//! Fast NDJSON (`lean4export` 3.1.0) record reader.
//!
//! Decimal integer parsing (`swar_digits`, `fast_u32`, `fast_u64`) uses Daniel Lemire's
//! 3-multiply SWAR 8-digit algorithm (https://lemire.me/blog/2022/01/21/swar-explained-parsing-eight-digits/).

use crate::ast::{Node, TermTag, HINT_ABBREV, HINT_OPAQUE};
use crate::decl::DeclKind;
use crate::env::Kernel;
use crate::error::{KResult, Verdict};
use crate::json::{parse_json, JsonVal};

/// Validate that a `natVal` JSON string matches `0|[1-9][0-9]*` strictly (lean4#16877).
#[inline]
pub fn is_valid_nat_decimal(s: &str) -> bool {
    let b = s.as_bytes();
    if b.is_empty() {
        return false;
    }
    if b.len() == 1 {
        return b[0].is_ascii_digit();
    }
    if !matches!(b[0], b'1'..=b'9') {
        return false;
    }
    b[1..].iter().all(|c| c.is_ascii_digit())
}

/// Decode a lowercase hexadecimal `byteArrayVal` string into bytes (lean4#16917).
/// Rejects odd lengths, uppercase hex digits, `0x` prefixes, and any non-hex characters.
pub fn decode_lowercase_hex(s: &str) -> KResult<Vec<u8>> {
    let b = s.as_bytes();
    if b.len() & 1 != 0 {
        return Err(Verdict::reject("byteArrayVal has odd hex length"));
    }
    let mut out = Vec::with_capacity(b.len() / 2);
    let mut i = 0usize;
    while i < b.len() {
        let hi = match b[i] {
            b'0'..=b'9' => b[i] - b'0',
            b'a'..=b'f' => b[i] - b'a' + 10,
            _ => {
                return Err(Verdict::reject(
                    "invalid lowercase hex digit in byteArrayVal",
                ))
            }
        };
        let lo = match b[i + 1] {
            b'0'..=b'9' => b[i + 1] - b'0',
            b'a'..=b'f' => b[i + 1] - b'a' + 10,
            _ => {
                return Err(Verdict::reject(
                    "invalid lowercase hex digit in byteArrayVal",
                ))
            }
        };
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

/// Read a little-endian `u64` from `ptr` (unaligned).
#[inline(always)]
unsafe fn load64(ptr: *const u8) -> u64 {
    (ptr as *const u64).read_unaligned().to_le()
}

/// Number of leading ASCII decimal digits (`'0'..='9'`) in a little-endian `u64` (0..=8).
#[inline(always)]
fn leading_digits(w: u64) -> u32 {
    let x = w ^ 0x3030_3030_3030_3030;
    let nondigit = (x | x.wrapping_add(0x0606_0606_0606_0606)) & 0xf0f0_f0f0_f0f0_f0f0;
    nondigit.trailing_zeros() >> 3
}

/// SWAR convert 8 packed decimal digit bytes (MSB-aligned in high bytes) into u64 value (3 multiplies).
#[inline(always)]
fn swar_digits(digits: u64) -> u64 {
    let pairs = (digits.wrapping_mul(2561) >> 8) & 0x00ff_00ff_00ff_00ff;
    let quads = (pairs.wrapping_mul(6_553_601) >> 16) & 0x0000_ffff_0000_ffff;
    quads.wrapping_mul((10_000u64 << 32) | 1) >> 32
}

/// Parse a compact JSON non-negative `u32` (< i32::MAX, no leading zero) starting at `p`.
/// Requires at least 16 readable bytes at `p`.
/// Returns `Some((value, next_ptr))` or `None` on mismatch.
#[inline(always)]
unsafe fn fast_u32(p: *const u8) -> Option<(u32, *const u8)> {
    let w = load64(p);
    let x = w ^ 0x3030_3030_3030_3030;
    let nondigit = (x | x.wrapping_add(0x0606_0606_0606_0606)) & 0xf0f0_f0f0_f0f0_f0f0;
    let tz = nondigit.trailing_zeros();
    let n = tz >> 3;
    if n == 0 {
        return None;
    }
    if n > 1 && (x & 0xff) == 0 {
        return None;
    }
    if n < 8 {
        let shift = 64 - (tz & !7);
        let val = swar_digits(x << shift);
        return Some((val as u32, p.add(n as usize)));
    }
    fast_u32_long(p.add(8), swar_digits(x))
}

#[cold]
#[inline(never)]
unsafe fn fast_u32_long(mut p: *const u8, mut val: u64) -> Option<(u32, *const u8)> {
    for _ in 0..2 {
        let c = *p;
        if !c.is_ascii_digit() {
            return Some((val as u32, p));
        }
        val = val * 10 + (c - b'0') as u64;
        p = p.add(1);
    }
    if (*p).is_ascii_digit() {
        return None;
    }
    if val < i32::MAX as u64 {
        Some((val as u32, p))
    } else {
        None
    }
}

/// Parse a compact JSON non-negative `u64` (up to 18 digits) starting at `p`.
#[inline(always)]
unsafe fn fast_u64(p: *const u8) -> Option<(u64, *const u8)> {
    let w = load64(p);
    let n = leading_digits(w);
    if n == 0 {
        return None;
    }
    if n > 1 && (w & 0xff) == b'0' as u64 {
        return None;
    }
    let d = w & 0x0f0f_0f0f_0f0f_0f0f;
    if n < 8 {
        return Some((swar_digits(d << (8 * (8 - n))), p.add(n as usize)));
    }
    let mut val = swar_digits(d);
    let mut q = p.add(8);
    let w2 = load64(q);
    let n2 = leading_digits(w2);
    if n2 == 0 {
        return Some((val, q));
    }
    let d2 = w2 & 0x0f0f_0f0f_0f0f_0f0f;
    if n2 < 8 {
        const POW10: [u64; 8] = [1, 10, 100, 1_000, 10_000, 100_000, 1_000_000, 10_000_000];
        val = val * POW10[n2 as usize] + swar_digits(d2 << (8 * (8 - n2)));
        return Some((val, q.add(n2 as usize)));
    }
    val = val * 100_000_000 + swar_digits(d2);
    q = q.add(8);
    for _ in 0..2 {
        let c = *q;
        if !c.is_ascii_digit() {
            return Some((val, q));
        }
        val = val * 10 + (c - b'0') as u64;
        q = q.add(1);
    }
    if (*q).is_ascii_digit() {
        None
    } else {
        Some((val, q))
    }
}

#[inline(always)]
unsafe fn match_bytes(p: *const u8, lit: &[u8]) -> Option<*const u8> {
    let len = lit.len();
    let mut i = 0;
    while i + 8 <= len {
        let a = load64(p.add(i));
        let b = load64(lit.as_ptr().add(i));
        if a != b {
            return None;
        }
        i += 8;
    }
    if i < len {
        let rem = len - i;
        let mask = (1u64 << (rem * 8)) - 1;
        let a = load64(p.add(i)) & mask;
        let mut b = 0u64;
        for j in 0..rem {
            b |= (*lit.get_unchecked(i + j) as u64) << (j * 8);
        }
        if a != b {
            return None;
        }
    }
    Some(p.add(len))
}

#[inline(always)]
unsafe fn skip_binder_info(p: *const u8) -> Option<*const u8> {
    // Matches `"default"`, `"implicit"`, `"instImplicit"`, `"strictImplicit"`
    match *p {
        b'd' => match_bytes(p, b"default\",\"body\":"),
        b'i' => {
            if *p.add(1) == b'm' {
                match_bytes(p, b"implicit\",\"body\":")
            } else {
                match_bytes(p, b"instImplicit\",\"body\":")
            }
        }
        b's' => match_bytes(p, b"strictImplicit\",\"body\":"),
        _ => None,
    }
}

/// Scan an ASCII-only unescaped JSON string up to `"` (rejecting `\` or control chars < 0x20 or non-ASCII >= 0x80 so UTF-8 validation is guaranteed trivial!).
#[inline(always)]
unsafe fn scan_simple_ascii_str<'a>(
    p: *const u8,
    limit: *const u8,
) -> Option<(&'a [u8], *const u8)> {
    let start = p;
    let mut q = p;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        use core::arch::x86_64::{
            __m256i, _mm256_cmpeq_epi8, _mm256_cmpgt_epi8, _mm256_loadu_si256,
            _mm256_movemask_epi8, _mm256_or_si256, _mm256_set1_epi8,
        };
        let space = _mm256_set1_epi8(0x20i8);
        let quote = _mm256_set1_epi8(b'"' as i8);
        let slash = _mm256_set1_epi8(b'\\' as i8);
        while limit.offset_from(q) >= 32 {
            let v = _mm256_loadu_si256(q as *const __m256i);
            let bad = _mm256_cmpgt_epi8(space, v);
            let is_q = _mm256_cmpeq_epi8(v, quote);
            let is_s = _mm256_cmpeq_epi8(v, slash);
            let mask =
                _mm256_movemask_epi8(_mm256_or_si256(bad, _mm256_or_si256(is_q, is_s))) as u32;
            if mask != 0 {
                let hit = q.add(mask.trailing_zeros() as usize);
                if *hit == b'"' {
                    let slice = std::slice::from_raw_parts(start, hit.offset_from(start) as usize);
                    return Some((slice, hit.add(1)));
                }
                return None;
            }
            q = q.add(32);
        }
    }
    while q < limit {
        let c = *q;
        if c == b'"' {
            let slice = std::slice::from_raw_parts(start, q.offset_from(start) as usize);
            return Some((slice, q.add(1)));
        }
        if c < 0x20 || c == b'\\' || c >= 0x80 {
            return None;
        }
        q = q.add(1);
    }
    None
}

impl Kernel {
    /// Import and check an mmap'd NDJSON file, periodically evicting already-parsed pages
    /// via `MADV_DONTNEED` and unmapping the file before Phase-2 verification.
    pub fn check_mmap(&mut self, guard: crate::sys::MmapGuard) -> KResult<()> {
        self.refresh_stack_limit();
        self.defer_decls = true;
        let stats = crate::env::stats_enabled();
        let t0 = if stats {
            Some(std::time::Instant::now())
        } else {
            None
        };
        let data = unsafe { std::slice::from_raw_parts(guard.ptr, guard.len) };
        let parse_res = self.parse_bytes_stream(data, true);
        let t_unmap = if stats {
            Some(std::time::Instant::now())
        } else {
            None
        };
        drop(guard);
        if let (Some(t0), Some(tu)) = (t0, t_unmap) {
            eprintln!(
                "phase1_mmap: total={:.3}s unmap={:.3}s",
                t0.elapsed().as_secs_f64(),
                tu.elapsed().as_secs_f64()
            );
        }
        let res = parse_res.and_then(|()| self.finalize_checks());
        self.defer_decls = false;
        res
    }

    /// Import and check an in-memory NDJSON byte buffer (e.g. from stdin or fallback read).
    pub fn check_bytes(&mut self, data: &[u8]) -> KResult<()> {
        self.refresh_stack_limit();
        self.defer_decls = true;
        let res = self
            .parse_bytes_stream(data, false)
            .and_then(|()| self.finalize_checks());
        self.defer_decls = false;
        res
    }

    fn finalize_checks(&mut self) -> KResult<()> {
        if (self.defer_decls || self.threads > 1) && !self.pending_decls.is_empty() {
            self.finish_parallel_checks()?;
        }
        if let Some(reason) = self.deferred_decline.take() {
            self.deferred_decline_seq = u32::MAX;
            return Err(Verdict::decline(reason));
        }
        Ok(())
    }

    fn parse_bytes_stream(&mut self, data: &[u8], is_mmap: bool) -> KResult<()> {
        if data.is_empty() {
            return Err(Verdict::reject("empty export"));
        }
        let stats = crate::env::stats_enabled();
        let t0 = if stats {
            Some(std::time::Instant::now())
        } else {
            None
        };
        self.reserve_for_file_size(data.len());
        let reserve_s = t0.map(|t| t.elapsed().as_secs_f64()).unwrap_or(0.0);
        // Line 1: header
        let first_nl = memchr_nl(data, 0).unwrap_or(data.len());
        let header_line = strip_cr(&data[..first_nl]);
        self.check_header(header_line)?;

        let pos = if first_nl < data.len() {
            first_nl + 1
        } else {
            data.len()
        };
        if self.threads >= 2
            && data.len() >= (32 << 20)
            && self.expr_intern.is_none()
            && self.exp_terms.is_empty()
            && self.try_parse_parallel_ndjson(data, pos, is_mmap, t0, reserve_s)?
        {
            return Ok(());
        }
        let mut line_no: usize = 1;
        let mut stat_fast_apps: usize = 0;
        let mut stat_fast_recs: usize = 0;
        let mut stat_slow_lines: usize = 0;
        let mut stat_slow_ns: u64 = 0;
        let mut stat_evict_ns: u64 = 0;

        // Safe fast-path limit: keep 64 bytes of readable tail room so unaligned `load64` never crosses buffer end.
        let safe_end = data.len().saturating_sub(64);
        let base = data.as_ptr();
        let end_ptr = unsafe { base.add(data.len()) };
        let safe_ptr = unsafe { base.add(safe_end) };

        const EVICT_STRIDE: usize = 32 << 20; // Evict parsed mmap pages every 32 MiB
        let mut evicted_end: usize = 0;
        let mut next_evict_ptr = if is_mmap {
            unsafe { base.add(EVICT_STRIDE.min(data.len())) }
        } else {
            end_ptr
        };

        let mut p = unsafe { base.add(pos) };
        while p < end_ptr {
            while p < safe_ptr {
                let w = unsafe { load64(p) };
                if w == u64::from_le_bytes(*b"{\"app\":{") || w == u64::from_le_bytes(*b"{\"forall")
                {
                    let run_limit = if is_mmap && next_evict_ptr < safe_ptr {
                        next_evict_ptr
                    } else {
                        safe_ptr
                    };
                    let (next_p, apps) = unsafe { self.fast_app_run(p, run_limit)? };
                    p = next_p;
                    line_no += apps;
                    if stats {
                        stat_fast_apps += apps;
                    }
                    if is_mmap && p >= next_evict_ptr {
                        let te = if stats {
                            Some(std::time::Instant::now())
                        } else {
                            None
                        };
                        let cur_off = unsafe { p.offset_from(base) as usize };
                        let aligned = cur_off & !4095usize;
                        if aligned > evicted_end {
                            unsafe {
                                crate::sys::madvise(
                                    base.add(evicted_end) as *mut u8,
                                    aligned - evicted_end,
                                    crate::sys::MADV_DONTNEED,
                                );
                            }
                            evicted_end = aligned;
                        }
                        next_evict_ptr =
                            unsafe { base.add((cur_off + EVICT_STRIDE).min(data.len())) };
                        if let Some(te) = te {
                            stat_evict_ns += te.elapsed().as_nanos() as u64;
                        }
                    }
                    if p >= safe_ptr {
                        break;
                    }
                    if apps > 0 {
                        continue;
                    }
                }
                line_no += 1;
                if let Some(next_p) = unsafe { self.try_fast_record(p, end_ptr)? } {
                    p = next_p;
                    if stats {
                        stat_fast_recs += 1;
                    }
                    if is_mmap && p >= next_evict_ptr {
                        let te = if stats {
                            Some(std::time::Instant::now())
                        } else {
                            None
                        };
                        let cur_off = unsafe { p.offset_from(base) as usize };
                        let aligned = cur_off & !4095usize;
                        if aligned > evicted_end {
                            unsafe {
                                crate::sys::madvise(
                                    base.add(evicted_end) as *mut u8,
                                    aligned - evicted_end,
                                    crate::sys::MADV_DONTNEED,
                                );
                            }
                            evicted_end = aligned;
                        }
                        next_evict_ptr =
                            unsafe { base.add((cur_off + EVICT_STRIDE).min(data.len())) };
                        if let Some(te) = te {
                            stat_evict_ns += te.elapsed().as_nanos() as u64;
                        }
                    }
                } else {
                    line_no -= 1;
                    break;
                }
            }
            if p >= end_ptr {
                break;
            }
            line_no += 1;
            let cur_pos = unsafe { p.offset_from(base) as usize };
            let nl = memchr_nl(data, cur_pos).unwrap_or(data.len());
            let line = strip_cr(&data[cur_pos..nl]);
            if !line.is_empty() {
                let ts = if stats {
                    Some(std::time::Instant::now())
                } else {
                    None
                };
                self.process_slow_line(line)
                    .map_err(|e| attach_line(e, line_no))?;
                if let Some(ts) = ts {
                    stat_slow_lines += 1;
                    stat_slow_ns += ts.elapsed().as_nanos() as u64;
                }
            }
            let next_pos = if nl < data.len() { nl + 1 } else { data.len() };
            p = unsafe { base.add(next_pos) };
        }
        if let Some(t0) = t0 {
            let total_s = t0.elapsed().as_secs_f64();
            let slow_s = (stat_slow_ns as f64) * 1e-9;
            let evict_s = (stat_evict_ns as f64) * 1e-9;
            let fast_s = (total_s - reserve_s - slow_s - evict_s).max(0.0);
            eprintln!(
                "phase1: total={total_s:.3}s (reserve={reserve_s:.3}s fast={fast_s:.3}s slow={slow_s:.3}s evict={evict_s:.3}s | apps={stat_fast_apps} recs={stat_fast_recs} slow_lines={stat_slow_lines})"
            );
        }
        Ok(())
    }

    fn check_header(&mut self, line: &[u8]) -> KResult<()> {
        let obj = parse_json(line)?;
        let meta = obj.req("meta")?;
        let fmt = meta.req("format")?;
        let ver = fmt.req("version")?.as_str()?;
        let parsed = match ver {
            "3.1.0" => (3, 1),
            "3.2.0" => (3, 2),
            _ => {
                return Err(Verdict::decline(format!(
                    "unsupported export format version {ver}"
                )));
            }
        };
        self.shared_mut().export_version = parsed;
        Ok(())
    }

    /// Parse an NDJSON stream (full export with header or incremental append chunk without header),
    /// interning all `in`/`il`/`ie` items via the SWAR fast path and invoking `on_decl` for each
    /// declaration record. Enforces identical linear backward-only ref order and duplicate-ID checks.
    pub(crate) fn parse_stream_items(
        &mut self,
        data: &[u8],
        expect_header: bool,
        mut on_decl: impl FnMut(&mut Self, &str, &JsonVal, usize) -> KResult<()>,
    ) -> KResult<()> {
        if data.is_empty() {
            if expect_header {
                return Err(Verdict::reject("empty export"));
            }
            return Ok(());
        }
        let mut pos = 0usize;
        let mut line_no: usize = 0;
        if expect_header {
            let first_nl = memchr_nl(data, 0).unwrap_or(data.len());
            let header_line = strip_cr(&data[..first_nl]);
            self.check_header(header_line)?;
            pos = if first_nl < data.len() {
                first_nl + 1
            } else {
                data.len()
            };
            line_no = 1;
        }

        let safe_end = data.len().saturating_sub(64);
        let base = data.as_ptr();
        let end_ptr = unsafe { base.add(data.len()) };
        let safe_ptr = unsafe { base.add(safe_end) };
        let mut p = unsafe { base.add(pos) };

        while p < end_ptr {
            while p < safe_ptr {
                line_no += 1;
                if let Some(next_p) = unsafe { self.try_fast_item(p, end_ptr)? } {
                    p = next_p;
                } else {
                    line_no -= 1;
                    break;
                }
            }
            if p >= end_ptr {
                break;
            }
            line_no += 1;
            let cur_pos = unsafe { p.offset_from(base) as usize };
            let nl = memchr_nl(data, cur_pos).unwrap_or(data.len());
            let line = strip_cr(&data[cur_pos..nl]);
            if !line.is_empty() {
                self.process_slow_item_or_decl(line, line_no, &mut on_decl)
                    .map_err(|e| attach_line(e, line_no))?;
            }
            let next_pos = if nl < data.len() { nl + 1 } else { data.len() };
            p = unsafe { base.add(next_pos) };
        }
        Ok(())
    }

    #[inline(always)]
    unsafe fn try_fast_item(&mut self, p: *const u8, end: *const u8) -> KResult<Option<*const u8>> {
        let w = load64(p);
        if w == u64::from_le_bytes(*b"{\"app\":{") {
            return self.fast_app(p);
        }
        let b2 = ((w >> 16) & 0xff) as u8;
        match b2 {
            b'i' => {
                let b3 = ((w >> 24) & 0xff) as u8;
                match b3 {
                    b'e' => self.fast_ie_first(p, end),
                    b'n' => self.fast_in(p, end),
                    b'l' => self.fast_il(p),
                    _ => Ok(None),
                }
            }
            b'f' => self.fast_forall(p),
            b'c' => self.fast_const(p, end),
            b'b' => self.fast_bvar(p),
            _ => Ok(None),
        }
    }

    fn process_slow_item_or_decl(
        &mut self,
        line: &[u8],
        line_no: usize,
        on_decl: &mut impl FnMut(&mut Self, &str, &JsonVal, usize) -> KResult<()>,
    ) -> KResult<()> {
        let obj = parse_json(line)?;
        if let Some(ie) = obj.get("ie") {
            let id_raw = ie.as_u32()?;
            let node = self.decode_json_expr(&obj)?;
            return self.add_node(id_raw, node);
        }
        if let Some(in_id) = obj.get("in") {
            let id_raw = in_id.as_u32()?;
            if let Some(s) = obj.get("str") {
                let pre = self.lookup_exp_name(s.req("pre")?.as_u32()?)?;
                let txt = s.req("str")?.as_str()?;
                let nid = self.shared_mut().names.intern_str(pre, txt.as_bytes());
                return self.register_exp_name(id_raw, nid);
            } else if let Some(n) = obj.get("num") {
                let pre = self.lookup_exp_name(n.req("pre")?.as_u32()?)?;
                let nid = match n.req("i")?.as_u64_or_big()? {
                    Ok(small) => self.shared_mut().names.intern_num(pre, small),
                    Err(big) => self.shared_mut().names.intern_bignum(pre, big),
                };
                return self.register_exp_name(id_raw, nid);
            } else {
                return Err(Verdict::reject("unknown name record"));
            }
        }
        if let Some(il) = obj.get("il") {
            let id_raw = il.as_u32()?;
            let lid = if let Some(s) = obj.get("succ") {
                let a = self.lookup_exp_level(s.as_u32()?)?;
                self.levels.mk_succ(a)
            } else if let Some(p) = obj.get("param") {
                let n = self.lookup_exp_name(p.as_u32()?)?;
                self.levels.mk_param(n)
            } else if let Some(m) = obj.get("max") {
                let arr = m.as_arr()?;
                if arr.len() != 2 {
                    return Err(Verdict::reject("max expects 2 levels"));
                }
                let a = self.lookup_exp_level(arr[0].as_u32()?)?;
                let b = self.lookup_exp_level(arr[1].as_u32()?)?;
                self.levels.mk_max(a, b)
            } else if let Some(im) = obj.get("imax") {
                let arr = im.as_arr()?;
                if arr.len() != 2 {
                    return Err(Verdict::reject("imax expects 2 levels"));
                }
                let a = self.lookup_exp_level(arr[0].as_u32()?)?;
                let b = self.lookup_exp_level(arr[1].as_u32()?)?;
                self.levels.mk_imax(a, b)
            } else {
                return Err(Verdict::reject("unknown level record"));
            };
            return self.register_exp_level(id_raw, lid);
        }
        let fields = obj.as_obj()?;
        if fields.len() != 1 {
            return Err(Verdict::reject("ambiguous declaration record"));
        }
        let (kind, data) = &fields[0];
        on_decl(self, kind.as_str(), data, line_no)
    }

    /// Ultra-fast SWAR record dispatcher.
    /// Returns `Ok(Some(next_ptr))` after `\n` if matched, `Ok(None)` to fall back to general JSON parser,
    /// or `Err(Verdict)` on a semantic/reference error.
    #[inline(always)]
    unsafe fn try_fast_record(
        &mut self,
        p: *const u8,
        end: *const u8,
    ) -> KResult<Option<*const u8>> {
        let w = load64(p);
        // Hot #1 (~80.4% of all lines!): `{"app":{"arg":A,"fn":F},"ie":ID}\n`
        if w == u64::from_le_bytes(*b"{\"app\":{") {
            return self.fast_app(p);
        }
        // Check byte 2 to dispatch directly!
        let b2 = ((w >> 16) & 0xff) as u8;
        match b2 {
            b'i' => {
                // `{"ie":...`, `{"in":...`, `{"il":...`
                let b3 = ((w >> 24) & 0xff) as u8;
                match b3 {
                    b'e' => self.fast_ie_first(p, end),
                    b'n' => self.fast_in(p, end),
                    b'l' => self.fast_il(p),
                    _ => Ok(None),
                }
            }
            b'f' => self.fast_forall(p),
            b'c' => self.fast_const(p, end),
            b'b' => self.fast_bvar(p),
            b't' => self.fast_thm(p, end),
            b'd' => self.fast_def(p, end),
            _ => Ok(None),
        }
    }

    /// `{"app":{"arg":A,"fn":F},"ie":ID}\n`
    #[inline(always)]
    unsafe fn fast_app(&mut self, p: *const u8) -> KResult<Option<*const u8>> {
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        {
            use core::arch::x86_64::{
                __m128i, _mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8, _mm_setr_epi8,
            };
            let prefix = _mm_setr_epi8(
                b'{' as i8, b'"' as i8, b'a' as i8, b'p' as i8, b'p' as i8, b'"' as i8, b':' as i8,
                b'{' as i8, b'"' as i8, b'a' as i8, b'r' as i8, b'g' as i8, b'"' as i8, b':' as i8,
                0, 0,
            );
            let v = _mm_loadu_si128(p as *const __m128i);
            if (_mm_movemask_epi8(_mm_cmpeq_epi8(v, prefix)) & 0x3fff) != 0x3fff {
                return Ok(None);
            }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
        if load64(p) != u64::from_le_bytes(*b"{\"app\":{")
            || load64(p.add(6)) != u64::from_le_bytes(*b":{\"arg\":")
        {
            return Ok(None);
        }
        let Some((arg_raw, q)) = fast_u32(p.add(14)) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b",\"fn\":") else {
            return Ok(None);
        };
        let Some((fn_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b"},\"ie\":") else {
            return Ok(None);
        };
        let Some((id_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        if *q != b'}' || *q.add(1) != b'\n' {
            return Ok(None);
        }
        let fn_id = self.lookup_exp_term(fn_raw)?;
        let arg_id = self.lookup_exp_term(arg_raw)?;
        self.add_app_node(id_raw, fn_id, arg_id)?;
        Ok(Some(q.add(2)))
    }

    #[cold]
    #[inline(never)]
    unsafe fn record_app_deep_support(
        sh: &mut crate::env::SharedEnv,
        new_id: u32,
        fn_id: u32,
        arg_id: u32,
        fn_sat: u8,
        arg_sat: u8,
    ) {
        let f_sup = if fn_sat < u8::MAX {
            fn_sat as u32
        } else {
            sh.deep_supports
                .get(&fn_id)
                .copied()
                .unwrap_or(u8::MAX as u32)
        };
        let a_sup = if arg_sat < u8::MAX {
            arg_sat as u32
        } else {
            sh.deep_supports
                .get(&arg_id)
                .copied()
                .unwrap_or(u8::MAX as u32)
        };
        sh.deep_supports.insert(new_id, f_sup.max(a_sup));
    }

    #[cold]
    #[inline(never)]
    unsafe fn fast_app_run_fallback(
        &mut self,
        mut p: *const u8,
        run_limit: *const u8,
    ) -> KResult<(*const u8, usize)> {
        let mut count = 0usize;
        while p < run_limit {
            let Some(next_p) = self.fast_app(p)? else {
                break;
            };
            p = next_p;
            count += 1;
            #[cfg(target_arch = "x86_64")]
            if (count & 3) == 0 {
                core::arch::x86_64::_mm_prefetch(
                    p.wrapping_add(256) as *const i8,
                    core::arch::x86_64::_MM_HINT_T0,
                );
            }
        }
        Ok((p, count))
    }

    #[inline(never)]
    unsafe fn fast_app_run(
        &mut self,
        mut p: *const u8,
        run_limit: *const u8,
    ) -> KResult<(*const u8, usize)> {
        // Cold-batch fast path: hoist `nodes`/`fact_masks` pointers, `len`, `cap`, and sequential
        // `next_raw` into registers so consecutive `{"app":...}` lines avoid per-line `Arc` loads,
        // `DenseIdMap` bookkeeping, `Vec::set_len`, and `expr_intern` checks.
        if self.expr_intern.is_none()
            && self.exp_terms.is_empty()
            && self.term_ids.sparse.is_empty()
            && (self.term_ids.dense_len as usize) + 1 == self.nodes.len()
        {
            #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
            let prefix = {
                use core::arch::x86_64::_mm_setr_epi8;
                _mm_setr_epi8(
                    b'{' as i8, b'"' as i8, b'a' as i8, b'p' as i8, b'p' as i8, b'"' as i8,
                    b':' as i8, b'{' as i8, b'"' as i8, b'a' as i8, b'r' as i8, b'g' as i8,
                    b'"' as i8, b':' as i8, 0, 0,
                )
            };
            let name_dense_len = self.name_ids.dense_len;
            let sh = self.shared_mut();
            let mut nodes_ptr = sh.nodes.as_mut_ptr();
            let mut masks_ptr = sh.fact_masks.as_mut_ptr();
            let mut cur_len = sh.nodes.len();
            let mut cap = sh.nodes.capacity().min(sh.fact_masks.capacity());
            let mut next_raw = (cur_len - 1) as u32;
            let mut count = 0usize;

            while p < run_limit {
                #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
                let is_app = {
                    use core::arch::x86_64::{
                        __m128i, _mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8,
                    };
                    let v = _mm_loadu_si128(p as *const __m128i);
                    (_mm_movemask_epi8(_mm_cmpeq_epi8(v, prefix)) & 0x3fff) == 0x3fff
                };
                #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
                let is_app = load64(p) == u64::from_le_bytes(*b"{\"app\":{")
                    && load64(p.add(6)) == u64::from_le_bytes(*b":{\"arg\":");

                if is_app {
                    let Some((arg_raw, q)) = fast_u32(p.add(14)) else {
                        break;
                    };
                    if (load64(q) & 0x0000_ffff_ffff_ffff) != u64::from_le_bytes(*b",\"fn\":\0\0") {
                        break;
                    }
                    let Some((fn_raw, q)) = fast_u32(q.add(6)) else {
                        break;
                    };
                    if (load64(q) & 0x00ff_ffff_ffff_ffff) != u64::from_le_bytes(*b"},\"ie\":\0") {
                        break;
                    }
                    let Some((id_raw, q)) = fast_u32(q.add(7)) else {
                        break;
                    };
                    if (q as *const u16).read_unaligned() != u16::from_ne_bytes(*b"}\n") {
                        break;
                    }
                    if id_raw != next_raw || fn_raw.max(arg_raw) >= next_raw {
                        // Sync registers and let the general path handle non-sequential/sparse/error IDs.
                        sh.nodes.set_len(cur_len);
                        sh.fact_masks.set_len(cur_len);
                        self.term_ids.dense_len = next_raw;
                        let (np, extra) = self.fast_app_run_fallback(p, p.add(1))?;
                        return Ok((np, count + extra));
                    }
                    if crate::error::unlikely(cur_len == cap) {
                        sh.nodes.set_len(cur_len);
                        sh.fact_masks.set_len(cur_len);
                        Self::grow_node_pair(sh);
                        nodes_ptr = sh.nodes.as_mut_ptr();
                        masks_ptr = sh.fact_masks.as_mut_ptr();
                        cap = sh.nodes.capacity().min(sh.fact_masks.capacity());
                    }
                    let fn_id = fn_raw + 1;
                    let arg_id = arg_raw + 1;
                    let arg_node = *nodes_ptr.add(arg_id as usize);
                    let bound = if arg_node.tag == TermTag::Bound {
                        arg_node.a + 1
                    } else {
                        0
                    };
                    let fn_node_ptr = nodes_ptr.add(fn_id as usize);
                    let fn_node = *fn_node_ptr;
                    if fn_node.tag == TermTag::App && fn_node.uses < 2 {
                        (*fn_node_ptr).uses = fn_node.uses + 1;
                    }
                    let slen = (fn_node.short_spine_len() + 1).min(crate::ast::SPINE_LIMIT);
                    let mask = *masks_ptr.add(fn_id as usize) | *masks_ptr.add(arg_id as usize);
                    let support_sat = fn_node.support_sat.max(arg_node.support_sat);
                    let level_flag = (fn_node.flags | arg_node.flags) & crate::ast::FLAG_LEVELDEP;
                    let flags = (slen << 3)
                        | level_flag
                        | (if support_sat == 0 {
                            crate::ast::FLAG_CLOSED
                        } else {
                            0
                        })
                        | (if (mask & 1) != 0 {
                            crate::ast::FLAG_READSZERO
                        } else {
                            0
                        });
                    *nodes_ptr.add(cur_len) = Node {
                        tag: TermTag::App,
                        flags,
                        uses: 0,
                        support_sat,
                        a: fn_id,
                        b: arg_id,
                        c: bound,
                    };
                    *masks_ptr.add(cur_len) = mask;
                    let new_id = cur_len as u32;
                    cur_len += 1;
                    next_raw += 1;
                    if crate::error::unlikely(support_sat == u8::MAX) {
                        sh.nodes.set_len(cur_len);
                        sh.fact_masks.set_len(cur_len);
                        Self::record_app_deep_support(
                            sh,
                            new_id,
                            fn_id,
                            arg_id,
                            fn_node.support_sat,
                            arg_node.support_sat,
                        );
                    }
                    p = q.add(2);
                    count += 1;
                    #[cfg(target_arch = "x86_64")]
                    if (count & 3) == 0 {
                        core::arch::x86_64::_mm_prefetch(
                            p.wrapping_add(256) as *const i8,
                            core::arch::x86_64::_MM_HINT_T0,
                        );
                    }
                    continue;
                }

                // Hot #2 (~10%) & #3 (~6%): `{"ie":ID,"lam":...}` and `{"forallE":...,"ie":ID}`
                let w = load64(p);
                let (tag, id_raw, name_raw, ty_raw, body_raw, next_p) =
                    if (w & 0x0000_ffff_ffff_ffff) == u64::from_le_bytes(*b"{\"ie\":\0\0") {
                        let Some((id_raw, q)) = fast_u32(p.add(6)) else {
                            break;
                        };
                        let Some(q) = match_bytes(q, b",\"lam\":{\"binderInfo\":\"") else {
                            break;
                        };
                        let Some(q) = skip_binder_info(q) else {
                            break;
                        };
                        let Some((body_raw, q)) = fast_u32(q) else {
                            break;
                        };
                        let Some(q) = match_bytes(q, b",\"name\":") else {
                            break;
                        };
                        let Some((name_raw, q)) = fast_u32(q) else {
                            break;
                        };
                        let Some(q) = match_bytes(q, b",\"type\":") else {
                            break;
                        };
                        let Some((ty_raw, q)) = fast_u32(q) else {
                            break;
                        };
                        if *q != b'}' || *q.add(1) != b'}' || *q.add(2) != b'\n' {
                            break;
                        }
                        (TermTag::Lam, id_raw, name_raw, ty_raw, body_raw, q.add(3))
                    } else if w == u64::from_le_bytes(*b"{\"forall") {
                        let Some(q) = match_bytes(p, b"{\"forallE\":{\"binderInfo\":\"") else {
                            break;
                        };
                        let Some(q) = skip_binder_info(q) else {
                            break;
                        };
                        let Some((body_raw, q)) = fast_u32(q) else {
                            break;
                        };
                        let Some(q) = match_bytes(q, b",\"name\":") else {
                            break;
                        };
                        let Some((name_raw, q)) = fast_u32(q) else {
                            break;
                        };
                        let Some(q) = match_bytes(q, b",\"type\":") else {
                            break;
                        };
                        let Some((ty_raw, q)) = fast_u32(q) else {
                            break;
                        };
                        let Some(q) = match_bytes(q, b"},\"ie\":") else {
                            break;
                        };
                        let Some((id_raw, q)) = fast_u32(q) else {
                            break;
                        };
                        if (q as *const u16).read_unaligned() != u16::from_ne_bytes(*b"}\n") {
                            break;
                        }
                        (TermTag::Pi, id_raw, name_raw, ty_raw, body_raw, q.add(2))
                    } else {
                        break;
                    };

                if id_raw != next_raw
                    || ty_raw.max(body_raw) >= next_raw
                    || name_raw >= name_dense_len
                {
                    break;
                }
                let ty_id = ty_raw + 1;
                let body_id = body_raw + 1;
                let ty_node = *nodes_ptr.add(ty_id as usize);
                let body_node = *nodes_ptr.add(body_id as usize);
                if crate::error::unlikely(
                    ty_node.support_sat == u8::MAX || body_node.support_sat == u8::MAX,
                ) {
                    break;
                }
                if crate::error::unlikely(cur_len == cap) {
                    sh.nodes.set_len(cur_len);
                    sh.fact_masks.set_len(cur_len);
                    Self::grow_node_pair(sh);
                    nodes_ptr = sh.nodes.as_mut_ptr();
                    masks_ptr = sh.fact_masks.as_mut_ptr();
                    cap = sh.nodes.capacity().min(sh.fact_masks.capacity());
                }
                let dm = *masks_ptr.add(ty_id as usize);
                let bm = *masks_ptr.add(body_id as usize);
                let under = (bm >> 1) | (((body_node.support_sat > 64) as u64) << 63);
                let mask = dm | under;
                let support_sat = ty_node
                    .support_sat
                    .max(body_node.support_sat.saturating_sub(1));
                let level_flag = (ty_node.flags | body_node.flags) & crate::ast::FLAG_LEVELDEP;
                let flags = level_flag
                    | (if support_sat == 0 {
                        crate::ast::FLAG_CLOSED
                    } else {
                        0
                    })
                    | (if (mask & 1) != 0 {
                        crate::ast::FLAG_READSZERO
                    } else {
                        0
                    });
                *nodes_ptr.add(cur_len) = Node {
                    tag,
                    flags,
                    uses: 0,
                    support_sat,
                    a: ty_id,
                    b: body_id,
                    c: 0,
                };
                *masks_ptr.add(cur_len) = mask;
                cur_len += 1;
                next_raw += 1;
                p = next_p;
                count += 1;
            }
            sh.nodes.set_len(cur_len);
            sh.fact_masks.set_len(cur_len);
            self.term_ids.dense_len = next_raw;
            return Ok((p, count));
        }
        self.fast_app_run_fallback(p, run_limit)
    }

    /// `{"ie":ID,"lam":...}` / `{"ie":ID,"letE":...}` / `{"ie":ID,"proj":...}` / `{"ie":ID,"sort":L}` / `natVal` / `strVal` / `mdata`
    #[inline(never)]
    unsafe fn fast_ie_first(&mut self, p: *const u8, end: *const u8) -> KResult<Option<*const u8>> {
        let Some(q) = match_bytes(p, b"{\"ie\":") else {
            return Ok(None);
        };
        let Some((id_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        if *q != b',' || *q.add(1) != b'"' {
            return Ok(None);
        }
        let q2 = q.add(2);
        match *q2 {
            b'l' => {
                if *q2.add(1) == b'a' {
                    // `lam":{"binderInfo":"...","body":B,"name":N,"type":T}}\n`
                    let Some(q) = match_bytes(q2, b"lam\":{\"binderInfo\":\"") else {
                        return Ok(None);
                    };
                    let Some(q) = skip_binder_info(q) else {
                        return Ok(None);
                    };
                    let Some((body_raw, q)) = fast_u32(q) else {
                        return Ok(None);
                    };
                    let Some(q) = match_bytes(q, b",\"name\":") else {
                        return Ok(None);
                    };
                    let Some((name_raw, q)) = fast_u32(q) else {
                        return Ok(None);
                    };
                    let Some(q) = match_bytes(q, b",\"type\":") else {
                        return Ok(None);
                    };
                    let Some((ty_raw, q)) = fast_u32(q) else {
                        return Ok(None);
                    };
                    if *q != b'}' || *q.add(1) != b'}' || *q.add(2) != b'\n' {
                        return Ok(None);
                    }
                    let _ = self.lookup_exp_name(name_raw)?;
                    let ty = self.lookup_exp_term(ty_raw)?;
                    let body = self.lookup_exp_term(body_raw)?;
                    self.add_node(id_raw, Node::new(TermTag::Lam, ty, body, 0))?;
                    Ok(Some(q.add(3)))
                } else {
                    // `letE":{"body":B,"name":N,"nondep":false|true,"type":T,"value":V}}\n`
                    let Some(q) = match_bytes(q2, b"letE\":{\"body\":") else {
                        return Ok(None);
                    };
                    let Some((body_raw, q)) = fast_u32(q) else {
                        return Ok(None);
                    };
                    let Some(q) = match_bytes(q, b",\"name\":") else {
                        return Ok(None);
                    };
                    let Some((name_raw, q)) = fast_u32(q) else {
                        return Ok(None);
                    };
                    let q = if let Some(q) = match_bytes(q, b",\"nondep\":false,\"type\":") {
                        q
                    } else if let Some(q) = match_bytes(q, b",\"nondep\":true,\"type\":") {
                        q
                    } else {
                        return Ok(None);
                    };
                    let Some((ty_raw, q)) = fast_u32(q) else {
                        return Ok(None);
                    };
                    let Some(q) = match_bytes(q, b",\"value\":") else {
                        return Ok(None);
                    };
                    let Some((val_raw, q)) = fast_u32(q) else {
                        return Ok(None);
                    };
                    if *q != b'}' || *q.add(1) != b'}' || *q.add(2) != b'\n' {
                        return Ok(None);
                    }
                    let _ = self.lookup_exp_name(name_raw)?;
                    let ty = self.lookup_exp_term(ty_raw)?;
                    let val = self.lookup_exp_term(val_raw)?;
                    let body = self.lookup_exp_term(body_raw)?;
                    self.add_node(id_raw, Node::new(TermTag::Let, ty, val, body))?;
                    Ok(Some(q.add(3)))
                }
            }
            b'p' => {
                // `proj":{"idx":I,"struct":S,"typeName":N}}\n`
                let Some(q) = match_bytes(q2, b"proj\":{\"idx\":") else {
                    return Ok(None);
                };
                let Some((idx_val, q)) = fast_u32(q) else {
                    return Ok(None);
                };
                let Some(q) = match_bytes(q, b",\"struct\":") else {
                    return Ok(None);
                };
                let Some((s_raw, q)) = fast_u32(q) else {
                    return Ok(None);
                };
                let Some(q) = match_bytes(q, b",\"typeName\":") else {
                    return Ok(None);
                };
                let Some((tn_raw, q)) = fast_u32(q) else {
                    return Ok(None);
                };
                if *q != b'}' || *q.add(1) != b'}' || *q.add(2) != b'\n' {
                    return Ok(None);
                }
                let tn = self.lookup_exp_name(tn_raw)?;
                let st = self.lookup_exp_term(s_raw)?;
                self.add_node(id_raw, Node::new(TermTag::Proj, tn, idx_val, st))?;
                Ok(Some(q.add(3)))
            }
            b's' => {
                // `sort":L}\n` or `strVal":"..."}\n`
                if let Some(q) = match_bytes(q2, b"sort\":") {
                    let Some((lev_raw, q)) = fast_u32(q) else {
                        return Ok(None);
                    };
                    if *q != b'}' || *q.add(1) != b'\n' {
                        return Ok(None);
                    }
                    let lev = self.lookup_exp_level(lev_raw)?;
                    self.add_node(id_raw, Node::new(TermTag::Sort, lev, 0, 0))?;
                    return Ok(Some(q.add(2)));
                }
                if let Some(q) = match_bytes(q2, b"strVal\":\"") {
                    if q >= end.sub(3) {
                        return Ok(None);
                    }
                    let Some((s_bytes, q)) = scan_simple_ascii_str(q, end.sub(3)) else {
                        return Ok(None);
                    };
                    if *q != b'}' || *q.add(1) != b'\n' {
                        return Ok(None);
                    }
                    let txt = std::str::from_utf8_unchecked(s_bytes).to_owned();
                    let idx = self.intern_literal(txt);
                    self.add_node(id_raw, Node::new(TermTag::StrLit, idx, 0, 0))?;
                    return Ok(Some(q.add(2)));
                }
                Ok(None)
            }
            b'n' => {
                // `natVal":"DIGITS"}\n`
                let Some(q) = match_bytes(q2, b"natVal\":\"") else {
                    return Ok(None);
                };
                if q >= end.sub(3) {
                    return Ok(None);
                }
                let Some((s_bytes, q)) = scan_simple_ascii_str(q, end.sub(3)) else {
                    return Ok(None);
                };
                if *q != b'}' || *q.add(1) != b'\n' {
                    return Ok(None);
                }
                let txt = std::str::from_utf8_unchecked(s_bytes);
                if !is_valid_nat_decimal(txt) {
                    return Err(Verdict::reject("invalid natVal decimal string"));
                }
                let idx = self.intern_literal(txt.to_owned());
                self.add_node(id_raw, Node::new(TermTag::NatLit, idx, 0, 0))?;
                Ok(Some(q.add(2)))
            }
            b'b' => {
                // `byteArrayVal":"<lowercase hex>"}\n`
                let Some(q) = match_bytes(q2, b"byteArrayVal\":\"") else {
                    return Ok(None);
                };
                if q >= end.sub(3) {
                    return Ok(None);
                }
                let Some((s_bytes, q)) = scan_simple_ascii_str(q, end.sub(3)) else {
                    return Ok(None);
                };
                if *q != b'}' || *q.add(1) != b'\n' {
                    return Ok(None);
                }
                let txt = std::str::from_utf8_unchecked(s_bytes);
                let bytes = decode_lowercase_hex(txt)?;
                let idx = self.intern_byte_literal(bytes);
                self.add_node(id_raw, Node::new(TermTag::ByteArrayLit, idx, 0, 0))?;
                Ok(Some(q.add(2)))
            }
            b'm' => {
                // `mdata":{"data":[],"expr":E}}\n`
                let Some(q) = match_bytes(q2, b"mdata\":{\"data\":[],\"expr\":") else {
                    return Ok(None);
                };
                if q >= end.sub(16) {
                    return Ok(None);
                }
                let Some((e_raw, q)) = fast_u32(q) else {
                    return Ok(None);
                };
                if *q != b'}' || *q.add(1) != b'}' || *q.add(2) != b'\n' {
                    return Ok(None);
                }
                let e = self.lookup_exp_term(e_raw)?;
                self.add_node(id_raw, Node::new(TermTag::Annot, e, 0, 0))?;
                Ok(Some(q.add(3)))
            }
            _ => Ok(None),
        }
    }

    /// `{"forallE":{"binderInfo":"...","body":B,"name":N,"type":T},"ie":ID}\n`
    #[inline(never)]
    unsafe fn fast_forall(&mut self, p: *const u8) -> KResult<Option<*const u8>> {
        let Some(q) = match_bytes(p, b"{\"forallE\":{\"binderInfo\":\"") else {
            return Ok(None);
        };
        let Some(q) = skip_binder_info(q) else {
            return Ok(None);
        };
        let Some((body_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b",\"name\":") else {
            return Ok(None);
        };
        let Some((name_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b",\"type\":") else {
            return Ok(None);
        };
        let Some((ty_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b"},\"ie\":") else {
            return Ok(None);
        };
        let Some((id_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        if *q != b'}' || *q.add(1) != b'\n' {
            return Ok(None);
        }
        let _ = self.lookup_exp_name(name_raw)?;
        let ty = self.lookup_exp_term(ty_raw)?;
        let body = self.lookup_exp_term(body_raw)?;
        self.add_node(id_raw, Node::new(TermTag::Pi, ty, body, 0))?;
        Ok(Some(q.add(2)))
    }

    /// `{"const":{"name":N,"us":[...]},"ie":ID}\n`
    #[inline(never)]
    unsafe fn fast_const(&mut self, p: *const u8, end: *const u8) -> KResult<Option<*const u8>> {
        let Some(q) = match_bytes(p, b"{\"const\":{\"name\":") else {
            return Ok(None);
        };
        let Some((name_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(mut q) = match_bytes(q, b",\"us\":[") else {
            return Ok(None);
        };
        let mut us = [0u32; 8];
        let mut nus = 0usize;
        if *q != b']' {
            loop {
                if q.add(16) > end || nus >= 8 {
                    return Ok(None);
                }
                let Some((l_raw, next_q)) = fast_u32(q) else {
                    return Ok(None);
                };
                us[nus] = self.lookup_exp_level(l_raw)?;
                nus += 1;
                q = next_q;
                if *q == b',' {
                    q = q.add(1);
                } else if *q == b']' {
                    break;
                } else {
                    return Ok(None);
                }
            }
        }
        q = q.add(1); // ']'
        if q.add(24) > end {
            return Ok(None);
        }
        let Some(q) = match_bytes(q, b"},\"ie\":") else {
            return Ok(None);
        };
        let Some((id_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        if *q != b'}' || *q.add(1) != b'\n' {
            return Ok(None);
        }
        let name_id = self.lookup_exp_name(name_raw)?;
        let us_id = if nus == 0 {
            0
        } else {
            self.levels.intern_list(&us[..nus])
        };
        self.add_node(id_raw, Node::new(TermTag::Const, name_id, us_id, 0))?;
        Ok(Some(q.add(2)))
    }

    /// `{"bvar":K,"ie":ID}\n`
    #[inline(always)]
    unsafe fn fast_bvar(&mut self, p: *const u8) -> KResult<Option<*const u8>> {
        let Some(q) = match_bytes(p, b"{\"bvar\":") else {
            return Ok(None);
        };
        let Some((idx, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b",\"ie\":") else {
            return Ok(None);
        };
        let Some((id_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        if *q != b'}' || *q.add(1) != b'\n' {
            return Ok(None);
        }
        self.add_node(id_raw, Node::new(TermTag::Bound, idx, 0, 0))?;
        Ok(Some(q.add(2)))
    }

    /// `{"in":ID,"str":{"pre":P,"str":"..."}}` or `{"in":ID,"num":{"i":K,"pre":P}}`
    #[inline(never)]
    unsafe fn fast_in(&mut self, p: *const u8, end: *const u8) -> KResult<Option<*const u8>> {
        let Some(q) = match_bytes(p, b"{\"in\":") else {
            return Ok(None);
        };
        let Some((id_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        if let Some(q) = match_bytes(q, b",\"str\":{\"pre\":") {
            let Some((pre_raw, q)) = fast_u32(q) else {
                return Ok(None);
            };
            let Some(q) = match_bytes(q, b",\"str\":\"") else {
                return Ok(None);
            };
            let Some((s_bytes, q)) = scan_simple_ascii_str(q, end.sub(8)) else {
                return Ok(None);
            };
            if *q != b'}' || *q.add(1) != b'}' || *q.add(2) != b'\n' {
                return Ok(None);
            }
            let pre_id = self.lookup_exp_name(pre_raw)?;
            let nid = self.shared_mut().names.intern_str(pre_id, s_bytes);
            self.register_exp_name(id_raw, nid)?;
            return Ok(Some(q.add(3)));
        }
        if let Some(q) = match_bytes(q, b",\"num\":{\"i\":") {
            let Some((num_val, q)) = fast_u64(q) else {
                return Ok(None);
            };
            let Some(q) = match_bytes(q, b",\"pre\":") else {
                return Ok(None);
            };
            let Some((pre_raw, q)) = fast_u32(q) else {
                return Ok(None);
            };
            if *q != b'}' || *q.add(1) != b'}' || *q.add(2) != b'\n' {
                return Ok(None);
            }
            let pre_id = self.lookup_exp_name(pre_raw)?;
            let nid = self.shared_mut().names.intern_num(pre_id, num_val);
            self.register_exp_name(id_raw, nid)?;
            return Ok(Some(q.add(3)));
        }
        Ok(None)
    }

    /// `{"il":ID,"succ":L}` / `{"il":ID,"param":N}` / `{"il":ID,"max":[A,B]}` / `{"il":ID,"imax":[A,B]}`
    #[inline(never)]
    unsafe fn fast_il(&mut self, p: *const u8) -> KResult<Option<*const u8>> {
        let Some(q) = match_bytes(p, b"{\"il\":") else {
            return Ok(None);
        };
        let Some((id_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        if let Some(q) = match_bytes(q, b",\"succ\":") {
            let Some((a_raw, q)) = fast_u32(q) else {
                return Ok(None);
            };
            if *q != b'}' || *q.add(1) != b'\n' {
                return Ok(None);
            }
            let a = self.lookup_exp_level(a_raw)?;
            let lid = self.levels.mk_succ(a);
            self.register_exp_level(id_raw, lid)?;
            return Ok(Some(q.add(2)));
        }
        if let Some(q) = match_bytes(q, b",\"param\":") {
            let Some((n_raw, q)) = fast_u32(q) else {
                return Ok(None);
            };
            if *q != b'}' || *q.add(1) != b'\n' {
                return Ok(None);
            }
            let nid = self.lookup_exp_name(n_raw)?;
            let lid = self.levels.mk_param(nid);
            self.register_exp_level(id_raw, lid)?;
            return Ok(Some(q.add(2)));
        }
        let (is_max, q) = if let Some(q) = match_bytes(q, b",\"max\":[") {
            (true, q)
        } else if let Some(q) = match_bytes(q, b",\"imax\":[") {
            (false, q)
        } else {
            return Ok(None);
        };
        let Some((a_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        if *q != b',' {
            return Ok(None);
        }
        let Some((b_raw, q)) = fast_u32(q.add(1)) else {
            return Ok(None);
        };
        if *q != b']' || *q.add(1) != b'}' || *q.add(2) != b'\n' {
            return Ok(None);
        }
        let a = self.lookup_exp_level(a_raw)?;
        let b = self.lookup_exp_level(b_raw)?;
        let lid = if is_max {
            self.levels.mk_max(a, b)
        } else {
            self.levels.mk_imax(a, b)
        };
        self.register_exp_level(id_raw, lid)?;
        Ok(Some(q.add(3)))
    }

    /// `{"thm":{"all":[N],"levelParams":[...],"name":N,"type":T,"value":V}}\n`
    #[inline(never)]
    unsafe fn fast_thm(&mut self, p: *const u8, end: *const u8) -> KResult<Option<*const u8>> {
        let Some(q) = match_bytes(p, b"{\"thm\":{\"all\":[") else {
            return Ok(None);
        };
        let Some((_, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(mut q) = match_bytes(q, b"],\"levelParams\":[") else {
            return Ok(None);
        };
        self.param_buf.clear();
        if *q != b']' {
            loop {
                if q.add(24) > end {
                    return Ok(None);
                }
                let Some((lp, next_q)) = fast_u32(q) else {
                    return Ok(None);
                };
                self.param_buf.push(lp);
                q = next_q;
                if *q == b',' {
                    q = q.add(1);
                } else if *q == b']' {
                    break;
                } else {
                    return Ok(None);
                }
            }
        }
        q = q.add(1);
        if q.add(48) > end {
            return Ok(None);
        }
        let Some(q) = match_bytes(q, b",\"name\":") else {
            return Ok(None);
        };
        let Some((name_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b",\"type\":") else {
            return Ok(None);
        };
        let Some((ty_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b",\"value\":") else {
            return Ok(None);
        };
        let Some((val_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        if *q != b'}' || *q.add(1) != b'}' || *q.add(2) != b'\n' {
            return Ok(None);
        }
        self.check_constant_fast(DeclKind::Thm, name_raw, ty_raw, Some(val_raw), HINT_OPAQUE)?;
        Ok(Some(q.add(3)))
    }

    /// `{"def":{"all":[N],"hints":...,"levelParams":[...],"name":N,"safety":"safe","type":T,"value":V}}\n`
    #[inline(never)]
    unsafe fn fast_def(&mut self, p: *const u8, end: *const u8) -> KResult<Option<*const u8>> {
        let Some(q) = match_bytes(p, b"{\"def\":{\"all\":[") else {
            return Ok(None);
        };
        let Some((_, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b"],\"hints\":") else {
            return Ok(None);
        };
        let (hint, q) = if let Some(q) = match_bytes(q, b"\"abbrev\"") {
            (HINT_ABBREV, q)
        } else if let Some(q) = match_bytes(q, b"\"opaque\"") {
            (HINT_OPAQUE, q)
        } else if let Some(q) = match_bytes(q, b"{\"regular\":") {
            let Some((h, q)) = fast_u32(q) else {
                return Ok(None);
            };
            if *q != b'}' {
                return Ok(None);
            }
            (h.saturating_add(1).min(HINT_ABBREV - 1), q.add(1))
        } else {
            return Ok(None);
        };
        if q.add(48) > end {
            return Ok(None);
        }
        let Some(mut q) = match_bytes(q, b",\"levelParams\":[") else {
            return Ok(None);
        };
        self.param_buf.clear();
        if *q != b']' {
            loop {
                if q.add(24) > end {
                    return Ok(None);
                }
                let Some((lp, next_q)) = fast_u32(q) else {
                    return Ok(None);
                };
                self.param_buf.push(lp);
                q = next_q;
                if *q == b',' {
                    q = q.add(1);
                } else if *q == b']' {
                    break;
                } else {
                    return Ok(None);
                }
            }
        }
        q = q.add(1);
        if q.add(64) > end {
            return Ok(None);
        }
        let Some(q) = match_bytes(q, b",\"name\":") else {
            return Ok(None);
        };
        let Some((name_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b",\"safety\":\"safe\",\"type\":") else {
            return Ok(None);
        };
        let Some((ty_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        let Some(q) = match_bytes(q, b",\"value\":") else {
            return Ok(None);
        };
        let Some((val_raw, q)) = fast_u32(q) else {
            return Ok(None);
        };
        if *q != b'}' || *q.add(1) != b'}' || *q.add(2) != b'\n' {
            return Ok(None);
        }
        self.check_constant_fast(DeclKind::Def, name_raw, ty_raw, Some(val_raw), hint)?;
        Ok(Some(q.add(3)))
    }

    #[inline(never)]
    fn process_slow_line(&mut self, line: &[u8]) -> KResult<()> {
        let obj = parse_json(line)?;
        if let Some(ie) = obj.get("ie") {
            let id_raw = ie.as_u32()?;
            let node = self.decode_json_expr(&obj)?;
            return self.add_node(id_raw, node);
        }
        if let Some(in_id) = obj.get("in") {
            let id_raw = in_id.as_u32()?;
            if let Some(s) = obj.get("str") {
                let pre = self.lookup_exp_name(s.req("pre")?.as_u32()?)?;
                let txt = s.req("str")?.as_str()?;
                let nid = self.shared_mut().names.intern_str(pre, txt.as_bytes());
                return self.register_exp_name(id_raw, nid);
            } else if let Some(n) = obj.get("num") {
                let pre = self.lookup_exp_name(n.req("pre")?.as_u32()?)?;
                let nid = match n.req("i")?.as_u64_or_big()? {
                    Ok(small) => self.shared_mut().names.intern_num(pre, small),
                    Err(big) => self.shared_mut().names.intern_bignum(pre, big),
                };
                return self.register_exp_name(id_raw, nid);
            } else {
                return Err(Verdict::reject("unknown name record"));
            }
        }
        if let Some(il) = obj.get("il") {
            let id_raw = il.as_u32()?;
            let lid = if let Some(s) = obj.get("succ") {
                let a = self.lookup_exp_level(s.as_u32()?)?;
                self.levels.mk_succ(a)
            } else if let Some(p) = obj.get("param") {
                let n = self.lookup_exp_name(p.as_u32()?)?;
                self.levels.mk_param(n)
            } else if let Some(m) = obj.get("max") {
                let arr = m.as_arr()?;
                if arr.len() != 2 {
                    return Err(Verdict::reject("max expects 2 levels"));
                }
                let a = self.lookup_exp_level(arr[0].as_u32()?)?;
                let b = self.lookup_exp_level(arr[1].as_u32()?)?;
                self.levels.mk_max(a, b)
            } else if let Some(im) = obj.get("imax") {
                let arr = im.as_arr()?;
                if arr.len() != 2 {
                    return Err(Verdict::reject("imax expects 2 levels"));
                }
                let a = self.lookup_exp_level(arr[0].as_u32()?)?;
                let b = self.lookup_exp_level(arr[1].as_u32()?)?;
                self.levels.mk_imax(a, b)
            } else {
                return Err(Verdict::reject("unknown level record"));
            };
            return self.register_exp_level(id_raw, lid);
        }
        let fields = obj.as_obj()?;
        if fields.len() != 1 {
            return Err(Verdict::reject("ambiguous declaration record"));
        }
        let (kind, data) = &fields[0];
        self.check_json_decl(kind.as_str(), data)
    }

    fn decode_json_expr(&mut self, obj: &JsonVal) -> KResult<Node> {
        if let Some(d) = obj.get("app") {
            let fn_id = self.lookup_exp_term(d.req("fn")?.as_u32()?)?;
            let arg_id = self.lookup_exp_term(d.req("arg")?.as_u32()?)?;
            return Ok(Node::new(TermTag::App, fn_id, arg_id, 0));
        }
        if let Some(d) = obj.get("const") {
            let name = self.lookup_exp_name(d.req("name")?.as_u32()?)?;
            let us_arr = d.req("us")?.as_arr()?;
            let mut us = Vec::with_capacity(us_arr.len());
            for x in us_arr {
                us.push(self.lookup_exp_level(x.as_u32()?)?);
            }
            let us_id = self.levels.intern_list(&us);
            return Ok(Node::new(TermTag::Const, name, us_id, 0));
        }
        if let Some(d) = obj.get("forallE") {
            let _ = self.lookup_exp_name(d.req("name")?.as_u32()?)?;
            let ty = self.lookup_exp_term(d.req("type")?.as_u32()?)?;
            let body = self.lookup_exp_term(d.req("body")?.as_u32()?)?;
            return Ok(Node::new(TermTag::Pi, ty, body, 0));
        }
        if let Some(d) = obj.get("lam") {
            let _ = self.lookup_exp_name(d.req("name")?.as_u32()?)?;
            let ty = self.lookup_exp_term(d.req("type")?.as_u32()?)?;
            let body = self.lookup_exp_term(d.req("body")?.as_u32()?)?;
            return Ok(Node::new(TermTag::Lam, ty, body, 0));
        }
        if let Some(v) = obj.get("bvar") {
            let idx = v.as_u32()?;
            return Ok(Node::new(TermTag::Bound, idx, 0, 0));
        }
        if let Some(v) = obj.get("sort") {
            let l = self.lookup_exp_level(v.as_u32()?)?;
            return Ok(Node::new(TermTag::Sort, l, 0, 0));
        }
        if let Some(d) = obj.get("letE") {
            let _ = self.lookup_exp_name(d.req("name")?.as_u32()?)?;
            let ty = self.lookup_exp_term(d.req("type")?.as_u32()?)?;
            let val = self.lookup_exp_term(d.req("value")?.as_u32()?)?;
            let body = self.lookup_exp_term(d.req("body")?.as_u32()?)?;
            return Ok(Node::new(TermTag::Let, ty, val, body));
        }
        if let Some(d) = obj.get("proj") {
            let tn = self.lookup_exp_name(d.req("typeName")?.as_u32()?)?;
            let idx = d.req("idx")?.as_u32()?;
            let s = self.lookup_exp_term(d.req("struct")?.as_u32()?)?;
            return Ok(Node::new(TermTag::Proj, tn, idx, s));
        }
        if let Some(v) = obj.get("natVal") {
            let s = v.as_str()?;
            if !is_valid_nat_decimal(s) {
                return Err(Verdict::reject("invalid natVal decimal string"));
            }
            let idx = self.intern_literal(s.to_owned());
            return Ok(Node::new(TermTag::NatLit, idx, 0, 0));
        }
        if let Some(v) = obj.get("strVal") {
            let idx = self.intern_literal(v.as_str()?.to_owned());
            return Ok(Node::new(TermTag::StrLit, idx, 0, 0));
        }
        if let Some(v) = obj.get("byteArrayVal") {
            let s = v.as_str()?;
            let bytes = decode_lowercase_hex(s)?;
            let idx = self.intern_byte_literal(bytes);
            return Ok(Node::new(TermTag::ByteArrayLit, idx, 0, 0));
        }
        if let Some(d) = obj.get("mdata") {
            let e = self.lookup_exp_term(d.req("expr")?.as_u32()?)?;
            return Ok(Node::new(TermTag::Annot, e, 0, 0));
        }
        Err(Verdict::decline("unknown expression kind"))
    }

    /// Zero-copy parallel chunked NDJSON parser for `-j N` (`N >= 2`) on large (`>= 32 MiB`) exports.
    ///
    /// Pass 1 (parallel across `N` workers): splits the `mmap` buffer into `N` newline-aligned chunks
    /// and decodes `app`, `ie:lam`, `forallE`, and `bvar` (~94–95% of all lines) directly into disjoint
    /// `&mut [Node]` slices of `SharedEnv::nodes`, recording the remaining ~5% (`in`, `il`, `const`,
    /// `letE`, `proj`, `sort`, `def`, `thm`, `inductive`, `quot`, etc.) as compact `(off, len, before_ie)`
    /// side-lines. Any non-sequential ID or syntax anomaly aborts cleanly and falls back to serial.
    ///
    /// Pass 2 (sequential, zero JSON parsing for 95% of lines): propagates `uses`, `short_spine_len`,
    /// `fact_masks`, `support_sat`, and `flags` over the pre-decoded `nodes` slice while replaying
    /// side-lines at their exact `before_ie` boundaries, preserving 100% identical backward-ref checks,
    /// `has_forward_const` proof-carrying tracking, and declaration ordering.
    #[inline(never)]
    fn try_parse_parallel_ndjson(
        &mut self,
        data: &[u8],
        pos: usize,
        is_mmap: bool,
        t0: Option<std::time::Instant>,
        reserve_s: f64,
    ) -> KResult<bool> {
        use std::sync::atomic::{AtomicBool, Ordering};

        let n_chunks = self.threads.min(8);
        if n_chunks < 2 || data.len() <= pos + 1024 {
            return Ok(false);
        }

        // 1. Find `max_ie` by scanning backwards from the end of the file (up to 1 MiB).
        let tail_start = data.len().saturating_sub(1 << 20).max(pos);
        let Some(max_ie) = find_last_ie_in_slice(&data[tail_start..]) else {
            return Ok(false);
        };
        if max_ie < 4096 {
            return Ok(false);
        }

        // 2. Partition `data[pos..]` into `64 MiB` waves (each split into `n_chunks` parallel sub-chunks)
        // so `mmap` pages are evicted immediately after each wave (keeping Peak RSS flat even on 1.5 GB
        // exports) while `nodes` stays L3-hot between Pass 1 and Pass 2.
        const WAVE_BYTES: usize = 64 << 20;
        let mut wave_bounds: Vec<usize> = Vec::new();
        wave_bounds.push(pos);
        let mut cur_w = pos;
        while cur_w + WAVE_BYTES < data.len() {
            let approx = cur_w + WAVE_BYTES;
            match memchr_nl(data, approx) {
                Some(nl) if nl + 1 < data.len() => {
                    wave_bounds.push(nl + 1);
                    cur_w = nl + 1;
                }
                _ => break,
            }
        }
        wave_bounds.push(data.len());

        // Pre-validate chunk boundaries and `first_ie` for every wave before touching `SharedEnv::nodes`.
        struct WavePlan {
            chunk_starts: Vec<usize>,
            first_ie: Vec<u32>,
        }
        let n_waves = wave_bounds.len() - 1;
        let mut waves: Vec<WavePlan> = Vec::with_capacity(n_waves);
        let mut prev_ie: Option<u32> = None;

        for w in 0..n_waves {
            let w_start = wave_bounds[w];
            let w_end = wave_bounds[w + 1];
            let w_span = w_end - w_start;
            let k = if w_span >= (4 << 20) { n_chunks } else { 1 };
            let mut c_starts = vec![0usize; k + 1];
            c_starts[0] = w_start;
            c_starts[k] = w_end;
            for c in 1..k {
                let approx = w_start + (w_span * c) / k;
                let nl = match memchr_nl(data, approx) {
                    Some(i) if i + 1 < w_end => i + 1,
                    _ => return Ok(false),
                };
                if nl <= c_starts[c - 1] {
                    return Ok(false);
                }
                c_starts[c] = nl;
            }
            let mut f_ie = vec![0u32; k + 1];
            for c in 0..k {
                let s = c_starts[c];
                let e = c_starts[c + 1].min(s + (512 << 10));
                let Some(ie) = find_first_ie_in_slice(&data[s..e]) else {
                    return Ok(false);
                };
                if let Some(p) = prev_ie {
                    if ie <= p {
                        return Ok(false);
                    }
                } else if ie != 0 {
                    return Ok(false);
                }
                f_ie[c] = ie;
                prev_ie = Some(ie);
            }
            waves.push(WavePlan {
                chunk_starts: c_starts,
                first_ie: f_ie,
            });
        }
        // Fill each wave's end `ie` from the next wave's first `ie` (or `max_ie + 1` for the last wave).
        for w in 0..n_waves {
            let next_ie = if w + 1 < n_waves {
                waves[w + 1].first_ie[0]
            } else {
                max_ie + 1
            };
            let k = waves[w].first_ie.len() - 1;
            if waves[w].first_ie[k - 1] >= next_ie {
                return Ok(false);
            }
            waves[w].first_ie[k] = next_ie;
        }

        // 3. Allocate exact zeroed `nodes` and `fact_masks` (`calloc` — zero page faults until written!).
        let total_nodes = (max_ie as usize) + 2;
        {
            let sh = self.shared_mut();
            sh.nodes = crate::tables::alloc_zeroed_vec(total_nodes);
            sh.fact_masks = crate::tables::alloc_zeroed_vec(total_nodes);
            sh.nodes[0] = Node::new(TermTag::Bound, 0, 0, 0);
        }

        let base = data.as_ptr();
        let end_ptr = unsafe { base.add(data.len()) };
        let safe_end = data.len().saturating_sub(64);
        let mut evicted_end: usize = 0;
        let mut stat_sides: usize = 0;
        let mut stat_slow: usize = 0;
        let mut pass1_ns: u64 = 0;

        for wave in &waves {
            let k = wave.chunk_starts.len() - 1;
            let abort = AtomicBool::new(false);
            let t_p1 = t0.map(|_| std::time::Instant::now());
            let all_sides: Vec<Vec<SideLineRec>>;
            {
                let sh = self.shared_mut();
                let w_first = wave.first_ie[0] as usize;
                let w_last = wave.first_ie[k] as usize;
                unsafe {
                    sh.nodes.set_len(total_nodes);
                }
                let mut rem_nodes: &mut [Node] = &mut sh.nodes[w_first + 1..w_last + 1];
                let mut node_slices: Vec<&mut [Node]> = Vec::with_capacity(k);
                for c in 0..k {
                    let len = (wave.first_ie[c + 1] - wave.first_ie[c]) as usize;
                    let (head, tail) = rem_nodes.split_at_mut(len);
                    node_slices.push(head);
                    rem_nodes = tail;
                }

                all_sides = std::thread::scope(|scope| {
                    let mut handles = Vec::with_capacity(k - 1);
                    let mut iter = node_slices.into_iter().enumerate();
                    let (_, first_slice) = iter.next().unwrap();
                    for (c, slice) in iter {
                        let c_start = wave.chunk_starts[c];
                        let c_end = wave.chunk_starts[c + 1];
                        let f_ie = wave.first_ie[c];
                        let e_ie = wave.first_ie[c + 1];
                        let abort_ref = &abort;
                        handles.push(scope.spawn(move || {
                            parse_parallel_chunk(data, c_start, c_end, slice, f_ie, e_ie, abort_ref)
                        }));
                    }
                    let mut results = Vec::with_capacity(k);
                    results.push(parse_parallel_chunk(
                        data,
                        wave.chunk_starts[0],
                        wave.chunk_starts[1],
                        first_slice,
                        wave.first_ie[0],
                        wave.first_ie[1],
                        &abort,
                    ));
                    for h in handles {
                        results.push(h.join().expect("parallel NDJSON worker panicked"));
                    }
                    results
                });
            }
            if let Some(tp) = t_p1 {
                pass1_ns += tp.elapsed().as_nanos() as u64;
            }

            if abort.load(Ordering::Relaxed) {
                if wave.first_ie[0] == 0 {
                    let sh = self.shared_mut();
                    sh.nodes.truncate(1);
                    sh.fact_masks.truncate(1);
                    self.term_ids.dense_len = 0;
                    return Ok(false);
                }
                // Later wave aborted after earlier waves committed: fall back cleanly by parsing remaining bytes serially.
                let w_first = wave.first_ie[0];
                {
                    let sh = self.shared_mut();
                    unsafe {
                        sh.nodes.set_len((w_first as usize) + 1);
                        sh.fact_masks.set_len((w_first as usize) + 1);
                    }
                    self.term_ids.dense_len = w_first;
                }
                let mut cur_pos = wave.chunk_starts[0];
                while cur_pos < data.len() {
                    let nl = memchr_nl(data, cur_pos).unwrap_or(data.len());
                    let line = strip_cr(&data[cur_pos..nl]);
                    if !line.is_empty() {
                        self.process_slow_line(line)?;
                    }
                    cur_pos = if nl < data.len() { nl + 1 } else { data.len() };
                }
                return Ok(true);
            }

            // Pass 2 for this wave: binary fact propagation + exact-boundary side-line replay.
            for c in 0..k {
                let sides = &all_sides[c];
                let mut si = 0usize;
                let mut raw = wave.first_ie[c];
                let e_ie = wave.first_ie[c + 1];

                while raw < e_ie {
                    while si < sides.len() && sides[si].before_ie == raw && !sides[si].is_ie {
                        let sl = sides[si];
                        si += 1;
                        stat_sides += 1;
                        {
                            let sh = self.shared_mut();
                            unsafe {
                                sh.nodes.set_len((raw as usize) + 1);
                                sh.fact_masks.set_len((raw as usize) + 1);
                            }
                            self.term_ids.dense_len = raw;
                        }
                        if sl.off <= safe_end {
                            let p = unsafe { base.add(sl.off) };
                            if unsafe { self.try_fast_record(p, end_ptr)? }.is_none() {
                                stat_slow += 1;
                                let line = strip_cr(&data[sl.off..sl.off + sl.len as usize]);
                                self.process_slow_line(line)?;
                            }
                        } else {
                            stat_slow += 1;
                            let line = strip_cr(&data[sl.off..sl.off + sl.len as usize]);
                            self.process_slow_line(line)?;
                        }
                    }

                    let next_side_ie = if si < sides.len() {
                        sides[si].before_ie
                    } else {
                        e_ie
                    };

                    if next_side_ie == raw {
                        let sl = sides[si];
                        si += 1;
                        stat_sides += 1;
                        {
                            let sh = self.shared_mut();
                            unsafe {
                                sh.nodes.set_len((raw as usize) + 1);
                                sh.fact_masks.set_len((raw as usize) + 1);
                            }
                            self.term_ids.dense_len = raw;
                        }
                        if sl.off <= safe_end {
                            let p = unsafe { base.add(sl.off) };
                            if unsafe { self.try_fast_record(p, end_ptr)? }.is_none() {
                                stat_slow += 1;
                                let line = strip_cr(&data[sl.off..sl.off + sl.len as usize]);
                                self.process_slow_line(line)?;
                            }
                        } else {
                            stat_slow += 1;
                            let line = strip_cr(&data[sl.off..sl.off + sl.len as usize]);
                            self.process_slow_line(line)?;
                        }
                        raw += 1;
                        continue;
                    }

                    let run_end = next_side_ie.min(e_ie);
                    let name_dense_len = self.name_ids.dense_len;
                    let sh = self.shared_mut();
                    let nodes_ptr = sh.nodes.as_mut_ptr();
                    let masks_ptr = sh.fact_masks.as_mut_ptr();
                    while raw < run_end {
                        let cur_len = (raw as usize) + 1;
                        let n = unsafe { *nodes_ptr.add(cur_len) };
                        match n.tag {
                            TermTag::App => {
                                let fn_id = n.a + 1;
                                let arg_id = n.b + 1;
                                let arg_node = unsafe { *nodes_ptr.add(arg_id as usize) };
                                let bound = if arg_node.tag == TermTag::Bound {
                                    arg_node.a + 1
                                } else {
                                    0
                                };
                                let fn_node_ptr = unsafe { nodes_ptr.add(fn_id as usize) };
                                let fn_node = unsafe { *fn_node_ptr };
                                if fn_node.tag == TermTag::App && fn_node.uses < 2 {
                                    unsafe {
                                        (*fn_node_ptr).uses = fn_node.uses + 1;
                                    }
                                }
                                let slen =
                                    (fn_node.short_spine_len() + 1).min(crate::ast::SPINE_LIMIT);
                                let mask = unsafe {
                                    *masks_ptr.add(fn_id as usize) | *masks_ptr.add(arg_id as usize)
                                };
                                let support_sat = fn_node.support_sat.max(arg_node.support_sat);
                                let level_flag =
                                    (fn_node.flags | arg_node.flags) & crate::ast::FLAG_LEVELDEP;
                                let flags = (slen << 3)
                                    | level_flag
                                    | (if support_sat == 0 {
                                        crate::ast::FLAG_CLOSED
                                    } else {
                                        0
                                    })
                                    | (if (mask & 1) != 0 {
                                        crate::ast::FLAG_READSZERO
                                    } else {
                                        0
                                    });
                                unsafe {
                                    *nodes_ptr.add(cur_len) = Node {
                                        tag: TermTag::App,
                                        flags,
                                        uses: 0,
                                        support_sat,
                                        a: fn_id,
                                        b: arg_id,
                                        c: bound,
                                    };
                                    *masks_ptr.add(cur_len) = mask;
                                }
                                if crate::error::unlikely(support_sat == u8::MAX) {
                                    unsafe {
                                        sh.nodes.set_len(cur_len + 1);
                                        sh.fact_masks.set_len(cur_len + 1);
                                        Self::record_app_deep_support(
                                            sh,
                                            cur_len as u32,
                                            fn_id,
                                            arg_id,
                                            fn_node.support_sat,
                                            arg_node.support_sat,
                                        );
                                    }
                                }
                            }
                            TermTag::Lam | TermTag::Pi => {
                                let name_raw = n.c;
                                if crate::error::unlikely(name_raw >= name_dense_len) {
                                    unsafe {
                                        sh.nodes.set_len(cur_len);
                                        sh.fact_masks.set_len(cur_len);
                                    }
                                    self.term_ids.dense_len = raw;
                                    let _ = self.lookup_exp_name(name_raw)?;
                                    let sh2 = self.shared_mut();
                                    let np = sh2.nodes.as_mut_ptr();
                                    let mp = sh2.fact_masks.as_mut_ptr();
                                    let ty_id = n.a + 1;
                                    let body_id = n.b + 1;
                                    let ty_node = unsafe { *np.add(ty_id as usize) };
                                    let body_node = unsafe { *np.add(body_id as usize) };
                                    let d_sup = if ty_node.support_sat < u8::MAX {
                                        ty_node.support_sat as u32
                                    } else {
                                        sh2.deep_supports
                                            .get(&ty_id)
                                            .copied()
                                            .unwrap_or(u8::MAX as u32)
                                    };
                                    let b_sup = if body_node.support_sat < u8::MAX {
                                        body_node.support_sat as u32
                                    } else {
                                        sh2.deep_supports
                                            .get(&body_id)
                                            .copied()
                                            .unwrap_or(u8::MAX as u32)
                                    };
                                    let dm = unsafe { *mp.add(ty_id as usize) };
                                    let bm = unsafe { *mp.add(body_id as usize) };
                                    let under = (bm >> 1) | (((b_sup > 64) as u64) << 63);
                                    let mask = dm | under;
                                    let exact_sup = d_sup.max(b_sup.saturating_sub(1));
                                    let support_sat = exact_sup.min(u8::MAX as u32) as u8;
                                    let level_flag = (ty_node.flags | body_node.flags)
                                        & crate::ast::FLAG_LEVELDEP;
                                    let flags = level_flag
                                        | (if support_sat == 0 {
                                            crate::ast::FLAG_CLOSED
                                        } else {
                                            0
                                        })
                                        | (if (mask & 1) != 0 {
                                            crate::ast::FLAG_READSZERO
                                        } else {
                                            0
                                        });
                                    unsafe {
                                        *np.add(cur_len) = Node {
                                            tag: n.tag,
                                            flags,
                                            uses: 0,
                                            support_sat,
                                            a: ty_id,
                                            b: body_id,
                                            c: 0,
                                        };
                                        *mp.add(cur_len) = mask;
                                    }
                                    if support_sat == u8::MAX {
                                        sh2.deep_supports.insert(cur_len as u32, exact_sup);
                                    }
                                    raw += 1;
                                    break;
                                }
                                let ty_id = n.a + 1;
                                let body_id = n.b + 1;
                                let ty_node = unsafe { *nodes_ptr.add(ty_id as usize) };
                                let body_node = unsafe { *nodes_ptr.add(body_id as usize) };
                                let (mask, support_sat, exact_sup) = if crate::error::unlikely(
                                    ty_node.support_sat == u8::MAX
                                        || body_node.support_sat == u8::MAX,
                                ) {
                                    let d_sup = if ty_node.support_sat < u8::MAX {
                                        ty_node.support_sat as u32
                                    } else {
                                        sh.deep_supports
                                            .get(&ty_id)
                                            .copied()
                                            .unwrap_or(u8::MAX as u32)
                                    };
                                    let b_sup = if body_node.support_sat < u8::MAX {
                                        body_node.support_sat as u32
                                    } else {
                                        sh.deep_supports
                                            .get(&body_id)
                                            .copied()
                                            .unwrap_or(u8::MAX as u32)
                                    };
                                    let dm = unsafe { *masks_ptr.add(ty_id as usize) };
                                    let bm = unsafe { *masks_ptr.add(body_id as usize) };
                                    let under = (bm >> 1) | (((b_sup > 64) as u64) << 63);
                                    let es = d_sup.max(b_sup.saturating_sub(1));
                                    (dm | under, es.min(u8::MAX as u32) as u8, es)
                                } else {
                                    let dm = unsafe { *masks_ptr.add(ty_id as usize) };
                                    let bm = unsafe { *masks_ptr.add(body_id as usize) };
                                    let under =
                                        (bm >> 1) | (((body_node.support_sat > 64) as u64) << 63);
                                    let ss = ty_node
                                        .support_sat
                                        .max(body_node.support_sat.saturating_sub(1));
                                    (dm | under, ss, ss as u32)
                                };
                                let level_flag =
                                    (ty_node.flags | body_node.flags) & crate::ast::FLAG_LEVELDEP;
                                let flags = level_flag
                                    | (if support_sat == 0 {
                                        crate::ast::FLAG_CLOSED
                                    } else {
                                        0
                                    })
                                    | (if (mask & 1) != 0 {
                                        crate::ast::FLAG_READSZERO
                                    } else {
                                        0
                                    });
                                unsafe {
                                    *nodes_ptr.add(cur_len) = Node {
                                        tag: n.tag,
                                        flags,
                                        uses: 0,
                                        support_sat,
                                        a: ty_id,
                                        b: body_id,
                                        c: 0,
                                    };
                                    *masks_ptr.add(cur_len) = mask;
                                }
                                if crate::error::unlikely(support_sat == u8::MAX) {
                                    sh.deep_supports.insert(cur_len as u32, exact_sup);
                                }
                            }
                            TermTag::Bound => {
                                let idx = n.a;
                                let mask = if idx < 64 { 1u64 << idx } else { 0 };
                                let exact_sup = idx + 1;
                                let support_sat = exact_sup.min(u8::MAX as u32) as u8;
                                let flags = if idx == 0 {
                                    crate::ast::FLAG_READSZERO
                                } else {
                                    0
                                };
                                unsafe {
                                    *nodes_ptr.add(cur_len) = Node {
                                        tag: TermTag::Bound,
                                        flags,
                                        uses: 0,
                                        support_sat,
                                        a: idx,
                                        b: 0,
                                        c: 0,
                                    };
                                    *masks_ptr.add(cur_len) = mask;
                                }
                                if crate::error::unlikely(support_sat == u8::MAX) {
                                    sh.deep_supports.insert(cur_len as u32, exact_sup);
                                }
                            }
                            _ => unreachable!("only App/Lam/Pi/Bound are pre-decoded in parallel"),
                        }
                        raw += 1;
                    }
                }

                // Sync length & replay any trailing non-`ie` side-lines in this chunk.
                {
                    let sh = self.shared_mut();
                    unsafe {
                        sh.nodes.set_len((e_ie as usize) + 1);
                        sh.fact_masks.set_len((e_ie as usize) + 1);
                    }
                    self.term_ids.dense_len = e_ie;
                }
                while si < sides.len() {
                    let sl = sides[si];
                    si += 1;
                    stat_sides += 1;
                    if sl.off <= safe_end {
                        let p = unsafe { base.add(sl.off) };
                        if unsafe { self.try_fast_record(p, end_ptr)? }.is_none() {
                            stat_slow += 1;
                            let line = strip_cr(&data[sl.off..sl.off + sl.len as usize]);
                            self.process_slow_line(line)?;
                        }
                    } else {
                        stat_slow += 1;
                        let line = strip_cr(&data[sl.off..sl.off + sl.len as usize]);
                        self.process_slow_line(line)?;
                    }
                }
            }

            // Immediately evict this `64 MiB` wave's `mmap` pages to keep Peak RSS flat!
            if is_mmap {
                let aligned = wave.chunk_starts[k] & !4095usize;
                if aligned > evicted_end {
                    unsafe {
                        crate::sys::madvise(
                            base.add(evicted_end) as *mut u8,
                            aligned - evicted_end,
                            crate::sys::MADV_DONTNEED,
                        );
                    }
                    evicted_end = aligned;
                }
            }
        }

        if let Some(t0) = t0 {
            let total_s = t0.elapsed().as_secs_f64();
            let pass1_s = (pass1_ns as f64) * 1e-9;
            let pass2_s = (total_s - reserve_s - pass1_s).max(0.0);
            eprintln!(
                "phase1: total={total_s:.3}s (reserve={reserve_s:.3}s fast={pass1_s:.3}s slow={pass2_s:.3}s evict=0.000s | par_waves={n_waves} chunks={n_chunks} nodes={total_nodes} sides={stat_sides} slow_lines={stat_slow})"
            );
        }
        Ok(true)
    }
}

/// Find the first `"ie":<u32>` record ID in `slice`.
fn find_first_ie_in_slice(slice: &[u8]) -> Option<u32> {
    let mut pos = 0usize;
    while pos < slice.len() {
        let nl = memchr_nl(slice, pos).unwrap_or(slice.len());
        let line = strip_cr(&slice[pos..nl]);
        if let Some(ie) = extract_ie_from_line(line) {
            return Some(ie);
        }
        pos = if nl < slice.len() {
            nl + 1
        } else {
            slice.len()
        };
    }
    None
}

/// Find the last `"ie":<u32>` record ID in `slice`.
fn find_last_ie_in_slice(slice: &[u8]) -> Option<u32> {
    let mut best: Option<u32> = None;
    let mut pos = 0usize;
    // Skip partial first line if we started mid-line.
    if let Some(nl) = memchr_nl(slice, 0) {
        pos = nl + 1;
    }
    while pos < slice.len() {
        let nl = memchr_nl(slice, pos).unwrap_or(slice.len());
        let line = strip_cr(&slice[pos..nl]);
        if let Some(ie) = extract_ie_from_line(line) {
            best = Some(ie);
        }
        pos = if nl < slice.len() {
            nl + 1
        } else {
            slice.len()
        };
    }
    best
}

/// Extract `"ie":<u32>` from a standard `lean4export 3.1.0` expression line (either `{"ie":N,...` or `...,"ie":N}`).
#[inline]
fn extract_ie_from_line(line: &[u8]) -> Option<u32> {
    if line.len() < 10 {
        return None;
    }
    if line.starts_with(b"{\"ie\":") {
        return parse_u32_ascii(&line[6..]);
    }
    // Check suffix `,"ie":<digits>}`
    if line[line.len() - 1] == b'}' {
        let mut i = line.len() - 1;
        while i > 0 && line[i - 1].is_ascii_digit() {
            i -= 1;
        }
        if i >= 6 && i < line.len() - 1 && &line[i - 6..i] == b",\"ie\":" {
            return parse_u32_ascii(&line[i..line.len() - 1]);
        }
    }
    None
}

#[inline]
fn parse_u32_ascii(s: &[u8]) -> Option<u32> {
    let mut val = 0u64;
    let mut n = 0usize;
    while n < s.len() && s[n].is_ascii_digit() {
        if n == 1 && val == 0 {
            return None;
        }
        val = val * 10 + (s[n] - b'0') as u64;
        if val >= i32::MAX as u64 {
            return None;
        }
        n += 1;
    }
    if n == 0 {
        None
    } else {
        Some(val as u32)
    }
}

#[derive(Clone, Copy)]
struct SideLineRec {
    off: usize,
    len: u32,
    before_ie: u32,
    is_ie: bool,
}

#[allow(clippy::too_many_arguments)]
fn parse_parallel_chunk(
    data: &[u8],
    chunk_start: usize,
    chunk_end: usize,
    chunk_nodes: &mut [Node],
    first_ie: u32,
    end_ie: u32,
    abort: &std::sync::atomic::AtomicBool,
) -> Vec<SideLineRec> {
    use std::sync::atomic::Ordering;

    let mut sides: Vec<SideLineRec> = Vec::with_capacity(((chunk_end - chunk_start) / 800).max(64));
    let mut expected_raw = first_ie;
    let base = data.as_ptr();
    let safe_limit = data.len().saturating_sub(64).min(chunk_end);
    let safe_ptr = unsafe { base.add(safe_limit) };
    let end_ptr = unsafe { base.add(chunk_end) };
    let nodes_ptr = chunk_nodes.as_mut_ptr();

    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    let app_prefix = unsafe {
        core::arch::x86_64::_mm_setr_epi8(
            b'{' as i8, b'"' as i8, b'a' as i8, b'p' as i8, b'p' as i8, b'"' as i8, b':' as i8,
            b'{' as i8, b'"' as i8, b'a' as i8, b'r' as i8, b'g' as i8, b'"' as i8, b':' as i8, 0,
            0,
        )
    };

    let mut p = unsafe { base.add(chunk_start) };
    let mut count = 0usize;

    while p < end_ptr {
        if (count & 4095) == 0 && abort.load(Ordering::Relaxed) {
            return sides;
        }
        if p < safe_ptr {
            unsafe {
                #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
                let is_app = {
                    use core::arch::x86_64::{
                        __m128i, _mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8,
                    };
                    let v = _mm_loadu_si128(p as *const __m128i);
                    (_mm_movemask_epi8(_mm_cmpeq_epi8(v, app_prefix)) & 0x3fff) == 0x3fff
                };
                #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
                let is_app = load64(p) == u64::from_le_bytes(*b"{\"app\":{")
                    && load64(p.add(6)) == u64::from_le_bytes(*b":{\"arg\":");

                if is_app {
                    if let Some((arg_raw, q)) = fast_u32(p.add(14)) {
                        if (load64(q) & 0x0000_ffff_ffff_ffff)
                            == u64::from_le_bytes(*b",\"fn\":\0\0")
                        {
                            if let Some((fn_raw, q)) = fast_u32(q.add(6)) {
                                if (load64(q) & 0x00ff_ffff_ffff_ffff)
                                    == u64::from_le_bytes(*b"},\"ie\":\0")
                                {
                                    if let Some((id_raw, q)) = fast_u32(q.add(7)) {
                                        if (q as *const u16).read_unaligned()
                                            == u16::from_ne_bytes(*b"}\n")
                                        {
                                            if id_raw != expected_raw
                                                || id_raw >= end_ie
                                                || fn_raw.max(arg_raw) >= id_raw
                                            {
                                                abort.store(true, Ordering::Relaxed);
                                                return sides;
                                            }
                                            *nodes_ptr.add((id_raw - first_ie) as usize) = Node {
                                                tag: TermTag::App,
                                                flags: 1,
                                                uses: 0,
                                                support_sat: 0,
                                                a: fn_raw,
                                                b: arg_raw,
                                                c: 0,
                                            };
                                            expected_raw += 1;
                                            p = q.add(2);
                                            count += 1;
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                let w = load64(p);
                if (w & 0x0000_ffff_ffff_ffff) == u64::from_le_bytes(*b"{\"ie\":\0\0") {
                    if let Some((id_raw, q)) = fast_u32(p.add(6)) {
                        if let Some(q) = match_bytes(q, b",\"lam\":{\"binderInfo\":\"") {
                            if let Some(q) = skip_binder_info(q) {
                                if let Some((body_raw, q)) = fast_u32(q) {
                                    if let Some(q) = match_bytes(q, b",\"name\":") {
                                        if let Some((name_raw, q)) = fast_u32(q) {
                                            if let Some(q) = match_bytes(q, b",\"type\":") {
                                                if let Some((ty_raw, q)) = fast_u32(q) {
                                                    if *q == b'}'
                                                        && *q.add(1) == b'}'
                                                        && *q.add(2) == b'\n'
                                                    {
                                                        if id_raw != expected_raw
                                                            || id_raw >= end_ie
                                                            || ty_raw.max(body_raw) >= id_raw
                                                        {
                                                            abort.store(true, Ordering::Relaxed);
                                                            return sides;
                                                        }
                                                        *nodes_ptr
                                                            .add((id_raw - first_ie) as usize) =
                                                            Node {
                                                                tag: TermTag::Lam,
                                                                flags: 1,
                                                                uses: 0,
                                                                support_sat: 0,
                                                                a: ty_raw,
                                                                b: body_raw,
                                                                c: name_raw,
                                                            };
                                                        expected_raw += 1;
                                                        p = q.add(3);
                                                        count += 1;
                                                        continue;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if w == u64::from_le_bytes(*b"{\"forall") {
                    if let Some(q) = match_bytes(p, b"{\"forallE\":{\"binderInfo\":\"") {
                        if let Some(q) = skip_binder_info(q) {
                            if let Some((body_raw, q)) = fast_u32(q) {
                                if let Some(q) = match_bytes(q, b",\"name\":") {
                                    if let Some((name_raw, q)) = fast_u32(q) {
                                        if let Some(q) = match_bytes(q, b",\"type\":") {
                                            if let Some((ty_raw, q)) = fast_u32(q) {
                                                if let Some(q) = match_bytes(q, b"},\"ie\":") {
                                                    if let Some((id_raw, q)) = fast_u32(q) {
                                                        if (q as *const u16).read_unaligned()
                                                            == u16::from_ne_bytes(*b"}\n")
                                                        {
                                                            if id_raw != expected_raw
                                                                || id_raw >= end_ie
                                                                || ty_raw.max(body_raw) >= id_raw
                                                            {
                                                                abort
                                                                    .store(true, Ordering::Relaxed);
                                                                return sides;
                                                            }
                                                            *nodes_ptr.add(
                                                                (id_raw - first_ie) as usize,
                                                            ) = Node {
                                                                tag: TermTag::Pi,
                                                                flags: 1,
                                                                uses: 0,
                                                                support_sat: 0,
                                                                a: ty_raw,
                                                                b: body_raw,
                                                                c: name_raw,
                                                            };
                                                            expected_raw += 1;
                                                            p = q.add(2);
                                                            count += 1;
                                                            continue;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if w == u64::from_le_bytes(*b"{\"bvar\":") {
                    if let Some((idx, q)) = fast_u32(p.add(8)) {
                        if let Some(q) = match_bytes(q, b",\"ie\":") {
                            if let Some((id_raw, q)) = fast_u32(q) {
                                if (q as *const u16).read_unaligned() == u16::from_ne_bytes(*b"}\n")
                                {
                                    if id_raw != expected_raw || id_raw >= end_ie {
                                        abort.store(true, Ordering::Relaxed);
                                        return sides;
                                    }
                                    *nodes_ptr.add((id_raw - first_ie) as usize) = Node {
                                        tag: TermTag::Bound,
                                        flags: 1,
                                        uses: 0,
                                        support_sat: 0,
                                        a: idx,
                                        b: 0,
                                        c: 0,
                                    };
                                    expected_raw += 1;
                                    p = q.add(2);
                                    count += 1;
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
        }

        // Side-line (~5% of lines): record offset & exact `before_ie` boundary.
        let cur_off = unsafe { p.offset_from(base) as usize };
        let nl = memchr_nl(data, cur_off).unwrap_or(chunk_end).min(chunk_end);
        let line = strip_cr(&data[cur_off..nl]);
        if !line.is_empty() {
            if let Some(id_raw) = extract_ie_from_line(line) {
                if id_raw != expected_raw || id_raw >= end_ie {
                    abort.store(true, Ordering::Relaxed);
                    return sides;
                }
                sides.push(SideLineRec {
                    off: cur_off,
                    len: line.len() as u32,
                    before_ie: expected_raw,
                    is_ie: true,
                });
                expected_raw += 1;
            } else if line.starts_with(b"{\"in\":")
                || line.starts_with(b"{\"il\":")
                || line.starts_with(b"{\"thm\":")
                || line.starts_with(b"{\"def\":")
                || line.starts_with(b"{\"inductive\":")
                || line.starts_with(b"{\"axiom\":")
                || line.starts_with(b"{\"opaque\":")
                || line.starts_with(b"{\"quot\":")
            {
                sides.push(SideLineRec {
                    off: cur_off,
                    len: line.len() as u32,
                    before_ie: expected_raw,
                    is_ie: false,
                });
            } else {
                // Unknown/malformed line: let serial parser handle it with exact diagnostics.
                abort.store(true, Ordering::Relaxed);
                return sides;
            }
        }
        let next_off = if nl < chunk_end { nl + 1 } else { chunk_end };
        p = unsafe { base.add(next_off) };
        count += 1;
    }

    if expected_raw != end_ie {
        abort.store(true, Ordering::Relaxed);
    }
    sides
}

#[inline(always)]
fn memchr_nl(buf: &[u8], start: usize) -> Option<usize> {
    let len = buf.len();
    let mut i = start;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        use core::arch::x86_64::{
            __m256i, _mm256_cmpeq_epi8, _mm256_loadu_si256, _mm256_movemask_epi8, _mm256_set1_epi8,
        };
        let ptr = buf.as_ptr();
        let nl = unsafe { _mm256_set1_epi8(b'\n' as i8) };
        while i + 32 <= len {
            let v = unsafe { _mm256_loadu_si256(ptr.add(i) as *const __m256i) };
            let m = unsafe { _mm256_movemask_epi8(_mm256_cmpeq_epi8(v, nl)) } as u32;
            if m != 0 {
                return Some(i + m.trailing_zeros() as usize);
            }
            i += 32;
        }
    }
    while i < len {
        if unsafe { *buf.get_unchecked(i) } == b'\n' {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[inline(always)]
fn strip_cr(s: &[u8]) -> &[u8] {
    if s.last() == Some(&b'\r') {
        &s[..s.len() - 1]
    } else {
        s
    }
}

#[cold]
fn attach_line(v: Verdict, line: usize) -> Verdict {
    v.with_line(line)
}
