//! Persistent BLAKE3-256 content-addressed verification cache (`--cache-dir <DIR>`).
//!
//! Stores a compact, integrity-checked binary manifest (`verified_v1.cache`) of verified
//! `(CACHE_FORMAT_VERSION, export_version, kind, decl_name, topo_body_hash)` digests.
//!
//! Because `topo_body_hash` (from `crate::inc::deps::compute_topo_hashes`) incorporates:
//! - `sig_hash` of transitive `Theorem` and `Opaque` dependencies, and
//! - `body_hash` of transitive `Def` (including `@[irreducible]`), `Inductive`, `Quot`, and
//!   `Axiom` dependencies,
//! editing only an upstream theorem's proof body automatically achieves **early cutoff** across
//! separate CLI invocations: downstream declarations hit the disk cache without re-checking,
//! while any `Def` / `Inductive` / `Quot` / `Axiom` / signature edit invalidates all transitive
//! dependents.

use crate::ast::{Declaration, HINT_OPAQUE};
use crate::decl::DeclKind;
use crate::env::{Kernel, PendingDecl, HC_DEF};
use crate::error::{KResult, Verdict};
use crate::inc::deps::{compute_topo_hashes, parse_declarations, CanonicalHasher, ParsedDecl};
use crate::inc::hash::{Blake3, Hash256};
use std::collections::HashSet;
use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

const CACHE_MAGIC: &[u8; 8] = b"HLDC0001";
const CACHE_FORMAT_VERSION: u32 = 1;
const CACHE_FILENAME: &str = "verified_v1.cache";

/// Telemetry returned by `check_with_disk_cache`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DiskCacheStats {
    pub total_decls: usize,
    pub checked_decls: usize,
    pub cache_hits: usize,
    pub cache_entries_total: usize,
}

/// Persistent set of verified declaration digests backed by an atomic BLAKE3-checksummed file.
#[derive(Clone, Debug, Default)]
pub struct DiskCache {
    entries: HashSet<Hash256>,
    loaded_from_disk: bool,
}

impl DiskCache {
    pub fn cache_path(cache_dir: &Path) -> PathBuf {
        cache_dir.join(CACHE_FILENAME)
    }

    /// Load an existing cache file from `cache_dir`. If the file is missing, corrupted,
    /// version-mismatched, or fails its trailing BLAKE3 checksum, returns an empty cache
    /// (safely degrading to a full verification).
    pub fn load(cache_dir: &Path) -> Self {
        let path = Self::cache_path(cache_dir);
        let Ok(mut f) = File::open(&path) else {
            return Self::default();
        };
        let mut data = Vec::new();
        if f.read_to_end(&mut data).is_err() {
            return Self::default();
        }
        // Minimum size: 8 (magic) + 4 (version) + 4 (count) + 32 (checksum) = 48 bytes
        if data.len() < 48 {
            return Self::default();
        }
        if &data[0..8] != CACHE_MAGIC {
            return Self::default();
        }
        let ver = u32::from_le_bytes(data[8..12].try_into().unwrap());
        if ver != CACHE_FORMAT_VERSION {
            return Self::default();
        }
        let count = u32::from_le_bytes(data[12..16].try_into().unwrap()) as usize;
        let expected_len = match 16usize
            .checked_add(count.saturating_mul(32))
            .and_then(|n| n.checked_add(32))
        {
            Some(n) => n,
            None => return Self::default(),
        };
        if data.len() != expected_len {
            return Self::default();
        }
        let payload = &data[..data.len() - 32];
        let stored_mac = &data[data.len() - 32..];
        let mut h = Blake3::new();
        h.update(payload);
        let computed_mac = h.finalize();
        if computed_mac.as_slice() != stored_mac {
            return Self::default();
        }
        let mut entries = HashSet::with_capacity(count);
        for i in 0..count {
            let off = 16 + i * 32;
            let mut key = [0u8; 32];
            key.copy_from_slice(&data[off..off + 32]);
            entries.insert(key);
        }
        Self {
            entries,
            loaded_from_disk: true,
        }
    }

    pub fn contains(&self, key: &Hash256) -> bool {
        self.entries.contains(key)
    }

    pub fn insert(&mut self, key: Hash256) -> bool {
        self.entries.insert(key)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Atomically persist the cache to `<cache_dir>/verified_v1.cache` via temp file + rename.
    pub fn save(&self, cache_dir: &Path) -> std::io::Result<()> {
        fs::create_dir_all(cache_dir)?;
        let mut sorted: Vec<Hash256> = self.entries.iter().copied().collect();
        sorted.sort_unstable();

        let mut buf = Vec::with_capacity(16 + sorted.len() * 32 + 32);
        buf.extend_from_slice(CACHE_MAGIC);
        buf.extend_from_slice(&CACHE_FORMAT_VERSION.to_le_bytes());
        buf.extend_from_slice(&(sorted.len() as u32).to_le_bytes());
        for k in &sorted {
            buf.extend_from_slice(k);
        }
        let mut h = Blake3::new();
        h.update(&buf);
        let mac = h.finalize();
        buf.extend_from_slice(&mac);

        let pid = std::process::id();
        let tmp_path = cache_dir.join(format!("{CACHE_FILENAME}.tmp.{pid}"));
        let final_path = Self::cache_path(cache_dir);
        {
            let mut f = File::create(&tmp_path)?;
            f.write_all(&buf)?;
            f.sync_all()?;
        }
        fs::rename(&tmp_path, &final_path)?;
        Ok(())
    }
}

/// Compute the persistent cache key for a single verified `Constant` declaration.
pub fn compute_cache_key(
    export_ver: u32,
    kind: DeclKind,
    name_str: &str,
    body_hash: &Hash256,
) -> Hash256 {
    let kind_tag: u8 = match kind {
        DeclKind::Axiom => 1,
        DeclKind::Def => 2,
        DeclKind::Thm => 3,
        DeclKind::Opaque => 4,
    };
    let mut h = Blake3::new();
    h.update(b"HLK1");
    h.update(&CACHE_FORMAT_VERSION.to_le_bytes());
    h.update(&export_ver.to_le_bytes());
    h.update(&[kind_tag]);
    h.update(&(name_str.len() as u32).to_le_bytes());
    h.update(name_str.as_bytes());
    h.update(body_hash);
    h.finalize()
}

/// Verify an NDJSON export using the persistent BLAKE3 disk cache at `cache_dir`.
///
/// Unchanged `Axiom`/`Def`/`Thm`/`Opaque` declarations whose topological `body_hash` is already
/// present in `cache_dir` are installed into `SharedEnv` (with `Def` primitive certification)
/// without re-running their type/value verification. `Inductive` and `Quot` blocks are always
/// installed faithfully so all kernel metadata tables stay 100% consistent.
pub fn check_with_disk_cache(
    ndjson: &[u8],
    cache_dir: &Path,
    threads: usize,
    max_steps: Option<i64>,
    timeout_ms: Option<u64>,
) -> (KResult<()>, DiskCacheStats) {
    let mut cache = DiskCache::load(cache_dir);
    let (res, stats) = check_with_optional_cache_and_skips(
        ndjson,
        Some(&mut cache),
        None,
        threads,
        max_steps,
        timeout_ms,
    );
    if res.is_ok() && (stats.checked_decls > 0 || !cache.loaded_from_disk) {
        let _ = cache.save(cache_dir);
    }
    (res, stats)
}

/// Internal shared verifier used by both `check_with_disk_cache` and `low_ram::verify_low_ram`.
///
/// - If `cache` is `Some`, checks/updates verified `Constant` digests in-memory (caller persists).
/// - If `skip_verified_names` is `Some`, any `Constant` whose formatted name is in that set
///   (already verified in an earlier wave) is installed into `SharedEnv` without re-checking.
pub(crate) fn check_with_optional_cache_and_skips(
    ndjson: &[u8],
    mut cache: Option<&mut DiskCache>,
    skip_verified_names: Option<&HashSet<String>>,
    threads: usize,
    max_steps: Option<i64>,
    timeout_ms: Option<u64>,
) -> (KResult<()>, DiskCacheStats) {
    let mut kernel = Kernel::new_content_addressed(threads);
    if let Some(steps) = max_steps {
        kernel.set_max_steps(steps);
    }
    if let Some(ms) = timeout_ms {
        kernel.set_timeout_ms(ms);
    }
    kernel.file_size = ndjson.len();

    let decls = match parse_declarations(&mut kernel, ndjson, true) {
        Ok(d) => d,
        Err(e) => {
            return (
                Err(e),
                DiskCacheStats {
                    cache_entries_total: cache.as_ref().map(|c| c.len()).unwrap_or(0),
                    ..Default::default()
                },
            );
        }
    };

    let mut hasher = CanonicalHasher::new();
    let computed = compute_topo_hashes(&kernel, &mut hasher, None, None, &decls);
    let export_ver: u32 = kernel.export_version.0 * 100 + kernel.export_version.1 * 10;

    let mut pending: Vec<PendingDecl> = Vec::new();
    let mut pending_params: Vec<u32> = Vec::new();
    let mut newly_verified_keys: Vec<Hash256> = Vec::new();

    let mut checked_decls: usize = 0;
    let mut cache_hits: usize = 0;
    let mut earliest_p1_reject: Option<(u32, Verdict)> = None;
    let mut earliest_p1_decline: Option<(u32, Verdict)> = None;

    for (idx, (decl, comp)) in decls.iter().zip(computed.iter()).enumerate() {
        let seq = (idx as u32) + 1;
        kernel.next_seq = seq;

        match decl {
            ParsedDecl::Unsafe { names, reason } => {
                if comp.duplicate_or_anon {
                    earliest_p1_reject = Some((
                        seq,
                        Verdict::reject("duplicate or anonymous unsafe declaration"),
                    ));
                    break;
                }
                for &nid in names {
                    kernel.shared_mut().unsafe_names.insert(nid);
                }
                if earliest_p1_decline.is_none() {
                    earliest_p1_decline = Some((seq, Verdict::decline(reason.clone())));
                }
                kernel.next_seq = seq + 1;
            }
            ParsedDecl::Inductive { raw_json, .. } => {
                if comp.duplicate_or_anon {
                    earliest_p1_reject = Some((
                        seq,
                        Verdict::reject("duplicate or anonymous inductive item"),
                    ));
                    break;
                }
                kernel.start_declaration();
                kernel.cur_seq = u32::MAX;
                match kernel.with_scratch(|k| k.check_inductive(raw_json)) {
                    Ok(()) => {
                        checked_decls += 1;
                    }
                    Err(e) if e.is_reject() => {
                        earliest_p1_reject = Some((seq, e));
                        break;
                    }
                    Err(e) => {
                        if earliest_p1_decline.is_none() {
                            earliest_p1_decline = Some((seq, e));
                        }
                    }
                }
                kernel.next_seq = seq + 1;
            }
            ParsedDecl::Quot { raw_json, .. } => {
                if comp.duplicate_or_anon {
                    earliest_p1_reject = Some((
                        seq,
                        Verdict::reject("incorrect or duplicate quotient name"),
                    ));
                    break;
                }
                kernel.start_declaration();
                kernel.cur_seq = u32::MAX;
                match kernel.with_scratch(|k| k.check_quotient(raw_json)) {
                    Ok(()) => {
                        checked_decls += 1;
                    }
                    Err(e) if e.is_reject() => {
                        earliest_p1_reject = Some((seq, e));
                        break;
                    }
                    Err(e) => {
                        if earliest_p1_decline.is_none() {
                            earliest_p1_decline = Some((seq, e));
                        }
                    }
                }
                kernel.next_seq = seq + 1;
            }
            ParsedDecl::Constant {
                kind,
                name,
                params,
                params_id,
                ty,
                value,
                hint,
            } => {
                if comp.duplicate_or_anon {
                    earliest_p1_reject =
                        Some((seq, Verdict::reject("duplicate or anonymous declaration")));
                    break;
                }
                let body = value.unwrap_or(0);
                let d = Declaration {
                    params_id: *params_id,
                    ty: *ty,
                    body: if *kind == DeclKind::Def { body } else { 0 },
                    height: if *kind == DeclKind::Def {
                        *hint
                    } else {
                        HINT_OPAQUE
                    },
                    seq,
                };
                kernel.shared_mut().decls.insert(*name, d);
                kernel.classify_and_set_sort_class(*name, *ty);
                if *kind == DeclKind::Def {
                    kernel.set_head_class(*name, HC_DEF);
                    if let Err(e) = kernel.try_certify_def(*name, seq) {
                        earliest_p1_reject = Some((seq, e));
                        break;
                    }
                }
                kernel.next_seq = seq + 1;

                let name_str = kernel.names.format_name(*name);
                let skip_by_wave = !comp.has_invalid_dep
                    && skip_verified_names
                        .map(|s| s.contains(&name_str))
                        .unwrap_or(false);

                let key_opt = cache
                    .as_ref()
                    .map(|_| compute_cache_key(export_ver, *kind, &name_str, &comp.body_hash));
                let hit_disk = !comp.has_invalid_dep
                    && match (&cache, key_opt) {
                        (Some(c), Some(k)) => c.contains(&k),
                        _ => false,
                    };

                if skip_by_wave || hit_disk {
                    cache_hits += 1;
                } else {
                    if let Some(k) = key_opt {
                        if !comp.has_invalid_dep {
                            newly_verified_keys.push(k);
                        }
                    }
                    let pd = PendingDecl {
                        seq,
                        kind: *kind,
                        name_id: *name,
                        params_start: pending_params.len() as u32,
                        params_len: params.len() as u32,
                        params_id: *params_id,
                        ty: *ty,
                        body,
                    };
                    pending_params.extend_from_slice(params);
                    pending.push(pd);
                    checked_decls += 1;
                }
            }
        }
    }

    let p2_res = if !pending.is_empty() {
        kernel.check_decls_parallel_by_namespace(pending, pending_params, false)
    } else {
        Ok(())
    };

    let verdict = match p2_res {
        Err(e) if e.is_reject() => Err(e),
        Err(e) => {
            if let Some((_, rej)) = earliest_p1_reject {
                Err(rej)
            } else if let Some((_, dec)) = earliest_p1_decline {
                Err(dec)
            } else {
                Err(e)
            }
        }
        Ok(()) => {
            if let Some((_, rej)) = earliest_p1_reject {
                Err(rej)
            } else if let Some((_, dec)) = earliest_p1_decline {
                Err(dec)
            } else {
                Ok(())
            }
        }
    };

    if verdict.is_ok() {
        if let Some(c) = cache.as_deref_mut() {
            for k in newly_verified_keys {
                c.insert(k);
            }
        }
    }

    let stats = DiskCacheStats {
        total_decls: decls.len(),
        checked_decls,
        cache_hits,
        cache_entries_total: cache.as_ref().map(|c| c.len()).unwrap_or(0),
    };
    (verdict, stats)
}
