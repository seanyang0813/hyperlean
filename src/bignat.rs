use std::cmp::Ordering;

/// Arbitrary-precision unsigned integer with little-endian u64 limbs (normalized: no trailing zeros).
/// Used only when a natural number exceeds `u64::MAX`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BigNat {
    pub limbs: Vec<u64>,
}

impl BigNat {
    #[inline]
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    #[inline]
    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            Self { limbs: vec![v] }
        }
    }

    #[inline]
    pub fn from_u128(v: u128) -> Self {
        let lo = v as u64;
        let hi = (v >> 64) as u64;
        if hi != 0 {
            Self {
                limbs: vec![lo, hi],
            }
        } else if lo != 0 {
            Self { limbs: vec![lo] }
        } else {
            Self::zero()
        }
    }

    #[inline]
    fn normalize(&mut self) {
        while let Some(&0) = self.limbs.last() {
            self.limbs.pop();
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    #[inline]
    pub fn to_u64(&self) -> Option<u64> {
        match self.limbs.len() {
            0 => Some(0),
            1 => Some(self.limbs[0]),
            _ => None,
        }
    }

    pub fn parse_decimal(bytes: &[u8]) -> Option<Self> {
        if bytes.is_empty() {
            return None;
        }
        let mut acc = Self::zero();
        let mut i = 0;
        while i < bytes.len() {
            let chunk_end = (i + 19).min(bytes.len());
            let mut chunk: u64 = 0;
            let mut pow10: u64 = 1;
            for &b in &bytes[i..chunk_end] {
                if !b.is_ascii_digit() {
                    return None;
                }
                chunk = chunk * 10 + (b - b'0') as u64;
                pow10 *= 10;
            }
            acc.mul_add_u64(pow10, chunk);
            i = chunk_end;
        }
        Some(acc)
    }

    fn mul_add_u64(&mut self, mul: u64, add: u64) {
        let mut carry = add as u128;
        let m = mul as u128;
        for limb in &mut self.limbs {
            let v = (*limb as u128) * m + carry;
            *limb = v as u64;
            carry = v >> 64;
        }
        if carry != 0 {
            self.limbs.push(carry as u64);
        }
    }

    pub fn add_limbs(a: &[u64], b: &[u64]) -> Self {
        let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
        let n = a.len();
        let m = b.len();
        let mut out = vec![0u64; n];
        let mut carry = 0u128;
        for i in 0..m {
            let s = (a[i] as u128) + (b[i] as u128) + carry;
            out[i] = s as u64;
            carry = s >> 64;
        }
        for i in m..n {
            if carry == 0 {
                out[i..n].copy_from_slice(&a[i..n]);
                break;
            }
            let s = (a[i] as u128) + carry;
            out[i] = s as u64;
            carry = s >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn add_u64_limbs(limbs: &[u64], y: u64) -> Self {
        if y == 0 {
            return Self {
                limbs: limbs.to_vec(),
            };
        }
        if limbs.is_empty() {
            return Self::from_u64(y);
        }
        let mut out = limbs.to_vec();
        let mut carry = y as u128;
        for limb in &mut out {
            let s = (*limb as u128) + carry;
            *limb = s as u64;
            carry = s >> 64;
            if carry == 0 {
                break;
            }
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self { limbs: out }
    }

    pub fn sub_sat_limbs(a: &[u64], b: &[u64]) -> Self {
        if Self::cmp_limbs(a, b) != Ordering::Greater {
            return Self::zero();
        }
        let n = a.len();
        let m = b.len();
        let mut out = vec![0u64; n];
        let mut borrow = 0u128;
        for i in 0..m {
            let ai = a[i] as u128;
            let bi = (b[i] as u128) + borrow;
            if ai >= bi {
                out[i] = (ai - bi) as u64;
                borrow = 0;
            } else {
                out[i] = ((1u128 << 64) + ai - bi) as u64;
                borrow = 1;
            }
        }
        for i in m..n {
            if borrow == 0 {
                out[i..n].copy_from_slice(&a[i..n]);
                break;
            }
            let ai = a[i] as u128;
            if ai >= borrow {
                out[i] = (ai - borrow) as u64;
                borrow = 0;
            } else {
                out[i] = ((1u128 << 64) + ai - borrow) as u64;
                borrow = 1;
            }
        }
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn sub_u64_limbs(limbs: &[u64], y: u64) -> Self {
        if y == 0 {
            return Self {
                limbs: limbs.to_vec(),
            };
        }
        if limbs.is_empty() {
            return Self::zero();
        }
        if limbs.len() == 1 {
            return Self::from_u64(limbs[0].saturating_sub(y));
        }
        let mut out = limbs.to_vec();
        let (v0, mut borrow) = out[0].overflowing_sub(y);
        out[0] = v0;
        let mut i = 1;
        while borrow && i < out.len() {
            let (vi, b) = out[i].overflowing_sub(1);
            out[i] = vi;
            borrow = b;
            i += 1;
        }
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn mul_u64_limbs(limbs: &[u64], y: u64) -> Self {
        if limbs.is_empty() || y == 0 {
            return Self::zero();
        }
        if y == 1 {
            return Self {
                limbs: limbs.to_vec(),
            };
        }
        let mut out = vec![0u64; limbs.len() + 1];
        let ym = y as u128;
        let mut carry = 0u128;
        for (i, &a) in limbs.iter().enumerate() {
            let p = (a as u128) * ym + carry;
            out[i] = p as u64;
            carry = p >> 64;
        }
        out[limbs.len()] = carry as u64;
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    #[inline]
    pub fn is_power_of_two_limbs(limbs: &[u64]) -> Option<usize> {
        let n = limbs.len();
        if n == 0 {
            return None;
        }
        let top = limbs[n - 1];
        if !top.is_power_of_two() || limbs[..n - 1].iter().any(|&w| w != 0) {
            return None;
        }
        Some((n - 1) * 64 + top.trailing_zeros() as usize)
    }

    pub fn mask_low_bits_limbs(limbs: &[u64], bits: usize) -> Self {
        if limbs.is_empty() || bits == 0 {
            return Self::zero();
        }
        let full = bits / 64;
        if full >= limbs.len() {
            return Self {
                limbs: limbs.to_vec(),
            };
        }
        let rem_bits = bits % 64;
        let out_len = full + usize::from(rem_bits > 0);
        let mut out = Vec::with_capacity(out_len);
        out.extend_from_slice(&limbs[..full]);
        if rem_bits > 0 {
            out.push(limbs[full] & ((1u64 << rem_bits) - 1));
        }
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn div_u64_limbs(limbs: &[u64], y: u64) -> Self {
        if y == 0 || limbs.is_empty() {
            return Self::zero();
        }
        if y.is_power_of_two() {
            return Self::shr_limbs(limbs, y.trailing_zeros() as u64);
        }
        let dv = y as u128;
        let mut q = vec![0u64; limbs.len()];
        let mut rem = 0u128;
        for i in (0..limbs.len()).rev() {
            let cur = (rem << 64) | (limbs[i] as u128);
            q[i] = (cur / dv) as u64;
            rem = cur % dv;
        }
        let mut qr = Self { limbs: q };
        qr.normalize();
        qr
    }

    pub fn mul_limbs(a: &[u64], b: &[u64]) -> Self {
        if a.is_empty() || b.is_empty() {
            return Self::zero();
        }
        let (short, long) = if a.len() <= b.len() { (a, b) } else { (b, a) };
        let mut out = vec![0u64; short.len() + long.len()];
        let long_len = long.len();
        for (i, &ai) in short.iter().enumerate() {
            if ai == 0 {
                continue;
            }
            let mut carry = 0u128;
            let ai = ai as u128;
            let dst = &mut out[i..i + long_len + 1];
            for j in 0..long_len {
                let prod = ai * (long[j] as u128) + (dst[j] as u128) + carry;
                dst[j] = prod as u64;
                carry = prod >> 64;
            }
            let mut k = long_len;
            while carry != 0 {
                let s = (dst[k] as u128) + carry;
                dst[k] = s as u64;
                carry = s >> 64;
                k += 1;
            }
        }
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn mul(&self, other: &Self) -> Self {
        Self::mul_limbs(&self.limbs, &other.limbs)
    }

    pub fn shl_limbs(limbs: &[u64], shift: usize) -> Self {
        if limbs.is_empty() || shift == 0 {
            return Self {
                limbs: limbs.to_vec(),
            };
        }
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        let mut out = vec![0u64; limbs.len() + word_shift + 1];
        if bit_shift == 0 {
            out[word_shift..word_shift + limbs.len()].copy_from_slice(limbs);
        } else {
            let mut carry = 0u64;
            let rshift = 64 - bit_shift;
            let dst = &mut out[word_shift..];
            for (i, &l) in limbs.iter().enumerate() {
                dst[i] = (l << bit_shift) | carry;
                carry = l >> rshift;
            }
            dst[limbs.len()] = carry;
        }
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn shl(&self, shift: usize) -> Self {
        Self::shl_limbs(&self.limbs, shift)
    }

    pub fn shr_limbs(limbs: &[u64], shift: u64) -> Self {
        if limbs.is_empty() || shift == 0 {
            return Self {
                limbs: limbs.to_vec(),
            };
        }
        let word_shift = (shift / 64) as usize;
        if word_shift >= limbs.len() {
            return Self::zero();
        }
        let bit_shift = (shift % 64) as u32;
        let src = &limbs[word_shift..];
        let new_len = src.len();
        let mut out = vec![0u64; new_len];
        if bit_shift == 0 {
            out.copy_from_slice(src);
        } else {
            let lshift = 64 - bit_shift;
            for i in 0..new_len - 1 {
                out[i] = (src[i] >> bit_shift) | (src[i + 1] << lshift);
            }
            out[new_len - 1] = src[new_len - 1] >> bit_shift;
        }
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn shr(&self, shift: u64) -> Self {
        Self::shr_limbs(&self.limbs, shift)
    }

    pub fn bitand_limbs(a: &[u64], b: &[u64]) -> Self {
        let n = a.len().min(b.len());
        let mut out = vec![0u64; n];
        for i in 0..n {
            out[i] = a[i] & b[i];
        }
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn bitor_limbs(a: &[u64], b: &[u64]) -> Self {
        let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
        let m = b.len();
        let mut out = a.to_vec();
        for i in 0..m {
            out[i] |= b[i];
        }
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn bitor_u64_limbs(limbs: &[u64], y: u64) -> Self {
        if y == 0 {
            return Self {
                limbs: limbs.to_vec(),
            };
        }
        if limbs.is_empty() {
            return Self::from_u64(y);
        }
        let mut out = limbs.to_vec();
        out[0] |= y;
        Self { limbs: out }
    }

    pub fn bitxor_limbs(a: &[u64], b: &[u64]) -> Self {
        let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
        let m = b.len();
        let mut out = a.to_vec();
        for i in 0..m {
            out[i] ^= b[i];
        }
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn bitxor_u64_limbs(limbs: &[u64], y: u64) -> Self {
        if y == 0 {
            return Self {
                limbs: limbs.to_vec(),
            };
        }
        if limbs.is_empty() {
            return Self::from_u64(y);
        }
        let mut out = limbs.to_vec();
        out[0] ^= y;
        let mut r = Self { limbs: out };
        r.normalize();
        r
    }

    pub fn div_rem_limbs(a: &[u64], d: &[u64]) -> (Self, Self) {
        if d.is_empty() {
            return (Self::zero(), Self { limbs: a.to_vec() });
        }
        match Self::cmp_limbs(a, d) {
            Ordering::Less => return (Self::zero(), Self { limbs: a.to_vec() }),
            Ordering::Equal => return (Self::from_u64(1), Self::zero()),
            Ordering::Greater => {}
        }
        if let Some(shift) = Self::is_power_of_two_limbs(d) {
            return (
                Self::shr_limbs(a, shift as u64),
                Self::mask_low_bits_limbs(a, shift),
            );
        }
        if d.len() == 1 {
            let dv = d[0] as u128;
            let mut q = vec![0u64; a.len()];
            let mut rem = 0u128;
            for i in (0..a.len()).rev() {
                let cur = (rem << 64) | (a[i] as u128);
                q[i] = (cur / dv) as u64;
                rem = cur % dv;
            }
            let mut qr = Self { limbs: q };
            qr.normalize();
            return (qr, Self::from_u64(rem as u64));
        }
        // Knuth Algorithm D
        let n = d.len();
        let m = a.len() - n;
        let shift = d[n - 1].leading_zeros() as usize;
        let vn = Self::shl_limbs(d, shift);
        let mut un = Self::shl_limbs(a, shift);
        un.limbs.resize(a.len() + 1, 0);

        let mut q = vec![0u64; m + 1];
        let v_hi = vn.limbs[n - 1] as u128;
        let v_lo = vn.limbs[n - 2] as u128;

        for j in (0..=m).rev() {
            let u2 = un.limbs[j + n] as u128;
            let u1 = un.limbs[j + n - 1] as u128;
            let u0 = un.limbs[j + n - 2] as u128;
            let num = (u2 << 64) | u1;
            let mut qhat = num / v_hi;
            let mut rhat = num % v_hi;
            while qhat >= (1u128 << 64) || qhat * v_lo > ((rhat << 64) | u0) {
                qhat -= 1;
                rhat += v_hi;
                if rhat >= (1u128 << 64) {
                    break;
                }
            }
            let mut borrow = 0u128;
            let mut carry = 0u128;
            for i in 0..n {
                let p = qhat * (vn.limbs[i] as u128) + carry;
                carry = p >> 64;
                let sub = (p as u64) as u128 + borrow;
                let ui = un.limbs[j + i] as u128;
                if ui >= sub {
                    un.limbs[j + i] = (ui - sub) as u64;
                    borrow = 0;
                } else {
                    un.limbs[j + i] = ((1u128 << 64) + ui - sub) as u64;
                    borrow = 1;
                }
            }
            let sub = carry + borrow;
            let u_top = un.limbs[j + n] as u128;
            if u_top >= sub {
                un.limbs[j + n] = (u_top - sub) as u64;
                q[j] = qhat as u64;
            } else {
                un.limbs[j + n] = ((1u128 << 64) + u_top - sub) as u64;
                q[j] = (qhat - 1) as u64;
                let mut c = 0u128;
                for i in 0..n {
                    let s = (un.limbs[j + i] as u128) + (vn.limbs[i] as u128) + c;
                    un.limbs[j + i] = s as u64;
                    c = s >> 64;
                }
                un.limbs[j + n] = un.limbs[j + n].wrapping_add(c as u64);
            }
        }
        let mut qr = Self { limbs: q };
        qr.normalize();
        un.limbs.truncate(n);
        un.normalize();
        let rem = un.shr(shift as u64);
        (qr, rem)
    }

    pub fn pow_limbs(limbs: &[u64], mut exp: u64) -> Self {
        let mut res = Self::from_u64(1);
        let mut base = Self {
            limbs: limbs.to_vec(),
        };
        while exp > 0 {
            if exp & 1 == 1 {
                res = res.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        res
    }

    pub fn pow(&self, exp: u64) -> Self {
        Self::pow_limbs(&self.limbs, exp)
    }

    pub fn gcd_limbs(a: &[u64], b: &[u64]) -> Self {
        let mut a = Self { limbs: a.to_vec() };
        let mut b = Self { limbs: b.to_vec() };
        while !b.is_zero() {
            let (_, r) = Self::div_rem_limbs(&a.limbs, &b.limbs);
            a = b;
            b = r;
        }
        a
    }

    #[inline]
    pub fn bit_len_limbs(limbs: &[u64]) -> u64 {
        match limbs.last() {
            None => 0,
            Some(&top) => ((limbs.len() - 1) as u64) * 64 + (64 - top.leading_zeros() as u64),
        }
    }

    #[inline]
    pub fn cmp_limbs(a: &[u64], b: &[u64]) -> Ordering {
        match a.len().cmp(&b.len()) {
            Ordering::Equal => {
                for i in (0..a.len()).rev() {
                    match a[i].cmp(&b[i]) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }

    /// O(1) content hash for fast BigNat interning (samples endpoints + middle limbs for huge numbers).
    #[inline]
    pub fn hash_limbs(limbs: &[u64]) -> u64 {
        let len = limbs.len();
        let mut h = (len as u64).wrapping_mul(0x9e3779b97f4a7c15);
        if len <= 8 {
            for &l in limbs {
                h = (h ^ l).wrapping_mul(0x517cc1b727220a95);
            }
        } else {
            let samples = [
                limbs[0],
                limbs[1],
                limbs[len >> 2],
                limbs[len >> 1],
                limbs[(len * 3) >> 2],
                limbs[len - 2],
                limbs[len - 1],
            ];
            for l in samples {
                h = (h ^ l).wrapping_mul(0x517cc1b727220a95);
            }
        }
        h ^ (h >> 32)
    }

    #[inline]
    pub fn content_hash(&self) -> u64 {
        Self::hash_limbs(&self.limbs)
    }
}

impl Ord for BigNat {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            Ordering::Equal => {
                for i in (0..self.limbs.len()).rev() {
                    match self.limbs[i].cmp(&other.limbs[i]) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }
}

impl PartialOrd for BigNat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
