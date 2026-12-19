use crate::bignat::BigNat;
use crate::error::{KResult, Verdict};

#[derive(Debug, Clone)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    BigInt(BigNat),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    #[inline]
    pub fn as_obj(&self) -> KResult<&[(String, JsonVal)]> {
        match self {
            JsonVal::Obj(v) => Ok(v),
            _ => Err(Verdict::reject("expected JSON object")),
        }
    }

    #[inline]
    pub fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(v) => v.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    #[inline]
    pub fn req(&self, key: &str) -> KResult<&JsonVal> {
        self.get(key)
            .ok_or_else(|| Verdict::reject(format!("missing JSON field '{key}'")))
    }

    #[inline]
    pub fn as_str(&self) -> KResult<&str> {
        match self {
            JsonVal::Str(s) => Ok(s.as_str()),
            _ => Err(Verdict::reject("expected JSON string")),
        }
    }

    #[inline]
    pub fn as_arr(&self) -> KResult<&[JsonVal]> {
        match self {
            JsonVal::Arr(a) => Ok(a.as_slice()),
            _ => Err(Verdict::reject("expected JSON array")),
        }
    }

    #[inline]
    pub fn as_bool(&self) -> KResult<bool> {
        match self {
            JsonVal::Bool(b) => Ok(*b),
            _ => Err(Verdict::reject("expected JSON bool")),
        }
    }

    #[inline]
    pub fn as_u32(&self) -> KResult<u32> {
        match self {
            JsonVal::Int(n) if *n >= 0 && *n < (i32::MAX as i64) => Ok(*n as u32),
            _ => Err(Verdict::reject("invalid non-negative index")),
        }
    }

    #[inline]
    pub fn as_u64(&self) -> KResult<u64> {
        match self {
            JsonVal::Int(n) if *n >= 0 => Ok(*n as u64),
            _ => Err(Verdict::reject("expected non-negative integer")),
        }
    }

    #[inline]
    pub fn as_u64_or_big(&self) -> KResult<Result<u64, BigNat>> {
        match self {
            JsonVal::Int(n) if *n >= 0 => Ok(Ok(*n as u64)),
            JsonVal::BigInt(b) => Ok(Err(b.clone())),
            _ => Err(Verdict::reject("expected non-negative integer")),
        }
    }
}

pub fn parse_json(bytes: &[u8]) -> KResult<JsonVal> {
    if std::str::from_utf8(bytes).is_err() {
        return Err(Verdict::reject("invalid UTF-8 in JSON"));
    }
    let mut p = Parser { b: bytes, i: 0 };
    p.skip_ws();
    let v = p.parse_val(0)?;
    p.skip_ws();
    if p.i != p.b.len() {
        return Err(Verdict::reject("trailing data in JSON"));
    }
    Ok(v)
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> Parser<'a> {
    #[inline]
    fn skip_ws(&mut self) {
        while self.i < self.b.len() {
            match self.b[self.i] {
                b' ' | b'\t' | b'\r' | b'\n' => self.i += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }

    fn parse_val(&mut self, depth: u32) -> KResult<JsonVal> {
        if depth > 128 {
            return Err(Verdict::reject("JSON nesting too deep"));
        }
        self.skip_ws();
        let ch = self
            .peek()
            .ok_or_else(|| Verdict::reject("unexpected EOF in JSON"))?;
        match ch {
            b'{' => self.parse_obj(depth + 1),
            b'[' => self.parse_arr(depth + 1),
            b'"' => Ok(JsonVal::Str(self.parse_str()?)),
            b't' => {
                if self.b[self.i..].starts_with(b"true") {
                    self.i += 4;
                    Ok(JsonVal::Bool(true))
                } else {
                    Err(Verdict::reject("invalid JSON token"))
                }
            }
            b'f' => {
                if self.b[self.i..].starts_with(b"false") {
                    self.i += 5;
                    Ok(JsonVal::Bool(false))
                } else {
                    Err(Verdict::reject("invalid JSON token"))
                }
            }
            b'n' => {
                if self.b[self.i..].starts_with(b"null") {
                    self.i += 4;
                    Ok(JsonVal::Null)
                } else {
                    Err(Verdict::reject("invalid JSON token"))
                }
            }
            b'-' | b'0'..=b'9' => self.parse_num(),
            _ => Err(Verdict::reject("unexpected character in JSON")),
        }
    }

    fn parse_obj(&mut self, depth: u32) -> KResult<JsonVal> {
        self.i += 1; // '{'
        self.skip_ws();
        let mut fields = Vec::new();
        if self.peek() == Some(b'}') {
            self.i += 1;
            return Ok(JsonVal::Obj(fields));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(Verdict::reject("expected string key in JSON object"));
            }
            let key = self.parse_str()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(Verdict::reject("expected ':' in JSON object"));
            }
            self.i += 1;
            let val = self.parse_val(depth)?;
            // Overwrite duplicate keys or reject? Keep last (standard JSON)
            fields.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    return Ok(JsonVal::Obj(fields));
                }
                _ => return Err(Verdict::reject("expected ',' or '}' in JSON object")),
            }
        }
    }

    fn parse_arr(&mut self, depth: u32) -> KResult<JsonVal> {
        self.i += 1; // '['
        self.skip_ws();
        let mut elems = Vec::new();
        if self.peek() == Some(b']') {
            self.i += 1;
            return Ok(JsonVal::Arr(elems));
        }
        loop {
            let v = self.parse_val(depth)?;
            elems.push(v);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b']') => {
                    self.i += 1;
                    return Ok(JsonVal::Arr(elems));
                }
                _ => return Err(Verdict::reject("expected ',' or ']' in JSON array")),
            }
        }
    }

    fn parse_str(&mut self) -> KResult<String> {
        self.i += 1; // '"'
        let start = self.i;
        // Fast scan for simple unescaped strings
        while self.i < self.b.len() {
            let ch = self.b[self.i];
            if ch == b'"' {
                let s = unsafe { std::str::from_utf8_unchecked(&self.b[start..self.i]) };
                self.i += 1;
                return Ok(s.to_owned());
            }
            if ch == b'\\' || ch < 0x20 {
                break;
            }
            self.i += 1;
        }
        let mut out = Vec::with_capacity(self.i - start + 16);
        out.extend_from_slice(&self.b[start..self.i]);
        while self.i < self.b.len() {
            let ch = self.b[self.i];
            self.i += 1;
            match ch {
                b'"' => {
                    return String::from_utf8(out)
                        .map_err(|_| Verdict::reject("invalid UTF-8 in JSON string"));
                }
                b'\\' => {
                    if self.i >= self.b.len() {
                        return Err(Verdict::reject("unterminated escape in JSON string"));
                    }
                    let esc = self.b[self.i];
                    self.i += 1;
                    match esc {
                        b'"' => out.push(b'"'),
                        b'\\' => out.push(b'\\'),
                        b'/' => out.push(b'/'),
                        b'b' => out.push(0x08),
                        b'f' => out.push(0x0c),
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'u' => {
                            let u1 = self.parse_hex4()?;
                            let cp = if (0xD800..=0xDBFF).contains(&u1) {
                                // Must be followed by \uDC00..=DFFF
                                if self.i + 2 > self.b.len()
                                    || self.b[self.i] != b'\\'
                                    || self.b[self.i + 1] != b'u'
                                {
                                    return Err(Verdict::reject("unpaired high surrogate in JSON"));
                                }
                                self.i += 2;
                                let u2 = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&u2) {
                                    return Err(Verdict::reject("invalid low surrogate in JSON"));
                                }
                                0x10000 + (((u1 as u32 - 0xD800) << 10) | (u2 as u32 - 0xDC00))
                            } else if (0xDC00..=0xDFFF).contains(&u1) {
                                return Err(Verdict::reject("unpaired low surrogate in JSON"));
                            } else {
                                u1 as u32
                            };
                            let c = char::from_u32(cp)
                                .ok_or_else(|| Verdict::reject("invalid unicode scalar"))?;
                            let mut buf = [0u8; 4];
                            out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
                        }
                        _ => return Err(Verdict::reject("invalid JSON escape sequence")),
                    }
                }
                0x00..=0x1f => {
                    return Err(Verdict::reject("unescaped control char in JSON string"))
                }
                _ => out.push(ch),
            }
        }
        Err(Verdict::reject("unterminated JSON string"))
    }

    fn parse_hex4(&mut self) -> KResult<u16> {
        if self.i + 4 > self.b.len() {
            return Err(Verdict::reject("short \\u escape"));
        }
        let mut val = 0u16;
        for _ in 0..4 {
            let d = match self.b[self.i] {
                b'0'..=b'9' => (self.b[self.i] - b'0') as u16,
                b'a'..=b'f' => (self.b[self.i] - b'a' + 10) as u16,
                b'A'..=b'F' => (self.b[self.i] - b'A' + 10) as u16,
                _ => return Err(Verdict::reject("invalid hex digit in \\u escape")),
            };
            val = (val << 4) | d;
            self.i += 1;
        }
        Ok(val)
    }

    fn parse_num(&mut self) -> KResult<JsonVal> {
        let start = self.i;
        let neg = if self.peek() == Some(b'-') {
            self.i += 1;
            true
        } else {
            false
        };
        let dstart = self.i;
        match self.peek() {
            Some(b'0') => {
                self.i += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(Verdict::reject("leading zero in JSON number"));
                }
            }
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.i += 1;
                }
            }
            _ => return Err(Verdict::reject("invalid JSON number")),
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(Verdict::reject("non-integer JSON number"));
        }
        let slice = &self.b[start..self.i];
        let s = unsafe { std::str::from_utf8_unchecked(slice) };
        if let Ok(v) = s.parse::<i64>() {
            return Ok(JsonVal::Int(v));
        }
        if neg {
            return Err(Verdict::reject("negative overflow integer"));
        }
        let bn = BigNat::parse_decimal(&self.b[dstart..self.i])
            .ok_or_else(|| Verdict::reject("invalid big integer"))?;
        Ok(JsonVal::BigInt(bn))
    }
}
