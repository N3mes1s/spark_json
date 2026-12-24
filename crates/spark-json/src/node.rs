use std::borrow::Cow;

use spark_json_sys::{self as sys, TapeEntry};

use crate::error::ErrorKind;
use crate::value::Value;

/// High-level JSON value kind for a tape cursor.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NodeKind {
    Null,
    Bool,
    Number,
    String,
    Array,
    Object,
}

/// Zero-copy cursor pointing to a single JSON value inside a [`crate::Tape`].
#[derive(Debug, Clone, Copy)]
pub struct Node<'a, 't> {
    input: &'a [u8],
    entries: &'t [TapeEntry],
    idx: usize,
}

impl<'a, 't> Node<'a, 't> {
    #[must_use]
    pub(crate) const fn new(input: &'a [u8], entries: &'t [TapeEntry], idx: usize) -> Self {
        Self {
            input,
            entries,
            idx,
        }
    }

    fn entry(&self) -> Option<TapeEntry> {
        self.entries.get(self.idx).copied()
    }

    #[must_use]
    pub fn kind(&self) -> NodeKind {
        match self.entry().map(|e| e.kind) {
            Some(sys::TOK_NULL) | None => NodeKind::Null,
            Some(sys::TOK_FALSE | sys::TOK_TRUE) => NodeKind::Bool,
            Some(sys::TOK_NUMBER) => NodeKind::Number,
            Some(sys::TOK_STRING | sys::TOK_KEY) => NodeKind::String,
            Some(sys::TOK_ARRAY_START) => NodeKind::Array,
            Some(sys::TOK_OBJECT_START) => NodeKind::Object,
            _ => NodeKind::Null,
        }
    }

    #[must_use]
    pub fn is_null(&self) -> bool {
        self.entry().is_some_and(|e| e.kind == sys::TOK_NULL)
    }

    #[must_use]
    pub fn as_bool(&self) -> Option<bool> {
        match self.entry()?.kind {
            sys::TOK_TRUE => Some(true),
            sys::TOK_FALSE => Some(false),
            _ => None,
        }
    }

    #[must_use]
    pub fn as_raw_number(&self) -> Option<&'a str> {
        let entry = self.entry()?;
        if entry.kind != sys::TOK_NUMBER {
            return None;
        }
        slice_str(self.input, entry.start_pos, entry.length)
    }

    /// Exact signed 64-bit integer decoding via the formally proved SPARK `Parse_I64`.
    ///
    /// Note: per RFC 8259 signed-integer semantics (`Matches_I64`), `"-0"` decodes to `Some(0)`.
    #[must_use]
    pub fn as_i64(&self) -> Option<i64> {
        let entry = self.entry()?;
        if entry.kind != sys::TOK_NUMBER {
            return None;
        }
        sys::parse_i64_raw(self.input, entry.start_pos, entry.length)
    }

    /// Exact unsigned 64-bit integer decoding via the formally proved SPARK `Parse_U64`.
    ///
    /// Rejects leading minus signs (including `"-0"`), matching strict unsigned integer syntax.
    /// Contrast with [`Value::as_u64`], where `Value::Int(0).as_u64()` returns `Some(0)`.
    #[must_use]
    pub fn as_u64(&self) -> Option<u64> {
        let entry = self.entry()?;
        if entry.kind != sys::TOK_NUMBER {
            return None;
        }
        sys::parse_u64_raw(self.input, entry.start_pos, entry.length)
    }

    /// IEEE-754 finite `f64` decoding from the verified RFC 8259 number slice.
    ///
    /// Note: decimal-to-binary floating-point conversion uses Rust's `str::parse::<f64>()`
    /// outside the SPARK formal proof and may round large integers or fractional values.
    /// Non-finite results (`Infinity` / `-Infinity`) return `None`.
    #[must_use]
    pub fn as_f64(&self) -> Option<f64> {
        let raw = self.as_raw_number()?;
        let val = raw.parse::<f64>().ok()?;
        val.is_finite().then_some(val)
    }

    /// Decode a JSON string. Borrows zero-copy when unescaped, or delegates to the
    /// formally proved SPARK unescaper when escapes are present.
    #[must_use]
    pub fn as_str(&self) -> Option<Cow<'a, str>> {
        let entry = self.entry()?;
        if entry.kind != sys::TOK_STRING && entry.kind != sys::TOK_KEY {
            return None;
        }
        decode_string_entry(self.input, entry).ok()
    }

    #[must_use]
    pub fn as_array(&self) -> Option<ArrayIter<'a, 't>> {
        let entry = self.entry()?;
        if entry.kind != sys::TOK_ARRAY_START {
            return None;
        }
        let end = entry.link as usize;
        if end >= self.entries.len() || end <= self.idx {
            return None;
        }
        Some(ArrayIter {
            input: self.input,
            entries: self.entries,
            cur: self.idx + 1,
            end,
        })
    }

    #[must_use]
    pub fn as_object(&self) -> Option<ObjectIter<'a, 't>> {
        let entry = self.entry()?;
        if entry.kind != sys::TOK_OBJECT_START {
            return None;
        }
        let end = entry.link as usize;
        if end >= self.entries.len() || end <= self.idx {
            return None;
        }
        Some(ObjectIter {
            input: self.input,
            entries: self.entries,
            cur: self.idx + 1,
            end,
        })
    }

    /// Look up `key` in a JSON object by decoded Unicode equality.
    ///
    /// In default strict mode (`reject_duplicate_keys: true`), keys are proved unique.
    /// In permissive mode (`reject_duplicate_keys: false`), returns the **first**
    /// matching key in document order.
    #[must_use]
    pub fn get(&self, key: &str) -> Option<Node<'a, 't>> {
        self.as_object()?
            .find(|(k, _)| k.as_ref() == key)
            .map(|(_, v)| v)
    }

    #[must_use]
    pub fn index(&self, idx: usize) -> Option<Node<'a, 't>> {
        self.as_array()?.nth(idx)
    }

    /// Exact source JSON substring for this value (including nested objects/arrays).
    #[must_use]
    pub fn raw_json(&self) -> Option<&'a str> {
        let entry = self.entry()?;
        let (start, len) = if entry.kind == sys::TOK_STRING || entry.kind == sys::TOK_KEY {
            (
                entry.start_pos.checked_sub(1)?,
                entry.length.checked_add(2)?,
            )
        } else {
            (entry.start_pos, entry.length)
        };
        slice_str(self.input, start, len)
    }

    /// Fallibly materialize this subtree into an owned [`Value`] without masking errors.
    ///
    /// Numbers that do not fit in `i64`/`u64` (or have fractions/exponents) are parsed
    /// as finite `f64` via Rust's `str::parse::<f64>()` (falling back to [`Value::NumberRaw`]
    /// if non-finite). Use [`Self::try_to_value_lossless`] to avoid all `f64` rounding.
    pub fn try_to_value(&self) -> Result<Value, ErrorKind> {
        self.materialize_value(false)
    }

    /// Fallibly materialize this subtree into an owned [`Value`] without lossy `f64` rounding.
    ///
    /// Exact 64-bit integers without fraction/exponent decode via the proved SPARK
    /// `Parse_I64`/`Parse_U64` into [`Value::Int`] / [`Value::Uint`]; all fractional,
    /// exponential, or out-of-64-bit-range numbers are preserved verbatim in [`Value::NumberRaw`].
    pub fn try_to_value_lossless(&self) -> Result<Value, ErrorKind> {
        self.materialize_value(true)
    }

    /// Materialize this subtree into an owned [`Value`].
    ///
    /// For any verified [`crate::Tape`] produced by `Tape::parse*`, this is infallible;
    /// callers wanting explicit error propagation can use [`Self::try_to_value`].
    #[must_use]
    pub fn to_value(&self) -> Value {
        self.try_to_value().unwrap_or(Value::Null)
    }

    /// Materialize this subtree into an owned [`Value`] without lossy `f64` rounding.
    #[must_use]
    pub fn to_value_lossless(&self) -> Value {
        self.try_to_value_lossless().unwrap_or(Value::Null)
    }

    pub(crate) fn materialize_value(&self, lossless_numbers: bool) -> Result<Value, ErrorKind> {
        let entry = self.entry().ok_or(ErrorKind::InvalidArgs)?;
        match entry.kind {
            sys::TOK_NULL => Ok(Value::Null),
            sys::TOK_FALSE => Ok(Value::Bool(false)),
            sys::TOK_TRUE => Ok(Value::Bool(true)),
            sys::TOK_NUMBER => self.materialize_number(entry, lossless_numbers),
            sys::TOK_STRING | sys::TOK_KEY => {
                decode_string_entry(self.input, entry).map(|s| Value::String(s.into_owned()))
            }
            sys::TOK_ARRAY_START => self.materialize_array(entry, lossless_numbers),
            sys::TOK_OBJECT_START => self.materialize_object(entry, lossless_numbers),
            _ => Err(ErrorKind::InvalidArgs),
        }
    }

    pub(crate) fn materialize_number(
        &self,
        entry: TapeEntry,
        lossless_numbers: bool,
    ) -> Result<Value, ErrorKind> {
        let has_frac_or_exp = (entry.flags & (sys::FLAG_HAS_FRAC | sys::FLAG_HAS_EXP)) != 0;
        if !has_frac_or_exp {
            if let Some(i) = self.as_i64() {
                return Ok(Value::Int(i));
            }
            if let Some(u) = self.as_u64() {
                return Ok(Value::Uint(u));
            }
        }
        let raw =
            slice_str(self.input, entry.start_pos, entry.length).ok_or(ErrorKind::InvalidNumber)?;
        if !lossless_numbers
            && let Ok(val) = raw.parse::<f64>()
            && val.is_finite()
        {
            return Ok(Value::Float(val));
        }
        Ok(Value::NumberRaw(raw.to_owned()))
    }

    pub(crate) fn materialize_array(
        &self,
        entry: TapeEntry,
        lossless_numbers: bool,
    ) -> Result<Value, ErrorKind> {
        let end = entry.link as usize;
        if end >= self.entries.len() || end <= self.idx {
            return Err(ErrorKind::InvalidArgs);
        }
        let mut items = Vec::new();
        let mut cur = self.idx + 1;
        while cur < end {
            let child = Self::new(self.input, self.entries, cur);
            items.push(child.materialize_value(lossless_numbers)?);
            cur = next_sibling_index(self.entries, cur, end);
        }
        Ok(Value::Array(items))
    }

    pub(crate) fn materialize_object(
        &self,
        entry: TapeEntry,
        lossless_numbers: bool,
    ) -> Result<Value, ErrorKind> {
        let end = entry.link as usize;
        if end >= self.entries.len() || end <= self.idx {
            return Err(ErrorKind::InvalidArgs);
        }
        let mut fields = Vec::new();
        let mut cur = self.idx + 1;
        while cur < end {
            if cur + 1 >= end {
                return Err(ErrorKind::InvalidArgs);
            }
            let key_entry = self
                .entries
                .get(cur)
                .copied()
                .ok_or(ErrorKind::InvalidArgs)?;
            if key_entry.kind != sys::TOK_KEY {
                return Err(ErrorKind::ExpectedKey);
            }
            let key = decode_string_entry(self.input, key_entry)?.into_owned();
            let val_idx = cur + 1;
            let val =
                Self::new(self.input, self.entries, val_idx).materialize_value(lossless_numbers)?;
            fields.push((key, val));
            cur = next_sibling_index(self.entries, val_idx, end);
        }
        Ok(Value::Object(fields))
    }
}

/// Zero-copy iterator over elements of a JSON array in O(1) per element.
#[derive(Debug, Clone)]
pub struct ArrayIter<'a, 't> {
    input: &'a [u8],
    entries: &'t [TapeEntry],
    cur: usize,
    end: usize,
}

impl<'a, 't> Iterator for ArrayIter<'a, 't> {
    type Item = Node<'a, 't>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.cur >= self.end {
            return None;
        }
        let idx = self.cur;
        self.cur = next_sibling_index(self.entries, idx, self.end);
        Some(Node::new(self.input, self.entries, idx))
    }
}

/// Zero-copy iterator over `(key, value)` pairs of a JSON object in O(1) per pair.
#[derive(Debug, Clone)]
pub struct ObjectIter<'a, 't> {
    input: &'a [u8],
    entries: &'t [TapeEntry],
    cur: usize,
    end: usize,
}

impl<'a, 't> Iterator for ObjectIter<'a, 't> {
    type Item = (Cow<'a, str>, Node<'a, 't>);

    fn next(&mut self) -> Option<Self::Item> {
        if self.cur + 1 >= self.end {
            return None;
        }
        let key_entry = self.entries.get(self.cur).copied()?;
        if key_entry.kind != sys::TOK_KEY {
            self.cur = self.end;
            return None;
        }
        let key = decode_string_entry(self.input, key_entry).ok()?;
        let val_idx = self.cur + 1;
        self.cur = next_sibling_index(self.entries, val_idx, self.end);
        Some((key, Node::new(self.input, self.entries, val_idx)))
    }
}

pub(crate) fn next_sibling_index(entries: &[TapeEntry], idx: usize, limit: usize) -> usize {
    let Some(entry) = entries.get(idx) else {
        return limit;
    };
    let min_next = idx.saturating_add(1);
    match entry.kind {
        sys::TOK_ARRAY_START | sys::TOK_OBJECT_START => {
            let next = (entry.link as usize).saturating_add(1).max(min_next);
            next.min(limit)
        }
        _ => min_next.min(limit),
    }
}

pub(crate) fn slice_str(input: &[u8], start: u32, length: u32) -> Option<&str> {
    let s = start as usize;
    let end = s.checked_add(length as usize)?;
    let bytes = input.get(s..end)?;
    core::str::from_utf8(bytes).ok()
}

pub(crate) fn decode_string_entry<'a>(
    input: &'a [u8],
    entry: TapeEntry,
) -> Result<Cow<'a, str>, ErrorKind> {
    if (entry.flags & sys::FLAG_HAS_ESCAPE) == 0 {
        return slice_str(input, entry.start_pos, entry.length)
            .map(Cow::Borrowed)
            .ok_or(ErrorKind::InvalidUtf8);
    }
    // Every JSON escape sequence shrinks or preserves byte length:
    //   \x (2) -> 1 byte, \uXXXX (6) -> 1..3 bytes, \uD8xx\uDCxx (12) -> 4 bytes.
    let mut out = vec![0u8; entry.length as usize];
    let (status, out_len) = sys::unescape_raw(input, entry.start_pos, entry.length, &mut out);
    if status != sys::STATUS_OK {
        return Err(ErrorKind::from_status(status));
    }
    out.truncate(out_len as usize);
    String::from_utf8(out)
        .map(Cow::Owned)
        .map_err(|_| ErrorKind::InvalidUtf8)
}
