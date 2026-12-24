//! Formal Kani proof harnesses for [`crate::node`] traversal, string decoding,
//! number decoding, and lossless DOM materialization.

use spark_json_sys as sys;

use crate::node::{Node, NodeKind, decode_string_entry, next_sibling_index, slice_str};
use crate::value::Value;

pub(crate) fn any_tape_entry() -> sys::TapeEntry {
    sys::TapeEntry {
        kind: kani::any(),
        flags: kani::any(),
        reserved: kani::any(),
        start_pos: kani::any(),
        length: kani::any(),
        link: kani::any(),
    }
}

fn any_flat_key_entry() -> sys::TapeEntry {
    sys::TapeEntry {
        kind: kani::any(),
        flags: sys::FLAG_NONE,
        reserved: kani::any(),
        start_pos: kani::any(),
        length: if kani::any() { 0 } else { 1 },
        link: kani::any(),
    }
}

pub(crate) fn slice_up_to_2(buf: &[u8; 2]) -> &[u8] {
    match kani::any::<u8>() % 3 {
        0 => &buf[..0],
        1 => &buf[..1],
        _ => &buf[..2],
    }
}

fn slice_up_to_3(buf: &[u8; 3]) -> &[u8] {
    match kani::any::<u8>() & 3 {
        0 => &buf[..0],
        1 => &buf[..1],
        2 => &buf[..2],
        _ => &buf[..3],
    }
}

pub(crate) fn len_0_to_2() -> u32 {
    match kani::any::<u8>() % 3 {
        0 => 0,
        1 => 1,
        _ => 2,
    }
}

/// Compositional over-approximation of [`slice_str`] used only in higher-level
/// container/DOM harnesses; `slice_str` itself is proved directly against
/// `core::str::from_utf8` with zero stubs in `verify_slice_str_no_panic_and_bounds`.
#[allow(dead_code)]
pub(crate) fn stub_slice_str_verified(input: &[u8], start: u32, length: u32) -> Option<&str> {
    let s = start as usize;
    let end = s.checked_add(length as usize)?;
    let _bytes = input.get(s..end)?;
    if !kani::any::<bool>() {
        return None;
    }
    match length {
        0 => Some(""),
        1 => Some(if kani::any() { "a" } else { "b" }),
        _ => Some("ab"),
    }
}

/// Compositional over-approximation of [`decode_string_entry`] used only in higher-level
/// container/DOM harnesses; `decode_string_entry` itself is proved directly against
/// `slice_str`, `unescape_raw`, and `String::from_utf8` with zero stubs.
#[allow(dead_code)]
pub(crate) fn stub_decode_string_entry_verified<'a>(
    input: &'a [u8],
    entry: sys::TapeEntry,
) -> Result<std::borrow::Cow<'a, str>, crate::error::ErrorKind> {
    let s = entry.start_pos as usize;
    let Some(end) = s.checked_add(entry.length as usize) else {
        return Err(crate::error::ErrorKind::InvalidUtf8);
    };
    if input.get(s..end).is_none() {
        return Err(crate::error::ErrorKind::InvalidUtf8);
    }
    match kani::any::<u8>() % 5 {
        0 => Ok(std::borrow::Cow::Borrowed("")),
        1 => Ok(std::borrow::Cow::Borrowed("a")),
        2 => Ok(std::borrow::Cow::Borrowed("b")),
        3 => Ok(std::borrow::Cow::Owned(String::new())),
        _ => Err(crate::error::ErrorKind::InvalidUtf8),
    }
}

impl<'a, 't> Node<'a, 't> {
    /// Inductive-step compositional stub for recursive child `Node::materialize_value(true)` calls.
    /// Enforces `lossless_numbers == true` and returns any lossless leaf or error.
    #[allow(dead_code)]
    pub(crate) fn stub_child_lossless_value(
        &self,
        lossless_numbers: bool,
    ) -> Result<Value, crate::error::ErrorKind> {
        assert!(lossless_numbers);
        let _ = self.kind();
        match kani::any::<u8>() % 5 {
            0 => Ok(Value::Null),
            1 => Ok(Value::Bool(kani::any())),
            2 => Ok(Value::Int(kani::any())),
            3 => Ok(Value::Uint(kani::any())),
            _ => Err(crate::error::ErrorKind::InvalidArgs),
        }
    }

    /// Base-case compositional stub for container arms when verifying primitive dispatch.
    #[allow(dead_code)]
    pub(crate) fn stub_container_lossless(
        &self,
        _entry: sys::TapeEntry,
        lossless_numbers: bool,
    ) -> Result<Value, crate::error::ErrorKind> {
        assert!(lossless_numbers);
        Err(crate::error::ErrorKind::InvalidArgs)
    }

    /// Compositional stub for [`Self::try_to_value_lossless`] used by top-level wrapper proofs.
    #[allow(dead_code)]
    pub(crate) fn stub_try_to_value_lossless(&self) -> Result<Value, crate::error::ErrorKind> {
        self.stub_child_lossless_value(true)
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn verify_next_sibling_index_strict_progress_and_bounds() {
    let entries = [
        any_tape_entry(),
        any_tape_entry(),
        any_tape_entry(),
        any_tape_entry(),
    ];
    let len: usize = kani::any();
    kani::assume(len <= entries.len());
    let limit: usize = kani::any();
    kani::assume(limit <= len);
    let idx: usize = kani::any();
    kani::assume(idx <= len);

    let next = next_sibling_index(&entries[..len], idx, limit);
    assert!(next <= limit);
    if idx < limit {
        assert!(next > idx);
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn verify_slice_str_no_panic_and_bounds() {
    let input_buf: [u8; 4] = kani::any();
    let input_len: usize = kani::any();
    kani::assume(input_len <= input_buf.len());
    let input = &input_buf[..input_len];

    let start: u32 = kani::any();
    let length: u32 = kani::any();
    if let Some(s) = slice_str(input, start, length) {
        assert_eq!(s.len(), length as usize);
        assert!((start as usize) + (length as usize) <= input_len);
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn verify_decode_string_entry_borrowed() {
    let input_buf: [u8; 3] = kani::any();
    let input = slice_up_to_3(&input_buf);

    let mut entry = any_tape_entry();
    entry.flags = sys::FLAG_NONE;
    entry.length = match kani::any::<u8>() & 3 {
        0 => 0,
        1 => 1,
        2 => 2,
        _ => 3,
    };
    if let Ok(decoded) = decode_string_entry(input, entry) {
        assert_eq!(decoded.len(), entry.length as usize);
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn verify_decode_string_entry_escaped() {
    let input_buf: [u8; 1] = kani::any();
    let input: &[u8] = if kani::any() {
        &input_buf[..0]
    } else {
        &input_buf[..1]
    };

    let mut entry = any_tape_entry();
    entry.flags = sys::FLAG_HAS_ESCAPE;
    entry.length = if kani::any() { 0 } else { 1 };
    if let Ok(decoded) = decode_string_entry(input, entry) {
        assert!(decoded.len() <= entry.length as usize);
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn verify_node_scalar_accessors_panic_free() {
    let input_buf: [u8; 3] = kani::any();
    let input = slice_up_to_3(&input_buf);

    let mut e0 = any_tape_entry();
    let mut e1 = any_tape_entry();
    kani::assume(e0.length <= 3 && e1.length <= 3);
    e0.reserved = 0;
    e1.reserved = 0;

    let entries = [e0, e1];
    let len: usize = kani::any();
    kani::assume(len <= entries.len());
    let idx: usize = kani::any();
    kani::assume(idx <= len + 1);

    let node = Node::new(input, &entries[..len], idx);
    let kind = node.kind();
    let is_null = node.is_null();
    let as_bool = node.as_bool();
    let _i64 = node.as_i64();
    let _u64 = node.as_u64();

    if idx >= len {
        assert_eq!(kind, NodeKind::Null);
        assert!(!is_null);
        assert!(as_bool.is_none());
    }
    if as_bool.is_some() {
        assert_eq!(kind, NodeKind::Bool);
    }
}

#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(slice_str, stub_slice_str_verified)]
fn verify_node_raw_accessors_panic_free() {
    let input_buf: [u8; 3] = kani::any();
    let input = slice_up_to_3(&input_buf);

    let mut entry = any_tape_entry();
    entry.length = len_0_to_2();
    let entries = [entry];
    let node = Node::new(input, &entries, 0);

    if kani::any() {
        let _ = node.as_raw_number();
    } else {
        let _ = node.raw_json();
    }
}

#[kani::proof]
#[kani::unwind(3)]
#[kani::stub(decode_string_entry, stub_decode_string_entry_verified)]
fn verify_node_as_str_panic_free() {
    let input_buf: [u8; 2] = kani::any();
    let input = slice_up_to_2(&input_buf);

    let mut entry = any_tape_entry();
    entry.length = len_0_to_2();
    let entries = [entry];
    let node = Node::new(input, &entries, 0);
    let _ = node.as_str();
}

#[kani::proof]
#[kani::unwind(6)]
fn verify_array_iter_and_index_terminate_panic_free() {
    let input_buf: [u8; 2] = kani::any();
    let entries = [any_tape_entry(), any_tape_entry(), any_tape_entry()];
    let len: usize = kani::any();
    kani::assume(len <= entries.len());

    let root = Node::new(&input_buf, &entries[..len], 0);
    if let Some(arr) = root.as_array() {
        let mut count = 0usize;
        for _item in arr {
            count += 1;
            assert!(count <= len);
        }
    }
    let _ = root.index(kani::any::<usize>() % 4);
}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(decode_string_entry, stub_decode_string_entry_verified)]
fn verify_object_iter_terminates_panic_free() {
    let input_buf: [u8; 2] = kani::any();
    let entries = [
        any_flat_key_entry(),
        any_flat_key_entry(),
        any_flat_key_entry(),
        any_flat_key_entry(),
        any_flat_key_entry(),
        any_flat_key_entry(),
    ];
    let slice: &[sys::TapeEntry] = match kani::any::<u8>() & 3 {
        0 => &entries[..0],
        1 => &entries[..3],
        2 => &entries[..4],
        _ => &entries[..6],
    };

    let root = Node::new(&input_buf, slice, 0);
    if let Some(obj) = root.as_object() {
        let mut count = 0usize;
        for (_k, _v) in obj {
            count += 1;
            assert!(count <= slice.len());
        }
    }
}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(decode_string_entry, stub_decode_string_entry_verified)]
fn verify_object_get_terminates_panic_free() {
    let input_buf: [u8; 2] = kani::any();
    let entries = [
        any_flat_key_entry(),
        any_flat_key_entry(),
        any_flat_key_entry(),
        any_flat_key_entry(),
    ];
    let slice: &[sys::TapeEntry] = match kani::any::<u8>() % 3 {
        0 => &entries[..0],
        1 => &entries[..3],
        _ => &entries[..4],
    };
    let root = Node::new(&input_buf, slice, 0);
    let _ = root.get("a");
}
