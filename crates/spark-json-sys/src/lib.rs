//! Minimal FFI bindings to the formally verified SPARK 2022 JSON parser (`libspark_json.a`).
//!
//! This crate isolates the entire `unsafe` FFI boundary into four small,
//! bounds-validated wrappers so downstream crates (including `spark-json`)
//! remain 100% `#![forbid(unsafe_code)]` / `unsafe_code = "deny"`.

use core::mem::{align_of, offset_of, size_of};
use core::ptr;

pub const MAX_INPUT_SIZE: u32 = 0x3FFF_FFFF;
pub const MAX_TAPE_SIZE: u32 = 0x1FFF_FFFF;
pub const MAX_NESTING_DEPTH: u32 = 128;
pub const NO_LINK: u32 = 0x7FFF_FFFF;

pub const C_FLAG_REJECT_DUPLICATE_KEYS: u32 = 1;

pub const FLAG_NONE: u8 = 0;
pub const FLAG_HAS_ESCAPE: u8 = 1;
pub const FLAG_IS_NEGATIVE: u8 = 2;
pub const FLAG_HAS_FRAC: u8 = 4;
pub const FLAG_HAS_EXP: u8 = 8;

pub const TOK_NULL: u8 = 0;
pub const TOK_FALSE: u8 = 1;
pub const TOK_TRUE: u8 = 2;
pub const TOK_NUMBER: u8 = 3;
pub const TOK_STRING: u8 = 4;
pub const TOK_KEY: u8 = 5;
pub const TOK_ARRAY_START: u8 = 6;
pub const TOK_ARRAY_END: u8 = 7;
pub const TOK_OBJECT_START: u8 = 8;
pub const TOK_OBJECT_END: u8 = 9;

pub const STATUS_OK: u32 = 0;
pub const ERR_EMPTY_INPUT: u32 = 1;
pub const ERR_TRAILING_DATA: u32 = 2;
pub const ERR_UNEXPECTED_BYTE: u32 = 3;
pub const ERR_UNEXPECTED_EOF: u32 = 4;
pub const ERR_INVALID_LITERAL: u32 = 5;
pub const ERR_INVALID_NUMBER: u32 = 6;
pub const ERR_INVALID_STRING: u32 = 7;
pub const ERR_INVALID_ESCAPE: u32 = 8;
pub const ERR_INVALID_SURROGATE: u32 = 9;
pub const ERR_INVALID_UTF8: u32 = 10;
pub const ERR_MAX_DEPTH_EXCEEDED: u32 = 11;
pub const ERR_TAPE_FULL: u32 = 12;
pub const ERR_DUPLICATE_KEY: u32 = 13;
pub const ERR_EXPECTED_COLON: u32 = 14;
pub const ERR_EXPECTED_COMMA_OR_END: u32 = 15;
pub const ERR_EXPECTED_KEY: u32 = 16;
pub const ERR_INVALID_ARGS: u32 = 17;

/// Bit-exact 16-byte layout matching `Spark_Json.Tape_Entry` (`spark_json.ads`).
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct TapeEntry {
    pub kind: u8,
    pub flags: u8,
    pub reserved: u16,
    pub start_pos: u32,
    pub length: u32,
    pub link: u32,
}

// Compile-time ABI layout verification against Ada representation clause in spark_json.ads.
const _: () = {
    assert!(size_of::<TapeEntry>() == 16);
    assert!(align_of::<TapeEntry>() == 4);
    assert!(offset_of!(TapeEntry, kind) == 0);
    assert!(offset_of!(TapeEntry, flags) == 1);
    assert!(offset_of!(TapeEntry, reserved) == 2);
    assert!(offset_of!(TapeEntry, start_pos) == 4);
    assert!(offset_of!(TapeEntry, length) == 8);
    assert!(offset_of!(TapeEntry, link) == 12);
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RawParseOutcome {
    pub status: u32,
    pub tape_len: u32,
    pub error_pos: u32,
    pub parsed_end: u32,
}

#[cfg(kani)]
mod kani_proofs;

#[cfg(not(kani))]
#[allow(unsafe_code)]
unsafe extern "C" {
    fn spark_json_parse(
        input_ptr: *const u8,
        input_len: u32,
        tape_ptr: *mut TapeEntry,
        tape_cap: u32,
        flags: u32,
        max_depth: u32,
        out_tape_len: *mut u32,
        out_error_pos: *mut u32,
        out_parsed_end: *mut u32,
    ) -> u32;

    fn spark_json_unescape(
        input_ptr: *const u8,
        input_len: u32,
        start_pos: u32,
        length: u32,
        out_ptr: *mut u8,
        out_cap: u32,
        out_len: *mut u32,
    ) -> u32;

    fn spark_json_parse_i64(
        input_ptr: *const u8,
        input_len: u32,
        start_pos: u32,
        length: u32,
        out_value: *mut i64,
    ) -> u32;

    fn spark_json_parse_u64(
        input_ptr: *const u8,
        input_len: u32,
        start_pos: u32,
        length: u32,
        out_value: *mut u64,
    ) -> u32;
}

/// Symbolic C ABI contract model used strictly under `cargo kani`.
///
/// Enforces the exact pointer/bounds preconditions required by `Spark_Json.C_Api`
/// and returns symbolic outputs constrained only by GNATprove's proved postconditions.
#[cfg(kani)]
#[allow(unsafe_code, clippy::too_many_arguments)]
unsafe fn spark_json_parse(
    input_ptr: *const u8,
    input_len: u32,
    tape_ptr: *mut TapeEntry,
    tape_cap: u32,
    _flags: u32,
    max_depth: u32,
    out_tape_len: *mut u32,
    out_error_pos: *mut u32,
    out_parsed_end: *mut u32,
) -> u32 {
    assert!(!out_tape_len.is_null() && out_tape_len.is_aligned());
    assert!(!out_error_pos.is_null() && out_error_pos.is_aligned());
    assert!(!out_parsed_end.is_null() && out_parsed_end.is_aligned());
    assert!(input_len == 0 || !input_ptr.is_null());
    assert!(tape_cap == 0 || (!tape_ptr.is_null() && tape_ptr.is_aligned()));

    // SAFETY: Caller-provided stack locals validated non-null and aligned above.
    unsafe {
        *out_tape_len = 0;
        *out_error_pos = 0;
        *out_parsed_end = 0;
    }

    if input_len > MAX_INPUT_SIZE || tape_cap > MAX_TAPE_SIZE || max_depth > MAX_NESTING_DEPTH {
        return ERR_INVALID_ARGS;
    }
    if input_len == 0 {
        return ERR_EMPTY_INPUT;
    }

    // Touch first and last input bytes to prove readable bounds under CBMC.
    // SAFETY: `input_len > 0` and caller guaranteed `input_ptr` valid for `input_len` bytes.
    let _first = unsafe { *input_ptr };
    let _last = unsafe { *input_ptr.add((input_len - 1) as usize) };

    let status: u32 = kani::any();
    kani::assume(status <= ERR_EXPECTED_KEY);

    if status == STATUS_OK {
        if tape_cap == 0 {
            return ERR_TAPE_FULL;
        }
        let tape_len: u32 = kani::any();
        kani::assume(tape_len >= 1 && tape_len <= tape_cap);
        let parsed_end: u32 = kani::any();
        kani::assume(parsed_end >= 1 && parsed_end <= input_len);

        // Touch first and last tape slots to prove writable bounds under CBMC.
        // SAFETY: `tape_len >= 1` and `tape_len <= tape_cap`.
        unsafe {
            *tape_ptr = TapeEntry::default();
            *tape_ptr.add((tape_len - 1) as usize) = TapeEntry::default();
            *out_tape_len = tape_len;
            *out_error_pos = 0;
            *out_parsed_end = parsed_end;
        }
        STATUS_OK
    } else if status == ERR_TAPE_FULL {
        let err_pos: u32 = kani::any();
        kani::assume(err_pos < input_len);
        // SAFETY: Validated non-null aligned stack locals.
        unsafe {
            *out_tape_len = tape_cap;
            *out_error_pos = err_pos;
            *out_parsed_end = 0;
        }
        ERR_TAPE_FULL
    } else {
        let err_pos: u32 = kani::any();
        kani::assume(err_pos <= input_len);
        // SAFETY: Validated non-null aligned stack locals.
        unsafe {
            *out_tape_len = 0;
            *out_error_pos = err_pos;
            *out_parsed_end = 0;
        }
        status
    }
}

#[cfg(kani)]
#[allow(unsafe_code)]
unsafe fn spark_json_unescape(
    input_ptr: *const u8,
    input_len: u32,
    start_pos: u32,
    length: u32,
    out_ptr: *mut u8,
    out_cap: u32,
    out_len: *mut u32,
) -> u32 {
    assert!(!out_len.is_null() && out_len.is_aligned());
    assert!(input_len == 0 || !input_ptr.is_null());
    assert!(out_cap == 0 || !out_ptr.is_null());

    // SAFETY: Validated non-null aligned stack local.
    unsafe {
        *out_len = 0;
    }

    if input_len > MAX_INPUT_SIZE
        || out_cap > MAX_INPUT_SIZE
        || start_pos > input_len
        || length > input_len - start_pos
    {
        return ERR_INVALID_ARGS;
    }

    if length > 0 {
        // SAFETY: `start_pos + length <= input_len` and `length > 0`.
        let _first = unsafe { *input_ptr.add(start_pos as usize) };
        let _last = unsafe { *input_ptr.add((start_pos + length - 1) as usize) };
    }

    let ok: bool = kani::any();
    if !ok {
        return ERR_INVALID_STRING;
    }

    let written: u32 = kani::any();
    let max_written = if out_cap < length { out_cap } else { length };
    kani::assume(written <= max_written);

    if written > 0 {
        let first_byte: u8 = kani::any();
        let last_byte: u8 = kani::any();
        // Proved by SPARK `Is_Valid_Utf8_Slice`; model ASCII UTF-8 bytes symbolically
        // while still verifying writable slice bounds at both ends under CBMC.
        kani::assume(first_byte < 0x80 && last_byte < 0x80);
        // SAFETY: `written >= 1` and `written <= out_cap`.
        unsafe {
            *out_ptr = first_byte;
            *out_ptr.add((written - 1) as usize) = last_byte;
        }
    }

    // SAFETY: Validated non-null aligned stack local.
    unsafe {
        *out_len = written;
    }
    STATUS_OK
}

#[cfg(kani)]
#[allow(unsafe_code)]
unsafe fn spark_json_parse_i64(
    input_ptr: *const u8,
    input_len: u32,
    start_pos: u32,
    length: u32,
    out_value: *mut i64,
) -> u32 {
    assert!(!out_value.is_null() && out_value.is_aligned());
    assert!(input_len == 0 || !input_ptr.is_null());

    // SAFETY: Validated non-null aligned stack local.
    unsafe {
        *out_value = 0;
    }

    if input_len > MAX_INPUT_SIZE || start_pos > input_len || length > input_len - start_pos {
        return ERR_INVALID_ARGS;
    }
    if length == 0 {
        return ERR_INVALID_NUMBER;
    }

    // SAFETY: `start_pos + length <= input_len` and `length > 0`.
    let _first = unsafe { *input_ptr.add(start_pos as usize) };
    let _last = unsafe { *input_ptr.add((start_pos + length - 1) as usize) };

    if kani::any() {
        // SAFETY: Validated non-null aligned stack local.
        unsafe {
            *out_value = kani::any();
        }
        STATUS_OK
    } else {
        ERR_INVALID_NUMBER
    }
}

#[cfg(kani)]
#[allow(unsafe_code)]
unsafe fn spark_json_parse_u64(
    input_ptr: *const u8,
    input_len: u32,
    start_pos: u32,
    length: u32,
    out_value: *mut u64,
) -> u32 {
    assert!(!out_value.is_null() && out_value.is_aligned());
    assert!(input_len == 0 || !input_ptr.is_null());

    // SAFETY: Validated non-null aligned stack local.
    unsafe {
        *out_value = 0;
    }

    if input_len > MAX_INPUT_SIZE || start_pos > input_len || length > input_len - start_pos {
        return ERR_INVALID_ARGS;
    }
    if length == 0 {
        return ERR_INVALID_NUMBER;
    }

    // SAFETY: `start_pos + length <= input_len` and `length > 0`.
    let _first = unsafe { *input_ptr.add(start_pos as usize) };
    let _last = unsafe { *input_ptr.add((start_pos + length - 1) as usize) };

    if kani::any() {
        // SAFETY: Validated non-null aligned stack local.
        unsafe {
            *out_value = kani::any();
        }
        STATUS_OK
    } else {
        ERR_INVALID_NUMBER
    }
}

/// Safe wrapper over `spark_json_parse`.
#[allow(unsafe_code)]
pub fn parse_raw(
    input: &[u8],
    tape: &mut [TapeEntry],
    flags: u32,
    max_depth: u32,
) -> RawParseOutcome {
    let Ok(input_len) = u32::try_from(input.len()) else {
        return RawParseOutcome {
            status: ERR_INVALID_ARGS,
            tape_len: 0,
            error_pos: 0,
            parsed_end: 0,
        };
    };
    let Ok(tape_cap) = u32::try_from(tape.len()) else {
        return RawParseOutcome {
            status: ERR_INVALID_ARGS,
            tape_len: 0,
            error_pos: 0,
            parsed_end: 0,
        };
    };

    let input_ptr = if input.is_empty() {
        ptr::null()
    } else {
        input.as_ptr()
    };
    let tape_ptr = if tape.is_empty() {
        ptr::null_mut()
    } else {
        tape.as_mut_ptr()
    };
    let mut out_tape_len = 0u32;
    let mut out_error_pos = 0u32;
    let mut out_parsed_end = 0u32;

    // SAFETY: `input_ptr` is valid for `input_len` bytes (or null when 0),
    // `tape_ptr` is uniquely borrowed and valid for `tape_cap` TapeEntry slots
    // (or null when 0), and all three output pointers point to valid stack locals.
    let status = unsafe {
        spark_json_parse(
            input_ptr,
            input_len,
            tape_ptr,
            tape_cap,
            flags,
            max_depth,
            &mut out_tape_len,
            &mut out_error_pos,
            &mut out_parsed_end,
        )
    };

    RawParseOutcome {
        status,
        tape_len: out_tape_len,
        error_pos: out_error_pos,
        parsed_end: out_parsed_end,
    }
}

/// Safe wrapper over `spark_json_unescape`.
#[allow(unsafe_code)]
pub fn unescape_raw(input: &[u8], start_pos: u32, length: u32, out: &mut [u8]) -> (u32, u32) {
    let Ok(input_len) = u32::try_from(input.len()) else {
        return (ERR_INVALID_ARGS, 0);
    };
    let Ok(out_cap) = u32::try_from(out.len()) else {
        return (ERR_INVALID_ARGS, 0);
    };

    let input_ptr = if input.is_empty() {
        ptr::null()
    } else {
        input.as_ptr()
    };
    let out_ptr = if out.is_empty() {
        ptr::null_mut()
    } else {
        out.as_mut_ptr()
    };
    let mut out_len = 0u32;

    // SAFETY: Both slices provide valid pointers for their exact lengths (or null
    // when empty), and `out_len` points to a valid stack local.
    let status = unsafe {
        spark_json_unescape(
            input_ptr,
            input_len,
            start_pos,
            length,
            out_ptr,
            out_cap,
            &mut out_len,
        )
    };
    (status, out_len)
}

/// Safe wrapper over `spark_json_parse_i64`.
#[allow(unsafe_code)]
pub fn parse_i64_raw(input: &[u8], start_pos: u32, length: u32) -> Option<i64> {
    let input_len = u32::try_from(input.len()).ok()?;
    let input_ptr = if input.is_empty() {
        ptr::null()
    } else {
        input.as_ptr()
    };
    let mut value = 0i64;

    // SAFETY: `input_ptr` is valid for `input_len` bytes (or null when 0),
    // and `value` is a valid stack local.
    let status =
        unsafe { spark_json_parse_i64(input_ptr, input_len, start_pos, length, &mut value) };
    (status == STATUS_OK).then_some(value)
}

/// Safe wrapper over `spark_json_parse_u64`.
#[allow(unsafe_code)]
pub fn parse_u64_raw(input: &[u8], start_pos: u32, length: u32) -> Option<u64> {
    let input_len = u32::try_from(input.len()).ok()?;
    let input_ptr = if input.is_empty() {
        ptr::null()
    } else {
        input.as_ptr()
    };
    let mut value = 0u64;

    // SAFETY: `input_ptr` is valid for `input_len` bytes (or null when 0),
    // and `value` is a valid stack local.
    let status =
        unsafe { spark_json_parse_u64(input_ptr, input_len, start_pos, length, &mut value) };
    (status == STATUS_OK).then_some(value)
}
