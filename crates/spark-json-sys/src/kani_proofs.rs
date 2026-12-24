//! Formal Kani proof harnesses verifying memory safety, pointer preconditions,
//! and bounds postconditions of every FFI wrapper in `spark-json-sys`.

use crate::{
    ERR_EMPTY_INPUT, ERR_INVALID_ARGS, ERR_TAPE_FULL, STATUS_OK, TapeEntry, parse_i64_raw,
    parse_raw, parse_u64_raw, unescape_raw,
};

#[kani::proof]
#[kani::unwind(10)]
fn verify_parse_raw_all_inputs_and_caps() {
    let input_buf: [u8; 8] = kani::any();
    let input_len: usize = kani::any();
    kani::assume(input_len <= input_buf.len());

    let mut tape_buf: [TapeEntry; 8] = [TapeEntry::default(); 8];
    let tape_cap: usize = kani::any();
    kani::assume(tape_cap <= tape_buf.len());

    let flags: u32 = kani::any();
    let max_depth: u32 = kani::any();

    let out = parse_raw(
        &input_buf[..input_len],
        &mut tape_buf[..tape_cap],
        flags,
        max_depth,
    );

    assert!(out.tape_len as usize <= tape_cap);
    assert!(out.error_pos as usize <= input_len);
    assert!(out.parsed_end as usize <= input_len);
    if out.status == STATUS_OK {
        assert!(out.tape_len >= 1);
        assert!(out.parsed_end >= 1);
        assert!(out.error_pos == 0);
    } else if out.status == ERR_TAPE_FULL {
        assert!(out.tape_len as usize == tape_cap);
        assert!(out.parsed_end == 0);
    } else {
        assert!(out.parsed_end == 0);
    }
    if input_len == 0 && max_depth <= crate::MAX_NESTING_DEPTH {
        assert!(out.status == ERR_EMPTY_INPUT);
    }
    if max_depth > crate::MAX_NESTING_DEPTH {
        assert!(out.status == ERR_INVALID_ARGS);
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn verify_unescape_raw_all_slices_and_indices() {
    let input_buf: [u8; 4] = kani::any();
    let input_len: usize = kani::any();
    kani::assume(input_len <= input_buf.len());

    let mut out_buf: [u8; 4] = [0u8; 4];
    let out_cap: usize = kani::any();
    kani::assume(out_cap <= out_buf.len());

    let start_pos: u32 = kani::any();
    let length: u32 = kani::any();

    let (status, written) = unescape_raw(
        &input_buf[..input_len],
        start_pos,
        length,
        &mut out_buf[..out_cap],
    );
    assert!(written as usize <= out_cap);
    if status == STATUS_OK {
        assert!(written <= length);
        assert!(core::str::from_utf8(&out_buf[..written as usize]).is_ok());
    } else {
        assert!(written == 0);
    }
}

#[kani::proof]
fn verify_parse_i64_raw_all_slices_and_indices() {
    let input_buf: [u8; 8] = kani::any();
    let input_len: usize = kani::any();
    kani::assume(input_len <= input_buf.len());

    let start_pos: u32 = kani::any();
    let length: u32 = kani::any();

    let res = parse_i64_raw(&input_buf[..input_len], start_pos, length);
    if length == 0
        || start_pos as usize > input_len
        || length as usize > input_len - start_pos as usize
    {
        assert!(res.is_none());
    }
}

#[kani::proof]
fn verify_parse_u64_raw_all_slices_and_indices() {
    let input_buf: [u8; 8] = kani::any();
    let input_len: usize = kani::any();
    kani::assume(input_len <= input_buf.len());

    let start_pos: u32 = kani::any();
    let length: u32 = kani::any();

    let res = parse_u64_raw(&input_buf[..input_len], start_pos, length);
    if length == 0
        || start_pos as usize > input_len
        || length as usize > input_len - start_pos as usize
    {
        assert!(res.is_none());
    }
}
