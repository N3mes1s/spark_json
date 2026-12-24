//! Structural-induction Kani proof harnesses for lossless DOM materialization
//! (`Node::materialize_number`, `try_to_value_lossless`, `to_value_lossless`,
//! `materialize_array`, and `materialize_object`).

use spark_json_sys as sys;

use crate::kani_node_proofs::{
    any_tape_entry, len_0_to_2, slice_up_to_2, stub_decode_string_entry_verified,
    stub_slice_str_verified,
};
use crate::node::{Node, decode_string_entry, slice_str};
use crate::value::Value;

fn any_primitive_kind() -> u8 {
    match kani::any::<u8>() % 6 {
        0 => sys::TOK_NULL,
        1 => sys::TOK_FALSE,
        2 => sys::TOK_TRUE,
        3 => sys::TOK_NUMBER,
        4 => sys::TOK_STRING,
        _ => sys::TOK_ARRAY_END,
    }
}

/// Drop a non-container `Value` cleanly without invoking recursive `drop_glue::<Value>`.
fn assert_lossless_leaf_and_drop(val: Value) {
    match val {
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Uint(_) => {}
        Value::NumberRaw(s) | Value::String(s) => drop(s),
        other => {
            kani::assert(
                false,
                "lossless leaf materialization returned Float or container",
            );
            // Unreachable (proved above): prevents dead-path recursive `drop_glue::<Value>` unwinding.
            core::mem::forget(other);
        }
    }
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(slice_str, stub_slice_str_verified)]
fn verify_materialize_number_lossless() {
    let input_buf: [u8; 2] = kani::any();
    let input = slice_up_to_2(&input_buf);
    let mut entry = any_tape_entry();
    entry.kind = sys::TOK_NUMBER;
    entry.length = len_0_to_2();
    let entries = [entry];
    let node = Node::new(input, &entries, 0);

    match node.materialize_number(entry, true) {
        Ok(Value::Int(_) | Value::Uint(_)) | Err(_) => {}
        Ok(Value::NumberRaw(s)) => drop(s),
        Ok(other) => {
            kani::assert(
                false,
                "materialize_number(lossless) returned invalid variant",
            );
            core::mem::forget(other);
        }
    }
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(slice_str, stub_slice_str_verified)]
#[kani::stub(decode_string_entry, stub_decode_string_entry_verified)]
#[kani::stub(Node::materialize_array, Node::stub_container_lossless)]
#[kani::stub(Node::materialize_object, Node::stub_container_lossless)]
fn verify_materialize_primitive_lossless() {
    let input_buf: [u8; 2] = kani::any();
    let input = slice_up_to_2(&input_buf);

    let mut entry = any_tape_entry();
    entry.kind = any_primitive_kind();
    entry.length = len_0_to_2();
    let entries = [entry];
    let slice: &[sys::TapeEntry] = if kani::any() { &[] } else { &entries };

    let root = Node::new(input, slice, 0);
    match root.try_to_value_lossless() {
        Ok(val) => assert_lossless_leaf_and_drop(val),
        Err(_) => {}
    }
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(slice_str, stub_slice_str_verified)]
#[kani::stub(decode_string_entry, stub_decode_string_entry_verified)]
#[kani::stub(Node::materialize_array, Node::stub_container_lossless)]
#[kani::stub(Node::materialize_object, Node::stub_container_lossless)]
fn verify_to_value_lossless_wrapper() {
    let input_buf: [u8; 2] = kani::any();
    let mut entry = any_tape_entry();
    entry.kind = any_primitive_kind();
    entry.length = len_0_to_2();
    let entries = [entry];
    let slice: &[sys::TapeEntry] = if kani::any() { &[] } else { &entries };

    let root = Node::new(&input_buf, slice, 0);
    let val = root.to_value_lossless();
    assert_lossless_leaf_and_drop(val);
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(Node::materialize_value, Node::stub_child_lossless_value)]
fn verify_materialize_array_lossless_terminates_panic_free() {
    let input_buf: [u8; 2] = kani::any();
    let mut e0 = any_tape_entry();
    let e1 = any_tape_entry();
    e0.kind = sys::TOK_ARRAY_START;
    e0.link = match kani::any::<u8>() & 3 {
        0 => 0,
        1 => 1,
        2 => 2,
        _ => 3,
    };

    let entries = [e0, e1, sys::TapeEntry::default()];
    let root = Node::new(&input_buf, &entries, 0);
    match root.materialize_array(e0, true) {
        Ok(Value::Array(mut items)) => {
            while let Some(item) = items.pop() {
                assert_lossless_leaf_and_drop(item);
            }
        }
        Err(_) => {}
        Ok(other) => {
            kani::assert(false, "expected Value::Array");
            core::mem::forget(other);
        }
    }
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(decode_string_entry, stub_decode_string_entry_verified)]
#[kani::stub(Node::materialize_value, Node::stub_child_lossless_value)]
fn verify_materialize_object_lossless_terminates_panic_free() {
    let input_buf: [u8; 2] = kani::any();
    let mut e0 = any_tape_entry();
    let e1 = any_tape_entry();
    let e2 = any_tape_entry();
    e0.kind = sys::TOK_OBJECT_START;
    e0.link = match kani::any::<u8>() & 3 {
        0 => 0,
        1 => 2,
        2 => 3,
        _ => 4,
    };

    let entries = [e0, e1, e2, sys::TapeEntry::default()];
    let root = Node::new(&input_buf, &entries, 0);
    match root.materialize_object(e0, true) {
        Ok(Value::Object(mut fields)) => {
            while let Some((k, v)) = fields.pop() {
                drop(k);
                assert_lossless_leaf_and_drop(v);
            }
        }
        Err(_) => {}
        Ok(other) => {
            kani::assert(false, "expected Value::Object");
            core::mem::forget(other);
        }
    }
}
