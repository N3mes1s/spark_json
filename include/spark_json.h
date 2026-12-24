/*
 * spark_json.h — C11 ABI for the formally verified SPARK 2022 RFC 8259 JSON parser.
 *
 * Linking:
 *   - Default (`verified_release`) static archive `libspark_json.a` requires no
 *     Ada runtime (only standard `memset` from libc).
 *   - Runtime-checked (`checked`, `-gnato -gnatVa`) builds additionally require
 *     linking GNAT's static runtime library (`-lgnat`).
 *
 * Caller pointer/extent preconditions (trusted boundary outside SPARK):
 *   - Whenever `input_len > 0`, `input_ptr` must be non-null and readable for
 *     `input_len` contiguous bytes.
 *   - Whenever `tape_cap > 0`, `tape_ptr` must be non-null, 4-byte aligned,
 *     writable for `tape_cap` `spark_json_tape_entry` elements, and must not
 *     alias `input_ptr` or any output pointer.
 *   - Whenever `out_cap > 0`, `out_ptr` must be non-null, writable for
 *     `out_cap` bytes, and must not alias `input_ptr` or `out_len`.
 *   - Output scalar pointers (`out_tape_len`, `out_error_pos`, `out_parsed_end`,
 *     `out_len`, `out_value`) must be non-null and writable (null pointers are
 *     rejected cleanly with `SPARK_JSON_ERR_INVALID_ARGS`).
 */

#ifndef SPARK_JSON_H
#define SPARK_JSON_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Hard bounds enforced inside SPARK_Mode => On */
#define SPARK_JSON_MAX_INPUT_SIZE     0x3FFFFFFFu
#define SPARK_JSON_MAX_TAPE_SIZE      0x1FFFFFFFu
#define SPARK_JSON_MAX_NESTING_DEPTH  128u
#define SPARK_JSON_NO_LINK            0x7FFFFFFFu

/* `flags` bitmask for spark_json_parse */
#define SPARK_JSON_FLAG_REJECT_DUPLICATE_KEYS  1u

/* `Tape_Entry.flags` bitmask */
#define SPARK_JSON_ENTRY_FLAG_NONE         0u
#define SPARK_JSON_ENTRY_FLAG_HAS_ESCAPE   1u
#define SPARK_JSON_ENTRY_FLAG_IS_NEGATIVE  2u
#define SPARK_JSON_ENTRY_FLAG_HAS_FRAC     4u
#define SPARK_JSON_ENTRY_FLAG_HAS_EXP      8u

/* `Tape_Entry.kind` values (exact match to Spark_Json.Token_Kind) */
enum spark_json_token_kind {
    SPARK_JSON_TOK_NULL         = 0,
    SPARK_JSON_TOK_FALSE        = 1,
    SPARK_JSON_TOK_TRUE         = 2,
    SPARK_JSON_TOK_NUMBER       = 3,
    SPARK_JSON_TOK_STRING       = 4,
    SPARK_JSON_TOK_KEY          = 5,
    SPARK_JSON_TOK_ARRAY_START  = 6,
    SPARK_JSON_TOK_ARRAY_END    = 7,
    SPARK_JSON_TOK_OBJECT_START = 8,
    SPARK_JSON_TOK_OBJECT_END   = 9
};

/* Return status codes (exact match to Spark_Json.Status_Code) */
enum spark_json_status {
    SPARK_JSON_STATUS_OK                 = 0,
    SPARK_JSON_ERR_EMPTY_INPUT           = 1,
    SPARK_JSON_ERR_TRAILING_DATA         = 2,
    SPARK_JSON_ERR_UNEXPECTED_BYTE       = 3,
    SPARK_JSON_ERR_UNEXPECTED_EOF        = 4,
    SPARK_JSON_ERR_INVALID_LITERAL       = 5,
    SPARK_JSON_ERR_INVALID_NUMBER        = 6,
    SPARK_JSON_ERR_INVALID_STRING        = 7,
    SPARK_JSON_ERR_INVALID_ESCAPE        = 8,
    SPARK_JSON_ERR_INVALID_SURROGATE     = 9,
    SPARK_JSON_ERR_INVALID_UTF8          = 10,
    SPARK_JSON_ERR_MAX_DEPTH_EXCEEDED    = 11,
    SPARK_JSON_ERR_TAPE_FULL             = 12,
    SPARK_JSON_ERR_DUPLICATE_KEY         = 13,
    SPARK_JSON_ERR_EXPECTED_COLON        = 14,
    SPARK_JSON_ERR_EXPECTED_COMMA_OR_END = 15,
    SPARK_JSON_ERR_EXPECTED_KEY          = 16,
    SPARK_JSON_ERR_INVALID_ARGS          = 17
};

/*
 * Exact 16-byte flat tape entry matching Ada representation clause in
 * `spark/src/spark_json.ads` and Rust `#[repr(C)] TapeEntry`.
 */
typedef struct spark_json_tape_entry {
    uint8_t  kind;
    uint8_t  flags;
    uint16_t reserved;
    uint32_t start_pos;
    uint32_t length;
    uint32_t link;
} spark_json_tape_entry;

#if defined(__cplusplus) && __cplusplus >= 201103L
static_assert(sizeof(spark_json_tape_entry) == 16, "spark_json_tape_entry size must be 16");
static_assert(alignof(spark_json_tape_entry) == 4, "spark_json_tape_entry align must be 4");
static_assert(offsetof(spark_json_tape_entry, kind) == 0, "kind offset");
static_assert(offsetof(spark_json_tape_entry, flags) == 1, "flags offset");
static_assert(offsetof(spark_json_tape_entry, reserved) == 2, "reserved offset");
static_assert(offsetof(spark_json_tape_entry, start_pos) == 4, "start_pos offset");
static_assert(offsetof(spark_json_tape_entry, length) == 8, "length offset");
static_assert(offsetof(spark_json_tape_entry, link) == 12, "link offset");
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
_Static_assert(sizeof(spark_json_tape_entry) == 16, "spark_json_tape_entry size must be 16");
_Static_assert(_Alignof(spark_json_tape_entry) == 4, "spark_json_tape_entry align must be 4");
_Static_assert(offsetof(spark_json_tape_entry, kind) == 0, "kind offset");
_Static_assert(offsetof(spark_json_tape_entry, flags) == 1, "flags offset");
_Static_assert(offsetof(spark_json_tape_entry, reserved) == 2, "reserved offset");
_Static_assert(offsetof(spark_json_tape_entry, start_pos) == 4, "start_pos offset");
_Static_assert(offsetof(spark_json_tape_entry, length) == 8, "length offset");
_Static_assert(offsetof(spark_json_tape_entry, link) == 12, "link offset");
#endif

/*
 * Parse a strict RFC 8259 JSON document into a caller-supplied flat tape buffer.
 * Zero dynamic allocation; iterative bounded stack (max_depth <= 128).
 */
uint32_t spark_json_parse(
    const uint8_t         *input_ptr,
    uint32_t               input_len,
    spark_json_tape_entry *tape_ptr,
    uint32_t               tape_cap,
    uint32_t               flags,
    uint32_t               max_depth,
    uint32_t              *out_tape_len,
    uint32_t              *out_error_pos,
    uint32_t              *out_parsed_end
);

/*
 * Unescape a JSON string inner slice `input_ptr[start_pos .. start_pos + length)`
 * into `out_ptr[0 .. *out_len)` as strict RFC 3629 UTF-8.
 * Output length is proved <= `length`.
 */
uint32_t spark_json_unescape(
    const uint8_t *input_ptr,
    uint32_t       input_len,
    uint32_t       start_pos,
    uint32_t       length,
    uint8_t       *out_ptr,
    uint32_t       out_cap,
    uint32_t      *out_len
);

/*
 * Parse an exact strict RFC 8259 signed 64-bit integer from
 * `input_ptr[start_pos .. start_pos + length)`.
 * Returns SPARK_JSON_STATUS_OK on exact match, else SPARK_JSON_ERR_INVALID_NUMBER
 * or SPARK_JSON_ERR_INVALID_ARGS.
 */
uint32_t spark_json_parse_i64(
    const uint8_t *input_ptr,
    uint32_t       input_len,
    uint32_t       start_pos,
    uint32_t       length,
    int64_t       *out_value
);

/*
 * Parse an exact strict RFC 8259 unsigned 64-bit integer from
 * `input_ptr[start_pos .. start_pos + length)`.
 * Rejects `-0` and negative numbers (strict unsigned RFC 8259 integer grammar).
 */
uint32_t spark_json_parse_u64(
    const uint8_t *input_ptr,
    uint32_t       input_len,
    uint32_t       start_pos,
    uint32_t       length,
    uint64_t      *out_value
);

#ifdef __cplusplus
}
#endif

#endif /* SPARK_JSON_H */
