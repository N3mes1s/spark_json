# `spark_json` — Formally Verified Strict RFC 8259 JSON Parser (SPARK 2022 + Rust + Kani)

A formally verified, zero-allocation, iterative (non-recursive) **strict RFC 8259 JSON tape parser** written in **SPARK (Ada 2022)**, verified with **`gnatprove 16.2.0`**, packaged as a zero-Ada-runtime static C library (`libspark_json.a`, **49 KB**, only `memset` external symbol; public C11 header in [`include/spark_json.h`](include/spark_json.h)), and wrapped by **`spark-json-sys`** + **`spark-json`** (`unsafe_code = "deny"`) whose Rust code is formally verified with AWS **Kani (`kani-verifier 0.69.0` / CBMC `6.11.0`)**.

Inspired by Sean Cassidy's [`verified-json`](https://github.com/cxxr/verified-json) (Lean 4), built directly in SPARK so the formally verified core compiles straight to native machine code with no extraction step, with end-to-end formal verification spanning both the SPARK parser/C-API and the Rust wrapper crates.

## Formal Verification Summary

### 1. SPARK Core & C ABI (`gnatprove 16.2.0`)

Across **all 12 / 12 Ada/SPARK units** (`Spark_Json`, `Spark_Json.Utf8`, `Spark_Json.Numbers`, `Spark_Json.Strings`, `Spark_Json.Bloom`, `Spark_Json.Proof_Model`, `Spark_Json.Parser_State`, `Spark_Json.Grammar_Spec`, `Spark_Json.Completeness_Model`, `Spark_Json.Parser`, `Spark_Json.Abi_Guards`, and `Spark_Json.C_Api` — **269 / 273 entities analyzed**: 256 subprograms + 12 package entities + 1 private type; the only 4 unanalyzed bodies are the four 4-line raw `System.Address` array-overlay helpers `Invoke_*` in `Spark_Json.C_Api`), a clean full-project `gnatprove --level=2` run proves **7,004 / 7,004 checks (100%)** with **0 unproved checks, 0 justified checks, 0 `pragma Assume`, and 0 unsuppressed warnings/errors**:

| Category | Proved / Total | Details |
| --- | ---: | --- |
| Data Dependencies | 181 / 181 | 100% pure (`Global => null`), zero mutable global state |
| Initialization | 929 / 929 | 163 flow + 766 prover checks, including `Relaxed_Initialization` on the output tape |
| Run-time Checks (AoRTE) | 3,403 / 3,403 | 1,901 index, 1,287 range, 183 overflow, 17 division, 12 null-pointer dereference, 3 length checks |
| Assertions & Loop Invariants | 254 / 254 | 158 assertions + 48 loop-invariant init + 48 loop-invariant preservation |
| Functional Contracts | 1,888 / 1,888 | 1,727 preconditions + 159 postconditions + 2 refined postconditions |
| Termination | 349 / 349 | `Always_Terminates` proved on all 256 / 256 analyzed subprograms + 81 subprogram variants + 12 loop variants |
| **Total (SPARK)** | **7,004 / 7,004** | **100% proved (0 unproved, 0 justified, 0 `pragma Assume`, max check 3.0 s, max 23,811 steps)** |

> **SARIF diagnostics note**: `spark/obj/gnatprove/gnatprove.sarif` contains **0** unsuppressed warnings/errors and **0** `operator-reassociation` warnings; the only default-suppressed GNATprove info hints are 29 `numeric-variant` notes and 3 `contracts-recursive` notes. All proof-only units (`Grammar_Spec`, `Completeness_Model`, `Proof_Model`) are marked `Ghost` and emit zero runtime code.

### 2. Rust Crates (`kani-verifier 0.69.0` / CBMC `6.11.0` + CaDiCaL `3.0.0`)

Across both Rust workspace crates (`spark-json-sys` and `spark-json`), `cargo kani -Z stubbing --workspace -j 6 --output-format=terse` verifies **30 / 30 proof harnesses** covering **12,363 / 12,363 CBMC checks (0 failures)**:

| Crate / Module | Harnesses | CBMC Checks | What Is Verified |
| --- | ---: | ---: | --- |
| `spark-json-sys` (`lib.rs`) | 4 | 526 | All 4 `unsafe` FFI wrappers (`parse_raw`, `unescape_raw`, `parse_i64_raw`, `parse_u64_raw`) satisfy every pointer non-null/alignment, null-iff-zero buffer, and readable/writable slice-bound precondition required by `Spark_Json.C_Api` against a symbolic C ABI contract matching GNATprove's proved postconditions |
| `spark-json` (`error`, `tape`, `value`, `lib`) | 11 | 3,744 | Exhaustive `ErrorKind::from_status` bijection over all `u32` values; `ParseOptions::flags` exactness; unconditional retry-capacity termination over all `input_len <= MAX_INPUT_SIZE` and `max_tape_entries <= usize::MAX` (`<= 17` doublings); `Tape::parse_into`, `Tape::parse_with_max_tape`, `parse`, `validate`, `validate_with_options`, `parse_value_lossless`; exact `Value` scalar & document-order first-key object accessors |
| `spark-json` (`node` accessors & iterators) | 10 | 2,431 | Direct (unstubbed) verification of `slice_str` and `decode_string_entry` (both borrowed and escaped paths) against `core::str::from_utf8` / `String::from_utf8`; `next_sibling_index` strict forward progress & bounds even on arbitrary/corrupted tape arrays; panic-freedom and termination of `Node` scalar/raw/string accessors, `ArrayIter`/`index`, and `ObjectIter`/`get` |
| `spark-json` (`node` lossless DOM materialization) | 5 | 5,662 | Compositional structural-induction proofs of `materialize_number`, `try_to_value_lossless`, `to_value_lossless`, `materialize_array`, and `materialize_object` (panic-freedom, bounds safety, termination, and `Value::Float` unreachability) |
| **Total (Rust / Kani)** | **30 / 30** | **12,363 / 12,363** | **100% verified (0 failures)** |

> **Compositional Kani methodology note**: `slice_str`, `decode_string_entry` (borrowed and escaped), and `Tape::parse` are verified directly with zero Rust stubs against the real standard library (`core::str::from_utf8`, `String::from_utf8`, `Vec`). Higher-level container/DOM harnesses (`ObjectIter`, `Node::get`, `materialize_*`, `parse_value_lossless`) use Kani's `-Z stubbing` to substitute over-approximating specs of those already-verified helpers and recursive child calls, enabling structural-induction verification of recursive DOM materialization without quadratic SWAR UTF-8 bit-blasting. Because Kani performs bounded model checking over Rust MIR (and cannot symbolically execute compiled Ada object files), `spark-json-sys` verifies against symbolic C ABI contracts matching GNATprove's proved postconditions.

### What Is Formally Proved vs. What Is Outside the Proof

| Property | Status | Details |
| --- | --- | --- |
| Memory safety / AoRTE in SPARK core & `C_Api` | **Proved (GNATprove)** | Zero out-of-bounds indexing, integer overflow, range errors, null-pointer dereferences (12/12 checks), or uninitialized reads across all 12 SPARK units |
| Termination of all SPARK subprograms & C exports | **Proved (GNATprove)** | `Always_Terminates` proved on 256 / 256 analyzed subprograms (including `Parser.Parse`, `Scan_String`, `Unescape_String`, `Scan_Number`, `Parse_I64`, `Parse_U64`, and all 4 `C_Api` exports) |
| **Acceptance soundness** (`Valid_Closed_Tape`) | **Proved (GNATprove)** | Whenever `Parse` returns `Status_Ok`, the tape partitions **100%** of `Input (0 .. Input'Length - 1)` into exact leading/trailing RFC 8259 whitespace, non-overlapping monotonic valid tokens, exact inter-token separators (`Valid_Inter_Token_Bytes`), bijective LIFO container links, well-formed recursive array/object AST structure, `Reserved = 0`, primitive `Link = No_Link`, exact number flags (`Number_Flags_Valid`), and complete pairwise distinctness of direct object keys in strict mode (`Lemma_Object_Direct_Keys_Pairwise_Distinct`) |
| **Parser completeness, exact capacity behavior & rejection soundness** (`Grammar_Spec`) | **Proved (GNATprove)** | Verified against the standalone pure Ghost RFC 8259 recursive-descent specification [`Spark_Json.Grammar_Spec`](spark/src/spark_json-grammar_spec.ads): whenever `Is_Valid_Json_Document (Input, Options.Max_Depth, Options.Reject_Duplicate_Keys)` holds, `Parse` MUST return `Status_Ok` with exact `Tape_Len = Document_Token_Count (...)` and `Parsed_End = Document_End_Pos (...)` when `Tape'Length` suffices, or `Err_Tape_Full` otherwise. As a direct corollary (**rejection soundness**), any non-`Err_Tape_Full` error proves `not Is_Valid_Json_Document (...)` |
| **Semantic diagnostic soundness** (`Diagnostic_Sound`) | **Proved (GNATprove)** | All 17 `Status_Code` variants satisfy explicit semantic failure invariants on `Parser.Parse`, including exact `All_Whitespace (Input, 0, Input'Length) = (Result.Status = Err_Empty_Input)` and exact byte-level offset / category invariants for `Err_Trailing_Data`, `Err_Unexpected_EOF`, `Err_Max_Depth_Exceeded`, `Err_Tape_Full`, `Err_Duplicate_Key`, `Err_Expected_Colon`, `Err_Expected_Comma_OR_End`, `Err_Expected_Key`, and lexical error variants |
| `Scan_String`, `Scan_Number`, `Unescape_String`, `Parse_I64`, `Parse_U64`, UTF-8 & Bloom | **Proved (GNATprove)** | Full soundness & completeness against RFC 8259 / RFC 3629 specs, exact Unicode scalar sequence equivalence (`Utf8_Matches_Json_String`), exact 64-bit integer equivalence (`Matches_I64` / `Matches_U64`), UTF-8 decode injectivity, FNV-1a-style scalar hash congruence, and zero-false-negative 128-bit Bloom monotonicity |
| Rust FFI marshaling, panic-freedom, bounds, termination & lossless DOM | **Proved (Kani / CBMC)** | 30 / 30 harnesses (12,363 / 12,363 checks, 0 failures) verifying `spark-json-sys` FFI pointer/extent preconditions and every safe module of `spark-json` (`error`, `tape`, `node`, `value`, `lib`) under `unsafe_code = "deny"` |
| Raw C-address array overlays (`Invoke_*`) | **Irreducible FFI boundary** | Four 4-line `SPARK_Mode => Off` bodies in [`spark_json-c_api.adb`](spark/src/spark_json-c_api.adb) overlaying caller-provided C `System.Address` buffers onto constrained Ada arrays (a C callee cannot independently prove foreign caller pointer validity; for Rust callers, `spark-json-sys` Kani proofs discharge those exact pointer/extent preconditions; tested under both `verified_release` and `checked` `-gnato -gnatVa` modes) |
| IEEE-754 `f64` decimal parsing | **Outside proof (opt-out available)** | `Node::as_f64()` / `to_value()` / `parse_value()` delegate non-64-bit/fractional/exponential numbers to Rust's `core::str::parse::<f64>()` (completely avoidable via the verified `parse_value_lossless` / `try_to_value_lossless` APIs) |
| Compiler, linker & verifier TCB | **Trusted** | GNAT 16.1, `gnatprove 16.2.0` / Why3 / Z3 / cvc5 / Alt-Ergo, `rustc` / Kani `0.69.0` / CBMC `6.11.0` / CaDiCaL `3.0.0` |

## Strict RFC 8259 Profile & Design Notes

- **Strict UTF-8 & surrogates**: Enforces strict RFC 3629 UTF-8 (rejects overlong sequences, UTF-8 encoded surrogates `U+D800..U+DFFF`, code points `> U+10FFFF`, and truncated sequences) and rejects unpaired/reversed UTF-16 `\uXXXX` surrogate escapes.
- **Strict syntax**: Rejects UTF-8 BOM, comments, trailing commas, leading `+` or leading zeros in numbers, unescaped control bytes `0x00..0x1F`, and non-RFC 8259 whitespace (only `0x20`, `0x09`, `0x0A`, `0x0D` are accepted).
- **Duplicate keys & complexity**: Rejected by default under decoded Unicode scalar equality (`{"a":1,"\u0061":2}` and `{"😀":1,"\uD83D\uDE00":2}` are both rejected). A proved zero-false-negative 128-bit Bloom filter over an **FNV-1a-style 32-bit hash of decoded Unicode scalar values** (note: mixes decoded 32-bit scalars directly rather than UTF-8 bytes, not byte-oriented RFC 9923 FNV-1a) provides O(1) miss rejection per pre-computed hash, falling back to backward key-chain comparison (**O(N²)** worst-case time under Bloom saturation on very large flat objects). Opt out via `ParseOptions { reject_duplicate_keys: false, .. }`; in permissive mode, `Node::get` / `Value::get` return the **first** matching key in document order.
- **Resource bounds**: `MAX_INPUT_SIZE = 1 GiB - 1` (`0x3FFF_FFFF`), `MAX_TAPE_SIZE = 536,870,911` entries (16 bytes each), `MAX_NESTING_DEPTH = 128`. Unbounded `Tape::parse` grows its `Vec<TapeEntry>` up to `min(input.len() + 1, MAX_TAPE_SIZE)` (~8 GiB theoretical ceiling on max-sized inputs); for untrusted inputs, use `Tape::parse_with_max_tape(input, options, max_entries)` or zero-allocation `Tape::parse_into`.
- **Numeric semantics in Rust**:
  - `Node::as_i64()` and `Node::as_u64()` delegate directly to the proved SPARK decoders (`as_i64` decodes `"-0"` to `Some(0)`, while strict unsigned `as_u64` returns `None` for `"-0"`; `Value::Int(0).as_u64()` returns `Some(0)`).
  - `Node::as_f64()` and `Node::to_value()` use Rust's `str::parse::<f64>()` outside the proof for non-64-bit/fractional/exponential numbers (returning `None` / `Value::NumberRaw` on non-finite overflow like `1e500`).
  - Use `Node::try_to_value_lossless()` / `parse_value_lossless()` for zero `f64` rounding (exact proved `i64`/`u64`, with all decimals, exponents, and >64-bit integers preserved verbatim in `Value::NumberRaw`).

## Compliance, Fuzzing & Benchmark

- **Nicolas Seriot's [`nst/JSONTestSuite`](https://github.com/nst/JSONTestSuite) (commit `1ef36fa`, all 318 `test_parsing/*.json` files)**:
  - `y_*.json`: **95 / 95 accepted** in RFC 8259 permissive mode with **0 mismatches** in differential comparison against Python `json.loads`; in default strict mode, exactly **2** are rejected (`y_object_duplicated_key.json` and `y_object_duplicated_key_and_value.json`).
  - `n_*.json`: **188 / 188 rejected** in both strict and permissive modes.
  - `i_*.json`: **35 / 35 handled safely** (**10** accepted valid extreme numbers, **25** rejected invalid UTF-8 / surrogates / BOM / depth 500; 0 panics).
- **Differential & Mutation Fuzzing**:
  - **500 / 500** generated random nested JSON documents matched Python `json.loads` with **0 mismatches** (`crates/spark-json/tests/differential_and_bloom.rs`).
  - **10,000** adversarial random-byte inputs + **5,000** valid-JSON mutation fuzz trials checking non-overlapping spans, `reserved == 0`, symmetric links, `try_to_value`, and `try_to_value_lossless` (`crates/spark-json/tests/rfc8259_suite.rs`).
  - **2,000-key flat object** Bloom saturation test catching both literal and `\uXXXX`-escaped duplicates.
  - All 17 Rust tests (including all 318 `JSONTestSuite` cases) pass under both `verified_release` and **`SPARK_JSON_BUILD_MODE=checked`** (`-gnato -gnatVa` runtime checks enabled across all Ada/SPARK units including `C_Api`).
- **Release Throughput** (`cargo test --release --test differential_and_bloom throughput_smoke_benchmark`, `Tape::parse_into`, zero heap allocation, 17 KiB structured JSON × 200 iterations, warm-cache runs on x86_64 Linux):
  - **~200–281 MiB/s** strict mode (full UTF-8 + escape + Bloom-accelerated duplicate-key checking)
  - **~332–358 MiB/s** RFC 8259 permissive mode

## Usage in Rust

```rust
use spark_json::{parse, parse_value, parse_value_lossless, ParseOptions, Tape, TapeEntry};

let tape = parse(br#"{"user": "ada", "scores": [10, 20], "ok": true}"#)?;
let root = tape.root();
assert_eq!(root.get("user").and_then(|n| n.as_str()).as_deref(), Some("ada"));
assert_eq!(root.get("scores").and_then(|n| n.index(1)).and_then(|n| n.as_i64()), Some(20));

// Bounded heap budget for untrusted inputs (e.g. max 1,024 tokens = 16 KiB):
let bounded = Tape::parse_with_max_tape(br#"[1, 2, 3]"#, ParseOptions::default(), 1024)?;
assert_eq!(bounded.entries().len(), 5);

// Zero-allocation parsing into a stack tape buffer:
let mut buf = [TapeEntry::default(); 32];
let token_count = Tape::parse_into(br#"[1, 2, 3]"#, &mut buf, ParseOptions::default())?;
assert_eq!(token_count, 5);

// Materialize into an owned Value (or lossless without f64 rounding):
let value = parse_value(br#"{"emoji": "\uD83D\uDE00"}"#)?;
assert_eq!(value.get("emoji").and_then(|v| v.as_str()), Some("😀"));

let exact = parse_value_lossless(br#"{"big": 18446744073709551616, "dec": 0.1}"#)?;
assert_eq!(exact.get("big"), Some(&spark_json::Value::NumberRaw("18446744073709551616".into())));
```

## Build, Prove, and Test

`spark-json-sys/build.rs` watches all SPARK sources under `spark/src/` and builds fresh into Cargo's `OUT_DIR` via Alire (never reusing stale archives). Set `SPARK_JSON_PREBUILT_LIB_DIR` only if linking a pre-built `libspark_json.a` in an offline environment without `alr`.

```bash
# 1. Run a completely fresh full GNATprove formal verification proof (7,004 checks across 12/12 units)
rm -rf spark/obj/gnatprove
alr -C spark exec -- gnatprove -P spark_json.gpr --level=2 --report=statistics

# 2. Build standalone zero-Ada-runtime static archive (spark/lib/libspark_json.a) & check C11 header
alr -C spark build
cc -std=c11 -Wall -Wextra -Werror -pedantic -fsyntax-only -x c include/spark_json.h

# 3. Run Rust formal verification with Kani (30/30 harnesses, 12,363 CBMC checks)
cargo kani -Z stubbing --workspace -j 6 --output-format=terse

# 4. Run Rust workspace formatting, 2-pass strict Clippy, and tests (verified_release)
cargo fmt --all -- --check
cargo clippy --workspace --lib --bins -- -D warnings -D clippy::expect_used
cargo clippy --workspace --all-targets -- -D warnings
cargo test --release --workspace

# 5. Run full Rust workspace tests against GNAT checked mode (-gnato -gnatVa + auto-linked libgnat)
SPARK_JSON_BUILD_MODE=checked cargo test --workspace

# 6. (Optional) Run the 318-file nst/JSONTestSuite compliance + Python differential check
JSON_TEST_SUITE_DIR=/path/to/JSONTestSuite cargo test --release --workspace -- --nocapture
```

### Tested Toolchain Versions

- Alire `2.1.1`
- GNAT FSF `16.1.0` (`gcc (GNAT-FSF-builds) 16.1.0`) & GPRBUILD `26.0.0`
- `gnatprove 16.2.0` (Why3 `1.8.2+git`, `Z3 5.4.1`, `cvc5 1.4.2`, `Alt-Ergo 2.6.5`)
- Rust `1.98.0` (`cargo 1.98.0`)
- AWS Kani `0.69.0` (`CBMC 6.11.0`, `CaDiCaL 3.0.0`)

## License

Licensed under the [MIT License](LICENSE).
