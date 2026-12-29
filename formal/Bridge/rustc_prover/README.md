# The `x86v3clmul` prover pin

`build.sh` compiles the `x86v3clmul` tier of the prover (`crates/tiers/x86v3clmul`) behind the C entry points of `shim/src/lib.rs` (below) into one fat-LTO assembly module, `shim/asm/prover-x86v3clmul.s`, which `SHA256SUMS` pins. The assembly is over the repository's 1 MiB file limit and is not committed: run `build.sh` before anything reads it, and `build.sh --check` to rebuild it twice and compare.

- Flags: the bindings' x86-64 baseline (`-C target-cpu=x86-64 -C target-feature=+avx2,+pclmulqdq`, `bindings/.cargo/config.toml`), and `scripts/tier-rustc`, which adds the tier's features (`crates/tiers/generate.sh`: `$x86v3,+vpclmulqdq`) to the tier's crates. The workspace's release profile, but fat LTO in place of thin.
- Allocator: the release links jemalloc (`allocator`), the pin links the C library's `malloc`, as the shim installs no global allocator. Both sit behind Rust's allocation entries (`__rust_alloc`, `__rust_dealloc`, `__rust_realloc`, `__rust_alloc_zeroed`), whose contract the proofs assume.
- Panics unwind, as in the release.
- `ingest/wrappers.sh` ingests the prover's component functions (`ingest/gaps.py`) and the standard-library functions of `RUNTIME` and `CUT` in `ingest/wrappers.py`. `CUT` has one: `std`'s thread-local `register`, up to the label where its fallback begins, whose code Kraken does not parse and whose proof (`Proofs/lean_prover_asm/ProverX64V3Clmul/Runtime/Register.lean`) does not enter. `ingest/prover-names.txt` records that label, and `ingest/faithful.sh` compares the ingested prefix with rustc's text up to and including it.
- `ingest/inventory.py` writes the lists of the ingested functions and of the read-only tables (`../ProverAsm/StatementX64/`), the tables from `ingest/inventory.json`. The functions that its `more` names are in a list of their own (`FunctionsMore.lean`). `Proofs/lean_prover_asm/scripts/inventory-gen.py` reads both again from the assembly, and `ProverAsm.Inventory.inventory_checked` and `inventory_more_checked` prove that they are equal.
- `build.sh --undefined` lists the symbols the assembly calls and does not define. It needs `clang`: GNU `as` rejects the quoted symbol names.
- `roundtrip/` compiles `shim/src/lib.rs` over the stable prover (`crates/prover`), whose proofs are the tier's, and tests it: `cargo test --release` there. On every program of `crates/zkdsl_compiler/tests/programs` the flat input decodes to what it encodes, `leanvm_prover_execute` writes `cpu::execute`'s execution and `leanvm_prover_prove` writes `cpu::prove`'s proof, which verifies; malformed inputs, small buffers and failed runs return their statuses.

## The C interface

Both entries decode a flat input into the program (`isa::Program`, its hints included), the witness streams and the public input, checking every pointer, count, tag and field width, then call the tier's `cpu::prove` or `cpu::execute`. Every word is a little-endian `uint64_t`; a field element is three words, `c0`, `c1`, `c2`. Every area is a pointer and a count below `2^32`; an area of nonzero count needs a nonzero pointer, 8-byte aligned for an area of words. Unused words are zero. The decoding's allocations fail with `ALLOC_FAILED`; an allocation failure inside the prover (`Program::new`, `cpu::prove`, `cpu::execute`) aborts, as Rust's allocation error handler does.

```c
#include <stdint.h>

struct leanvm_prover_input {        /* 24 words, 8-byte aligned */
  const uint64_t *instructions;     /* instruction_count records of 12 words, pc by pc */
  uint64_t instruction_count;
  const uint64_t *hints;            /* hint_count records of 11 words, by pc ascending */
  uint64_t hint_count;
  const uint64_t *arm_sizes;        /* every AllocArm hint's sizes, in hint order */
  uint64_t arm_size_count;
  const uint8_t *name_bytes;        /* the names, UTF-8, one after another */
  uint64_t name_byte_count;
  const uint64_t *name_lengths;     /* each name's byte count, summing to name_byte_count; a name's index is its place */
  uint64_t name_count;
  const uint64_t *streams;          /* stream_count records {name index, entry count}, in order */
  uint64_t stream_count;
  const uint64_t *entries;          /* each entry's value count, the streams' entries one after another */
  uint64_t entry_count;
  const uint64_t *values;           /* value_count values of 3 words, the entries' values one after another */
  uint64_t value_count;
  uint64_t main_frame;              /* below 2^32 */
  uint64_t public_input[6];         /* word 0's c0, c1, c2, then word 1's */
  uint64_t log_inv_rate;            /* below 2^32; execute does not read it */
};

struct leanvm_prover_output {       /* 4 words, 8-byte aligned */
  uint64_t buffer;                  /* prove: bytes; execute: 8-byte aligned words; nonzero when capacity is */
  uint64_t capacity;                /* in the buffer's units; execute: below 2^32 */
  uint64_t length;                  /* written: OK: the result's size; BUFFER_TOO_SMALL: the size needed; else 0 */
  uint64_t fault_pc;                /* written: under a FAULT_* status the pc of the fault, else 0 */
};

uint32_t leanvm_prover_prove(const struct leanvm_prover_input *, struct leanvm_prover_output *);
uint32_t leanvm_prover_execute(const struct leanvm_prover_input *, struct leanvm_prover_output *);

/* Instruction record: word 0 the tag, the operands from word 1, offsets below 2^32. */
enum { OP_XOR = 0,    /* a, b, c */
       OP_MUL = 1,    /* a, b, c */
       OP_SET = 2,    /* o, k.c0, k.c1, k.c2 */
       OP_DEREF = 3,  /* o1, o2, o3, mode (0 cell, 1 pc, 2 fp) */
       OP_JUMP = 4,   /* oc, od, of */
       OP_KECCAK = 5  /* m[0..4], tail, b8, cap, out, x[0..2], flags' bytecode word (KeccakFlags::word) */ };

/* Hint record: word 0 the pc (below instruction_count), word 1 the kind, the fields from word 2 in isa::RHint's
   order, each a word below 2^32, but: a BitsDest is two words (0 stack or 1 heap, then the offset); a name is its
   index; AllocFrames' start_inverse is a whole word; AllocArm's sizes are their count, the sizes the next of
   arm_sizes; DigitDecomposeExp's start_cell is two words (0, 0 for none; 1, cell for some). */
enum { HINT_FRAME_ADDRESS = 0,       /* offset */
       HINT_ALLOC_FRAMES = 1,        /* ptr, size, end, start_inverse, tail */
       HINT_ALLOC = 2,               /* ptr, size */
       HINT_ALLOC_DYN = 3,           /* ptr, size */
       HINT_ALLOC_ARM = 4,           /* ptr, sel, size count */
       HINT_CELL_ADDRESS = 5,        /* ptr, cell */
       HINT_WITNESS_STACK = 6,       /* name, base, len */
       HINT_WITNESS_HEAP = 7,        /* name, ptr, lo, len */
       HINT_LOG2_CEIL = 8,           /* bits (2), dst, nbits, floor */
       HINT_BIT_DECOMPOSE = 9,       /* value, bits (2), nbits (at most 192) */
       HINT_BIT_DECOMPOSE_EXP = 10,  /* value, bits (2), nbits */
       HINT_DIGIT_DECOMPOSE_EXP = 11,/* value, dst (2), nbits, ndigits, digit_bits, start, start_cell (2) */
       HINT_WINDOWS_EXP = 12,        /* value, dest (2), at, start, width, count (start + width * count <= 192) */
       HINT_FIELD_LIMBS = 13,        /* value, base, len (1 to 3) */
       HINT_INVERSE = 14,            /* value, dst */
       HINT_PRINT = 15               /* label, cell */ };

/* Statuses. */
enum { OK = 0,
       BAD_INPUT = 1,         /* a pointer, count, tag, field or unused word as above is wrong, or the hints'
                                 pcs are out of range or order */
       BAD_PROGRAM = 2,       /* isa::Program::new refuses the program */
       BUFFER_TOO_SMALL = 3,
       ALLOC_FAILED = 4,      /* the decoding's allocation failed */
       INVALID_RATE = 16, UNCONSTRAINED_READS = 17, WITNESS_OUT_OF_RANGE = 18, GRIND_FAILED = 19, /* ProveError */
       FAULT_CONFLICT = 32, FAULT_WILD_POINTER = 33, FAULT_NOT_IN_K = 34, FAULT_NOT_A_G_POWER = 35,
       FAULT_BACK_SOLVE_THROUGH_ZERO = 36, FAULT_WITNESS = 37, FAULT_OUT_OF_MEMORY = 38,
       FAULT_HALT_OUTSIDE_MAIN = 39, FAULT_STEP_LIMIT = 40, FAULT_KECCAK_INPUT = 41 /* ExecError, by Fault */ };
```

`leanvm_prover_prove` writes the proof's bytes. `leanvm_prover_execute` writes the execution as words: the step count, the memory's cell count `n` (the least power of two covering the cells the run used), the unconstrained reads' count `r`, the `n` cells of 3 words, then the `r` cells read before any write, a word each, in the run's order.
