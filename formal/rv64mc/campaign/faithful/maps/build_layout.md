# Map: `verifier::layout::build_layout` on the faithful image (wave L1b, contract only)

The template is `Rv64mc/GenF/Tmpl/Verifier/Layout/BuildLayout.lean` (1,448 instructions, `GenF.Idx.Verifier.Layout.BuildLayout`, 54 back-edges, 62 call sites), the Rust `crates/verifier/src/layout.rs` (`fn build_layout`), the Model `Model.buildLayoutRust` (`Rv64mc/Model/Layout.lean`). This file records the interface the frozen `BuildLayoutC` (`Rv64mcFaithful/ProofF/Shared/Contracts/Layout.lean`) states; the cut into parts (`waves.md`: 12) is wave L3's.

## Entry

- `a0`: the result's slot, `Result<Layout, VerifierError>` (192 bytes). `walk` passes a slot on its own stack.
- `a1`: `&Bytecode` (64 bytes, `GenF.Layouts.Bytecode`); the code reads only `len` (offset 24), once, and stores the pointer in the layout (`Layout.bytecode`, offset 144). On the capture it lies on `walk`'s caller's stack.
- `a2`: `log_memory`.
- `a3`, `a4`: the rows' slice `&[u64]` (pointer, length). `walk` passes `announced[1..1 + N_TABLES]` collected into a heap `Vec`, so the length is always 6.
- Prologue: `sp -= 0x240`.

## The slot (sret)

`GenF.Layouts` prints no `Result<Layout, VerifierError>`. Read off the code: niche-encoded in the first word (`Layout.tables`' capacity). `Err` stores `2^64 - 1` at `a0 + 0` and the `VerifierError` discriminant at `a0 + 8` (15, `AnnouncedTableSizes`, at the guards' exit, label 162; the inlined `log2_strict` joins at label 163 with its own code); `Ok` is the `Layout` itself at `a0` (`GenF.Layouts.Layout`: `tables` 0, `push` 24, `pull` 48, `count` 72, `placements` 96, `table_log_heights` 120, `bytecode` 144, `log_memory` 152, `log_bytecode` 160, `stack_log` 168, `keccak` 176). The contract pins only the tag word on `Err` (the Model is an `Option`).

## Callees (call sites)

`allocate_first_fit` 18 (inlined allocations), `__rust_alloc` 1, `deallocate` 13, `do_reserve_and_handle` 6 (the three `extend`s and the column sizes' `extend`s), `memcpy` 5, `memset` 2, `tables` 1, `stack_offsets` 2, `drop<Vec<BusBlock>>` 3 and `drop<Vec<Vec<Form>>>` 2 (presumably the placements' `Err` exit, not confirmed against the listing; the Model never fails there, since every column but a q_keccak slot and an output lane has an offset, and no fuzz case reached it), `capacity_overflow` 1, `halt` 1 (an allocation failing), `panic_bounds_check` 7 (the heights indexed by table opcode and by `OP_KECCAK`: unreachable with six rows).

## Frozen statement (`Shared/Contracts/Layout.lean`)

- `BuildLayoutPre rows`: `own = []`; `rows.length = 6` (excludes the seven panics); `a4 = |rows|`; `WordsAt m a3 rows`; `HdrH` of the slot (192), the bytecode (64) and the rows (48); the slot apart from the bytecode and from the rows.
- `BuildLayoutPost rows`: either `buildLayoutRust (bytecodeLenAt m a1) a2 rows = some l`, the first word not `buildLayoutErrTag`, `LayoutAtH m' a0 l a1 bs`, `live' ~ bs ++ live`, `bs` fresh; or `buildLayoutRust … = none`, the first word `buildLayoutErrTag`, `live' ~ live`.
- `BuildLayoutC`: `∀ rows, ContractTH … (BuildLayoutPre rows) (BuildLayoutPost rows)` with `Out` the slot, peak and drift `buildLayoutP = 2^22` (`waves.md` section 6's allowance; a constant since six rows fix every allocation's size), stop `HeapStop`.
- `walk` discharges K3's `depth = 12` from the `some` disjunct by `LayoutAtH`'s `keccak.depth` word and `buildLayoutRust_depth` (`Shared/Lemmas/LayoutBuild.lean`).

## Fuzz

`campaign/faithful/contract-fuzz/fuzz_build_layout.py` with `contracts/build_layout.py`, logs `run_build_layout_*.log` beside it, driven by `run_build_layout.sh`.
