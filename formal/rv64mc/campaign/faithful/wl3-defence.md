# Defence: `TablesC` frozen, and the `tables` cuts (track L, wave L3 preparation)

- **Worktree / branch:** `leanVM-t14`, `formal/rv64mc-faithful-wl1b`.
- **Base:** `4ea2b381bf` (merge of faithful `6b6670f736` into wl1b); the review `review-wl1b-buildlayout-tables.md` is `6864659bea`.
- **Head:** the commit that adds this file.
- **Brief:** the track L worker's brief: freeze `TablesC` (review B-1), fuzz it, fix `buildLayoutP`'s docstring and the allowance rows (A-2), fix the panic story in `BuildLayoutPre`'s and `BuildLayoutC`'s docstrings (A-3), add `frame`, `saved`, `sret` mutations to `cut_tables.py` (B-2), and write the cuts' section (B-3).
- **Files:** `Rv64mcFaithful/ProofF/Shared/Contracts/Layout.lean` (the `tables` section, A-2, A-3), `Rv64mcFaithful/ProofF/Layout/Tables/Cut.lean` (`TablesPre` moved out, docstring), `campaign/faithful/contract-fuzz/contracts/tables.py`, `fuzz_tables.py`, `run_tables.sh`, `cut_tables.py` (B-2), their logs `run_tables_*_150N.log` and `run_cut_tables_mutation_{frame,saved,sret}_1506.log`, `heap-framework.md` and `waves.md` (A-2), `status.md` row 119.

Addresses are those of `out/genF.elf`, disassembled with the toolchain's `llvm-objdump`: `build_layout` is `0x80025518`, `tables` is `0x80027bcc`.

## 1. `TablesC`

### The statement

```lean
def TablesPre (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Vec.byteSize

def TablesPost (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bs, VecAtH GenF.Layouts.Table.byteSize TableAtH m' (regs .x10) Model.tablesRust bs ∧ (∀ b ∈ bs, b ∉ live) ∧
    live'.Perm (bs ++ live)

def tablesP : Nat := 2 ^ 18

def TablesC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need TablesPre TablesPost
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize)
    (fun _ _ => tablesP) (fun _ _ => tablesP)
```

Owner's theorem: `Layout.Tables.total_image : TablesC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Tables need` for `need ≥ GenF.Needs.Verifier.Layout.Tables`.

**What.** `TablesPost` is `BuildLayoutPost`'s `some` side for a constant value: the slot holds `Model.tablesRust` as a `Vec<Table>`, owning `bs`, fresh, and the live set is `bs` and the entry's up to order. No `Fail`, no `none` side: `tablesRust` is a total constant and `tables` returns a plain `Vec`. The stop is `ContractTH`'s `HeapStop`.

**Where `TablesPre` lives.** Moved verbatim (docstring and body) from `Cut.lean` to `Shared/Contracts/Layout.lean`, namespace `Rv64mc.ProofF.Shared.Contracts`. `Cut.lean` imports the contract file through `Layout.Defs` and already opens `Rv64mc.ProofF.Shared.Contracts`, so `Fx.pre : TablesPre live [] τ R0 m0` now names the contract's definition with the same body: the cuts' meaning is unchanged. The only other edits in `Cut.lean` are its module docstring (`TablesPre` dropped from "Main definitions", one sentence saying it is `TablesC`'s). Nothing else imports `Cut.lean` or names `Layout.Tables.TablesPre`.

### `Pre`, conjunct by conjunct, at the one call site

The one call is `0x80025804` in `build_layout`: `0x80025800 addi a0, sp, 0x100`, then `jalr` to `tables`; `build_layout`'s frame is `0x240` bytes (`0x80025518 addi sp, sp, -0x240`).

| conjunct | discharged by |
| --- | --- |
| `own = []` | `build_layout` owns nothing (`BuildLayoutPre`'s `own = []`) and hands `tables` none of its blocks (the heights' buffer stays the caller's); the caller instantiates `own := []`. |
| `HdrH`: `a0 % 8 = 0` | `a0 = sp_bl + 0x100` with `sp_bl % 16 = 0` (the convention half of `HoldsTH`'s `Pre`, at the call: `tables`' entry `sp` is `sp_bl`). |
| `HdrH`: `sp ≤ a0 ∧ a0 + 24 ≤ 0xc0000000` | `tables`' entry `sp` is `sp_bl`, so `sp ≤ sp_bl + 0x100`; `sp_bl + 0x118 ≤ sp_bl + 0x240`, `build_layout`'s entry `sp`, which is at most `0xc0000000` (its own stack window). The left disjunct holds; the heap disjunct is not needed here. |
| `HeapPre` (from `ContractTH`) | the caller's ghost allocator at the call, with `τ` its current top (`HeapPost.trans`'s pattern). |

### `Post`, conjunct by conjunct, and the caller's use

| conjunct | used by `build_layout` |
| --- | --- |
| `VecAtH` header (`cap`, `ptr`, `len`) | `0x8002580c ld a1, 0x110(sp)` (the length, `6`, against the rows' count), `0x80025850`/`0x80025878 ld a0, 0x108(sp)` (the buffer), `0x800266a0..a8` (the header copied into `Layout.tables`, which `LayoutAtH` then states), and on the `Err` tail `0x80026894..0x80026908` (the tables dropped: length, pointer, capacity for the dealloc size, which `BufH` ties to the block). |
| `TableAtH` per table: `opcode` | `0x80025dd0 ld a0, 0x48(a0)` then `0x80025ddc bgeu a0, 6` (panic `0x80026b20`) and `0x8002618c` (panic `0x80026b5c`): `tablesRust`'s opcodes are 0 to 5, so both checks pass. This is the A-3 fact: two of the seven bounds checks are excluded by this conjunct, not by `rows.length = 6`. |
| `TableAtH`: `padding`, `flushes` | the bus blocks' coordinates are cloned from each table's flushes and the paddings moved into the `Layout`; `BuildLayoutPost`'s value `buildLayoutRust` is computed from `tablesRust`, so the exact value is what lets L3 prove `LayoutAtH … l` with `l = buildLayoutRust …`. |
| `bs` fresh | the `Layout`'s owned blocks in `BuildLayoutPost` are fresh against `build_layout`'s entry `live`, which is contained in `tables`' entry live set. |
| `live'.Perm (bs ++ live)` | the caller's heap bookkeeping after the call: it names its live set exactly, as every cut of `tables` does, and later frees or keeps each of `bs`. |

### Why `CR` implies `TablesPost` at the return

`CR` (label 2820, `Cut.lean`) gives `∃ bs, … HeapAt env live τ D bs M g lv ∧ VecAtH GenF.Layouts.Table.byteSize TableAtH M (R0 .x10) tablesRust bs ∧ …`. With `regs := R0` (the entry's registers, so `regs .x10 = R0 .x10`), `m' := M`, `live' := lv`:

- `VecAtH … m' (regs .x10) Model.tablesRust bs` is `CR`'s conjunct verbatim (`tablesRust` there is `Rv64mc.Model.tablesRust` under `open Rv64mc.Model`).
- `HeapAt`'s third conjunct `∀ b ∈ bs, b ∉ live ∧ b.stop ≤ τ + D` gives `bs` fresh (its first half).
- `HeapAt`'s second conjunct is `lv.Perm (bs ++ live)`, the live set.

The rest of `ContractTH`'s post comes from `CR` too: `HeapAt`'s `AllocAt` and the `b.stop ≤ τ + D` half give `HeapPost`'s `AllocAt` and `PostRel` at drift `D` (the entry's blocks stay by the `Perm`; a new block is in `bs`), so at `tablesP` once the composition shows `D ≤ tablesP`; `CR`'s `FrameW (StepW … ∨ the slot)` is `HeapW env live [] Out` with `Out` the slot's 24 bytes; `CR`'s register equalities and `sp` are the ABI. So `TablesPost` is read off `CR` and asks nothing more.

### `tablesP`

**What.** `tablesP = 2 ^ 18 = 262,144`, a closed constant.

**Why.** Every allocation's size in `tables` is fixed by the code (no argument), so the charge (every allocation `alignSize`d, frees not credited, callees included) is the same on every call. Measured by `fuzz_tables.py` on every call it checks (all modes that return): allocated 97,168 bytes, peak above `τ` at most 58,616, net growth 57,760, identical across fixtures, flips, fragmented heaps and moved slots (the peak is lower when first fit reuses holes below `τ`). The composition will charge the callees' contracted peaks, not their actual allocations, and L2's `Flushes` contracts (`state_derived`, `bytecode`, `counted`, `memory`, `memory_cols`) are not frozen yet; `2 ^ 17` would leave a 35% margin over the actual charge, which a geometric `growsP` bound in L2 could eat. `2 ^ 18` leaves 2.7 times the charge and costs nothing downstream: `walk`'s budget sums `buildLayoutP = 2 ^ 22`, which already contains `tables`' allocations (197,432 for the whole of `build_layout`), so L3 owes `charge ≤ buildLayoutP` with `tablesP` as one summand, far inside.

**Deviation recorded (WFcommon 4).** `P` is not "a function of the arguments with `<fn>P_le`": `tables` takes no argument but its slot, so a constant is that function, as `buildLayoutP` is for `build_layout` (whose arguments `BuildLayoutPre` fixes in shape). `tables` has no row in `waves.md` section 6 (it is inside `cP45`), so there is no `tablesP_le` to prove; L4 owes the composition's `charge ≤ tablesP`, L3 its use inside `buildLayoutP`.

### Fuzz evidence

`fuzz_tables.py` registers `TablesC` (`contracts/tables.py`) as the capture key `tables` and runs `capture.py`'s checks at every `tables` call from `_start` on the 36 fixtures and their stream flips: the convention (`sp % 16`, `stackLimit + need ≤ sp`), `TablesPre` at entry (`own = []` and `HdrH`, both disjuncts), the ABI registers, the frame against `HeapW` with `Out` the slot, `TablesPost` (every header and element word of `VecAtH`/`TableAtH` read by `read_vec`/`read_table`, the value rendered and compared with Lean's `tablesRust` by the Model route, `bs` Nodup and fresh), the heap post (the returned blocks are exactly `bs`, no block in use at entry freed: with `bs` fresh, that is `live' ~ bs ++ live`), peak and drift at most `tablesP`, and the stop (`stop_exact` with no `Fail`: `a0 = 2` only without `Room τ tablesP`). Modes: `capture` (the inputs as they are), `heap` (the last hole carved into one to eight blocks in use with holes between, and on half the calls the slot moved into one of those blocks: `HdrH`'s heap disjunct), `stack` (random words over the `need` bytes below `sp` and over the slot, random values in every register but `ra`, `sp`, `gp`, `tp`), `full` (a top hole of `16..2^19` bytes: allocator stops where it is below the run's peak, returns without `Room` between the peak and `tablesP`, returns with `Room` above). Truncated inputs halt before `build_layout` and never reach `tables`.

| mode, log | runs | calls checked | returned | allocator stops | failures | Model route |
| --- | --- | --- | --- | --- | --- | --- |
| `capture`, `run_tables_capture_1501.log` | 72 | 48 | 48 | 0 | 0 | 48 checked, 0 differ |
| `heap`, `run_tables_heap_1502.log` | 2,016 | 1,341 | 1,341 (669 with the slot in a heap block) | 0 | 0 | 1,341 checked, 0 differ |
| `stack`, `run_tables_stack_1503.log` | 1,008 | 669 | 669 | 0 | 0 | 669 checked, 0 differ |
| `full`, `run_tables_full_1504.log` | 1,008 | 670 | 592 | 78 | 0 | 592 checked, 0 differ |

Total 2,728 calls, 0 failures; the runs not counted as calls are the truncated inputs (a third of each set), which halt before `tables`. On every returning call: allocated 97,168 bytes, net 57,760, peak above `τ` at most 58,616 (at most 58,528 in `heap`), all far below `tablesP`. In `full` the 78 stops are exactly the calls whose top hole was below their peak; each passed `stop_exact` (no `Room` at `tablesP`). Each line's last words are `summary: …` in its log; the command is `run_tables.sh` (`WORDS` the 36 fixtures, `CAPTURE_LEAN_DIR` a scratch directory).

**Mutations** (`contracts/tables.py`'s `MUTATIONS`, 144 runs each, seed 1505), each caught:

| mutation | conjunct it breaks | mode | caught as | log |
| --- | --- | --- | --- | --- |
| `tb-P-low` (P, D = 2^15) | peak, drift | `heap` | 190 failures: `drift above D`, `peak … above P 32768` on all 95 calls | `run_tables_heap_mutation_tb-P-low_1505.log` |
| `tb-value` (second opcode + 1) | `TableAtH`'s opcode (value) | `heap` | Model route: 95 of 95 differ | `…_tb-value_1505.log` |
| `tb-pad` (`KECCAK` padding's last limb flipped) | `TableAtH`'s padding (value) | `heap` | Model route: 95 of 95 differ | `…_tb-pad_1505.log` |
| `tb-bufs-drop` (last block left out of `bs`) | `bs` / the live set | `heap` | 95 `returned blocks are not bufs` | `…_tb-bufs-drop_1505.log` |
| `tb-bs-stale` (an entry block added to `bs`) | `bs` fresh | `heap` | 95 `bs not fresh` (and `returned blocks are not bufs`) | `…_tb-bs-stale_1505.log` |
| `tb-pre-heap` (slot required inside a heap block) | `Pre` (`HdrH`) | `stack` | 95 `Pre` failures | `run_tables_stack_mutation_tb-pre-heap_1505.log` |
| `tb-out-short` (`Out` 16 bytes) | the frame | `stack` | 95 `frame … writes` the slot's third word | `…_tb-out-short_1505.log` |
| `tb-stop-loose` (stop only with `Room`) | the stop | `full` | 11 of 11 stops fail | `run_tables_full_mutation_tb-stop-loose_1505.log` |

Coverage per conjunct: `own = []` (`own` returns `[]`, and the capture fails any freed entry block), `HdrH` stack disjunct (`capture`, `stack`, `full`) and heap disjunct (`heap`, 669 calls), the convention, `VecAtH`'s header and every element (read; `read_vec` rejects `len > cap` and overflow; `BufH`'s block size is checked by the block comparison), the value (Model route on every returning call), `bs` Nodup and fresh, the live set, the frame with `Out`, peak and drift, the stop.

## 2. The `tables` cuts (review B-3)

`Cut.lean` freezes 35 cut predicates at 31 labels (`maps/tables.md` section 9 lists them with what each names). Every cut is `Base` (the frame's `sp`, the 13 saves, `sret` at `sp + 0x10`, `HeapAt` with the blocks `B` built so far, the `StepW` frame, static data, code) and the cut's own conjuncts: the callee-saved registers live at its label, the frame slots read after it, and the Model's value built so far as representation predicates over named blocks. Review B's liveness analysis shows that each cut names exactly the registers some path reads before writing; the slots were checked by hand at the labels the review lists.

### Which part consumes which conjunct

Each part runs from one cut to the next; it reads its entry cut's registers and slots (all live, by the liveness check) and carries the values it does not touch to its exit cut. The table names, per part, what it advances; `Base` is consumed and re-established by every part (`HeapAt` with `B` extended by the blocks it allocates, minus the temporaries it frees; `Saved`, `sret`, `frame`, `static`, `code` carried, the frame through `FrameW`'s transitivity).

| part | labels | from, to | consumes and advances | callees (contracts) |
| --- | --- | --- | --- | --- |
| T1 | 0 to 59 | `Fx`, `TablesPre`, `HeapPre`; `C60` | `Fx` (template, link, `AllocEnv.image`, stack, `WindowsH`); `HeapPre` becomes `HeapAt` with `B = []`; the prologue writes `Saved` and `sret`; `kf0` built at `0x4c0`, the operands' buffer allocated | `ColC` ×2, `state_derived` (L2), aff |
| T2 | 60 to 151 | `C60`; `C152` | `C60`'s buffer and `col(2, 0)`: eight operands into the buffer | `ColC` ×8 |
| T3 | 152 to 202 | `C152`; `C203` | the buffer and `kf0`: `kf1` (operands moved into `bytecode`) | `ColC` ×3, `bytecode` (L2) |
| T4 | 203 to 339 | `C203`; `HS 0` | `C203`'s constants: `LaneTabs`, the tuples (`SideTup`) | none |
| T5 | 340 to 368 | `HS s`; `HC s 0` | `HS`'s side, `kfSide s`, the lane tables: `SideSlots s` | none |
| T6 | 369 to 409 | `HC s c`; `CV s c` | `SideSlots`, `LaneTabs`: `Vals` (`kLimbs s c`), the count in `s10` | closure 3 ×2 (L2) |
| T7 | 410 to 460, 895 to 954 | `CV 0 c`; `CA0 c` | `Cell`, `Vals`: `keccakAddressRust c` at `0xc0` | `ProdC`, `EPowC`, aff |
| T8 | 955 to 1035 | `CA0 c`; `CC0 c` | the address, `Vals`, `kfCell 0 c`: `kfCell 0 (c + 1)` by `kfCell_succ` | aff, `EPowC`, `counted` (L2) |
| T9a | 1036 to 1092 | `CC0 c`; `HV 0 c` | the prefix (`constant(GEN)`, the address) dropped | dealloc |
| T9b | 1093 to 1165 | `HV s c`; `HD s c` | `Vals` dropped | dealloc |
| step | 366 to 368, 337 to 339 | `HD s c`; `HC s (c + 1)`, `HS (s + 1)` or `CX` | the cell and side counters (`kfCell_full`, `kfSide_two`) | none |
| T10 | 410, 461 to 573 | `CV 1 0`; `CC1 0` | `Vals`: `memory(prod(FP, O_OUT, 0), …)`, `kfCell 1 1` | aff, `ColC`, `counted` |
| T11 | 574 to 598, 881 to 894, 1088 to 1092 | `CC1 c`; `HV 1 c` | the prefix dropped | dealloc |
| T12 | 410, 599 to 680 | `CV 1 c`, `c > 0`; `CM0 c` | `Vals`: the address's buffer (`TermBufH`), `col(count, 0)`, the flag | aff, `EPowC`, `ColC` |
| T13a | 681 to 737 | `CM0 c`; `CM1 c` | the first `+` | aff, `EPowC`, `AddScaledC`, dealloc |
| T13b | 738 to 805 | `CM1 c`; `CM2 c` | the second `+`: `kCounter 1 c` | `ProdC`-shaped inline, `AddScaledC`, dealloc |
| T14 | 806 to 858 | `CM2 c`; `CC1 c` | `counted`: `kfCell 1 (c + 1)` | aff, `counted` |
| T15 | 1166 to 1291 | `CX`; `CP` | `flushesKeccakRust` moved to `0x30`, `keccakPaddingRust` in the padding buffer | aff, `MemsetGH` ×2, `KeccakFC` |
| T16 | 1292 to 1385 | `CP`; `CF` | the result's buffer, `XOR`'s and `MUL`'s tables (`TabAt`), `Kept` | aff ×3, `flushes_arith` ×2 (L3), `MemsetGH` ×2 |
| T17, T18 | 1386 to 1563 | `CF`; `CS1`; `CS2` | `SET`: `sF0`, operands, `sF1`, `flushesSetRust` (`sF1_full`); `Fin3` | `state_derived`, aff, `ColC` ×3, `bytecode`, `ProdC`, `memory_cols`, `MemsetGH` |
| T19 to T22 | 1564 to 1936 | `CS2`; `CD0 1`, `CD0 3`, `CD0 5`; `CD1` | `store[0]`'s sum (`formSumRust (dS0.take k)`), then `store[0]` in registers (`FormRegH`) | `ColC`, `ProdC`, `AddScaledC`, drops |
| T23 to T26 | 1937 to 2302 | `CD1`; `CD2` (2076, 2148, 2200); `CD5` | `store` (`StoreAt`), `dF0`, `dF1`, `flushesDerefRust` (`dF1_full`), `store` dropped, `DEREF`'s table | `AddScaledC`, `state_derived`, aff, `ColC` ×5, `bytecode`, `ProdC`, `memory_cols` ×2, `memory`, drops, `MemsetGH` |
| T27 to T31 | 2303 to 2685 | `CD5`; `CJ1`; `CJ2`; `CJ3`; `CJ4`; `CJ5` | `jNpc`, `jNfp`, `jF0`, `jOps`, `jF2` (`jF2_full`), `Ops`, `JUMP`'s table | `ProdC`, `AddScaledC`, `ColC`, `state_derived`, aff, `bytecode`, `memory_cols` ×3, `MemsetGH` |
| T32 | 2686 to 2820 | `CJ5`; `CR` | every `TabAt`, `Kept`, `Fin3`, the paddings' registers: the six tables written into the buffer, the header at `sret` (`Base.sret`), the epilogue restores `Saved` and `sp` | none |

The halt at 2821 to 2822 is no cut: it is every inlined allocation's failure branch, the stop of the part that holds the site (`alloc_site_err`, `AffErr`).

### The `D` discipline

Every cut takes `D`, the bound on the new blocks' ends and on the allocator's top, as an argument (`HeapAt`: `b.stop ≤ τ + D`, `g.list.hi ≤ τ + D`), monotone in `D`. Each part is to be stated

`∀ D, Cut D → Next (D + c)` with stop `¬ Room env.alloc τ (D + c)`,

with `c` the part's charge: a closed `Nat` sum (a function of its atoms, never unfolded under `omega`) of its inlined allocations' `alignSize`s and its callees' contracted peaks. `c` must not depend on the capacities the cuts leave existential: `FlushesAtH` and `FormAtH` pin lengths, not capacities. Where a callee's peak depends on a capacity (a `Flushes` method's `growsP sz cap (len + 1)`), the part bounds it by the two cases, `cap = len` (one regrowth, `alignSize (sz * max (2 len) 4)`, a function of the pinned length) and `cap > len` (none), and charges the larger. The composition instantiates `D` along each path: the loops' charges sum over 2 sides of 13 cells (the per-cell charge depends on the side and on `c = 0`, `c = 1`, `c ≥ 2` only), and at `CR` it shows the total at most `tablesP`; then each part's stop `¬ Room τ (D + c)` implies `HeapStop`'s `¬ Room τ tablesP` (`Room` is antitone in its peak), and `CR`'s `HeapAt` at that `D` gives `PostRel … tablesP`. The fuzz instantiates `D` with what the run has allocated by the cut (`cut_tables.py`'s `spent`), the instantiation the composition uses.

### B-2: the new `cut_tables.py` mutations

`frame` (`Base.frame`'s and `CR.frame`'s `StepW` without the function's own frame `[sp, sp + 0x600)`), `saved` (`Saved` with the slots of `ra` and `s0` swapped), `sret` (`Base.sret` at `sp + 0x18`), each on the inputs of the existing mutation runs (`chain4-rate1`, `hint-rate4-flip`, `wots-walk-rate1-trunc`):

| mutation | caught | log |
| --- | --- | --- |
| `frame` | 406 cut failures on the 2 runs that reach `tables` (`Base.frame word … changed` from `C60` on, and `CR.frame`); only the entry held | `run_cut_tables_mutation_frame_1506.log` |
| `saved` | 404 cut failures (`Base.saved slot 5f0` from `C60` on; `CR` does not read `Saved`) | `run_cut_tables_mutation_saved_1506.log` |
| `sret` | 404 cut failures (`Base.sret` from `C60` on; `CR` reads the slot through `R0 .x10`, not the saved copy) | `run_cut_tables_mutation_sret_1506.log` |

The unmutated run is the review's `run_cut_tables_9620.log` (0 failures); the code of the existing checks is unchanged.

## Not done

- No Lean proof of anything beyond the definitions (statement authoring only). `TablesC`'s owner (L4) proves it after L2 and L3 freeze the `Flushes` contracts and `flushes_arith`; until then only the parts over existing contracts can start (review B-1's list).

## Where to look hardest

- `tablesP = 2 ^ 18` against L2's peaks: the composition charges contracted peaks; if L2's `Flushes` contracts charge much more than they allocate, the sum over the 26 cells could approach the constant. The actual charge is 97,168 bytes.
- `HdrH`'s heap disjunct at `tables` is never met by the one call site (the slot is always on `build_layout`'s stack); the fuzz exercises it only in the `heap` mode's moved slots.

## 3. After the pause: the capacity pins of `CC0`, `CC1`, `CM1`, `CM2` (statement change, approved by the coordinator for all four: `CC0` and `CC1` first, `CM1` and `CM2` in the pin review)

- **What.** Four frozen cuts gain a conjunct each pinning a one-term `Form`'s terms capacity to 1: `CC0` and `CM1`, `CM2` `M.getMem (sl sp 0x538) = 1#64`; `CC1` that and `M.getMem (sl sp 0x550) = 1#64`. Docstrings say why (the free of 40 bytes). Nothing else in `Cut.lean` changes.
- **Why.** The code frees these terms' buffers with the constant size `0x28` (`a3 := 0x28` at labels 1048, 586, 871, 891, 750, 818, then `deallocate` at 1052, 590, 875, 1089, 754, 822), not with `cap * 40`. `FormAtH` (`VecAtH`) leaves the capacity existential (`xs.length ≤ cap`), and `dealloc_site` needs the size passed to equal the block's (`alignSize (40 * cap)`), so without the pin T9a, T11, T13b and T14 cannot be proved: the cuts were unusable as frozen (WFcommon rule 17's "a free with a constant size needs the capacity word equal to that constant"). The coordinator's brief named `CC0` and `CC1`. The check below found the same free in `CM1` (T13b drops `prod(flag, count, 1)` at 754) and `CM2` (T14 drops `prod(flag, count, 0)` at 822), so they get the same pin. The brief also mentioned the address's term 0 monomial capacity. No pin is needed there: every monomial free (581, 866, 886, 1043, 1075, and the loop at 1068 to 1079) takes its size from the capacity word it loads (`x13 := cap << 3`), as does side 0's address's terms' buffer at 1080 to 1089 (`cap * 40`). A pin there would only make the cut harder to establish.
- **Claims.** (1) Every constant-size free in `tables` is reached from exactly one of these four cuts, and its pointer is the terms' buffer of the `Form` whose capacity word the cut pins. (2) The pins hold on every visit of the fixtures. (3) The earlier parts can establish them: T8, T10 and T14 build `constant(GEN)` inline and write its header `(1, buf, 1)` with a constant capacity; T10 builds `prod(FP, O_OUT, 0)` inline, and T14 writes the address's header from `CM2`'s `TermBufH` (one term, 40 bytes), both with capacity 1; T13a and T13b build their `prod` inline the same way (the map's section 0, "the inlined `Form::term`").
- **Evidence.**
  - `liveness.py --frees deallocate` (new: `free_pins`, with a selftest case; header documents it), over the 34 cut labels: `free pins missing: 0`, rc 0, listing the six frees and their capacity words; with the six pins dropped from `Cut.lean` (`sed -E 's/ ?M\.getMem \(sl sp 0x5[35][08]\) = 1#64 ∧//'`) it reports 7 gaps (`CC0` 0x538; `CC1` 0x538 and 0x550 at both labels; `CM1`, `CM2` 0x538), rc 1. Both runs are in `contract-fuzz/liveness/tables_frees.txt`. No constant-size free is unattributed.
  - `cut_tables.py` checks each pin (`pin1`: `CC0.cap`, `CC1.cap`, `CC1.addrcap`, `CM1.cap`, `CM2.cap`). Honest run `run_cut_tables_1601.log` (36 inputs, the review's fixtures): `0 failures, 352s`; conjuncts evaluated `CC0.cap 312`, `CC1.cap 312`, `CC1.addrcap 312`, `CM1.cap 288`, `CM2.cap 288`. Mutation `cap` (each pin expected 2): `run_cut_tables_mutation_cap_1602.log`, `CC0@1036 FAILED 26, CC1@574 FAILED 2, CC1@859 FAILED 24, CM1@738 FAILED 24, CM2@806 FAILED 24`, every other cut held, `100 failures`.
  - Lean: `lake build` of `Tables.Cut`, `Parts`, `Budget`, `Lemmas`, `Ret`, `Free`, `Move`, `Step`, `T4`, `T5`, `T9b` through `lean-slot.sh`: rc 0 (the proved parts do not use the four cuts).
- **Where to look hardest.** That `free_pins`' provenance is sound where it matters: it follows `rd := rs + 0` copies and 8-byte frame loads, drops a register's source on a store to that slot or on a call that may write it (a frame-pointer argument's `ESC` window), and takes the cut's `r .xN = M.getMem (sl sp C)` equations as given (the cut fuzz checks them). It does not follow a pointer computed by arithmetic, or one loaded from the heap; such a free with a constant size would be reported as unattributed, and none is.
- **Who writes each pinned word (coordinator's check).** All six are inline stores of `s2` in `tables`, never a callee's post: `CC0`'s 0x538 at label 981 (T8); `CC1`'s 0x538 at 516 (T10) and 845 (T14), its 0x550 at 519 (T10) and 848 (T14); `CM1`'s 0x538 at 729 (T13a); `CM2`'s 0x538 at 797 (T13b). Every cell cut states `r .x18 = 1#64` (`Cell`), and nothing in labels 337 to 1165 writes `x18`, so each store writes the literal 1 and the parts can establish the pins.
- **Proposed for WFcommon rule 17:** run `liveness.py --frees <dealloc>` beside the liveness pass for every map with cuts, and commit its output; a constant-size free it reports must have its capacity word pinned by the cut before it.

## 4. The proofs of `tables` (wave L4) and its image theorem

**What is proved.** `Layout/Tables/Total.lean`: `total_of : TablesC env p i need` for any program holding the template, from `total_of_parts tablesCharges` (`Parts.lean`), the 37 part theorems (`T1.lean` to `T32.lean`, `Step.lean`, `Ret.lean`), `tablesBudget` (`Budget.lean`) and `fx_of_pre`, which derives every field of `Fx` from `HoldsTH.pre` (stack, alignment, windows and `sp` from the entry, the rest from the template and the environment). `total_image : TablesC env (liftProg GenF.fns) Idx.Verifier.Layout.Tables need` discharges `Callees` from the callees' image theorems (`Col`, `Prod`, `AddScaled`, `EPow`, `Memset`, `keccakF_closed`, `AllocateFirstFit`, `Deallocate`, `Halt`). It is named `total_of` because `Parts.lean` declares `total`, the charges' sum, as `Keccak.Open` does.

**Hypotheses left in `total_image`.** `CalleesL` at the image's link: L2's and L3's seven frozen contracts (`StateDerivedC`, `BytecodeFC`, `CountedC`, `MemoryC`, `MemoryColsC`, `Closure3C`, `FlushesArithC`), each `∃ n, … ∧ 0x600 + n ≤ need`, being proved now; their generated needs (at most 1536) fit at `need = 3072`. The environment facts: `hae`; `TablesData env` (`Shared/Contracts/LayoutData.lean`, beside `KeccakFData`: the seven data references' 12 words, checked against `out/genF.elf` and by `decide +kernel` against `GenF.image.data` in the proof review, and listed in `status.md`'s E3 note); `KeccakFData env` and the 8-aligned stack limit (`keccak_f`'s); the masks of `clmul` and `E::pow` at `0xa0000348` and `0xa00003e0`.

**The parts.** Each is a theorem from its entry cut to its exit cut, in continuation form, its stop `Stops V (D + c)`. The parts over L2's and L3's callees go through six call lemmas: `counted_call` (`CallL2.lean`), `stateDerived_call` (`CallSD.lean`), `bytecode_call` (`CallBC.lean`), `memory_call` and `memoryCols_call` (`CallMem.lean`), `closure3_call` and `flushesArith_call` (`CallCl.lean`), each from `Base` at `D` to `Base` at `D` plus the callee's peak with the result at its slot, the callee's `HeapStop` mapped to `Stops`. Every allocation's failure goes to `Stops` by monotonicity of `Room` (rule 18: no `Room` or `¬ Fail` lemma outside a stop branch). The workers found no false or unusable cut: every exit cut is established from the executor's state, and every charge matches the code's allocations in order.

**Heartbeat raises** (per declaration, about 1.5 times the measured use, the reason beside each): `T32.pA` 740,000 (measured 487,155), `T32.pB` 680,000 (444,546), `gT4` 560,000 (370,222), `T15.runC` 320,000 (208,254). Every other declaration fits the default; T9b's five copied 1M limits were removed (measured 16,875 to 35,030). `Budget.lean`'s `maxRecDepth 100000` is for the kernel's evaluation of the 26 cells' charges.

**Legacy lemmas imported** (rule 7): `Rv64mc.Proof.Hash.KeccakHashP.Defs` (`T15.lean`, for `length_keccakFRust`) and `Rv64mc.Proof.Bytecode.StartsB` (`T15a.lean`, `T16.lean`, `T26.lean`, for `starts_zero`, also used in `T18.lean` and `T31.lean`). Both are pure list facts about the Model, no machine statement.

**Deduplication** (review m6, m7). `blk_bd`, `getMem_pp_ne`, `getMem_p0_ne` and `PW` live once in `Tables/Lemmas.lean`, `blk_bd` through the generic `alloc_block_bd` in `Shared/Lemmas/Free.lean` (which `hs_block` now uses too). `erase_mid`, `drop_split`, `pvec_buf`, `buf_blk` moved to `Shared/Lemmas/BufAt.lean`, `hdr3` and `foldl_set_length` to `Shared/Lemmas/Move.lean`, `ofNat_eq` to `Shared/Lemmas/Store.lean`; `le_alignSize'` is gone for `Shared/Repr/Vec.lean`'s `le_alignSize`. `Layout/Concat` uses track T's `Shared/Lemmas/Concat.lean` (`Saved`, `memP`, `saved_keep`, `memP_ok`, `live_bound`, `not_stepW_above`, `not_stepW_live`, `flatten_take_succ`); its `Fx` wrappers are one line each. Not moved: `formsAtH_move` and `flushesAtH_move` (`Tables/Move.lean`) use `Layout`'s `formAtH_move` and `InBlocks`, so `Shared/` cannot hold them; `AddScaled.ofNat_inj` and `Keccak/LaneWeights`' copy of `ofNat_eq` are left to their owners; the twin executor runs (`T11.b1z`/`b1s`, `T9a.a1`) stay, since the executor needs literal labels.


## 5. flushes_arith's map and cuts

The map is `maps/flushes_arith.md`; the statements are `Rv64mcFaithful/ProofF/Layout/FlushesArith/Cut.lean` and `Parts.lean` (both build, no `sorry`; `budget` and `total_of_parts` pinned to `propext`, `Classical.choice`, `Quot.sound`). Nothing is proved but the budget and the composition.

**What each cut states and why.** Every cut but the return is `Base` (the `sp`, the 13 saves equal to `R0`, `sret` in `s1`, `Tables.HeapAt` over the function's blocks with the composition's `D`, `FrameW` of `StepW` at the entry's `sp`, static, code) plus `Alc` (`s6 = ALLOC`, `s0 = ALLOC + 8`, read by every allocator call and drop) plus the `Flushes` at `0x18` at its Model prefix. Beyond that, each states exactly what the code after it reads (the liveness pass finds no gap): `C70` the two arguments still needed (`s2`, `s3`) and the operands' three `Form`s and buffer; `C171` only `multiply`; the multiply arm's cuts the partial sums as `FormRegH` over the registers that hold their headers, with the capacity pinned to 4 where the next `add_scaled` adds into it, and `x27 = sp + 0x108` where the next part passes it unchanged; `C300` the sum of lane 0 at `0x120`; `J772` the result at `0xf0`, `0x108` and the two registers the tail's first drop uses in place of their slots (`x19 = M[0xf8]`, `x23 = M[0x100]`, set in both arms); `CR` the contract's post in the form `GRet` turns into `Rets`. The arms' cuts carry `R0 .x12 ≠ 0` or `= 0`, so each arm's goals can rewrite `decide (R0 .x12 ≠ 0)` and `J772` and `CR` are stated once for both.

**The charges.** Each is a closed Nat in the contracts' peak functions, chosen so that `budget` closes by `cases mul; simp; omega` against `flushesArithP`. The multiply arm's split (`cM0` for a product into an empty lane, which allocates the 4-term buffer, `cM` for one into a lane pinned at capacity 4) is what makes the capacity pins necessary: without them `AddScaledC` charges a regrowth (`growsP 40 cap`) and the five products exceed `arithResultP true`. The add arm's `cA` charges `alignSize 160` directly since `ColC`'s post leaves the capacity existential.

**Evidence.** `contract-fuzz/cut_flushes_arith.py` (twin of `cut_tables.py`) checks every conjunct at its label: on the 12 inputs (8 reach `flushes_arith`, both calls each), 0 failures in mode `capture` (`run_cut_flushes_arith_1701.log`) and mode `shape` (random opcode including 64-bit words, `multiply` 0, 1 or a random word, random caller-saved registers, garbage stack and result slot, the result slot in a carved heap block on half the calls; seeds 1702, 1703, 1705). Each of the 8 mutations fails at the conjunct it breaks (`run_cut_flushes_arith_mutation_<m>_1704.log`: `reg` at `Alc`, `heap` at `HeapAt.perm`, `model` at every cut's Model value, `frame` at `Base.frame` and `CR.frame`, `saved`, `sret`, `cap` at the three pins, `charge` at `C70`). Liveness: `liveness/flushes_arith_cuts.txt` (`gaps: 0`, and 5 gaps on a copy with four conjuncts dropped: `J772`'s two register equations, `C300`'s `FormAtH`, `C668`'s pin), `liveness/flushes_arith_frees.txt` (no constant-size free), raw sets in `liveness/flushes_arith_live.txt`.

**Evidence after the cut review's minors** (m1, m2, m3, m5, `35971461a8`, and the proof review's m6). `cut_flushes_arith.py` checks each part's own charge (m1), places `sret` at the entry's `sp` (m2), has a `stop` mode that cuts the heap's last hole so that an allocation inside a chosen part fails and checks `Stops` there (m3), and a `regs` mutation (m5). Runs, each with 0 failures where unmutated: `run_cut_flushes_arith_capture_1711.log`; `shape` seeds 1712 to 1719; `stop` seeds 1721 to 1728 (40 stops); `mutation_regs_1731` fails at every conjunct it shifts and `mutation_charge_1731` at every cut after `C171`. Seeds 1721 to 1728 aimed only at the multiply arm, so A1 and A2 never stopped; the proof review's m6 extended the aim to the add arm (`AIM` entries with `multiply = 0`), and seeds 1741 to 1746 (`run_cut_flushes_arith_stop_174N.log`, 0 failures) stop in A1 (`C171->C300`) 4 times and in A2 (`C300->J772`) 4 times, besides F1, F2, M1, M3 and T. M2, M4 and M5 stay unreachable in this mode: their allocations fit in the blocks the previous part's drop freed, so no cut of the last hole fails inside them without failing earlier (the script reports each such aim as unreachable).

**Unsure.**

- `Base.sret` is a register fact (`r .x9 = R0 .x10`), unlike `tables`' slot at `sp + 0x10`. A port of `tables`' call lemmas therefore renames `0x600` to `0x1a0` and drops the `sret` slot's frame side condition, which this cut does not need: `x9` is callee-saved across every call.
- The `charge` mutation fails only at `C70`: at the later cuts the run's allocations stay at least 16 below `D` (frees are not credited, and the drops free blocks the bound counts), so `charge` there checks a non-tight bound.
- The Python Model port: the twin compares each cut's Model prefix with the image's at that cut (and the full value at `CR`), so each prefix is checked where it is stated.
- `flushesArithP op mul` mentions `op` through `bytecodeP`, which sees only the shapes of its arguments (the opcode's constant `Form` has one term of degree zero whatever `op` is), so its value does not depend on `op`. `cF2 op` keeps the argument so that `budget` matches syntactically, and the goals take `V.op = (R0 .x11).toNat` as the contract does.

## 6. L2's and L3's proofs, and `tables` at the image with no contract hypothesis (wave L4, `CalleesL`)

**What is proved.** Each of the seven frozen contracts of `Layout/Flushes/Defs.lean` has `total` (over any program holding the template, from its callees' contracts) and `total_image` (at `liftProg GenF.fns`, the callees discharged by their image theorems), each pinned to `propext`, `Classical.choice`, `Quot.sound`:

| contract | `total` | `total_image` | frame, generated need | extra hypotheses of the image theorem |
|---|---|---|---|---|
| `StateDerivedC` | `Layout/Flushes/StateDerived.lean` | `StateDerivedImage.lean` | 0x70, 480 | none |
| `CountedC` | `Counted.lean` | `CountedImage.lean` | 0xd0, 704 | the capacity word (concat's) |
| `MemoryC` | `Memory.lean` | `MemoryImage.lean` | 144, 848 | the capacity word (counted's) |
| `MemoryColsC` | `MemoryCols.lean` | `MemoryColsImage.lean` | 272, 1120 | the capacity word (memory's) |
| `BytecodeFC` | `Bytecode.lean` | `BytecodeImage.lean` | 208, 912 | the capacity word (its own guard and counted's) |
| `Closure3C` | `Closure3.lean` | `Closure3Image.lean` | 0xb0, 592 | none |
| `FlushesArithC` | `FlushesArith/Total.lean` (`total_of`) | `FlushesArith/Total.lean` | 0x1a0, 1536 | `VA`, `VB` (`DataWords`), the capacity word |

Every image theorem also takes `hae` and the masks of `clmul` and `E::pow` at `0xa0000348` and `0xa00003e0`. The capacity word is `(0xa0000388, 0x0555555555555555)`, the link's `d_c8_d6dfd6bc`: `concat`'s bound, which `Layout.Concat.total_image` already takes. Only `Bytecode.total` takes it at the `total` level, since its own `capacityOverflow` (label 70) is unreachable only through it (`len + 1 < 0x0555555555555555` as `len < 2^28`); everyone else inherits it from a callee's image. `Layout/Tables/Total.lean`'s `total_image` now builds `CalleesL` from the seven image theorems (their needs plus `0x600` fit in 3072) and takes environment facts only. `TablesData` gains three conjuncts for that: `flushes_arith`'s `VA` and `VB` and the capacity word, which `status.md`'s E3 note records; they are not yet checked by `decide +kernel` against `GenF.image.data` (the first seven were in the wl1b review), so the review should run that check.

**Statements.** No frozen statement changed. No contract looked wrong to any worker: every peak decomposes exactly into the charges the proofs make (for example `MemoryCols.d4_peak`, `Closure3.Model.budget` for each `a != b` case, `Bytecode/Calls.lean`'s `pf_eq`), and the only stop in every function is the allocator's `HeapStop`, each `Err` branch closed by `galloc_none_not_room`.

**Internal cuts worth a look.**
- `Bytecode/Post.lean`'s `SC` at pc 520, the interface between the two workers who proved `bytecode`'s halves in parallel, is stated in the method's terms (frame `HeapW … FlushesOut R0 m0`, the post, `stops` against `PF`), as `Memory`'s state after `counted` is, not with `Bytecode/Defs.lean`'s running invariant `HC`: `HC.frame` is a `StepW` frame, which cannot hold once `counted` writes the `Flushes`' header and buffers, which may lie in a live block the method does not own. The concatenation's header at `sp + 0x20` is overwritten by the separator's `Form` before `counted`, so `SC` keeps it split (elements at `cp`, capacity at `sp + 0x10`, pointer and length in `x9`, `x18`).
- `Counted`'s second `concat` may reuse the freed `counter` blocks' addresses, so those blocks may be in `V.live`; the proof assumes no freshness against `V.live` and gets disjointness from `B`'s `Nodup` (the post's `b ∉ live ∨ b ∈ own` covers it since the concat blocks are owned).
- `Closure3`'s tail call (labels 49 to 67, `a = b = some`) goes through the executor's `Ltail` support (`stepT_tail`) at `ColC`; no new contract lemma.
- Drops duplicated at other pcs or registers (MemoryCols' two limbs, Counted's two drops, Closure3's three summands, Bytecode's inner loops) were generated from one verified copy by text substitution; the generators live in the lead's scratchpad and are not needed to build. `PostConcat`'s `formBuf` became `formBufC`, since D2's of the same name shares the namespace.

**Heartbeat raises** (per declaration, measured by `#count_heartbeats in` under `Elab.async false`): `FlushesArith` `M1.seg1` to `M5.seg1` 620,000 each (402,228, 411,436, 402,852, 411,849, 413,232); `StateDerived` `at124` 400,000 (252,903), `Alloc2.at96` 550,000 (354,682), `Seg212.at212` 1,000,000 (702,359); `Counted` `Push.at133` 400,000 (265,715), `Front.call71` 450,000 (294,799); `Closure3` `Front.at28` 825,000 (547,526). `Seg212.at212` sits at 1.42 times its measurement, not 1.5: 1.5 times would be 1,053,539, over the campaign's cap of 1,000,000, so it is at the cap (one executor run with nine stores, then the `Flushes` at the cut). Memory, MemoryCols, Bytecode and Closure3's other parts raise nothing.

**Workers' lessons, briefly.**
- `rv_symTH` closes window, alignment, callee and `noCodeAt` side goals only with the exact facts in context (`WindowsH env top M`, the static fact, `allocFacts`, block bounds, `eS : (spOf top).toNat = top.toNat - c` at an exit).
- It rewrites loads through context keep facts (results come back over an earlier memory) but never reads a value from a value hypothesis: stop after the loads, `rw` the memory facts into the registers, run again.
- It stops at a back-edge target even on fall-through, and a second run from a stop runs past it.
- `rw [Tactic.rf_get_xN]` before `exact` for register goals: unifying `Tactic.rf … .xN` against a `getMem` unfolded memory until RSS passed 20 GB (killed).
- Kernel deep recursion came from `simp` closing list membership and from `rfl` unfolding `alignSize`; explicit `List.mem_*` lemmas and `alignSize 40 = 40 := by decide` fix them.
- In `refine` with a callee lemma pass the implicit `D`, `B`, `M` explicitly, and wrap arguments over unresolved metavariables in `by exact`.

**Linters silenced** (both reviews' m5). 26 modules (StateDerived, Counted, Closure3) wrap their executor-run declarations in `set_option linter.unusedTactic false` and `linter.unreachableTactic false`. Built without them (scratch copies, `lake env lean`), every warning names a side-goal closer after an executor run: `all_goals try with_reducible first | exact w0 | exact a0 | …` lists of window, alignment and slot facts that `rv_symTH` now discharges itself once those facts are in context, so the lists are dead or partly dead. Removing them needs one rebuild per declaration for no proof change; it goes with the post-merge deduplication pass (`status.md`'s Shared candidates), and the options stay until then because a remaining warning fails `lake build`.

**`StateDerived`'s own `Ent`** (L2 review m3). `StateDerived/Defs.lean`'s `Ent` (also used by `Counted`) has `own` where the frame kit's `Frame/Base.lean` `Ent` has `sp`: the kit was written for `tables` and `flushes_arith`, whose `Pre` has `own = []` and whose cuts are stated over a fixed frame base, while the consuming methods (`state_derived`, `counted`, and `memory`, `memory_cols`, `bytecode` in their `Fx`) own the `Flushes`' buffers and their arguments' blocks, which every cut and the post read. Extending the kit's `Ent` with `own` would touch every `tables` and `flushes_arith` part; it is listed for the post-merge deduplication pass rather than done now.

**Where to look hardest.** `SC` (above) against `CountedPost`; `TablesData`'s three new conjuncts against the image's data; `Closure3/Front.lean`'s eight-case split and its `OptMemH` closures of the missing tag's branches; the `Seg212` cap.
