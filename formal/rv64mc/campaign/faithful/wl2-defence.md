# Defence: wave L2 (track L, the `Flushes` builders) and `flushes_arith` (L3)

- **Worktree / branch:** `leanVM-t14`, `formal/rv64mc-faithful-wl1b`.
- **Brief:** the track L lead's L2 brief: freeze the total contracts of the seven functions `tables()` calls to build its `Flushes`, fuzz each, write this defence, mark rows 111 to 117 of `status.md` frozen. Statement authoring only: nothing is proved beyond the two `rfl` lemmas the definitions need.
- **Files:** `Rv64mcFaithful/ProofF/Layout/Flushes/Defs.lean` (the contracts), `campaign/faithful/contract-fuzz/contracts/flushes.py` (their Python port), `fuzz_flushes.py` and `run_flushes.sh` (the runner), `sim_tables_budget.py` (extended for m1), the `run_flushes_*.log` logs.
- **Binary:** `out/genF.elf`, the seven functions read from its disassembly (listings in the scratchpad's `run-wl2/`).

## 0. Shared shape

Every contract is a `ContractTH env p i need Pre Post Out P D`, universally quantified over the ghost values (the `Flushes` `f`, the `Form` arguments, their blocks). None has a `Fail`: the stop is `HeapStop` alone (m4, section 9).

**The `&mut Flushes`** (`FlushesArgH live own sp m a0 f ebs`): the 48-byte header under `HdrH` (on the caller's stack or in a live block not owned), `FlushesAtH m a0 f bs` with `bs ~ flushesBufs m a0 ++ ebs`, and `KeptB live own a0 ebs` (each element block live, not owned, apart from the header). `flushesBufs` is `oldBlocks` of push's then pull's `(cap, ptr)` (no block at capacity 0). The method owns exactly those two buffers and the blocks of the arguments it consumes:

| contract | `own` | kept (in the post) |
| --- | --- | --- |
| `StateDerivedC` | `flushesBufs` | `ebs ++ nbs ++ fbs` (npc's and nfp's blocks move into the pushed element) |
| `CountedC` | `flushesBufs ++ cbs` (counter) | `ebs` |
| `BytecodeFC` | `flushesBufs ++ obs` (the operands `Vec<Form>`, buffer and elements) | `ebs` |
| `MemoryC` | `flushesBufs ++ abs` (address) | `ebs` |
| `MemoryColsC` | `flushesBufs ++ abs` (address) | `ebs` |

`own.Nodup` is a Pre conjunct of each. Borrowed arguments (counted's prefix and suffix, memory's values) need only their blocks `∈ live ∧ ∉ own`: the call reads them and never writes into their blocks.

**The post** (`FlushesPost f' kept`): `∃ bufs bs, FlushesAtH m' a0 f' bs ∧ bs ~ bufs ++ kept ∧ live' ~ bufs ++ live.diff own ∧ ∀ b ∈ bufs, b ∉ live ∨ b ∈ own`. This is exact in the value (`f'` is the Model's), in the live set (the brief's `live' ~ bufs ++ live.diff own`) and in the blocks (every block of the result is new or recycled, or one of the kept ones). The disjunct `b ∈ own` is needed and observed: an owned block freed by the call (counter's terms buffer, say) is reallocated at its address and size by a later clone, so the result holds a block that was in `live` (the fuzz's first run failed exactly there before `bufs` counted allocation order rather than addresses). No capacity is pinned: the callers' cuts need only `FlushesAtH`, and the peak charges a regrowth on every push instead (section 7).

**Out** is the header's 48 bytes at `a0` for the methods (`FlushesOut`; push's length is at +16, pull's at +40, a regrowth writes the capacities and pointers), `FormOut` (24 bytes) for closure 3, the 48-byte slot for `flushes_arith`. Results go out through `a0` only for closure 3 and `flushes_arith` (sret); the methods return nothing.

## 1. `StateDerivedC` (`Flushes::state_derived`, 0x8000ea9c)

```lean
def StateDerivedPre (f : Flushes) (npc nfp : Form) (ebs nbs fbs : List Hole) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  own = flushesBufs m (regs .x10).toNat ∧ own.Nodup ∧ FlushesArgH live own (regs .x2) m (regs .x10) f ebs ∧
    HdrH live own (regs .x2) (regs .x11).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x11) npc nbs ∧
    KeptB live own (regs .x10).toNat nbs ∧
    HdrH live own (regs .x2) (regs .x12).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x12) nfp fbs ∧
    KeptB live own (regs .x10).toNat fbs
def StateDerivedPost … := FlushesPost (Model.FlushesRust.stateDerived f 0 1 npc nfp) (ebs ++ nbs ++ fbs) live own regs m' live'
P = D = stateDerivedP f.push.length f.pull.length
stateDerivedP lp lq = 2 * (alignSize (24 * 3) + alignSize 40) + 2 * colP + pairP lp lq
```

- **Pre from the call sites.** `pc = PC = 0` and `fp = FP = 1` are folded into the code (`li` constants; every caller, `state_step` inlined into `tables` four times and into `flushes_arith`, passes them), so they are not arguments and the post names `0 1`. `npc` (a1) and `nfp` (a2) are `*Form` the caller built on its own stack just before the call (`HdrH` by the stack case); their blocks are fresh from `add`/`col` and so live, not owned, apart from the caller's `Flushes` header (`KeptB`). `nbs`, `fbs` and `ebs` are disjoint because each is a separate fresh allocation set.
- **Post to the callers.** The cut after each `state_step` needs `FlushesAtH` of `stateDerived …` (the Model's `stateStep` unfolds to it), the kept blocks (the next call's `ebs` is `ebs ++ nbs ++ fbs ++` the new pushed vectors' blocks, which `bufs` supplies) and the exact live set.
- **Reads before writes.** It allocates the push vector (72) and the constant (40) before reading npc's and nfp's headers; since those headers are on the caller's stack (or in a live unowned block), the allocations cannot overwrite them (the write set does not reach them).

## 2. `CountedC` (`Flushes::counted`, 0x8000ef40)

```lean
def CountedPre (f : Flushes) (pre : List Form) (counter : Form) (suffix : List Form) (ebs pbs cbs sbs : List Hole)
    (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = flushesBufs m (regs .x10).toNat ++ cbs ∧ own.Nodup ∧ FlushesArgH live own (regs .x2) m (regs .x10) f ebs ∧
    pre.length = 2 ∧ HdrH live own (regs .x2) (regs .x11).toNat (GenF.Layouts.Form.byteSize * 2) ∧
    FormSliceAtH m (regs .x11) pre pbs ∧ (∀ b ∈ pbs, b ∈ live ∧ b ∉ own) ∧
    HdrH live own (regs .x2) (regs .x12).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x12) counter cbs ∧
    regs .x15 = BitVec.ofNat 64 suffix.length ∧
    SrcH live own (regs .x2) (regs .x14).toNat (GenF.Layouts.Form.byteSize * suffix.length) ∧
    FormSliceAtH m (regs .x14) suffix sbs ∧ ∀ b ∈ sbs, b ∈ live ∧ b ∉ own
def CountedPost … := FlushesPost (Model.FlushesRust.counted f pre counter (regs .x13).toNat suffix) ebs live own regs m' live'
P = D = countedP f.push.length f.pull.length pre counter (regs .x13).toNat suffix
countedP lp lq pre counter count suffix =
  concatP [pre, [counter], suffix] + colP + concatP [pre, [Model.colRust count 0], suffix] + pairP lp lq
```

- **Pre.** a1 is `&[Form; 2]` (two `Form`s on the caller's stack: `[constant(SEP), address]` built by `memory`, `bytecode` or `tables`' inline `memory_if`/keccak cells). a2 is the moved counter, its header read at entry before any allocation. a3 the count (any `u64`), a4/a5 the suffix slice (`SrcH`: empty suffixes have no window). The suffix may be a slice of a `Vec<Form>` on the heap (bytecode's concatenation): `HdrH`'s heap case, the block live and not owned.
- **Post.** `counted` drops the counter's monomials and terms buffer after the first concat; these blocks are in `own` and absent from the result, so the live-set conjunct records their release. The callers (`memory`, `bytecode`, the 26 inline sites in `tables`) need the new `FlushesAtH` and the live set.
- **`count` in the value.** `count` enters only through `col(count, 0)`, which takes any word: the post names `(regs .x13).toNat`.

## 3. `BytecodeFC` (`Flushes::bytecode`, 0x8000f21c)

```lean
def BytecodePre (f : Flushes) (operands : List Form) (ebs obs : List Hole) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  own = flushesBufs m (regs .x10).toNat ++ obs ∧ own.Nodup ∧ FlushesArgH live own (regs .x2) m (regs .x10) f ebs ∧
    HdrH live own (regs .x2) (regs .x13).toNat GenF.Layouts.Vec.byteSize ∧ FormsAtH m (regs .x13) operands obs
def BytecodePost … := FlushesPost (Model.FlushesRust.bytecode f 0 (regs .x11).toNat (regs .x12).toNat operands) ebs live own regs m' live'
P = D = bytecodeP f.push.length f.pull.length (regs .x11).toNat (regs .x12).toNat operands
bytecodeP lp lq count opcode operands =
  let head := constantRust (gpowRust (BitVec.ofNat 64 opcode))
  alignSize 24 + alignSize 40 + concatP [[head], operands] + alignSize 40 + 2 * colP +
    countedP lp lq [constantRust sepBytecodeRust, colRust 0 0] (colRust count 1) count ([head] ++ operands)
```

- **Pre.** a3 is `&Vec<Form>` whose contents are moved (the code drops the operands' monomials, terms buffers and the buffer itself after the concatenation): its blocks `obs` (FormsAtH's order: buffer, then each Form's) are owned. `pc` is folded to 0. The only non-allocator panic of the seven, the concatenation's `CapacityOverflow` (taken when `len + 1` exceeds the largest `Form` count an allocation may hold, a constant of the image's data), is unreachable: a nonempty operands vector has its buffer of `24 cap` bytes as a live heap block (`FormsAtH`), so `len + 1` is far below that bound.
- **Opcode.** `gpowRust (BitVec.ofNat 64 opcode)`: the image raises `GEN` to the 64-bit register, the Model takes a `Nat`; `bytecode`'s Model value uses `opcode` through the same `ofNat 64` (checked by the Model route at random 64-bit opcodes in mode `shape`).

## 4. `MemoryC` (`Flushes::memory`, 0x8000ed3c)

```lean
def MemoryPre (f : Flushes) (address : Form) (values : List Form) (ebs abs vbs : List Hole) (live own : List Hole)
    (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = flushesBufs m (regs .x10).toNat ++ abs ∧ own.Nodup ∧ FlushesArgH live own (regs .x2) m (regs .x10) f ebs ∧
    HdrH live own (regs .x2) (regs .x11).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x11) address abs ∧
    values.length = 2 ∧ HdrH live own (regs .x2) (regs .x13).toNat (GenF.Layouts.Form.byteSize * 2) ∧
    FormSliceAtH m (regs .x13) values vbs ∧ ∀ b ∈ vbs, b ∈ live ∧ b ∉ own
def MemoryPost … := FlushesPost (Model.FlushesRust.memory f address (regs .x12).toNat values) ebs live own regs m' live'
P = D = memoryP f.push.length f.pull.length address (regs .x12).toNat values
memoryP lp lq address count values =
  alignSize 40 + colP + countedP lp lq [constantRust gen, address] (colRust count 1) count values
```

- **Pre.** `address` (a1) is moved: `memory` copies its header into the prefix on its stack and drops its blocks after `counted` returns, so its blocks are owned. Its header is read after the constant's 40-byte allocation, which is why it must lie where the allocator cannot write (`HdrH`). Callers: `memory_cols` (passes its own `address` through), `flushes_arith` (`prod(FP, O_C)`, on its stack) and `tables` once (the keccak table's last memory flush).

## 5. `MemoryColsC` (`Flushes::memory_cols`, 0x8000e7e8)

```lean
def MemoryColsPre (env : EnvH) (f : Flushes) (address : Form) (cols : List Word) (ebs abs : List Hole)
    (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = flushesBufs m (regs .x10).toNat ++ abs ∧ own.Nodup ∧ FlushesArgH live own (regs .x2) m (regs .x10) f ebs ∧
    HdrH live own (regs .x2) (regs .x11).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x11) address abs ∧
    1 ≤ cols.length ∧ cols.length < 2 ^ 64 ∧ regs .x14 = BitVec.ofNat 64 cols.length ∧ DataWords env (regs .x13) cols
def MemoryColsPost … := FlushesPost (Model.FlushesRust.memoryCols f address (regs .x12).toNat (cols.map BitVec.toNat)) ebs live own regs m' live'
P = D = memoryColsP f.push.length f.pull.length address (regs .x12).toNat (cols.map BitVec.toNat)
memoryColsP lp lq address count cols =
  colP + (if 2 ≤ cols.length then colP else alignSize 40) + memoryP lp lq address count (memColsValues cols)
```

- **Pre.** The columns are constant slices of the image's static data at every call (`tables`' `&[A0]`, `&[A, B]`...; `flushes_arith`'s `VA` at `0xa0000400`, `VB` at `0xa00003f0`), so `DataWords` (the `env.data` words, `Shared/Contracts/Hash`) and not a heap or stack placement. `1 ≤ cols.length` is needed: the code loads `columns[0]` unconditionally (no bounds check; the Rust's `columns.get(0)` was folded because every call has one). The Model's `memoryCols` handles an empty list; the Pre excludes it because the image would read past the slice.
- **`memColsValues`** restates the Model's two limbs; `memoryCols_eq` (`rfl`) gives `memoryCols f a c cols = memory f a c (memColsValues cols)`, the step the proof takes to call `MemoryC`.

## 6. `Closure3C` (`flushes_keccak::{closure#3}`, 0x800051a0)

```lean
def OptRegH (t v : Word) : Option Nat → Prop
  | none => t = 0#64
  | some x => t = 1#64 ∧ v = BitVec.ofNat 64 x
def OptMemH (m : MachineState) (a : Word) : Option Nat → Prop
  | none => m.getMem a = 0#64
  | some x => m.getMem a = 1#64 ∧ m.getMem (a + 8#64) = BitVec.ofNat 64 x
def LimbEnvH (live own : List Hole) (sp : Word) (m : MachineState) (e : Word) (lanes flag : Nat)
    (missing : Option Nat) : Prop :=
  HdrH live own sp e.toNat 24 ∧ HdrH live own sp (m.getMem e).toNat 8 ∧
    HdrH live own sp (m.getMem (m.getMem e)).toNat 8 ∧ m.getMem (m.getMem (m.getMem e)) = BitVec.ofNat 64 lanes ∧
    HdrH live own sp (m.getMem (e + 8#64)).toNat 8 ∧ m.getMem (m.getMem (e + 8#64)) = BitVec.ofNat 64 flag ∧
    HdrH live own sp (m.getMem (e + 16#64)).toNat 16 ∧ OptMemH m (m.getMem (e + 16#64)) missing
def Closure3Pre (lanes flag : Nat) (missing e o : Option Nat) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Form.byteSize ∧
    LimbEnvH live own (regs .x2) m (regs .x11) lanes flag missing ∧ OptRegH (regs .x12) (regs .x13) e ∧
    OptRegH (regs .x14) (regs .x15) o ∧ flag < 2 ^ 64 ∧ (∀ x, missing = some x → x < 2 ^ 64) ∧
    (∀ x, e = some x → lanes + x < 2 ^ 64) ∧ ∀ x, o = some x → lanes + x < 2 ^ 64
def Closure3Post … := FreshForm (Model.layoutLimbRust (e.map (lanes + ·)) (o.map (lanes + ·)) flag missing) live regs m' live'
P = D = closure3P ((e.map (lanes + ·)).or missing) ((o.map (lanes + ·)).or missing)
closure3P a b =
  if a = b then (if a.isSome then colP else alignSize 40)
  else (if a.isSome then colP + prodP + bufCost 8 1 + bufCost 8 2 else 0) +
    (if b.isSome then prodP + bufCost 8 2 else 0) + alignSize (40 * 4)
```

- **Pre.** In `tables` the environment is at `sp+0x90` = `[sp+0x30, sp+0x580, sp+0x60]` in `tables`' frame (the `lane` closure's environment pointing to `lanes`, `flag`, `missing`), all on the caller's stack; the result slots are `sp+0xf0` and `sp+0x538`. Every environment read precedes the first allocation. The tags of `e`, `o` are tested `== 1` and `missing`'s is combined by `or`, so 0 or 1 is all the code supports; `OptMemH` is the shape of `Tables/Cut.lean`'s `OptUsizeAtH` (inlined here because the brief forbids importing the track's cut; I propose the lead move one copy to `Shared`). The bounds `lanes + x < 2^64` make `lane(x) = lanes + x` the Model's `Nat` sum (the image adds modulo `2^64`).
- **m3.** `OptRegH none` and `OptMemH none` say nothing about the payload, and the post (`layoutLimbRust` of `e.map`, `o.map`, `missing`) mentions no payload of a `none`. Mode `stack` writes random words into every `None` payload (both registers and `missing`'s memory word) at the perturbed call, and mutation `fl-c3-payload` (a Pre that asks the payload to be zero) fails there.
- **Post.** `FreshForm`: the `Form` at the slot is the Model's, its blocks fresh, `live' ~ bufs ++ live`. `tables` then reads both limb results into the keccak cell values for `counted`.

## 7. `FlushesArithC` (`flushes_arith`, 0x80026bb8)

```lean
def FlushesArithPre (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Flushes.byteSize
def FlushesArithPost (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, FlushesAtH m' (regs .x10) (Model.flushesArithRust (regs .x11).toNat (decide (regs .x12 ≠ 0#64))) bufs ∧
    live'.Perm (bufs ++ live) ∧ ∀ b ∈ bufs, b ∉ live
P = D = flushesArithP (regs .x11).toNat (decide (regs .x12 ≠ 0#64))
flushesArithP opcode multiply =
  2 * colP + stateDerivedP 0 0 + alignSize (24 * 5) + 3 * colP + 2 * alignSize 40 + bytecodeP 1 1 cntBc opcode arithOperands +
    prodP + memoryColsP 2 2 (prodRust fp oA 0) cntA va + prodP + memoryColsP 3 3 (prodRust fp oB 0) cntB vb +
    arithResultP multiply + prodP + memoryP 4 4 (prodRust fp oC 0) cntC (arithResult multiply)
```

- **Pre.** `tables` calls it twice (ADD and MUL tables), the slot on its stack. `multiply` is tested with `beqz` on the whole register, hence `decide (regs .x12 ≠ 0)`; the opcode is any word.
- **Post.** `tables` moves the result into the table vector; the cut needs `FlushesAtH` of `flushesArithRust`, fresh blocks and the live set.
- **`flushesArith_eq`** (`rfl`) unfolds the Model's `flushesArithRust` into the chain of `stateStep`, `bytecode`, two `memoryCols`, `memory` with the named `arithOperands` and `arithResult`, which is the order the image calls the L2 contracts in, at lengths `0, 1, 2, 3, 4` (each L2 call pushes one element on each side), whence the literal lengths in `flushesArithP`.

## 8. Peaks and drifts, and m1

**The convention.** `P` and `D` are the call's charge: every allocation `alignSize`d, frees not credited, the callees' peaks included, as functions of the argument shapes (lengths of the `Flushes`' sides, term counts and monomial degrees of the `Form`s, the opcode and count only through the `Form`s they make), never of a capacity. Each push is charged as a regrowth from `cap = len` (`pushP len = alignSize (24 * max (2 len) 4)`), the one case in which `grow_one` runs; with `cap > len` nothing is allocated, so `pushP` bounds both cases. `D = P` (no drift is credited for the frees either). L1's peaks are reused (`colP = prodP = 56`, `concatP`, `cloneCost`); `add_scaled` inside closure 3 and `flushes_arith` is charged at a regrowth from capacity zero, the one its empty accumulator does (the `alignSize 160` terms and the `bufCost 8 _` monomial clones).

**Tightness.** In mode `capture` the measured charge equals `P` at the calls whose pushes regrow (every `state_derived` from `tables`: 528 of 528), and differs only by the pushes that did not regrow elsewhere.

**m1** (`sim_tables_budget.py`, extended; its output is `run_flushes_m1.log`). The proof's charge for one `tables` call is what `tables` allocates itself (the 36 inline allocations and its own `col`/`prod`/`constant`), L1's peaks at its `add_scaled` calls (charged as one regrowth each, 36 calls), and the seven contracts' `P` at each of their calls from `tables` (callee allocations not counted twice). Totals:

| callee | calls from `tables` | charged |
| --- | --- | --- |
| `counted` | 26 | 66016 |
| `closure3` | 52 | 14216 |
| `flushes_arith` | 2 | 16280 |
| `bytecode` | 4 | 10704 |
| `memory_cols` | 6 | 7632 |
| `add_scaled` (L1) | 36 | 6576 |
| `state_derived` | 4 | 2112 |
| `memory` | 1 | 1880 |

**Sum: 137,248 ≤ `tablesP = 2^18 = 262,144`.** It fits with room; `tablesP` is unchanged. Per `WFcommon` rule 18 the fit is not part of any contract: it is the named obligation `TablesFlushesBudget inline charges : Prop := inline + charges.sum ≤ tablesP` (`Layout/Flushes/Defs.lean`), which `tables`' proof discharges at its own call list for `BoolVerdict` only; the soundness path does not use it. For comparison, the measured charge of a `tables` call is 97,168 and `review-wl3-tablesc.md`'s per-push-regrowth model gives 146,656.

## 9. m4: the stops

Each contract's stop is `HeapStop` (`a0 = 2 ∧ ¬Room τ P`), with no `Fail`, so rule 18's second obligation (a `Fail` unreachable on `tables`' arguments) does not arise and no name is introduced for it. The non-allocator exits of the seven functions: none calls `panic_bounds_check`; `grow_one`'s `CapacityOverflow` cannot fire because a `Vec<Vec<Form>>`'s buffer is a live heap block (`GrowOvf` impossible, as in L1); `bytecode`'s concatenation's `CapacityOverflow` cannot fire because the operands' buffer is a live heap block (or empty). The allocator's halt is reached only on allocation failure, which `HeapStop` covers at the peak `P`. Mode `full` shows stops firing inside the calls, each accepted by `stop_exact` (no stop with `Room` at `P`), and mutation `fl-stop-loose` fails on them.

## 10. Fuzz

`fuzz_flushes.py MODE SEED`, every call of the seven reached from `_start` on the 36 fixtures (`run-wi/capture/words`): `Pre` at every call, the convention, ABI, frame (`Out`), each post conjunct (value by the Model route in Lean, `bs ~ bufs ++ kept`, `bufs` new or recycled, live set exact), the heap post (frees only owned blocks, returned blocks are `bufs`), the peak `≤ P`, the drift `≤ D`, the charge `≤ P`, the stop. Perturbed modes pick one call per run (module and occurrence at random), perturb it at entry and end the run at its return: `heap` (carved heap, the header or slot moved into a heap block on half the runs), `stack` (random stack below `sp`, random non-argument registers, random `None` payloads for closure 3), `full` (low room: stops fire), `shape` (counted's suffix truncated, random counts and opcodes, `memory_cols` with one column, bytecode's operands truncated, closure 3's options and lanes, `flushes_arith`'s opcode and `multiply`).

Each perturbed mode ends its run at the perturbed call's return. That call's outer calls are dropped from the checks: the perturbation changed the heap under them after they entered, so their `Room` at `τ` no longer describes the machine. Without this, `full` mode's outer `flushes_arith` and `memory_cols` reported a stop with `Room` six times on the first run. The outer calls are checked unperturbed in mode `capture`.

| run (log `run_flushes_*`) | runs | calls checked | Model route | failures |
| --- | --- | --- | --- | --- |
| `capture_2101` | 72 | 6432 | 6432, 0 differ | 0 |
| `heap_2102` | 288 | 14215 | 14215, 0 differ | 0 |
| `stack_2103` | 288 | 14310 | 14310, 0 differ | 0 |
| `full_2104` | 288 | 14784 | 14730, 0 differ | 0 |
| `shape_2105` | 288 | 14882 | 14882, 0 differ | 0 |

Targeted (perturbed) calls per contract: `heap` 32 bytecode, 27 closure 3, 38 counted, 20 `flushes_arith`, 22 memory, 23 memory_cols, 30 state_derived, of which 100 had the header or slot relocated into a heap block; `stack` 28, 28, 30, 33, 26, 26, 21; `shape` 19, 27, 27, 26, 39, 30, 23. In `full`, 54 calls stopped inside the allocator (5 bytecode, 18 counted, 11 `flushes_arith`, 12 memory, 7 memory_cols, 1 state_derived), and each stop was accepted as `HeapStop` (no `Room` at `P`). The charge never exceeded `P`. It equals `P` at every `state_derived` from `tables` (528) and at the three-summand closure 3 calls (376).

**Mutations** (`run_flushes_*_mutation_*_2106.log`, four fixtures, plus 15 flips each for `full` and `stack`). Every mutation is caught:

| family | mutation | what it changes | caught |
| --- | --- | --- | --- |
| value | `fl-value` | the expected first coefficient flipped | 536 of 536 calls (Model route) |
| live set | `fl-live-keep` | `live'` read as `bufs ++ live` | 296 (every call that consumes or regrows) |
| live set / bufs | `fl-bufs-drop` | the last new block left out of `bufs` | 536 |
| consumed blocks | `fl-own-noconsume` | `own` without the consumed argument's blocks | 296 (frees a block it does not own) |
| kept blocks | `fl-kept-own` | the kept blocks treated as new | 320 |
| `HdrH` | `fl-hdr-heap` | the header (slot) required to lie in a heap block | 536 `Pre` failures |
| static data | `fl-cols-stack` | the columns required to lie on the stack | 40 `Pre` failures (every `memory_cols`) |
| peak | `fl-P-nogrow` | `pairP` dropped | 212 |
| charge | `fl-P-noclone` | `counted`'s second concat dropped from `P` | 428 |
| stop | `fl-stop-loose` | every stop refused | 9 (every stop) |
| frame | `fl-out-short` | `Out` cut to 40 bytes | 328 (pull's length at +40) |
| m3 | `fl-c3-payload` | a `None` payload required to be zero | 1401 `Pre` failures |

The `fl-c3-payload` count shows that even unperturbed calls from `tables` pass nonzero `None` payloads, so the honest Pre's freedom there (m3) is exercised by every run.

**m1** is `run_flushes_m1.log`: 137,248 against 262,144.

## 11. Where to look hardest

1. **`b ∈ own` in `FlushesPost`'s `bufs`.** It lets the result hold a block that was owned at entry. That is the image's behaviour (a freed owned block reallocated at the same address), but a proof must show such a block is really new, not a still-owned buffer it forgot to free: `live' ~ bufs ++ live.diff own` with `own.Nodup` and `bufs` disjoint from `live.diff own` is what pins it.
2. **`KeptB` for npc and nfp.** `state_derived` moves their blocks into the result without freeing; the Pre asks them live and unowned, the post lists them as kept. If a caller passed a `Form` whose blocks overlap `ebs`, the `bs` permutation would double count; the cuts after `add` give disjoint fresh blocks.
3. **`memory_cols`' `1 ≤ cols.length`.** A Pre conjunct that the Model does not need, read off the image; every call site passes a nonempty constant slice.
4. **No capacity in the post, a regrowth per push in `P`.** The m1 sum fits, but a later proof of `tables` must accept that `P` overcharges a push that did not regrow; that is the brief's convention.
5. **`closure3P`'s non-equal branch** charges `add_scaled`'s regrowth from capacity zero to four (`alignSize 160`) once, and each summand's monomial clone; the measured charge reaches it exactly at the three-summand calls (376).
6. **`OptMemH` duplicates `OptUsizeAtH`.** Same shape, different module; unify in `Shared` when the lead is ready.

## 12. After the statement review (`review-wl2-flushes.md`)

The seven contracts are accepted as frozen; nothing critical or major. Notes on its minors, no statement change:

- **Environment facts (minor 4).** The image theorems take three `DataWords` facts of `env` as hypotheses, which no contract can state: `bytecode`'s overflow guard loads `d_c8_d6dfd6bc` (`0x0555555555555555`); `flushes_arith` passes `VA` (`d_c16_1f281a4e`, `[5, 6]` at `0xa0000400`) and `VB` (`d_c16_493630ab`, `[7, 8]` at `0xa00003f0`) to `MemoryColsC`, whose `Pre` asks `DataWords` of its columns. `status.md`'s `open` column names them for rows 114 and 117.
- **Aliased kept blocks (minor 7).** Nothing asks the kept lists (`ebs`, `nbs`, `fbs`) duplicate free or mutually disjoint, so `a1 = a2` in `state_derived` is admitted. The contracts stay true: nothing kept is freed, and the post lists the duplicates as they came. That is consistent double counting, not a hole (section 11.2's wording): a caller gets `bs.Nodup` from its own invariant (`Base`'s `HeapAt`), not from the contract.
- **`b ∈ own`, the no-regrowth case (minor 8).** Besides a freed owned block reallocated at the same address (section 11.1), `b ∈ own` covers the common case: a push that does not regrow keeps the old `push` or `pull` buffer, which is owned (`flushesBufs`) and in `live`, so it is in `bufs` with `b ∈ own`. That case occurs on most calls.
- **Still to do** (minors 1, 2, 3, 6, the next L worker): `Charges` instantiated from the frozen peaks with `total ≤ tablesP` proved in its own module, replacing the hollow `TablesFlushesBudget` (and its docstring: `TablesC`'s proof does use the budget, since a contract's `P` is part of its statement; rule 18 separates the budget against the heap at walk); the read-before-write argument for rule 16 per function and a placement mode in the fuzz; the stop gap drawn from `[0, P + 64]` so closure 3's stop fires; the bridges `FlushesAtH → FlushesArgH` and `bufs.Nodup` and disjointness from `FlushesPost` in `Layout/Flushes/Lemmas.lean`. Minor 5 (`OptMemH`) stays on the consolidation list; minor 9 is optional.

## 13. After the pause: minors 2 and 3

### Minor 2: rule 16's placement, fuzzed (`fuzz_flushes.py` mode `place`)

- **What.** A new mode moves the written region of the targeted call (the `Flushes` header at `a0`, 48 bytes, copied there first; for closure 3 and `flushes_arith` the result's slot, 24 or 48 bytes) **on**, or **next to**, an argument region. An argument region is any argument register pointing into the stack above `sp` or into a block in use, taken as 24 bytes there. The new place is an 8-aligned offset within 48 bytes of that region, and is kept only where the contract's `Pre` still holds. Candidates are tried in random order, overlaps first; a placement whose `Pre` fails is undone. The target's site line names the outcome (`placed on`, `placed next`, `placed none`).
- **Why.** No `Pre` separates the written header or slot from the argument headers and borrowed blocks, so each contract holds only if the code reads every argument before its first write through `a0`. The review's per-function argument says it does: `counted` and `state_derived` write the header only after their last argument read (`Counted.s` 130 on, `StateDerived.s` 112 on); `bytecode` keeps the operands' header in registers and reaches the `Flushes` through `counted`; `memory` and `memory_cols` read only their own frames and blocks after the inner call; closure 3 reads its environment at 17 to 44 and 69, before any call or store through `s0`. I did not re-derive the order statically for `bytecode`, `memory` and `memory_cols` (`bytecode` reaches the header through a nested `counted` call, and a static check would need pointer tracking through callees). The placement fuzz is the mechanical check for all six.
- **Evidence.** `run_flushes_place_2207.log` (36 fixtures, `--flips 15`, Model route): `576 runs, 29793 calls checked, 0 failures (Pre 0, other 0) ... Model route 29793 checked 0 failures`. Placements by target: `state_derived` on 26; `counted` on 3, next 45; `bytecode` on 4; `memory` on 2, next 13; `memory_cols` next 20; closure 3 on 23; `flushes_arith` none 2 (its slot has no admissible place near an argument). Every function but `flushes_arith` ran with its written region on or next to an argument. The overlapping placements that `Pre` admits are those whose shared words are consistent, such as an empty `Flushes` over an empty argument. The post check is the same as in the other modes; no mutation is specific to this mode.
- **`HdrH`'s heap disjunct for the argument headers.** No caller uses it (every argument header in `tables` is on its stack). `place` exercises it only where a placement lands in a block in use, so it stays unused generality, as the review allows.

### Minor 3: closure 3's stop fires

- **What.** Mode `full` now leaves a hole of `16..P + 64` bytes at the top of the heap, `P` the targeted call's peak, computed from its contract on the entry state (`target_p`). On half the runs the hole is at most 128 bytes, because closure 3's `P` (at most 376) is well above what most of its calls allocate, and a uniform draw up to `P + 64` stopped it only once in 288 runs.
- **Evidence.** `run_flushes_full_2204.log` (36 fixtures, `--flips 15`, Model route): `576 runs, 30000 calls checked, 0 failures ... Model route 29513 checked 0 failures`. Stops in flight per contract: closure 3 6 (was 0 in `run_flushes_full_2104.log`), `bytecode` 58, `counted` 167, `flushes_arith` 45, `memory` 102, `memory_cols` 51, `state_derived` 58. Mutation `fl-stop-loose` (`run_flushes_full_mutation_fl-stop-loose_2206.log`, 64 runs): `91 failures (Pre 0, other 91)`, with each contract failing at least once, closure 3 included (1). In the old run 2106, closure 3 did not fail.
- `run_flushes.sh` runs both, after the old ones.
