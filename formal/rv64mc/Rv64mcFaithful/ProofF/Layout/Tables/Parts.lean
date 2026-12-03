/-
  Rv64mcFaithful.ProofF.Layout.Tables.Parts

  **The parts of `tables`' proof as statements** (C1's discipline: each a `def G… : Prop`, proved later as a theorem
  of that type), between the frozen cuts of `Cut.lean`, and **`TotalOfPartsGoal`**: `TablesC` from them. Each goal
  is in the continuation form of `Keccak/VerifyLayer/Parts.lean`: from its cut, given that every cut it reaches is
  total, its own label is total. Label `N` of the template is instruction `2 N` of its body (`At V (2 N)`).

  **The `D` discipline** (`wl3-defence.md` section 2). Every cut takes `D`, the bound on the new blocks' ends and on
  the allocator's top above `τ`. A part that allocates, from its cut at `D`, reaches its next cut at `D + c`, its
  charge `c` a closed `Nat`: its inlined allocations' `alignSize`s and its callees' peaks at the shapes its cut pins,
  never a capacity the cuts leave existential. Its stops (an inlined allocation's failure, to `halt` at label 2822;
  a callee's `HeapStop`) go to `Stops V (D + c)`, the stop without `Room` for `D + c` above `τ`, which the
  composition turns into `TablesC`'s `HeapStop` at `tablesP` once the charges sum to at most `tablesP`. A part that
  allocates nothing keeps `D` and takes no stop.

  **Callees.** `Ok` bundles L1's, F1's, T1's and the allocator's frozen contracts (`Callees`) and the entry; the parts
  over them (`maps/tables.md` section 11) take `Ok` only. The parts that call a function of track L2 (`Flushes`'
  methods, `flushes_keccak`'s closure 3) or L3 (`flushes_arith`) take `OkP`, `Ok` with those seven frozen contracts
  (`CalleesL`, `Layout/Flushes/Defs.lean`).

  **Charges.** The parts over L2's and L3's callees state their charge as a parameter (`GT1 c`, `GT6 c`, ...);
  `tablesCharges` instantiates them from the frozen peaks at the arguments each cut pins (`cT1`, `cT3`, `cT6`, ...),
  and each such part is proved at its field of `tablesCharges`. `total tablesCharges ≤ tablesP`, the budget, is
  proved apart (`Tables/Budget.lean`).

  ## Main definitions

  * `Ent`, `Ent.on`, `At`, `From`, `Stops`, `TablesOut`, `Rets`, `Callees`, `Ok`, `CalleesL`, `OkP`
  * `asP`, the charges `cT2`, `cT7`, `cT12`, `cT13a`, `cT13b`, `cT15`, `cT19`, `cT20`, `cT21`, `cT22`, `cT26`,
    `cT27`, `cT28`; `Charges`, `cellCharge`, `cellsLeft`, `tailC`, `total`
  * the charges over L2's and L3's callees: `limbLane`, `dF2`, `dF3`, `jF1`, `jF3`, `cT1`, `cT3`, `cT6`, `cT8`,
    `cT10`, `cT14`, `cT16`, `cT17`, `cT18`, `cT23`, `cT24`, `cT25`, `cT29`, `cT30`, `cT31`; `tablesCharges`
  * the goals over frozen contracts: `GT2`, `GT4`, `GT5`, `GStep`, `GT7`, `GT9a`, `GT9b`, `GT11`, `GT12`, `GT13a`,
    `GT13b`, `GT15`, `GT19`, `GT20`, `GT21`, `GT22`, `GT26`, `GT27`, `GT28`, `GT32`, `GRet`
  * the goals over L2's and L3's: `GT1`, `GT3`, `GT6`, `GT8`, `GT10`, `GT14`, `GT16`, `GT17`, `GT18`, `GT23`,
    `GT24`, `GT25`, `GT29`, `GT30`, `GT31`
  * `TotalOfPartsGoal`

  ## Main results

  * `total_of_parts`: `TotalOfPartsGoal` for every charge
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Cut
import Rv64mcFaithful.ProofF.Layout.Flushes.Defs
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

/-! ## The entry, the states, the continuations -/

/-- **The call's entry**: the program and the function's index, the continuation's goal `Q`, the frame it returns
to, the entry's registers and memory, the ghost live set and bound. -/
structure Ent where
  env : EnvH
  p : Lprog (Op Reg) Reg
  i : Nat
  Q : State rvIsa → Prop
  ret : Word
  top : Word
  rest : List Frame
  R0 : Reg → Word
  m0 : MachineState
  live : List Hole
  τ : Nat

/-- The frame's base, `top - 0x600`. -/
def Ent.sp (V : Ent) : Word := V.top + 0xfffffffffffffa00#64

/-- A cut of `Cut.lean` at `V`'s entry: its arguments up to `τ` given, `D` next. -/
abbrev Ent.on {α : Type} (V : Ent)
    (C : EnvH → Word → (Reg → Word) → MachineState → List Hole → Nat → α) : α :=
  C V.env V.sp V.R0 V.m0 V.live V.τ

/-- **The state at instruction `pc` of `tables`**, with registers `r` and memory `M`. -/
abbrev At (V : Ent) (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨⟨V.i, pc, V.ret, V.top⟩ :: V.rest, r, M⟩

/-- **Every state at the cut `C` is total from `pc`.** -/
def From (V : Ent) (C : (Reg → Word) → MachineState → LHeap → List Hole → Prop) (pc : Nat) : Prop :=
  ∀ r M g lv, C r M g lv → At V pc r M

/-- **A part's stop**: `a0 = 2` without `Room` for `P` above `τ`. -/
def Stops (V : Ent) (P : Nat) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ ¬ Room V.env.alloc V.τ P →
    rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩

/-- `TablesC`'s write set beyond the stack: the result's slot (a `Vec`'s 24 bytes at `a0`). -/
def TablesOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize

/-- **The return continuation** `TablesC` gives: `TablesPost` under `HeapPost` at `tablesP`, the frame `HeapW`. -/
def Rets (V : Ent) : Prop :=
  ∀ r' m', HoldsTH.post V.env
      (fun regs m r' m' => HeapPost V.env.alloc V.live [] V.τ tablesP (TablesPost V.live [] V.τ regs m r' m') m')
      (HeapW V.env V.live [] TablesOut) V.ret V.top V.R0 V.m0 r' m' →
    rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨V.rest, r', m'⟩

/-- **The frozen callees' contracts**, each at a stack need that fits below the frame (`0x600` bytes) within
`need`: L1's `col`, `prod`, `add_scaled`, F1's `E::pow`, T1's `memset` and `keccak_f`, the allocator and `halt`. -/
structure Callees (env : EnvH) (p : Lprog (Op Reg) Reg) (L : Link) (need : Nat) : Prop where
  col : ∃ n, ColC env p L.col.idx n ∧ 0x600 + n ≤ need
  prod : ∃ n, ProdC env p L.prod.idx n ∧ 0x600 + n ≤ need
  addScaled : ∃ n, AddScaledC env p L.addScaled.idx n ∧ 0x600 + n ≤ need
  pow : ∃ n, EPowC env p L.pow.idx n ∧ 0x600 + n ≤ need
  memset : ∃ n, MemsetGH env p L.memset.idx n ∧ 0x600 + n ≤ need
  keccakF : ∃ n, KeccakFC env p L.keccakF.idx n ∧ 0x600 + n ≤ need
  aff : AffSpecT env p L.allocateFirstFit.idx
  dealloc : ∃ n, DeallocSpecTC env p L.deallocate.idx n ∧ 0x600 + n ≤ need
  halt : HaltH env p L.halt.idx

/-- **What every part may use**: the run's fixed facts (`Fx`: the template, its link, the allocator, the constant
arrays, the stack, `TablesPre`, `HeapPre`), the frozen callees, the entry's `HoldsTH` precondition (the return
address, the static data) and the return continuation. -/
structure Ok (V : Ent) (L : Link) (need : Nat) : Prop where
  fx : Fx V.env V.p V.i L need V.sp V.m0 V.R0 V.live V.τ
  callees : Callees V.env V.p L need
  pre : HoldsTH.pre V.env need
    (fun regs m => TablesPre V.live [] V.τ regs m ∧ HeapPre V.env.alloc V.live [] V.τ m) V.ret V.top V.R0 V.m0
  hk : Rets V

/-- **L2's and L3's frozen contracts** (`Layout/Flushes/Defs.lean`), each at a stack need that fits below the frame
within `need`: `Flushes::state_derived`, `bytecode`, `counted`, `memory`, `memory_cols`, `flushes_keccak`'s closure 3
(`layout_limb`), and `flushes_arith`. No part over `Callees` alone uses them. -/
structure CalleesL (env : EnvH) (p : Lprog (Op Reg) Reg) (L : Link) (need : Nat) : Prop where
  stateDerived : ∃ n, StateDerivedC env p L.stateDerived.idx n ∧ 0x600 + n ≤ need
  bytecode : ∃ n, BytecodeFC env p L.bytecode.idx n ∧ 0x600 + n ≤ need
  counted : ∃ n, CountedC env p L.counted.idx n ∧ 0x600 + n ≤ need
  memory : ∃ n, MemoryC env p L.memory.idx n ∧ 0x600 + n ≤ need
  memoryCols : ∃ n, MemoryColsC env p L.memoryCols.idx n ∧ 0x600 + n ≤ need
  closure3 : ∃ n, Closure3C env p L.closure3.idx n ∧ 0x600 + n ≤ need
  flushesArith : ∃ n, FlushesArithC env p L.flushesArith.idx n ∧ 0x600 + n ≤ need

/-- **What a part over an L2 or L3 callee may use**: `Ok` and L2's and L3's contracts. -/
structure OkP (V : Ent) (L : Link) (need : Nat) : Prop extends Ok V L need where
  l2 : CalleesL V.env V.p L need

/-! ## The charges of the parts over frozen contracts -/

/-- **`add_scaled`'s peak bound** when `self` has `lf` terms (its capacity at least `lf`, else unknown) and `other`
one term of degree `deg ≥ 1`: at most one regrowth, from capacity `lf` (`growsP`'s first step), and the clone of
`other`'s monomial. -/
def asP (lf deg : Nat) : Nat := alignSize (GenF.Layouts.VecUsizeE.byteSize * max (2 * lf) 4) + bufCost 8 deg

/-- T2: eight `col`s. -/
def cT2 : Nat := 8 * colP

/-- T7: side 0's address, the larger of its paths: the inlined `Form::term` (monomial, then the one-term buffer;
cells 0 to 7) and `prod` (cells 8 to 12). -/
def cT7 : Nat := alignSize 16 + alignSize 40

/-- T12: the address's monomial and terms' buffer, then `col(count, 0)` inlined. -/
def cT12 : Nat := alignSize 16 + alignSize 40 + alignSize 8 + alignSize 40

/-- T13a: `prod(flag, count, 1)` inlined, added to `col(count, 0)`. -/
def cT13a : Nat := alignSize 16 + alignSize 40 + asP 1 2

/-- T13b: `prod(flag, count, 0)` inlined, added to the two-term sum. -/
def cT13b : Nat := alignSize 16 + alignSize 40 + asP 2 2

/-- T15: `KECCAK`'s padding (`0x5c0` bytes). -/
def cT15 : Nat := alignSize 1472

/-- T19: `col`, four `prod`s, and `store[0]`'s first summand added to the empty form. -/
def cT19 : Nat := colP + 4 * prodP + asP 0 1

/-- T20: `store[0]`'s second and third summands. -/
def cT20 : Nat := asP 1 2 + asP 2 2

/-- T21: `store[0]`'s fourth and fifth summands. -/
def cT21 : Nat := asP 3 2 + asP 4 2

/-- T22: `col`, two `prod`s, and `store[1]`'s first summand added to the empty form. -/
def cT22 : Nat := colP + 2 * prodP + asP 0 1

/-- T26: `DEREF`'s padding (`0xe0` bytes). -/
def cT26 : Nat := alignSize 224

/-- T27: two `prod`s, the second added to the first. -/
def cT27 : Nat := 2 * prodP + asP 1 2

/-- T28: `col(PC, 1)` added to the two-term sum, two `prod`s, the second added to the first. -/
def cT28 : Nat := colP + asP 2 1 + 2 * prodP + asP 1 2

/-! ## The goals over frozen contracts (labels in the docstrings; `pc = 2 label`) -/

/-- **T2** (labels 60 to 151): eight operands `col(2 + k, 0)` into the buffer. -/
def GT2 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cT2) →
  From V (V.on C152 (D + cT2)) 304 → From V (V.on C60 D) 120

/-- **T4** (labels 203 to 339): the lane tables and the sides' tuples. -/
def GT4 : Prop := ∀ V L need, Ok V L need → ∀ D, From V (V.on HS D 0) 680 → From V (V.on C203 D) 406

/-- **T5** (labels 340 to 365): side `s`'s slots; to the cell loop at cell `0`. -/
def GT5 : Prop := ∀ V L need, Ok V L need → ∀ D s, From V (V.on HC D s 0) 738 → From V (V.on HS D s) 680

/-- **The step** (labels 366 to 368, 337 to 339): the next cell, the next side, or past the loops. -/
def GStep : Prop := ∀ V L need, Ok V L need → ∀ D s c,
  (c + 1 < keccakCellsRust → From V (V.on HC D s (c + 1)) 738) →
  (c + 1 = keccakCellsRust → s + 1 < 2 → From V (V.on HS D (s + 1)) 680) →
  (c + 1 = keccakCellsRust → s + 1 = 2 → From V (V.on CX D) 2332) → From V (V.on HD D s c) 732

/-- **T7** (labels 410 to 460, 895 to 954): side 0's address `keccakAddressRust c`. -/
def GT7 : Prop := ∀ V L need, Ok V L need → ∀ D c, Stops V (D + cT7) →
  From V (V.on CA0 (D + cT7) c) 1910 → From V (V.on CV D 0 c) 820

/-- **T9a** (labels 1036 to 1092): side 0's prefix dropped. -/
def GT9a : Prop := ∀ V L need, Ok V L need → ∀ D c, From V (V.on HV D 0 c) 2186 → From V (V.on CC0 D c) 2072

/-- **T9b** (labels 1093 to 1165): the `values` dropped. -/
def GT9b : Prop := ∀ V L need, Ok V L need → ∀ D s c, From V (V.on HD D s c) 732 → From V (V.on HV D s c) 2186

/-- `CC1`'s label: 574 after cell 0 (T10), 859 after a later cell (T14). -/
def cc1Pc (c : Nat) : Nat := if c = 0 then 1148 else 1718

/-- **T11** (labels 574 to 598 or 859 to 880, then 881 to 894, 1088 to 1092): side 1's prefix dropped. -/
def GT11 : Prop := ∀ V L need, Ok V L need → ∀ D c,
  From V (V.on HV D 1 c) 2186 → From V (V.on CC1 D c) (cc1Pc c)

/-- **T12** (labels 410, 599 to 680): side 1 past cell 0, the address's buffer and `col(count, 0)`. -/
def GT12 : Prop := ∀ V L need, Ok V L need → ∀ D c, 0 < c → Stops V (D + cT12) →
  From V (V.on CM0 (D + cT12) c) 1362 → From V (V.on CV D 1 c) 820

/-- **T13a** (labels 681 to 737): the counter's first `+`. -/
def GT13a : Prop := ∀ V L need, Ok V L need → ∀ D c, Stops V (D + cT13a) →
  From V (V.on CM1 (D + cT13a) c) 1476 → From V (V.on CM0 D c) 1362

/-- **T13b** (labels 738 to 805): the right operand dropped, the counter's second `+`. -/
def GT13b : Prop := ∀ V L need, Ok V L need → ∀ D c, Stops V (D + cT13b) →
  From V (V.on CM2 (D + cT13b) c) 1612 → From V (V.on CM1 D c) 1476

/-- **T15** (labels 1166 to 1291): `KECCAK`'s flushes moved, its padding (`keccak_f` of the zero state). -/
def GT15 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cT15) →
  From V (V.on CP (D + cT15)) 2584 → From V (V.on CX D) 2332

/-- **T19** (labels 1564 to 1646): `store[0]`'s summands, the first added. -/
def GT19 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cT19) →
  From V (V.on CD0 (D + cT19) 1) 3294 → From V (V.on CS2 D) 3128

/-- **T20** (labels 1647 to 1755): the second and third summands added. -/
def GT20 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cT20) →
  From V (V.on CD0 (D + cT20) 3) 3512 → From V (V.on CD0 D 1) 3294

/-- **T21** (labels 1756 to 1863): the fourth and fifth summands added. -/
def GT21 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cT21) →
  From V (V.on CD0 (D + cT21) 5) 3728 → From V (V.on CD0 D 3) 3512

/-- **T22** (labels 1864 to 1936): `store[1]`'s summands, the first added. -/
def GT22 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cT22) →
  From V (V.on CD1 (D + cT22)) 3874 → From V (V.on CD0 D 5) 3728

/-- **T26** (labels 2200 to 2302): `store` dropped, `DEREF`'s padding. -/
def GT26 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cT26) →
  From V (V.on CD5 (D + cT26)) 4606 → From V (V.on CD2 D 0xf0 flushesDerefRust) 4400

/-- **T27** (labels 2303 to 2356): `next_pc`'s first `+`. -/
def GT27 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cT27) →
  From V (V.on CJ1 (D + cT27)) 4714 → From V (V.on CD5 D) 4606

/-- **T28** (labels 2357 to 2457): `next_pc` built, `next_fp`'s first `+`. -/
def GT28 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cT28) →
  From V (V.on CJ2 (D + cT28)) 4916 → From V (V.on CJ1 D) 4714

/-- **T32** (labels 2686 to 2819): the six tables into the result's buffer, its header at `sret`, the epilogue. -/
def GT32 : Prop := ∀ V L need, Ok V L need → ∀ D, From V (V.on CR D) 5640 → From V (V.on CJ5 D) 5372

/-- **The return** (label 2820): at a bound within `tablesP`, the `ret` to `Rets`. -/
def GRet : Prop := ∀ V L need, Ok V L need → ∀ D, D ≤ tablesP → From V (V.on CR D) 5640

/-! ## The goals over L2's and L3's callees, each with its charge `c` as a parameter -/

/-- **T1** (labels 0 to 59): the prologue, `col` twice, `state_derived`, the operands' buffer (`0x120` bytes),
`col(2, 0)`. Its charge: those allocations and `state_derived`'s peak. -/
def GT1 (c : Nat) : Prop := ∀ V L need, OkP V L need → Stops V c →
  From V (V.on C60 c) 120 → At V 0 V.R0 V.m0

/-- **T3** (labels 152 to 202): three `col`s, `bytecode`. -/
def GT3 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on C203 (D + c)) 406 → From V (V.on C152 D) 304

/-- **T6** (labels 369 to 409): the two `limb` calls (closure 3), the count; charge `c s c'` for cell `c'` of side
`s`. -/
def GT6 (c : Nat → Nat → Nat) : Prop := ∀ V L need, OkP V L need → ∀ D s c',
  Stops V (D + c s c') → From V (V.on CV (D + c s c') s c') 820 → From V (V.on HC D s c') 738

/-- **T8** (labels 955 to 1035): side 0's `memory`: `constant(GEN)` inlined, `counted`; charge `c c'` for cell
`c'`. -/
def GT8 (c : Nat → Nat) : Prop := ∀ V L need, OkP V L need → ∀ D c', Stops V (D + c c') →
  From V (V.on CC0 (D + c c') c') 2072 → From V (V.on CA0 D c') 1910

/-- **T10** (labels 410, 461 to 573): side 1's cell 0: `memory(prod(FP, O_OUT, 0), …)` inlined, `counted`. -/
def GT10 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on CC1 (D + c) 0) 1148 → From V (V.on CV D 1 0) 820

/-- **T14** (labels 806 to 858): side 1 past cell 0: `constant(GEN)` inlined, `counted`; charge `c c'` for cell
`c'`. -/
def GT14 (c : Nat → Nat) : Prop := ∀ V L need, OkP V L need → ∀ D c', Stops V (D + c c') →
  From V (V.on CC1 (D + c c') c') 1718 → From V (V.on CM2 D c') 1612

/-- **T16** (labels 1292 to 1385): the result's buffer, `XOR`'s and `MUL`'s tables (`flushes_arith` twice, their
paddings). -/
def GT16 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on CF (D + c)) 2772 → From V (V.on CP D) 2584

/-- **T17** (labels 1386 to 1429): `SET`'s `state_step`, the operands' buffer, three `col`s. -/
def GT17 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on CS1 (D + c)) 2860 → From V (V.on CF D) 2772

/-- **T18** (labels 1430 to 1563): `SET`'s two constants, `bytecode`, `memory_cols`, its padding. -/
def GT18 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on CS2 (D + c)) 3128 → From V (V.on CS1 D) 2860

/-- **T23** (labels 1937 to 2075): `store[1]`'s last summands, `store` built, `DEREF`'s `state_step`. -/
def GT23 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on CD2 (D + c) 0x538 dF0) 4152 → From V (V.on CD1 D) 3874

/-- **T24** (labels 2076 to 2147): `DEREF`'s operands, `bytecode`. -/
def GT24 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on CD2 (D + c) 0x538 dF1) 4296 → From V (V.on CD2 D 0x538 dF0) 4152

/-- **T25** (labels 2148 to 2199): `memory_cols`, `memory`, `memory_cols`; the flushes moved to `sp + 0xf0`. -/
def GT25 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on CD2 (D + c) 0xf0 flushesDerefRust) 4400 → From V (V.on CD2 D 0x538 dF1) 4296

/-- **T29** (labels 2458 to 2537): `next_fp` built, `state_derived`, `JUMP`'s operands' buffer, three `col`s. -/
def GT29 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on CJ3 (D + c)) 5076 → From V (V.on CJ2 D) 4916

/-- **T30** (labels 2538 to 2626): two constants, `bytecode`, the first `memory_cols`. -/
def GT30 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on CJ4 (D + c)) 5254 → From V (V.on CJ3 D) 5076

/-- **T31** (labels 2627 to 2685): the other two `memory_cols`, `JUMP`'s padding. -/
def GT31 (c : Nat) : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + c) →
  From V (V.on CJ5 (D + c)) 5372 → From V (V.on CJ4 D) 5254

/-! ## The composition -/

/-- **The charges of the parts over L2's and L3's callees**, the composition's parameters; `tablesCharges` gives the
values the parts are proved at. -/
structure Charges where
  c1 : Nat
  c3 : Nat
  c6 : Nat → Nat → Nat
  c8 : Nat → Nat
  c10 : Nat
  c14 : Nat → Nat
  c16 : Nat
  c17 : Nat
  c18 : Nat
  c23 : Nat
  c24 : Nat
  c25 : Nat
  c29 : Nat
  c30 : Nat
  c31 : Nat

/-- **Cell `c` of side `s`'s charge**: side 0 through T6, T7, T8; side 1's cell 0 through T6, T10; its later cells
through T6, T12, T13a, T13b, T14 (the drops and the step charge nothing). -/
def cellCharge (Q : Charges) (s c : Nat) : Nat :=
  if s = 0 then Q.c6 0 c + cT7 + Q.c8 c
  else if c = 0 then Q.c6 1 0 + Q.c10 else Q.c6 1 c + cT12 + cT13a + cT13b + Q.c14 c

/-- **The charges of side `s`'s last `n` cells.** -/
def cellsLeft (Q : Charges) (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cellCharge Q s (keccakCellsRust - (n + 1)) + cellsLeft Q s n

/-- **The charges after the loops** (T15 to T31). -/
def tailC (Q : Charges) : Nat :=
  cT15 + Q.c16 + Q.c17 + Q.c18 + cT19 + cT20 + cT21 + cT22 + Q.c23 + Q.c24 + Q.c25 + cT26 + cT27 + cT28 + Q.c29 +
    Q.c30 + Q.c31

/-- **The run's charge**: every part's, the loops over 2 sides of 13 cells. -/
def total (Q : Charges) : Nat :=
  Q.c1 + cT2 + Q.c3 + cellsLeft Q 0 keccakCellsRust + cellsLeft Q 1 keccakCellsRust + tailC Q

/-! ## The charges over L2's and L3's callees, at the frozen peaks

Each is what its part allocates inline (`alignSize`-charged, the inlined `col`, `prod` and `constant` as `colP`,
`prodP` and one 40-byte terms' buffer) and its callees' peaks at the arguments its cuts pin, in program order. -/

/-- Limb `k` (`0` or `1`) of cell `c` of side `s`, `lane(l).or(missing)` for the even (`odd = false`) or odd lanes:
`Closure3C`'s peak argument at T6's calls. -/
def limbLane (s c k : Nat) (odd : Bool) : Option Nat :=
  let x := kSide s
  let l := if k = 0 then (keccakCellLanesRust odd c).1 else (keccakCellLanesRust odd c).2
  (l.map (x.2.1 + ·)).or x.2.2.2

/-- `DEREF`'s flushes after its first `memory_cols`. -/
def dF2 : Flushes := FlushesRust.memoryCols dF1 (prodRust DerefCol.fp DerefCol.o1 0) DerefCol.cntPtr [DerefCol.ptr]

/-- `DEREF`'s flushes after `memory`. -/
def dF3 : Flushes := FlushesRust.memory dF2 (prodRust DerefCol.ptr DerefCol.o2 0) DerefCol.cntTarget dStore

/-- `JUMP`'s flushes after `bytecode`. -/
def jF1 : Flushes := FlushesRust.bytecode jF0 JumpCol.pc JumpCol.cntBc 4 jOps

/-- `JUMP`'s flushes after its second `memory_cols`. -/
def jF3 : Flushes := FlushesRust.memoryCols jF2 (prodRust JumpCol.fp JumpCol.oD 0) JumpCol.cntD [JumpCol.vPc]

/-- T1: `col` twice, `state_derived` on `Flushes::default()`, the operands' buffer, `col`. -/
def cT1 : Nat :=
  2 * colP + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length + alignSize 0x120 + colP

/-- T3: three `col`s, `bytecode` on `kf0`. -/
def cT3 : Nat := 3 * colP + bytecodeP kf0.push.length kf0.pull.length keccakCntBcRust opKeccakRust kOperands

/-- T6: closure 3 on cell `c` of side `s`'s two limbs. -/
def cT6 (s c : Nat) : Nat :=
  closure3P (limbLane s c 0 false) (limbLane s c 0 true) + closure3P (limbLane s c 1 false) (limbLane s c 1 true)

/-- T8: `constant(GEN)`'s terms' buffer, `col(count, 1)`, `counted` on cell `c` of side 0. -/
def cT8 (c : Nat) : Nat :=
  alignSize 40 + colP + countedP (kfCell 0 c).push.length (kfCell 0 c).pull.length [constantRust gen, kAddr 0 c]
    (kCounter 0 c) (kCount 0 c) (kLimbs 0 c)

/-- T10: `prod(FP, O_OUT, 0)`, `constant(GEN)`'s terms' buffer, `col(count, 1)`, `counted` on side 1's cell 0. -/
def cT10 : Nat :=
  prodP + alignSize 40 + colP + countedP (kfCell 1 0).push.length (kfCell 1 0).pull.length
    [constantRust gen, kAddr 1 0] (kCounter 1 0) (kCount 1 0) (kLimbs 1 0)

/-- T14: `constant(GEN)`'s terms' buffer, `counted` on cell `c` of side 1. -/
def cT14 (c : Nat) : Nat :=
  alignSize 40 + countedP (kfCell 1 c).push.length (kfCell 1 c).pull.length [constantRust gen, kAddr 1 c]
    (kCounter 1 c) (kCount 1 c) (kLimbs 1 c)

/-- T16: the result's buffer, `flushes_arith(XOR, false)`, its padding, `flushes_arith(MUL, true)`, its padding. -/
def cT16 : Nat := alignSize 0x1e0 + flushesArithP 0 false + alignSize 0xd0 + flushesArithP 1 true + alignSize 0xd0

/-- T17: `SET`'s `state_step` (`col` twice, `state_derived` on `Flushes::default()`), the operands' buffer, three
`col`s. -/
def cT17 : Nat :=
  2 * colP + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length + alignSize 0x78 + 3 * colP

/-- T18: two `constant(ZERO)`s' terms' buffers, `bytecode` on `sF0`, `prod`, `memory_cols` on `sF1`, the padding. -/
def cT18 : Nat :=
  2 * alignSize 40 + bytecodeP sF0.push.length sF0.pull.length SetCol.cntBc 2 sOps + prodP +
    memoryColsP sF1.push.length sF1.pull.length (prodRust SetCol.fp SetCol.o 0) SetCol.cnt SetCol.k + alignSize 0x70

/-- T23: `store[1]`'s second and third summands added, `DEREF`'s `state_step`. -/
def cT23 : Nat := asP 1 2 + asP 2 2 + 2 * colP + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length

/-- T24: `DEREF`'s operands' buffer, five `col`s, `bytecode` on `dF0`. -/
def cT24 : Nat := alignSize 0x78 + 5 * colP + bytecodeP dF0.push.length dF0.pull.length DerefCol.cntBc 3 dOps

/-- T25: three `prod`s, `memory_cols` on `dF1`, `memory` on `dF2`, `memory_cols` on `dF3`. -/
def cT25 : Nat :=
  3 * prodP + memoryColsP dF1.push.length dF1.pull.length (prodRust DerefCol.fp DerefCol.o1 0) DerefCol.cntPtr
      [DerefCol.ptr] +
    memoryP dF2.push.length dF2.pull.length (prodRust DerefCol.ptr DerefCol.o2 0) DerefCol.cntTarget dStore +
    memoryColsP dF3.push.length dF3.pull.length (prodRust DerefCol.fp DerefCol.o3 0) DerefCol.cntLocal DerefCol.v3

/-- T29: `col(FP, 0)` added to the two-term sum, `state_derived` on `Flushes::default()`, the operands' buffer,
three `col`s. -/
def cT29 : Nat :=
  colP + asP 2 1 + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length + alignSize 0x78 + 3 * colP

/-- T30: two `constant(ZERO)`s' terms' buffers, `bytecode` on `jF0`, `prod`, `memory_cols` on `jF1`. -/
def cT30 : Nat :=
  2 * alignSize 40 + bytecodeP jF0.push.length jF0.pull.length JumpCol.cntBc 4 jOps + prodP +
    memoryColsP jF1.push.length jF1.pull.length (prodRust JumpCol.fp JumpCol.oC 0) JumpCol.cntC [JumpCol.vCond]

/-- T31: two `prod`s, `memory_cols` on `jF2` and on `jF3`, the padding. -/
def cT31 : Nat :=
  2 * prodP + memoryColsP jF2.push.length jF2.pull.length (prodRust JumpCol.fp JumpCol.oD 0) JumpCol.cntD
      [JumpCol.vPc] +
    memoryColsP jF3.push.length jF3.pull.length (prodRust JumpCol.fp JumpCol.oF 0) JumpCol.cntF [JumpCol.vFp] +
    alignSize 0xe0

/-- **The charges the parts over L2's and L3's callees are proved at.** -/
def tablesCharges : Charges :=
  ⟨cT1, cT3, cT6, cT8, cT10, cT14, cT16, cT17, cT18, cT23, cT24, cT25, cT29, cT30, cT31⟩

/-- **`tables` meets `TablesC`** from its parts' goals, its callees (L2's and L3's included), the run's fixed
facts at every entry, and the charges' sum within `tablesP`. -/
def TotalOfPartsGoal (Q : Charges) : Prop :=
  ∀ (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) (L : Link), Callees env p L need →
    CalleesL env p L need →
    (∀ ret top R0 m0 live τ, HoldsTH.pre env need
      (fun regs m => TablesPre live [] τ regs m ∧ HeapPre env.alloc live [] τ m) ret top R0 m0 →
      Fx env p i L need (top + 0xfffffffffffffa00#64) m0 R0 live τ) →
    GT1 Q.c1 → GT2 → GT3 Q.c3 → GT4 → GT5 → GT6 Q.c6 → GT7 → GT8 Q.c8 → GT9a → GT9b →
    GT10 Q.c10 → GT11 → GT12 → GT13a → GT13b → GT14 Q.c14 → GStep → GT15 → GT16 Q.c16 →
    GT17 Q.c17 → GT18 Q.c18 → GT19 → GT20 → GT21 → GT22 → GT23 Q.c23 → GT24 Q.c24 →
    GT25 Q.c25 → GT26 → GT27 → GT28 → GT29 Q.c29 → GT30 Q.c30 → GT31 Q.c31 → GT32 → GRet →
    total Q ≤ tablesP → TablesC env p i need

/-- **`TablesC` from the parts**: the composition backwards from the return, the cell loop by the cells left on
each side; each part's stop within `tablesP`, since the charges left from its cut sum to at most `tablesP` minus
its bound. -/
theorem total_of_parts (Q : Charges) : TotalOfPartsGoal Q := by
  intro env p i need L hC hL2 hfx g1 g2 g3 g4 g5 g6 g7 g8 g9a g9b g10 g11 g12 g13a g13b g14 gS g15 g16 g17 g18
    g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 g31 g32 gR htot live own τ Qc ret top rest regs m hpre hstop hk
  have hown : own = [] := hpre.1.2.2.2.1.1.1
  subst hown
  let V : Ent := ⟨env, p, i, Qc, ret, top, rest, regs, m, live, τ⟩
  have O : Ok V L need := ⟨hfx ret top regs m live τ hpre, hC, hpre, hk⟩
  have O' : OkP V L need := ⟨O, hL2⟩
  have st : ∀ P, P ≤ tablesP → Stops V P := fun P hP fr st r' m' h ha =>
    hstop fr st r' m' ⟨h.1, fun hR : τ + tablesP + minSize ≤ env.alloc.top =>
      h.2 (show τ + P + minSize ≤ env.alloc.top by omega)⟩ ha
  -- after the loops, backwards from the return
  have k31 : ∀ D, D + Q.c31 ≤ tablesP → From V (V.on CJ4 D) 5254 := fun D h =>
    g31 V L need O' D (st _ h) (g32 V L need O _ (gR V L need O _ h))
  have k30 : ∀ D, D + Q.c30 + Q.c31 ≤ tablesP → From V (V.on CJ3 D) 5076 := fun D h =>
    g30 V L need O' D (st _ (by omega)) (k31 _ h)
  have k29 : ∀ D, D + Q.c29 + Q.c30 + Q.c31 ≤ tablesP → From V (V.on CJ2 D) 4916 := fun D h =>
    g29 V L need O' D (st _ (by omega)) (k30 _ h)
  have k28 : ∀ D, D + cT28 + Q.c29 + Q.c30 + Q.c31 ≤ tablesP → From V (V.on CJ1 D) 4714 := fun D h =>
    g28 V L need O D (st _ (by omega)) (k29 _ h)
  have k27 : ∀ D, D + cT27 + cT28 + Q.c29 + Q.c30 + Q.c31 ≤ tablesP → From V (V.on CD5 D) 4606 := fun D h =>
    g27 V L need O D (st _ (by omega)) (k28 _ h)
  have k26 : ∀ D, D + cT26 + cT27 + cT28 + Q.c29 + Q.c30 + Q.c31 ≤ tablesP →
      From V (V.on CD2 D 0xf0 flushesDerefRust) 4400 := fun D h =>
    g26 V L need O D (st _ (by omega)) (k27 _ h)
  have k25 : ∀ D, D + Q.c25 + cT26 + cT27 + cT28 + Q.c29 + Q.c30 + Q.c31 ≤ tablesP →
      From V (V.on CD2 D 0x538 dF1) 4296 := fun D h =>
    g25 V L need O' D (st _ (by omega)) (k26 _ h)
  have k24 : ∀ D, D + Q.c24 + Q.c25 + cT26 + cT27 + cT28 + Q.c29 + Q.c30 + Q.c31 ≤ tablesP →
      From V (V.on CD2 D 0x538 dF0) 4152 := fun D h =>
    g24 V L need O' D (st _ (by omega)) (k25 _ h)
  have k23 : ∀ D, D + Q.c23 + Q.c24 + Q.c25 + cT26 + cT27 + cT28 + Q.c29 + Q.c30 + Q.c31 ≤ tablesP →
      From V (V.on CD1 D) 3874 := fun D h =>
    g23 V L need O' D (st _ (by omega)) (k24 _ h)
  have k22 : ∀ D, D + cT22 + Q.c23 + Q.c24 + Q.c25 + cT26 + cT27 + cT28 + Q.c29 + Q.c30 + Q.c31 ≤ tablesP →
      From V (V.on CD0 D 5) 3728 := fun D h =>
    g22 V L need O D (st _ (by omega)) (k23 _ h)
  have k21 : ∀ D, D + cT21 + cT22 + Q.c23 + Q.c24 + Q.c25 + cT26 + cT27 + cT28 + Q.c29 + Q.c30 + Q.c31 ≤
      tablesP → From V (V.on CD0 D 3) 3512 := fun D h =>
    g21 V L need O D (st _ (by omega)) (k22 _ h)
  have k20 : ∀ D, D + cT20 + cT21 + cT22 + Q.c23 + Q.c24 + Q.c25 + cT26 + cT27 + cT28 + Q.c29 + Q.c30 + Q.c31 ≤
      tablesP → From V (V.on CD0 D 1) 3294 := fun D h =>
    g20 V L need O D (st _ (by omega)) (k21 _ h)
  have k19 : ∀ D, D + cT19 + cT20 + cT21 + cT22 + Q.c23 + Q.c24 + Q.c25 + cT26 + cT27 + cT28 + Q.c29 + Q.c30 +
      Q.c31 ≤ tablesP → From V (V.on CS2 D) 3128 := fun D h =>
    g19 V L need O D (st _ (by omega)) (k20 _ h)
  have k18 : ∀ D, D + Q.c18 + cT19 + cT20 + cT21 + cT22 + Q.c23 + Q.c24 + Q.c25 + cT26 + cT27 + cT28 + Q.c29 +
      Q.c30 + Q.c31 ≤ tablesP → From V (V.on CS1 D) 2860 := fun D h =>
    g18 V L need O' D (st _ (by omega)) (k19 _ h)
  have k17 : ∀ D, D + Q.c17 + Q.c18 + cT19 + cT20 + cT21 + cT22 + Q.c23 + Q.c24 + Q.c25 + cT26 + cT27 + cT28 +
      Q.c29 + Q.c30 + Q.c31 ≤ tablesP → From V (V.on CF D) 2772 := fun D h =>
    g17 V L need O' D (st _ (by omega)) (k18 _ h)
  have k16 : ∀ D, D + Q.c16 + Q.c17 + Q.c18 + cT19 + cT20 + cT21 + cT22 + Q.c23 + Q.c24 + Q.c25 + cT26 + cT27 +
      cT28 + Q.c29 + Q.c30 + Q.c31 ≤ tablesP → From V (V.on CP D) 2584 := fun D h =>
    g16 V L need O' D (st _ (by omega)) (k17 _ h)
  have kX : ∀ D, D + tailC Q ≤ tablesP → From V (V.on CX D) 2332 := fun D h => by
    unfold tailC at h
    exact g15 V L need O D (st _ (by omega)) (k16 _ (by omega))
  -- side 1, by the cells left
  have kC1 : ∀ k c D, keccakCellsRust - c = k → D + cellsLeft Q 1 k + tailC Q ≤ tablesP →
      From V (V.on HC D 1 c) 738 := by
    intro k
    induction k with
    | zero => intro c D hk _ r M g lv h; exact absurd h.2.1 (by omega)
    | succ k ih =>
      intro c D hk hb
      have hl : cellsLeft Q 1 (k + 1) = cellCharge Q 1 c + cellsLeft Q 1 k := by
        rw [cellsLeft, show keccakCellsRust - (k + 1) = c by omega]
      have kD : From V (V.on HD (D + cellCharge Q 1 c) 1 c) 732 := gS V L need O _ 1 c
        (fun _ => ih (c + 1) _ (by omega) (by omega)) (fun _ h => absurd h (by decide))
        (fun h1 _ => by
          obtain rfl : k = 0 := by omega
          have h0 : cellsLeft Q 1 0 = 0 := rfl
          exact kX _ (by omega))
      by_cases hc0 : c = 0
      · subst hc0
        have e : cellCharge Q 1 0 = Q.c6 1 0 + Q.c10 := by simp [cellCharge]
        rw [e, ← Nat.add_assoc] at kD
        exact g6 V L need O' D 1 0 (st _ (by omega)) (g10 V L need O' _ (st _ (by omega))
          (g11 V L need O _ 0 (g9b V L need O _ 1 0 kD)))
      · have e : cellCharge Q 1 c = Q.c6 1 c + cT12 + cT13a + cT13b + Q.c14 c := by simp [cellCharge, hc0]
        rw [e] at kD hl
        simp only [← Nat.add_assoc] at kD
        have k11 := g11 V L need O _ c (g9b V L need O _ 1 c kD)
        rw [show cc1Pc c = 1718 by simp [cc1Pc, hc0]] at k11
        exact g6 V L need O' D 1 c (st _ (by omega)) (g12 V L need O _ c (by omega) (st _ (by omega))
          (g13a V L need O _ c (st _ (by omega)) (g13b V L need O _ c (st _ (by omega))
            (g14 V L need O' _ c (st _ (by omega)) k11))))
  -- side 0, by the cells left, then side 1
  have kC0 : ∀ k c D, keccakCellsRust - c = k →
      D + cellsLeft Q 0 k + cellsLeft Q 1 keccakCellsRust + tailC Q ≤ tablesP → From V (V.on HC D 0 c) 738 := by
    intro k
    induction k with
    | zero => intro c D hk _ r M g lv h; exact absurd h.2.1 (by omega)
    | succ k ih =>
      intro c D hk hb
      have hl : cellsLeft Q 0 (k + 1) = cellCharge Q 0 c + cellsLeft Q 0 k := by
        rw [cellsLeft, show keccakCellsRust - (k + 1) = c by omega]
      have kD : From V (V.on HD (D + cellCharge Q 0 c) 0 c) 732 := gS V L need O _ 0 c
        (fun _ => ih (c + 1) _ (by omega) (by omega))
        (fun h1 _ => by
          obtain rfl : k = 0 := by omega
          have h0 : cellsLeft Q 0 0 = 0 := rfl
          exact g5 V L need O _ 1 (kC1 _ 0 _ (Nat.sub_zero _) (by omega)))
        (fun _ h => absurd h (by decide))
      have e : cellCharge Q 0 c = Q.c6 0 c + cT7 + Q.c8 c := by simp [cellCharge]
      rw [e] at kD hl
      simp only [← Nat.add_assoc] at kD
      exact g6 V L need O' D 0 c (st _ (by omega)) (g7 V L need O _ c (st _ (by omega))
        (g8 V L need O' _ c (st _ (by omega)) (g9a V L need O _ c (g9b V L need O _ 0 c kD))))
  -- before the loops
  unfold total at htot
  exact g1 V L need O' (st _ (by omega)) (g2 V L need O _ (st _ (by omega)) (g3 V L need O' _ (st _ (by omega))
    (g4 V L need O _ (g5 V L need O _ 0 (kC0 _ 0 _ (Nat.sub_zero _) (by omega))))))

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.total_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.total_of_parts
