/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.Parts

  **The parts of `flushes_arith`'s proof as statements** (C1's discipline: each a `def G… : Prop`, proved later as a
  theorem of that type), between the cuts of `Cut.lean`, and **`TotalOfPartsGoal`**: `FlushesArithC` from them. Each
  goal is in the continuation form of `Tables/Parts.lean`: from its cut, given that the cut it reaches is total, its
  own label is total. Label `N` of the template is instruction `2 N` of its body (`At V (2 N)`).

  **The `D` discipline** (`Tables/Parts.lean`'s). Every cut takes `D`, the bound on the new blocks' ends and on the
  allocator's top above `τ`. A part that allocates, from its cut at `D`, reaches its next cut at `D + c`, its charge
  `c` a closed `Nat`: its inlined allocations' `alignSize`s and its callees' peaks at the shapes its cut pins (the
  lengths of the `Flushes`, the terms and degrees of each `Form`, and the capacities the cuts pin: `4` for a sum
  `add_scaled` regrew from an empty `Form`). Its stops (an inlined allocation's failure, to `halt` at label 882; a
  callee's `HeapStop`) go to `Stops V (D + c)`. `budget` shows the charges of either arm's path within
  `flushesArithP opcode multiply`, the contract's peak and drift, so the composition turns each part's stop into the
  contract's `HeapStop`.

  **Callees.** `Ok` bundles L1's `col`, `prod`, `add_scaled`, F1's `E::pow`, the allocator and `halt` (`Callees`), and
  the entry; `OkP` adds L2's `state_derived`, `bytecode`, `memory_cols` and `memory` (`CalleesL`). The parts F1, F2
  and the tail call L2's contracts; the arms call only `Callees`.

  ## Main definitions

  * `Ent`, `Ent.on`, `Ent.op`, `Ent.mul`, `Ent.P`, `At`, `From`, `Stops`, `Rets`, `Callees`, `Ok`, `CalleesL`, `OkP`
  * the charges `cF1`, `cF2`, `cM0`, `cM`, `cA`, `cT`, `armC`
  * the goals `GF1`, `GF2`, `GM1` to `GM5`, `GA1`, `GA2`, `GT`, `GRet`
  * `TotalOfPartsGoal`

  ## Main results

  * `budget`: either path's charges within `flushesArithP`
  * `total_of_parts`: `TotalOfPartsGoal`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.Cut
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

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

/-- The frame's base, `top - 0x1a0`. -/
def Ent.sp (V : Ent) : Word := V.top + 0xfffffffffffffe60#64

/-- The opcode argument (`a1` at entry). -/
abbrev Ent.op (V : Ent) : Nat := (V.R0 .x11).toNat

/-- The `multiply` argument (`a2` at entry, true where not zero). -/
abbrev Ent.mul (V : Ent) : Bool := decide (V.R0 .x12 ≠ 0#64)

/-- The contract's peak and drift at the entry's arguments. -/
abbrev Ent.P (V : Ent) : Nat := flushesArithP V.op V.mul

/-- A cut of `Cut.lean` at `V`'s entry: its arguments up to `τ` given, `D` next. -/
abbrev Ent.on {α : Type} (V : Ent)
    (C : EnvH → Word → (Reg → Word) → MachineState → List Hole → Nat → α) : α :=
  C V.env V.sp V.R0 V.m0 V.live V.τ

/-- **The state at instruction `pc` of `flushes_arith`**, with registers `r` and memory `M`. -/
abbrev At (V : Ent) (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨⟨V.i, pc, V.ret, V.top⟩ :: V.rest, r, M⟩

/-- **Every state at the cut `C` is total from `pc`.** -/
def From (V : Ent) (C : (Reg → Word) → MachineState → LHeap → List Hole → Prop) (pc : Nat) : Prop :=
  ∀ r M g lv, C r M g lv → At V pc r M

/-- **A part's stop**: `a0 = 2` without `Room` for `P` above `τ`. -/
def Stops (V : Ent) (P : Nat) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ ¬ Room V.env.alloc V.τ P →
    rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `FlushesArithC` gives: `FlushesArithPost` under `HeapPost` at `flushesArithP` of
the entry's arguments, the frame `HeapW` with the result's slot as `Out`. -/
def Rets (V : Ent) : Prop :=
  ∀ r' m', HoldsTH.post V.env
      (fun regs m r' m' => HeapPost V.env.alloc V.live [] V.τ
        (flushesArithP (regs .x11).toNat (decide (regs .x12 ≠ 0#64))) (FlushesArithPost V.live [] V.τ regs m r' m') m')
      (HeapW V.env V.live [] FlushesOut) V.ret V.top V.R0 V.m0 r' m' →
    rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨V.rest, r', m'⟩

/-- **The frozen callees' contracts**, each at a stack need that fits below the frame (`0x1a0` bytes) within
`need`: L1's `col`, `prod`, `add_scaled`, F1's `E::pow`, the allocator and `halt`. -/
structure Callees (env : EnvH) (p : Lprog (Op Reg) Reg) (L : Link) (need : Nat) : Prop where
  col : ∃ n, ColC env p L.col.idx n ∧ 0x1a0 + n ≤ need
  prod : ∃ n, ProdC env p L.prod.idx n ∧ 0x1a0 + n ≤ need
  addScaled : ∃ n, AddScaledC env p L.addScaled.idx n ∧ 0x1a0 + n ≤ need
  pow : ∃ n, EPowC env p L.pow.idx n ∧ 0x1a0 + n ≤ need
  aff : AffSpecT env p L.allocateFirstFit.idx
  dealloc : ∃ n, DeallocSpecTC env p L.deallocate.idx n ∧ 0x1a0 + n ≤ need
  halt : HaltH env p L.halt.idx

/-- **What every part may use**: the run's fixed facts (`Fx`), the frozen callees, the entry's `HoldsTH`
precondition (the return address, the static data) and the return continuation. -/
structure Ok (V : Ent) (L : Link) (need : Nat) : Prop where
  fx : Fx V.env V.p V.i L need V.sp V.m0 V.R0 V.live V.τ
  callees : Callees V.env V.p L need
  pre : HoldsTH.pre V.env need
    (fun regs m => FlushesArithPre V.live [] V.τ regs m ∧ HeapPre V.env.alloc V.live [] V.τ m) V.ret V.top V.R0 V.m0
  hk : Rets V

/-- **L2's frozen contracts** `flushes_arith` calls (`Layout/Flushes/Defs.lean`), each at a stack need that fits
below the frame within `need`: `Flushes::state_derived`, `bytecode`, `memory_cols`, `memory`. -/
structure CalleesL (env : EnvH) (p : Lprog (Op Reg) Reg) (L : Link) (need : Nat) : Prop where
  stateDerived : ∃ n, StateDerivedC env p L.stateDerived.idx n ∧ 0x1a0 + n ≤ need
  bytecode : ∃ n, BytecodeFC env p L.bytecode.idx n ∧ 0x1a0 + n ≤ need
  memoryCols : ∃ n, MemoryColsC env p L.memoryCols.idx n ∧ 0x1a0 + n ≤ need
  memory : ∃ n, MemoryC env p L.memory.idx n ∧ 0x1a0 + n ≤ need

/-- **What a part over an L2 callee may use**: `Ok` and L2's contracts. -/
structure OkP (V : Ent) (L : Link) (need : Nat) : Prop extends Ok V L need where
  l2 : CalleesL V.env V.p L need

/-! ## The charges, in program order -/

/-- F1: `col` twice, `state_derived` on `Flushes::default()`, the operands' buffer, three `col`s. -/
def cF1 : Nat := 2 * colP + stateDerivedP 0 0 + alignSize (GenF.Layouts.Form.byteSize * 5) + 3 * colP

/-- F2: two `constant(ZERO)`s' terms' buffers, `bytecode` on `aF0`, `prod` and `memory_cols` on `aF1`, `prod` and
`memory_cols` on `aF2`. -/
def cF2 (op : Nat) : Nat :=
  2 * alignSize GenF.Layouts.VecUsizeE.byteSize + bytecodeP 1 1 ArithCol.cntBc op arithOperands + prodP +
    memoryColsP 2 2 (prodRust ArithCol.fp ArithCol.oA 0) ArithCol.cntA ArithCol.va + prodP +
    memoryColsP 3 3 (prodRust ArithCol.fp ArithCol.oB 0) ArithCol.cntB ArithCol.vb

/-- M1, M3: a product inlined (its monomial and one-term buffer) and added to an empty sum (capacity `0`): the
regrowth to `4` terms and the monomial's clone. -/
def cM0 : Nat := prodP + alignSize (GenF.Layouts.VecUsizeE.byteSize * 4) + bufCost 8 2

/-- M2, M4, M5: a product inlined and added to a sum of capacity `4` with fewer terms: no regrowth, the clone. -/
def cM : Nat := prodP + bufCost 8 2

/-- A1, A2: `col(VA[i], 0)`, `col(VB[i], 0)` and the sum: at most one regrowth (from capacity `1`, the least the
first `col`'s one term allows) and the second monomial's clone. -/
def cA : Nat := 2 * colP + alignSize (GenF.Layouts.VecUsizeE.byteSize * 4) + bufCost 8 1

/-- The tail: `prod(FP, O_C, 0)`, `memory` on `aF3` with `result`. -/
def cT (mul : Bool) : Nat :=
  prodP + memoryP 4 4 (prodRust ArithCol.fp ArithCol.oC 0) ArithCol.cntC (arithResult mul)

/-- `result`'s charges: the five products, or the two lanes' sums. -/
def armC : Bool → Nat
  | true => cM0 + cM + cM0 + cM + cM
  | false => cA + cA

/-- **The charges of either path are within the contract's peak.** -/
theorem budget (op : Nat) (mul : Bool) : cF1 + cF2 op + armC mul + cT mul ≤ flushesArithP op mul := by
  cases mul <;> simp only [cF1, cF2, armC, cM0, cM, cA, cT, flushesArithP, arithResultP, Bool.false_eq_true,
    ite_true, ite_false] <;> omega

/-! ## The goals (labels in the docstrings; `pc = 2 label`) -/

/-- **F1** (labels 0 to 69): the prologue, `state_step`, the operands' buffer, three `col`s. -/
def GF1 : Prop := ∀ V L need, OkP V L need → Stops V cF1 →
  From V (V.on C70 cF1) 140 → At V 0 V.R0 V.m0

/-- **F2** (labels 70 to 170): two `constant(ZERO)`s, the operands into their buffer, `bytecode`, two `memory_cols`
with their addresses. -/
def GF2 : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + cF2 V.op) →
  From V (V.on C171 (D + cF2 V.op)) 342 → From V (V.on C70 D) 140

/-- **M1** (labels 171 to 248, 389 to 401): multiplying; `prod(VA[0], VB[0], 0)` inlined, added to the empty sum,
dropped. -/
def GM1 : Prop := ∀ V L need, Ok V L need → V.R0 .x12 ≠ 0#64 → ∀ D, Stops V (D + cM0) →
  From V (V.on C402 (D + cM0)) 804 → From V (V.on C171 D) 342

/-- **M2** (labels 402 to 489): `prod(VA[1], VB[1], 0)` added to lane 0, dropped. -/
def GM2 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cM) →
  From V (V.on C490 (D + cM)) 980 → From V (V.on C402 D) 804

/-- **M3** (labels 490 to 579): lane 1's `prod(VA[0], VB[1], 0)` added to the empty sum, dropped. -/
def GM3 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cM0) →
  From V (V.on C580 (D + cM0)) 1160 → From V (V.on C490 D) 980

/-- **M4** (labels 580 to 667): `prod(VA[1], VB[0], 0)` added to lane 1, dropped. -/
def GM4 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cM) →
  From V (V.on C668 (D + cM)) 1336 → From V (V.on C580 D) 1160

/-- **M5** (labels 668 to 771): `prod(VA[1], VB[1], 1)` (with `E::pow`) added to lane 1, dropped; `result` at
`sp + 0xf0`. -/
def GM5 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cM) →
  From V (V.on J772 (D + cM)) 1544 → From V (V.on C668 D) 1336

/-- **A1** (labels 171, 172, 249 to 299): adding; lane 0's `col(VA[0], 0) + col(VB[0], 0)`. -/
def GA1 : Prop := ∀ V L need, Ok V L need → V.R0 .x12 = 0#64 → ∀ D, Stops V (D + cA) →
  From V (V.on C300 (D + cA)) 600 → From V (V.on C171 D) 342

/-- **A2** (labels 300 to 388): lane 1's sum; `result` at `sp + 0xf0`. -/
def GA2 : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cA) →
  From V (V.on J772 (D + cA)) 1544 → From V (V.on C300 D) 600

/-- **The tail** (labels 772 to 879): `prod(FP, O_C, 0)`, `memory`, the `Flushes` moved to `sret`, `result` dropped,
the epilogue. -/
def GT : Prop := ∀ V L need, OkP V L need → ∀ D, Stops V (D + cT V.mul) →
  From V (V.on CR (D + cT V.mul)) 1760 → From V (V.on J772 D) 1544

/-- **The return** (label 880): at a bound within the contract's peak, the `ret` to `Rets`. -/
def GRet : Prop := ∀ V L need, Ok V L need → ∀ D, D ≤ V.P → From V (V.on CR D) 1760

/-! ## The composition -/

/-- **`flushes_arith` meets `FlushesArithC`** from its parts' goals, its callees (L2's included) and the run's fixed
facts at every entry. -/
def TotalOfPartsGoal : Prop :=
  ∀ (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) (L : Link), Callees env p L need →
    CalleesL env p L need →
    (∀ ret top R0 m0 live τ, HoldsTH.pre env need
      (fun regs m => FlushesArithPre live [] τ regs m ∧ HeapPre env.alloc live [] τ m) ret top R0 m0 →
      Fx env p i L need (top + 0xfffffffffffffe60#64) m0 R0 live τ) →
    GF1 → GF2 → GM1 → GM2 → GM3 → GM4 → GM5 → GA1 → GA2 → GT → GRet → FlushesArithC env p i need

/-- **`FlushesArithC` from the parts**: the composition backwards from the return, by cases on `multiply`; each
part's stop within the contract's peak by `budget`. -/
theorem total_of_parts : TotalOfPartsGoal := by
  intro env p i need L hC hL2 hfx g1 g2 gm1 gm2 gm3 gm4 gm5 ga1 ga2 gT gR live own τ Qc ret top rest regs m hpre
    hstop hk
  have hown : own = [] := hpre.1.2.2.2.1.1.1
  subst hown
  let V : Ent := ⟨env, p, i, Qc, ret, top, rest, regs, m, live, τ⟩
  have O : Ok V L need := ⟨hfx ret top regs m live τ hpre, hC, hpre, hk⟩
  have O' : OkP V L need := ⟨O, hL2⟩
  have st : ∀ P, P ≤ V.P → Stops V P := fun P hP fr st r' m' h ha =>
    hstop fr st r' m' ⟨h.1, fun hR : τ + V.P + minSize ≤ env.alloc.top =>
      h.2 (show τ + P + minSize ≤ env.alloc.top by omega)⟩ ha
  have hb : cF1 + cF2 V.op + armC V.mul + cT V.mul ≤ V.P := budget V.op V.mul
  have kJ : ∀ D, D + cT V.mul ≤ V.P → From V (V.on J772 D) 1544 := fun D h =>
    gT V L need O' D (st _ h) (gR V L need O _ h)
  have k171 : ∀ D, D + armC V.mul + cT V.mul ≤ V.P → From V (V.on C171 D) 342 := by
    intro D h
    by_cases hm : regs .x12 = 0#64
    · have e : V.mul = false := by simp [V, hm]
      rw [e] at h kJ
      simp only [armC] at h
      exact ga1 V L need O hm D (st _ (by omega)) (ga2 V L need O _ (st _ (by omega)) (kJ _ (by omega)))
    · have e : V.mul = true := by simp [V, hm]
      rw [e] at h kJ
      simp only [armC] at h
      exact gm1 V L need O hm D (st _ (by omega)) (gm2 V L need O _ (st _ (by omega))
        (gm3 V L need O _ (st _ (by omega)) (gm4 V L need O _ (st _ (by omega))
          (gm5 V L need O _ (st _ (by omega)) (kJ _ (by omega))))))
  exact g1 V L need O' (st _ (by omega)) (g2 V L need O' _ (st _ (by omega)) (k171 _ (by omega)))

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.budget

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.total_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.total_of_parts
