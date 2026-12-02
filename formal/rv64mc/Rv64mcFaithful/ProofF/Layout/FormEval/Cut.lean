/-
  Rv64mcFaithful.ProofF.Layout.FormEval.Cut

  **The cut predicates of `Form::evaluate`** (`campaign/faithful/maps/form_evaluate.md`): the Model's partial values
  the loops carry, their steps, and the states at the term loop's head (label 69, `HT`), the monomial loop's head
  (label 82, `HM`), the term's tail (label 61, `H61`) and the epilogue (label 812, `HX`), over the frame's constants
  (`Consts`) and the memory kept outside the stack (`Fr`). `MulBlock` states the product's obligation (labels 85 to
  810): the value's limbs times a column element's, `Model.eMul`'s, the spill slots its only writes.

  ## Main definitions

  * `colF`, `accK`, `tvJ`, `GoodK`: the Model's partial sum, partial term value and the indices checked so far
  * `Consts`, `Saves`, `Fr`, `Rd`, `MonoAt`, `ColAt`, `HT`, `HM`, `H61`, `HX`, `MulBlock`

  ## Main results

  * `accK_zero`, `accK_succ`, `accK_len`, `tvJ_zero`, `tvJ_succ`, `tvJ_len`, `good_zero`, `good_succ`,
    `notFail_of_good`, `fail_of_bad`, `colF_eq`
-/

import Rv64mcFaithful.ProofF.Layout.FormEval.Defs

namespace Rv64mc.ProofF.Layout.FormEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Model

/-! ## The Model's partial values -/

/-- The column as the Model reads it: `column.getD · 0`. -/
def colF (cols : List E) : ℕ → E := (cols.getD · 0)

/-- **The sum of the first `k` terms' values.** -/
def accK (f : Form) (cols : List E) (k : ℕ) : E :=
  ((f.terms.take k).map (termValue (colF cols))).foldl (· + ·) 0

/-- **A term's value after its first `j` factors.** -/
def tvJ (cols : List E) (t : List ℕ × E) (j : ℕ) : E := termValue (colF cols) (t.1.take j, t.2)

/-- **The indices of the first `k` terms are inside the column.** -/
def GoodK (f : Form) (cols : List E) (k : ℕ) : Prop :=
  ∀ k' (h : k' < f.terms.length), k' < k → ∀ i ∈ f.terms[k'].1, i < cols.length

theorem accK_zero (f : Form) (cols : List E) : accK f cols 0 = 0 := rfl

theorem accK_succ {f : Form} {cols : List E} {k : ℕ} (hk : k < f.terms.length) :
    accK f cols (k + 1) = accK f cols k + termValue (colF cols) f.terms[k] := by
  unfold accK
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.foldl_append]
  rfl

theorem accK_len (f : Form) (cols : List E) : accK f cols f.terms.length = formEvaluateRust f cols := by
  unfold accK formEvaluateRust colF; rw [List.take_length]

theorem tvJ_zero (cols : List E) (t : List ℕ × E) : tvJ cols t 0 = t.2 := rfl

theorem tvJ_succ {cols : List E} {t : List ℕ × E} {j : ℕ} (hj : j < t.1.length) :
    tvJ cols t (j + 1) = tvJ cols t j * colF cols t.1[j] := by
  unfold tvJ termValue
  rw [List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

theorem tvJ_len (cols : List E) (t : List ℕ × E) : tvJ cols t t.1.length = termValue (colF cols) t := by
  unfold tvJ; rw [List.take_length]

theorem good_zero (f : Form) (cols : List E) : GoodK f cols 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem good_succ {f : Form} {cols : List E} {k : ℕ} (hk : k < f.terms.length) (h : GoodK f cols k)
    (ht : ∀ j (hj : j < f.terms[k].1.length), f.terms[k].1[j] < cols.length) : GoodK f cols (k + 1) := by
  intro k' hk' hlt i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h' | rfl
  · exact h k' hk' h' i hi
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    exact ht j hj

theorem notFail_of_good {f : Form} {cols : List E} (h : GoodK f cols f.terms.length) : ¬ FormFail f cols := by
  rintro ⟨t, ht, i, hi, hle⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
  have := h k hk hk i hi
  omega

theorem fail_of_bad {f : Form} {cols : List E} {k j : ℕ} (hk : k < f.terms.length)
    (hj : j < f.terms[k].1.length) (hi : cols.length ≤ f.terms[k].1[j]) : FormFail f cols :=
  ⟨_, List.getElem_mem hk, _, List.getElem_mem hj, hi⟩

theorem colF_eq {cols : List E} {i : ℕ} (h : i < cols.length) : colF cols i = cols[i] := by
  unfold colF; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-! ## The states at the cuts -/

/-- **The frame's constants after the prologue** (`sp = top - 0x150`): the thirteen saves of the entry's `regs`, the
column's pointer and length, the terms' pointer `ptrT` and length `nT`, the class masks and the reversal masks. -/
def Consts (top : Word) (regs : Reg → Word) (ptrT nT : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = regs .x1 ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
  M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
  M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
  M.getMem (top + 18446744073709551560#64) = regs .x21 ∧ M.getMem (top + 18446744073709551552#64) = regs .x22 ∧
  M.getMem (top + 18446744073709551544#64) = regs .x23 ∧ M.getMem (top + 18446744073709551536#64) = regs .x24 ∧
  M.getMem (top + 18446744073709551528#64) = regs .x25 ∧ M.getMem (top + 18446744073709551520#64) = regs .x26 ∧
  M.getMem (top + 18446744073709551512#64) = regs .x27 ∧
  M.getMem (top + 18446744073709551344#64) = regs .x12 ∧ M.getMem (top + 18446744073709551336#64) = regs .x11 ∧
  M.getMem (top + 18446744073709551288#64) = nT ∧ M.getMem (top + 18446744073709551280#64) = ptrT ∧
  M.getMem (top + 18446744073709551488#64) = 0x8888888888888888#64 ∧
  M.getMem (top + 18446744073709551480#64) = 0x4444444444444444#64 ∧
  M.getMem (top + 18446744073709551472#64) = 0x2222222222222222#64 ∧
  M.getMem (top + 18446744073709551464#64) = 0x1111111111111111#64 ∧
  M.getMem (top + 18446744073709551504#64) = 0xff000000#64 ∧ M.getMem (top + 18446744073709551456#64) = 0xff00#64 ∧
  M.getMem (top + 18446744073709551448#64) = 0x0f0f0f0f0f0f0f0f#64 ∧
  M.getMem (top + 18446744073709551328#64) = 0x33333333#64 ∧ M.getMem (top + 18446744073709551320#64) = 0x55555555#64

/-- **The thirteen saves of the entry's `regs`**, all the epilogue reads (`Consts`' first thirteen). -/
def Saves (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = regs .x1 ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
  M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
  M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
  M.getMem (top + 18446744073709551560#64) = regs .x21 ∧ M.getMem (top + 18446744073709551552#64) = regs .x22 ∧
  M.getMem (top + 18446744073709551544#64) = regs .x23 ∧ M.getMem (top + 18446744073709551536#64) = regs .x24 ∧
  M.getMem (top + 18446744073709551528#64) = regs .x25 ∧ M.getMem (top + 18446744073709551520#64) = regs .x26 ∧
  M.getMem (top + 18446744073709551512#64) = regs .x27

theorem Consts.saves {top : Word} {regs : Reg → Word} {ptrT nT : Word} {M : MachineState}
    (h : Consts top regs ptrT nT M) : Saves top regs M :=
  let ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, _⟩ := h
  ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩

/-- **The memory kept**: outside the stack below `top` as at entry, the static data, the code. -/
def Fr (env : EnvH) (top : Word) (m0 M : MachineState) : Prop :=
  FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- The loop state in the frame: the term index and the accumulator. -/
def Acc (f : Form) (cols : List E) (top : Word) (k : ℕ) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551296#64) = BitVec.ofNat 64 k ∧
    M.getMem (top + 18446744073709551304#64) = (Model.limbs (accK f cols k)).1 ∧
    M.getMem (top + 18446744073709551312#64) = (Model.limbs (accK f cols k)).2

/-- **The term loop's head** (label 69): term `k` next, the accumulator in `(x13, x11)`, `k` in `x14`. -/
def HT (env : EnvH) (f : Form) (cols : List E) (top : Word) (regs : Reg → Word) (ptrT : Word) (m0 : MachineState)
    (k : ℕ) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551280#64 ∧ r .x14 = BitVec.ofNat 64 k ∧
    r .x13 = (Model.limbs (accK f cols k)).1 ∧ r .x11 = (Model.limbs (accK f cols k)).2 ∧
    k < f.terms.length ∧ GoodK f cols k ∧ Consts top regs ptrT (BitVec.ofNat 64 f.terms.length) M ∧
    Fr env top m0 M

/-- **The monomial loop's head** (label 82): term `k`, its factor `j` next at `x11` (the monomial's pointer
`mptr` plus `8 j`), `|m| - j` left in `x12`, the value so far in `(x15, x16)`. -/
def HM (env : EnvH) (f : Form) (cols : List E) (top : Word) (regs : Reg → Word) (ptrT mptr : Word)
    (m0 : MachineState) (k j : ℕ) (hk : k < f.terms.length) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551280#64 ∧ r .x11 = mptr + BitVec.ofNat 64 (8 * j) ∧
    r .x12 = BitVec.ofNat 64 (f.terms[k].1.length - j) ∧ j < f.terms[k].1.length ∧
    r .x15 = (Model.limbs (tvJ cols f.terms[k] j)).1 ∧ r .x16 = (Model.limbs (tvJ cols f.terms[k] j)).2 ∧
    GoodK f cols k ∧ (∀ j' (h : j' < f.terms[k].1.length), j' < j → f.terms[k].1[j'] < cols.length) ∧
    Acc f cols top k M ∧ Consts top regs ptrT (BitVec.ofNat 64 f.terms.length) M ∧ Fr env top m0 M

/-- **The term's tail** (label 61): its value in `(x15, x16)`, its indices checked. -/
def H61 (env : EnvH) (f : Form) (cols : List E) (top : Word) (regs : Reg → Word) (ptrT : Word) (m0 : MachineState)
    (k : ℕ) (hk : k < f.terms.length) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551280#64 ∧
    r .x15 = (Model.limbs (termValue (colF cols) f.terms[k])).1 ∧
    r .x16 = (Model.limbs (termValue (colF cols) f.terms[k])).2 ∧ GoodK f cols (k + 1) ∧
    Acc f cols top k M ∧ Consts top regs ptrT (BitVec.ofNat 64 f.terms.length) M ∧ Fr env top m0 M

/-- **The epilogue** (label 812): the Model's value in `(x13, x11)`, no failure, the saves (all it reads: on the
empty form's path the prologue reaches it before the other constants are stored). -/
def HX (env : EnvH) (f : Form) (cols : List E) (top : Word) (regs : Reg → Word) (m0 : MachineState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551280#64 ∧ r .x13 = (Model.limbs (formEvaluateRust f cols)).1 ∧
    r .x11 = (Model.limbs (formEvaluateRust f cols)).2 ∧ ¬ FormFail f cols ∧
    Saves top regs M ∧ Fr env top m0 M

/-- **A word read through `Fr`**: 8-aligned, in a window, outside the stack below `top`. -/
def Rd (env : EnvH) (top a : Word) : Prop :=
  inWindow a 8 = true ∧ a.toNat % 8 = 0 ∧ ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat)

/-- **A monomial's indices at `mptr`** in the entry's memory. -/
def MonoAt (env : EnvH) (top : Word) (m0 : MachineState) (mptr : Word) (ms : List ℕ) : Prop :=
  ∀ j (h : j < ms.length), m0.getMem (mptr + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 ms[j] ∧ ms[j] < 2 ^ 64 ∧
    Rd env top (mptr + BitVec.ofNat 64 (8 * j))

/-- **The column at `cptr`** in the entry's memory. -/
def ColAt (env : EnvH) (top : Word) (m0 : MachineState) (cptr : Word) (cols : List E) : Prop :=
  ∀ k (h : k < cols.length), EAtH m0 (cptr + BitVec.ofNat 64 (16 * k)) (Model.limbs cols[k]) ∧
    Rd env top (cptr + BitVec.ofNat 64 (16 * k)) ∧ Rd env top (cptr + BitVec.ofNat 64 (16 * k) + 8#64)

/-- The state at body index `pc` of function `i` (label `N` is at index `2 N`). -/
abbrev At (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The product's obligation** (labels 85 to 810, straight-line, no call): from the value `v` in `(x15, x16)`,
the column's element `e` at `colptr + 16 x14` (the column's pointer in its frame slot), both its words outside the
stack below `top` (`Rd`: the block spills to the frame before it reads the high limb), the frame's masks, the run
reaches label 810 with `Model.eMul v e` in `(x15, x16)`, `x12 - 1`, `x11 + 8`, `sp` kept, every frame slot but the
product's spills (`0x048` to `0x0a0`, `0x0d8`) kept, and the memory outside the stack kept. -/
def MulBlock (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (r : Reg → Word) (M m0 : MachineState)
    (regs : Reg → Word) (ptrT nT : Word) (v e : Model.Limbs),
    r .x2 = top + 18446744073709551280#64 → WindowsH env top m0 → Fr env top m0 M →
    env.stackLimit.toNat + 0x150 ≤ top.toNat → top.toNat % 16 = 0 → Consts top regs ptrT nT M →
    (r .x15, r .x16) = v →
    M.getMem (regs .x11 + (r .x14 <<< 4)) = e.1 → M.getMem (regs .x11 + (r .x14 <<< 4) + 8#64) = e.2 →
    inWindow (regs .x11 + (r .x14 <<< 4)) 16 = true → (regs .x11 + (r .x14 <<< 4)).toNat % 8 = 0 →
    Rd env top (regs .x11 + (r .x14 <<< 4)) → Rd env top (regs .x11 + (r .x14 <<< 4) + 8#64) →
    (∀ r' M', r' .x2 = r .x2 → (r' .x15, r' .x16) = Model.eMul v e → r' .x12 = r .x12 + 0xffffffffffffffff#64 →
      r' .x11 = r .x11 + 8#64 →
      (∀ o : Word, (o.toNat < 0x48 ∨ 0xa8 ≤ o.toNat) → o.toNat < 0x150 → o.toNat ≠ 0xd8 →
        M'.getMem (top + 18446744073709551280#64 + o) = M.getMem (top + 18446744073709551280#64 + o)) →
      Fr env top m0 M' → At p i Q ret top rest 1620 r' M') →
    At p i Q ret top rest 170 r M

end Rv64mc.ProofF.Layout.FormEval
