/-
  Aggregation.Guest.Memory.Family

  A family of static certificates of the guest by core index, checked by the kernel in ranges of
  the core IR, one pass over each (`RangeOk`), its call sites' certificates found by the callees'
  indices.
-/

module

public import Aggregation.Guest.Memory.StaticVec
public import Aggregation.Guest.Memory.Walk
public import Aggregation.Guest.Memory.GuestCallees
public import Aggregation.Guest.CoreData
public import Aggregation.Guest.CoreIds

/-!
# Certificate families

A family gives each function of the guest's core IR, by index, a certificate and a frame weight.
The kernel checks it in ranges of functions, walking the function list once per range
(`RangeOk`: `walkOk` over `(coreProgram.drop a).take n`), never indexing it; ranges join
(`RangeOk.append`) into the whole program. A call site's callee `g` is function `g - 1`
(`coreIdx`): `lookV` and `lookS` read its certificate there, `omLookS` its frame weight if it is
among function `j`'s callees (`calleeIdx`, through the generated `Data.calleesJ`, checked once by
`calleeIdx_spec`, `Memory/CalleeIdx.lean`); the checks of a vector family (`chkV`, the instruction
counts by opcode) and of a scalar one (`chkS`, the words) are `chkFnV` and `chkFn` with them.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core LeanVM.Guest

@[expose] public section

/-- **The `n` functions from the `a`-th pass `chk`**, in one walk of the core IR. -/
def RangeOk (chk : ℕ → Fn → Bool) (a n : ℕ) : Prop :=
  walkOk chk a ((coreProgram.drop a).take n) = true

/-- The index of function `j`'s callee `g`, if it is one. -/
noncomputable def calleeIdx (j : ℕ) (g : FnId) : Option ℕ :=
  (Data.calleesJ j).find? fun k => Nat.beq (k + 1) g

/-- A vector family's certificates of the callees. -/
def lookV (cert : ℕ → CertV) (g : FnId) : CertV := cert (g - 1)

/-- A scalar family's certificates of the callees. -/
def lookS (cert : ℕ → Cert) (g : FnId) : Cert := cert (g - 1)

/-- A scalar family's frame weights of function `j`'s callees. -/
noncomputable def omLookS (om : ℕ → ℕ) (j : ℕ) (g : FnId) : Option ℕ := (calleeIdx j g).map om

/-- The check of function `j` in a vector family. -/
noncomputable def chkV (cert : ℕ → CertV) (om : ℕ → Vec) (j : ℕ) (fn : Fn) : Bool :=
  chkFnV (lookV cert) (cert j) (om j) fn

/-- The check of function `j` in a scalar family, counting words if `α`. -/
noncomputable def chkS (α : Bool) (cert : ℕ → Cert) (om : ℕ → ℕ) (j : ℕ) (fn : Fn) : Bool :=
  chkFn (lookS cert) (omLookS om j) α (cert j) (om j) fn

/-! ## Ranges -/

/-- Two adjacent ranges are one. -/
theorem RangeOk.append {chk : ℕ → Fn → Bool} {a n m : ℕ} (h1 : RangeOk chk a n)
    (h2 : RangeOk chk (a + n) m) : RangeOk chk a (n + m) := by
  unfold RangeOk at *
  rw [List.take_add, walkOk_append, h1, Bool.true_and]
  by_cases hl : ((coreProgram.drop a).take n).length = n
  · rw [hl, List.drop_drop]; exact h2
  · have hs : (coreProgram.drop a).length < n := by
      rw [List.length_take] at hl; omega
    rw [List.drop_eq_nil_of_le (Nat.le_of_lt hs), List.take_nil]
    rfl

theorem RangeOk.get {chk : ℕ → Fn → Bool} {a n j : ℕ} {fn : Fn} (h : RangeOk chk a n) (h1 : a ≤ j)
    (h2 : j < a + n) (hj : coreProgram[j]? = some fn) : chk j fn = true := by
  have hk : ((coreProgram.drop a).take n)[j - a]? = some fn := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1, hj]
  have := walkOk_get h hk
  rwa [Nat.add_sub_cancel' h1] at this

/-- A range passing `chk` passes `chk'` where every function passing `chk` passes `chk'`. -/
theorem RangeOk.mono {chk chk' : ℕ → Fn → Bool} {a n : ℕ} (h : RangeOk chk a n)
    (hc : ∀ j fn, coreProgram[j]? = some fn → chk j fn = true → chk' j fn = true) : RangeOk chk' a n := by
  unfold RangeOk at *
  have hw : ∀ (i : ℕ) (l : List Fn), (∀ k x, l[k]? = some x → coreProgram[i + k]? = some x) →
      walkOk chk i l = true → walkOk chk' i l = true := by
    intro i l
    induction l generalizing i with
    | nil => intro _ _; rfl
    | cons x l ih =>
      intro hl hwl
      simp only [walkOk, Bool.and_eq_true] at hwl ⊢
      refine ⟨hc i x (by simpa using hl 0 x rfl) hwl.1, ih (i + 1) (fun k y hy ↦ ?_) hwl.2⟩
      have := hl (k + 1) y (by simpa using hy)
      rwa [show i + 1 + k = i + (k + 1) by omega]
  refine hw a _ (fun k x hx ↦ ?_) h
  rw [List.getElem?_take] at hx
  split_ifs at hx
  rwa [List.getElem?_drop] at hx

/-- A function checked alone is a range. -/
theorem RangeOk.one {chk : ℕ → Fn → Bool} {j : ℕ} {fn : Fn} (hj : coreProgram[j]? = some fn)
    (h : chk j fn = true) : RangeOk chk j 1 := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  unfold RangeOk
  rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero, walkOk, walkOk, h]; rfl

/-- **Every function passes** a check whose ranges cover the core IR. -/
theorem RangeOk.all {chk : ℕ → Fn → Bool} (h : RangeOk chk 0 coreProgram.length) {j : ℕ}
    (hj : j < coreProgram.length) : chk j coreProgram[j] = true :=
  h.get (Nat.zero_le j) (by omega) (List.getElem?_eq_getElem hj)

end
end LeanVM.Guest.Memory
