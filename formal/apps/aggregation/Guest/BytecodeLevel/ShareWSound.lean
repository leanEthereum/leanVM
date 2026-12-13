/-
  Guest.BytecodeLevel.ShareWSound

  Facts of the sharing check's pieces (`ShareW.lean`), for the verified emitter's sharing companion.
-/

module

public import Guest.BytecodeLevel.ShareW
import Guest.BytecodeLevel.ShareFacts
import Guest.BytecodeLevel.Static
public import Guest.Memory.Fresh
import Mathlib.Tactic.NormNum

/-!
# Facts of the sharing check's pieces

What `Emit/ShareKSound.lean` and `Emit/ShareKLink.lean` read of the pieces: the tagged bit sets'
tests (`bitT_setT`, `bitT_land`, `bitT_lor`), the extension of the words claimed (`Ext`), a frame
run's cells (`runOk_spec`) and the fixed cells' words (`psi0`, `statCst_of`).
-/

namespace LeanVM.Guest.BytecodeLevel.ShareW

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec
  Common.Parameters
open LeanVM.Guest.Check LeanVM.Guest.Memory

@[expose] public section

/-! ## Small facts -/

/-- `vnOk v` says `v` is the plain value of its number. -/
theorem vn_of_ok {v : V} (h : vnOk v = true) : v = V.n v.idx := by
  unfold vnOk at h
  simp only [Bool.and_eq_true, nbeq_iff] at h
  obtain ⟨h1, h2⟩ := h
  rcases v with ⟨path, tag, idx⟩
  cases path with
  | nil => simp only at h2; subst h2; rfl
  | cons _ _ => cases h1

theorem memN_spec {c : ℕ} : ∀ {l : List ℕ}, memN c l = true → c ∈ l
  | [], h => by cases h
  | d :: l, h => by
      simp only [memN, Bool.or_eq_true, nbeq_iff] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (memN_spec h)

/-! ## Tagged bit sets -/

theorem two_pow_64 : (18446744073709551615 : ℕ) = 2 ^ 64 - 1 := by norm_num

/-- Setting bit `i` of a tagged set sets bit `i` and keeps the others; the tag is below bit 64. -/
theorem bitT_setT (s i j : ℕ) : bitT (setT s i) j = (bitT s j || decide (i = j)) := by
  have e : setT s i = ((s >>> 64) <<< 64 ||| 1 <<< (i + 64)) ||| (i &&& 18446744073709551615) := rfl
  rw [bitT, bitT, e, bitN_eq, bitN_eq, Nat.add_eq, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_and, two_pow_64, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  have a1 : 64 + (j + 64 - 64) = j + 64 := by omega
  have a2 : decide (j + 64 ≥ 64) = true := decide_eq_true (by omega)
  have a3 : decide (j + 64 < 64) = false := decide_eq_false (by omega)
  have a4 : decide (i + 64 = j + 64) = decide (i = j) := decide_eq_decide.mpr (by omega)
  rw [a1, a2, a3, a4, Bool.true_and, Bool.and_false, Bool.or_false]

theorem bitT_land (a b c : ℕ) : bitT (Nat.land a b) c = (bitT a c && bitT b c) := by
  simp only [bitT, bitN_eq, testBit_land']

theorem bitT_lor (a b c : ℕ) : bitT (Nat.lor a b) c = (bitT a c || bitT b c) := by
  simp only [bitT, bitN_eq, testBit_lor']

theorem bitT_zero (c : ℕ) : bitT 0 c = false := by
  simp only [bitT, bitN_eq, Nat.zero_testBit]

theorem hint_sub {hh : Hint} {v : V} (h : v ∈ hintUses hh) : v ∈ hh.vals := by
  have hd : ∀ d : Dest, destUses d = d.vals := fun d ↦ by cases d <;> rfl
  cases hh <;> simp only [hintUses, Core.Hint.vals, hd, List.mem_cons, List.mem_append] at h ⊢ <;> tauto

/-- More cells claimed, the claimed ones' words kept. -/
def Ext (Ψ : ℕ → E) (Cl : ℕ → Prop) (Ψ' : ℕ → E) (Cl' : ℕ → Prop) : Prop :=
  (∀ c, Cl c → Cl' c) ∧ ∀ c, Cl c → Ψ' c = Ψ c

section Ext

variable {F : Fx} {rd : Reader} {σ : Val} {Ψ Ψ' Ψ'' : ℕ → E} {Cl Cl' Cl'' : ℕ → Prop}

theorem Ext.refl : Ext Ψ Cl Ψ Cl := ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩

theorem Ext.trans (h : Ext Ψ Cl Ψ' Cl') (h' : Ext Ψ' Cl' Ψ'' Cl'') : Ext Ψ Cl Ψ'' Cl'' :=
  ⟨fun c hc ↦ h'.1 c (h.1 c hc), fun c hc ↦ (h'.2 c (h.1 c hc)).trans (h.2 c hc)⟩

end Ext

/-! ## A path's events -/

section Path

variable {F : Fx} {rd : Reader} {σ : Val}

theorem pick_out {x : V} {args rets : List V} : ∀ (fs : List FnId) (j : ℕ),
    pick σ x args rets j fs = .stuck ∨ ∃ f, pick σ x args rets j fs = .fall [.call f args rets]
  | [], _ => .inl rfl
  | f :: fs, j => by
      unfold pick
      split
      · exact .inr ⟨f, rfl⟩
      · exact pick_out fs (j + 1)

/-- A branch's condition and its block's values: what its path names. -/
theorem uses_inK {c v : V} {e2 : List Ev} (h : v ∈ ([Ev.inK c] ++ e2).flatMap Ev.uses) :
    v = c ∨ v ∈ e2.flatMap Ev.uses := by
  rw [List.flatMap_append, List.mem_append, show [Ev.inK c].flatMap Ev.uses = [c] from rfl,
    List.mem_singleton] at h
  exact h

end Path

/-! ## Frame runs -/

section Static

variable {F : Fx}

theorem runOk_spec {base : ℕ} : ∀ {k0 : ℕ} {vs : List V}, runOk F base k0 vs = true → ∀ (k : ℕ) (hk : k < vs.length),
    vs[k] = V.n vs[k].idx ∧ F.cl vs[k].idx = base + (k0 + k) ∧ (vs[k].idx, base + (k0 + k)) ∈ F.runs
  | _, [], _, k, hk => by simp at hk
  | k0, v :: vs, h, k, hk => by
      simp only [runOk, Bool.and_eq_true, nbeq_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      cases k with
      | zero =>
        obtain ⟨e, hm⟩ := listed_spec h2
        simp only [List.getElem_cons_zero, Nat.add_zero]
        exact ⟨e, h1, hm⟩
      | succ k =>
        have := runOk_spec h3 k (by simpa using hk)
        simp only [List.getElem_cons_succ]
        rw [show k0 + (k + 1) = k0 + 1 + k by omega]; exact this

end Static

/-! ## The fixed cells -/

section Init

variable {F : Fx} {rd : Reader} {σ : Val}

/-- The fixed cells' words. -/
noncomputable def psi0 (P : Plumb) (c : ℕ) : E :=
  match getF (statCst P) c with
  | some (a, b) => OffsetInstruction.immediateWord a b
  | none => 0

/-- `listsOk` keeps each fixed cell's constant in `statCst`. -/
theorem statCst_of {P : Plumb} {n : ℕ} (hl : listsOk P n = true) {o a b : ℕ} (hm : (o, PC.k a b) ∈ P.stat) :
    getF (statCst P) o = some (a, b) := by
  simp only [listsOk, Exec.Trie.seq_eq, natSeq_eq, Bool.and_eq_true, List.all_eq_true] at hl
  have := (hl.1.1.1.1.1 _ hm).2
  simpa using this

end Init

end
end LeanVM.Guest.BytecodeLevel.ShareW
