/-
  Guest.BytecodeLevel.CellsHold

  What a frame holding what the honest memory puts there gives of the cells a certificate names.
-/

module

public import Guest.BytecodeLevel.CplSpec
public import Guest.BytecodeLevel.CLoc
import Mathlib.Data.List.GetD
import Common.Field

/-!
# The facts on a frame's cells

`clocW_get`: a window's packed cells are the certificate's (`LocOk`).
-/

namespace LeanVM.Guest.BytecodeLevel

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec
  Common.Parameters
open LeanVM.Guest.Check LeanVM.Guest.Memory

@[expose] public section

theorem isInK_ofK (a : K) : IsInK (ofK a) := (isInK_iff _).mpr ⟨a, rfl⟩

theorem imm_one : OffsetInstruction.immediateWord 1 0 = 1 := (imm_of_ofBits rfl).trans ofK_one

/-! ## A window's cells -/

theorem packC_digit : ∀ (l : List ℕ), (∀ c ∈ l, c < 65536) → ∀ k (hk : k < l.length),
    Nat.mod (Nat.div (packC l) (Nat.pow 65536 k)) 65536 = l[k]
  | [], _, k, hk => absurd hk (Nat.not_lt_zero _)
  | c :: cs, h, 0, _ => by
    have hc := h c List.mem_cons_self
    show (c + packC cs * 65536) / 65536 ^ 0 % 65536 = c
    rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  | c :: cs, h, k + 1, hk => by
    have hc := h c List.mem_cons_self
    have hk' : k < cs.length := by simpa using hk
    have ih := packC_digit cs (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) k hk'
    rw [List.getElem_cons_succ]
    show (c + packC cs * 65536) / 65536 ^ (k + 1) % 65536 = cs[k]
    rw [Nat.pow_succ, Nat.mul_comm (65536 ^ k), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hc, Nat.zero_add]
    exact ih

theorem insC_get : ∀ {v c : ℕ} (ps : List (ℕ × ℕ × ℕ)), insC v ps = some c → ∃ j, (v, c, j) ∈ ps
  | _, _, [], h => by simp [insC] at h
  | v, c, p :: ps, h => by
    simp only [insC] at h
    cases hb : Nat.beq p.1 v
    · rw [hb] at h
      obtain ⟨j, hj⟩ := insC_get ps h
      exact ⟨j, List.mem_cons_of_mem _ hj⟩
    · rw [hb] at h
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain rfl := Option.some.inj h
      exact ⟨p.2.2, List.mem_cons_self⟩

/-- A base-`2^16` digit by a shift and a mask, as `CLoc.get?` reads it. -/
theorem digit16_eq (x k : ℕ) :
    Nat.land (Nat.shiftRight x (Nat.mul 16 k)) 65535 = Nat.mod (Nat.div x (Nat.pow 65536 k)) 65536 := by
  have h1 : Nat.land (Nat.shiftRight x (Nat.mul 16 k)) 65535 = (x >>> (16 * k)) &&& (2 ^ 16 - 1) := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rfl

/-- **A window's packed cells are the certificate's.** -/
theorem clocW_get {C : Cert} {n i : ℕ} (hcont : Cont C n) (hi : i ≤ n)
    (hins : C.insOk (listElementOrDefault C.ins i []) = true) (hn : C.cuts.length = n)
    (hb : (listElementOrDefault C.cells i []).all (fun c ↦ Nat.blt c 65536) = true) {v c : ℕ}
    (h : (clocW C i).get? v = some c) : C.locs.getD v 0 = c := by
  unfold CLoc.get? clocW at h
  simp only at h
  cases hr : (Nat.ble (listElementOrDefault C.los i 0) v && Nat.blt v (Nat.add (listElementOrDefault C.los i 0) (listElementOrDefault C.cells i []).length))
  · rw [hr] at h
    obtain ⟨j, hj⟩ := insC_get _ h
    have := List.all_eq_true.mp hins _ hj
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at this
    obtain ⟨⟨hjn, hlo⟩, hget⟩ := this
    obtain ⟨hm, hget⟩ := List.getElem?_eq_some_iff.mp hget
    rw [show v = listElementOrDefault C.los j 0 + (v - listElementOrDefault C.los j 0)
        by omega, cont_locs hcont (hn ▸ hjn) hm, hget]
  · rw [hr] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
    obtain ⟨h1, h2⟩ := hr
    have hm : v - listElementOrDefault C.los i 0 < (listElementOrDefault C.cells i []).length := by
      change v < listElementOrDefault C.los i 0 + _ at h2
      omega
    simp only [Bool.cond_true, Option.some.injEq] at h
    rw [show v = listElementOrDefault C.los i 0 + (v - listElementOrDefault C.los i 0)
        by omega, cont_locs hcont hi hm]
    rw [digit16_eq, show Nat.sub v (listElementOrDefault C.los i 0) = v - listElementOrDefault C.los i 0
        from rfl,
      packC_digit _ (fun x hx ↦ Nat.blt_eq.mp (List.all_eq_true.mp hb x hx)) _ hm] at h
    exact h

/-- A window's cells are the certificate's. -/
def LocOk (j : ℕ) (loc : CLoc) : Prop := ∀ (v : V) (c : ℕ), loc.get? v.idx = some c → cellJ j v = c

end
end LeanVM.Guest.BytecodeLevel
