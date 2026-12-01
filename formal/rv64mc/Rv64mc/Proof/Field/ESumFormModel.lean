/-
  Rv64mc.Proof.Field.ESumFormModel

  Two facts about `ESumFormW` (`Form::evaluate`'s sum, index 33) that its caller `Form::evaluate` needs: the sum
  `Model.eSum (ts.map (tval cs))` of a form's terms at a column is `Model.formEvaluateRust` in limbs, for monomial
  indices below `2 ^ 64` (`eSum_tval_eq`); and `TermData` is kept by a change that keeps every word the caller owns
  and `NEXT`, for a callee at a lower stack pointer (`termData_keep`).

  ## Main results

  * `eSum_tval_eq`, `termData_keep`, `termDataE_keep` (the same for `ESumFormWE.TermDataE`)
-/

import Rv64mc.Proof.Field.ESumFormWE
import Rv64mc.Model.Layout

namespace Rv64mc.Proof.Field.ESumFormModel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Field.ESumFormW (pprod tval TermData)

/-- A form's terms as `ESumFormW` takes them: the monomials' indices as words, the coefficients' limbs. -/
def termsW (f : Form) : List (List Word × Model.Limbs) :=
  f.terms.map fun t => (t.1.map (BitVec.ofNat 64), Model.limbs t.2)

theorem eSum_tval_eq (f : Form) (xs : List E) (hb : ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64) :
    Model.eSum ((termsW f).map (tval (xs.map Model.limbs))) = Model.limbs (Model.formEvaluateRust f xs) := by
  have g : ∀ k, (xs.map Model.limbs).getD k Model.eZero = Model.limbs (xs.getD k 0) := fun k => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases xs[k]? <;> simp [Model.limbs_zero]
  have ht : ∀ (ms : List Nat), (∀ i ∈ ms, i < 2 ^ 64) → ∀ c : E,
      (ms.map (BitVec.ofNat 64)).foldl (fun acc i => Model.eMul acc ((xs.map Model.limbs).getD i.toNat Model.eZero))
        (Model.limbs c) = Model.limbs (ms.foldl (fun acc i => acc * xs.getD i 0) c) := by
    intro ms; induction ms with
    | nil => intro _ c; rfl
    | cons i ms ih =>
      intro hms c
      have hi : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hms i (List.mem_cons_self ..))
      rw [List.map_cons, List.foldl_cons, hi, g, Model.eMul_eq]
      exact ih (fun j hj => hms j (List.mem_cons_of_mem _ hj)) _
  have hm : (termsW f).map (tval (xs.map Model.limbs)) =
      (f.terms.map (Model.termValue (xs.getD · 0))).map Model.limbs := by
    rw [termsW, List.map_map, List.map_map]
    apply List.map_congr_left
    intro t htm
    simp only [Function.comp, tval, pprod, Model.termValue]
    rw [List.take_of_length_le (by simp)]
    exact ht t.1 (hb t htm) t.2
  unfold Model.formEvaluateRust
  rw [hm, Model.eSum_eq]
  rfl

/-- **`TermData` is kept** by a change that keeps every word below `NEXT` or at or above `top`, and `NEXT`, for a
    callee at a lower `top'`. -/
theorem termData_keep {env : Env} {m M : MachineState} {top top' q : Word} {ts : List (List Word × Model.Limbs)}
    (h : TermData env top m q ts) (hoq : ts.length = 0 ∨ env.Owned m top q (40 * ts.length))
    (hk : ∀ a : Word, a.toNat < (env.next m).toNat ∨ top.toNat ≤ a.toNat → M.getMem a = m.getMem a)
    (hn : env.next M = env.next m) (ht : top'.toNat ≤ top.toNat) : TermData env top' M q ts := by
  have kq : ∀ j, j < ts.length → ∀ o, o + 8 ≤ 40 → M.getMem (q + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) =
      m.getMem (q + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) := fun j hj o ho => by
    have hoq := hoq.resolve_left (by omega)
    have hq := hoq.2
    refine hk _ ?_
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    rcases hoq.1 with h | h <;> omega
  have own : ∀ j (hj : j < ts.length), ∀ b, InRange (m.getMem (q + BitVec.ofNat 64 (40 * j) + 8#64))
      (8 * ts[j].1.length) b → M.getMem b = m.getMem b := fun j hj b hb => by
    have ho := h.mown j hj
    unfold InRange at hb
    exact hk b (by rcases ho.1 with h | h <;> omega)
  refine ⟨h.bnd, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [kq j hj 8 (by omega)]
    exact (h.mono j hj).keep (own j hj)
  · rw [kq j hj 16 (by omega)]; exact h.mlen j hj
  · rw [kq j hj 8 (by omega)]
    have ho := h.mown j hj
    exact ⟨by rw [hn]; rcases ho.1 with h | h <;> omega, ho.2⟩
  · rw [kq j hj 24 (by omega)]; exact h.c0 j hj
  · rw [kq j hj 32 (by omega)]; exact h.c1 j hj

/-- **`TermDataE` is kept**, as `termData_keep`. -/
theorem termDataE_keep {env : Env} {m M : MachineState} {top top' q : Word} {ts : List (List Word × Model.Limbs)}
    (h : ESumFormWE.TermDataE env top m q ts) (hoq : ts.length = 0 ∨ env.Owned m top q (40 * ts.length))
    (hk : ∀ a : Word, a.toNat < (env.next m).toNat ∨ top.toNat ≤ a.toNat → M.getMem a = m.getMem a)
    (hn : env.next M = env.next m) (ht : top'.toNat ≤ top.toNat) : ESumFormWE.TermDataE env top' M q ts := by
  have kq : ∀ j, j < ts.length → ∀ o, o + 8 ≤ 40 → M.getMem (q + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) =
      m.getMem (q + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) := fun j hj o ho => by
    have hoq := hoq.resolve_left (by omega)
    have hq := hoq.2
    refine hk _ ?_
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    rcases hoq.1 with h | h <;> omega
  have own : ∀ j (hj : j < ts.length), ∀ b, InRange (m.getMem (q + BitVec.ofNat 64 (40 * j) + 8#64))
      (8 * ts[j].1.length) b → M.getMem b = m.getMem b := fun j hj b hb => by
    unfold InRange at hb
    rcases h.mown j hj with h0 | ho
    · omega
    · exact hk b (by rcases ho.1 with h | h <;> omega)
  refine ⟨h.bnd, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [kq j hj 8 (by omega)]
    exact (h.mono j hj).keep (own j hj)
  · rw [kq j hj 16 (by omega)]; exact h.mlen j hj
  · rw [kq j hj 8 (by omega)]
    rcases h.mown j hj with h0 | ho
    · exact .inl h0
    · exact .inr ⟨by rw [hn]; rcases ho.1 with h | h <;> omega, ho.2⟩
  · rw [kq j hj 24 (by omega)]; exact h.c0 j hj
  · rw [kq j hj 32 (by omega)]; exact h.c1 j hj

end Rv64mc.Proof.Field.ESumFormModel
