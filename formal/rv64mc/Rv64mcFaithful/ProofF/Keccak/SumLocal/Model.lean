/-
  Rv64mcFaithful.ProofF.Keccak.SumLocal.Model

  **`Model.atLocalRust` term by term**, as `E::sum` over `verify_layer`'s closure 3 computes it: the pairs
  `weights.chunks(64).zip(eq_lane)` (`pairs`), pair `j` the chunk `chunk ws j` and `eq_lane[j]`, its term
  `eq_lane[j] * dot(eq_z, chunk)` (`term`, `none` where `dot` is). After `j` pairs the loop holds `eSum` of the first
  `j` terms' limbs, all defined (`Acc`); the next pair's term extends it (`Acc.succ`), or, `none`, makes the whole sum
  `none` (`atLocal_none`); after every pair `Acc` is the sum (`atLocal_some`).

  ## Main definitions

  * `chunk`, `pairs`, `term`, `Acc`

  ## Main results

  * `pairs_length`, `pairs_get`, `Acc.zero`, `Acc.succ`, `atLocal_none`, `atLocal_some`
-/

import Rv64mc.Model.KeccakGkr

namespace Rv64mc.ProofF.Keccak.SumLocal

open LeanVM.Parameters

/-- Chunk `j` of `ws`: its `64` elements from `64 j`, fewer at the end. -/
def chunk (ws : List E) (j : Nat) : List E := (ws.drop (64 * j)).take 64

/-- The pairs the loop walks: `ws.chunks(64).zip(ls)`. -/
def pairs (ws ls : List E) : List (List E × E) := (Model.chunksRust 64 ws).zip ls

/-- A pair's term: `e * dot(zs, chunk)`, where `dot` has a value. -/
def term (zs : List E) (le : List E × E) : Option E := (Model.dotRust zs le.1).map (le.2 * ·)

theorem pairs_length (ws ls : List E) : (pairs ws ls).length = min ((ws.length + 63) / 64) ls.length := by
  simp [pairs, Model.chunksRust]

theorem pairs_get {ws ls : List E} {j : Nat} (h : j < (pairs ws ls).length) :
    (pairs ws ls)[j] = (chunk ws j, ls[j]'(by rw [pairs_length] at h; omega)) := by
  simp [pairs, Model.chunksRust, chunk]

/-- **After `j` pairs**: each of their terms has a value, and `acc` is their sum's limbs. -/
def Acc (ws zs ls : List E) (j : Nat) (acc : Model.Limbs) : Prop :=
  ∃ ts, ((pairs ws ls).take j).mapM (term zs) = some ts ∧ acc = Model.eSum (ts.map Model.limbs)

theorem Acc.zero (ws zs ls : List E) : Acc ws zs ls 0 Model.eZero := ⟨[], by simp, rfl⟩

/-- **One more pair**, its `dot` defined: the sum extended by its term. -/
theorem Acc.succ {ws zs ls : List E} {j : Nat} {acc : Model.Limbs} (h : Acc ws zs ls j acc)
    (hj : j < (pairs ws ls).length) {d : E} (hd : Model.dotRust zs (chunk ws j) = some d) :
    Acc ws zs ls (j + 1) (Model.eAdd acc (Model.limbs (ls[j]'(by rw [pairs_length] at hj; omega) * d))) := by
  obtain ⟨ts, hts, rfl⟩ := h
  refine ⟨ts ++ [ls[j]'(by rw [pairs_length] at hj; omega) * d], ?_, ?_⟩
  · rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.mapM_append, hts, pairs_get hj]
    simp [term, hd]
  · simp [Model.eSum, List.foldl_append]

/-- **A pair whose `dot` fails** makes the whole sum fail. -/
theorem atLocal_none {ws zs ls : List E} {j : Nat} (hj : j < (pairs ws ls).length)
    (hd : Model.dotRust zs (chunk ws j) = none) : Model.atLocalRust ws zs ls = none := by
  have e : (pairs ws ls).mapM (term zs) = none := by
    rw [← List.take_append_drop (j + 1) (pairs ws ls), List.mapM_append, List.take_add_one,
      List.getElem?_eq_getElem hj, Option.toList_some, List.mapM_append, pairs_get hj]
    simp [term, hd]
  show (do let terms ← (pairs ws ls).mapM (term zs); pure (Model.sumRust terms)) = none
  rw [e]; rfl

/-- **After every pair** the sum is `atLocalRust`'s, in limbs. -/
theorem atLocal_some {ws zs ls : List E} {acc : Model.Limbs} (h : Acc ws zs ls (pairs ws ls).length acc) :
    ∃ v, Model.atLocalRust ws zs ls = some v ∧ acc = Model.limbs v := by
  obtain ⟨ts, hts, rfl⟩ := h
  rw [List.take_length] at hts
  refine ⟨Model.sumRust ts, ?_, ?_⟩
  · show (do let terms ← (pairs ws ls).mapM (term zs); pure (Model.sumRust terms)) = _
    rw [hts]; rfl
  · rw [Model.sumRust_eq, Model.eSum_eq]

end Rv64mc.ProofF.Keccak.SumLocal
