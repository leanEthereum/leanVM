/-
  LeanVM.Guest.B1.Digest.ChildPtrs

  The pointers a child's claim list reads its caller's tables through: on either walk, each claim's coverage slot
  and its cells, words of the tables at the claim's slot.
-/

module

public import LeanVM.Guest.B1.Common.PlainVia
public import LeanVM.Guest.B1.Digest.MonoOwnWalk
public import LeanVM.Guest.B1.Digest.AnyLastTok
import Mathlib.Tactic.Ring

/-!
# A child's claim list's pointers

* `monoPtrs as cp ep G`: on the gap walk, from the slot pointer `cp` and the entry pointer `ep`, claim `j < G`'s
  coverage slot at offset `j` of the slot pointer after its gap, its cells at offsets `2j`, `2j + 1` of the entry
  pointer after it (`monoWalk`); `monoPtrs_in`: popping the gaps of claims `S ..< S + G`, they read the coverage
  words `rg + o j` and the table's cells `eP + 2 o j + c` of those claims.
* `anyPtrs as ep rp G`: on the walk by hinted indices, claim `j`'s slot at `rp · h` and its cells at `ep · h²` for
  its hint `h`; `anyPtrs_in` likewise, popping the indices.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The gap walk's pointers**, from claim `j` on, `G` claims left, from the slot pointer `cq` and the entry pointer
`eq` before claim `j`: claim `j`'s coverage slot at offset `j` of `cq · h`, its cells at offsets `2j`, `2j + 1` of
`eq · h²`, for its hint `h`. -/
noncomputable def monoWalk (as : List Atom) (ws : List (String × Dest)) : ℕ → V → V → ℕ → List (V × ℕ × ℕ)
  | 0, _, _, _ => []
  | G + 1, cq, eq, j => match witVar ws j with
    | some h => match mulBy as cq h, (mulBy as h h).bind (mulBy as eq) with
      | some cq', some eq' => (cq', j, j + 1) :: (eq', claimCells * j, claimCells * j + claimCells) ::
          monoWalk as ws G cq' eq' (j + 1)
      | _, _ => []
    | none => []

/-- **The gap walk's pointers** of `G` claims from the slot pointer `cp` and the entry pointer `ep`. -/
noncomputable def monoPtrs (as : List Atom) (cp ep : V) (G : ℕ) : List (V × ℕ × ℕ) :=
  monoWalk as (as.flatMap atomWit) G cp ep 0

/-- **The walk by hinted indices' pointers**: claim `j < G`'s coverage slot at `rp · h`, its cells at `ep · h²`, for
its hint `h`. -/
noncomputable def anyPtrs (as : List Atom) (ep rp : V) (G : ℕ) : List (V × ℕ × ℕ) :=
  (List.range G).flatMap fun j => match witVar (as.flatMap atomWit) j with
    | some h => ((mulBy as rp h).toList.map fun q => (q, 0, 1)) ++
        (((mulBy as h h).bind (mulBy as ep)).toList.map fun q => (q, 0, claimCells))
    | none => []

section

variable {as : List Atom} {rdm : Reader} {σ : Val} {o : ℕ → ℕ} {S G n rg eP : ℕ} {X : ℕ → Prop}

/-- **The gap walk reads its claims' slots and cells**: popping the gaps of claims `S ..< S + G0` from the walk's
slot and entry before claim `S`. -/
theorem monoPtrs_in {cp ep : V} {G0 : ℕ} (hat : ∀ a ∈ as, a.Holds rdm σ)
    (hpops : (as.flatMap atomWit).map (fun q => (q.1, q.2.words rdm σ)) = gapPops o S G0)
    (hinc : ∀ j < n, mStart o j ≤ o j) (hSG : S + G0 ≤ n) (hcp : σ cp = gen ^ (rg + mStart o S))
    (hep : σ ep = gen ^ (eP + claimCells * mStart o S)) (hRc : ∀ j < n, X (rg + o j))
    (hRe : ∀ j < n, ∀ c < claimCells, X (eP + claimCells * o j + c)) : PtrsIn σ (monoPtrs as cp ep G0) X := by
  suffices h : ∀ G j cq eq, j + G ≤ G0 → σ cq = gen ^ (rg + mStart o S + gapSum o S j) →
      σ eq = gen ^ (eP + claimCells * mStart o S + 2 * gapSum o S j) →
      PtrsIn σ (monoWalk as (as.flatMap atomWit) G cq eq j) X from
    h G0 0 cp ep (by omega) (by rw [hcp]; rfl) (by rw [hep]; rfl)
  intro G
  induction G with
  | zero => intro j cq eq _ _ _ q hq; simp [monoWalk] at hq
  | succ G ih =>
    intro j cq eq hj hcq heq q hq
    simp only [monoWalk] at hq
    split at hq
    · rename_i h hh
      obtain ⟨s', hws⟩ := witVar_sound hh
      have hpj := congrArg (·[j]?) hpops
      simp only [List.getElem?_map, hws, Option.map_some, gapPops, List.getElem?_range (by omega : j < G0),
        Option.some.injEq, Prod.mk.injEq, Dest.words, List.map_cons, List.map_nil, List.cons.injEq,
        and_true] at hpj
      have vh : σ h = gen ^ mGap o (S + j) := hpj.2
      split at hq
      · rename_i cq' eq' hc he
        obtain ⟨b, hb, he'⟩ := Option.bind_eq_some_iff.mp he
        have vc : σ cq' = gen ^ (rg + mStart o S + gapSum o S (j + 1)) := by
          rw [mulBy_sound hc hat, hcq, vh, ← pow_add, show gapSum o S (j + 1) = gapSum o S j + mGap o (S + j) from rfl,
            Nat.add_assoc (rg + mStart o S)]
        have ve : σ eq' = gen ^ (eP + claimCells * mStart o S + 2 * gapSum o S (j + 1)) := by
          rw [mulBy_sound he' hat, mulBy_sound hb hat, heq, vh, ← pow_add, ← pow_add,
            show gapSum o S (j + 1) = gapSum o S j + mGap o (S + j) from rfl]
          congr 1; ring
        have hs := slot_gapSum (o := o) (S := S) j fun i hi => hinc _ (by omega)
        simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | hq
        · refine ⟨_, vc, fun k h1 h2 => ?_⟩
          dsimp only at h1 h2
          obtain rfl : k = j := by omega
          rw [show rg + mStart o S + gapSum o S (k + 1) + k = rg + o (S + k) by omega]
          exact hRc _ (by omega)
        · refine ⟨_, ve, fun k h1 h2 => ?_⟩
          dsimp only at h1 h2
          have e : eP + claimCells * mStart o S + 2 * gapSum o S (j + 1) + k =
              eP + claimCells * o (S + j) + (k - claimCells * j) := by
            simp only [claimCells] at h1 h2 ⊢; omega
          rw [e]
          exact hRe _ (by omega) _ (by simp only [claimCells] at h1 h2 ⊢; omega)
        · exact ih (j + 1) cq' eq' (by omega) vc ve q hq
      · exact (List.not_mem_nil hq).elim
    · exact (List.not_mem_nil hq).elim

/-- **The walk by hinted indices reads its claims' slots and cells**: popping the indices of claims
`S ..< S + G`. -/
theorem anyPtrs_in {ep rp : V} (hat : ∀ a ∈ as, a.Holds rdm σ)
    (hpops : (as.flatMap atomWit).map (fun q => (q.1, q.2.words rdm σ)) = idxPops o S G) (hSG : S + G ≤ n)
    (hrp : σ rp = gen ^ rg) (hep : σ ep = gen ^ eP) (hRc : ∀ j < n, X (rg + o j))
    (hRe : ∀ j < n, ∀ c < claimCells, X (eP + claimCells * o j + c)) : PtrsIn σ (anyPtrs as ep rp G) X := by
  intro q hq
  simp only [anyPtrs, List.mem_flatMap, List.mem_range] at hq
  obtain ⟨j, hj, hq⟩ := hq
  split at hq
  · rename_i h hh
    obtain ⟨s', hws⟩ := witVar_sound hh
    have hpj := congrArg (·[j]?) hpops
    simp only [List.getElem?_map, hws, Option.map_some, idxPops, List.getElem?_range hj, Option.some.injEq,
      Prod.mk.injEq, Dest.words, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpj
    have vh : σ h = gen ^ o (S + j) := hpj.2
    simp only [List.mem_append, List.mem_map, Option.mem_toList] at hq
    rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · refine ⟨rg + o (S + j), ?_, fun k h1 h2 => ?_⟩
      · rw [mulBy_sound hq' hat, hrp, vh, ← pow_add]
      · dsimp only at h1 h2
        obtain rfl : k = 0 := by omega
        exact hRc _ (by omega)
    · obtain ⟨b, hb, hq''⟩ := Option.bind_eq_some_iff.mp hq'
      refine ⟨eP + claimCells * o (S + j), ?_, fun k h1 h2 => hRe _ (by omega) k h2⟩
      rw [mulBy_sound hq'' hat, mulBy_sound hb hat, hep, vh, ← pow_add, ← pow_add]
      congr 1
      simp only [claimCells]; omega
  · exact (List.not_mem_nil hq).elim

end

end
end LeanVM.Guest.B1.Digest
