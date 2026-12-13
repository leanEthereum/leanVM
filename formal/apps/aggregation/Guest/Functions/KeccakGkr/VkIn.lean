/-
  Guest.Functions.KeccakGkr.VkIn

  `verify_keccak`'s slices and its dot products of loaded words.
-/

module

import Guest.Functions.KeccakGkr.VkFirst
public import Guest.Functions.KeccakGkr.VkT
import Guest.StmtsAppend
import Guest.Functions.KeccakGkr.Lib

/-!
`verify_keccak`'s 64 slices: read at the cursor, stored, absorbed four to a permutation; and the
dot product of values with loaded words (`dotLoadsT`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript
open Common

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

theorem absorbAll_append (s : Fs) (xs ys : List E) (t : ℕ) :
    s.absorbAll (xs ++ ys) t = (s.absorbAll xs t).absorbAll ys t := by
  simp [Fs.absorbAll, List.foldl_append]

/-- The words of group `g`. -/
def slWords (σ : Val) (b g : ℕ) : List E := (List.range 4).map fun j ↦ σ (.n (slB b (4 * g + j)))

theorem absorbAll_full {s : Fs} (h : s.pend.length = 4) (x : E) (xs : List E) (t : ℕ) :
    s.absorbAll (x :: xs) t = (⟨s.perm, []⟩ : Fs).absorbAll (x :: xs) t := by
  have h1 : s.pend.length = rateScalars := by rw [h]; rfl
  have h2 : ¬ ([] : List (E × ℕ)).length = rateScalars := by simp [rateScalars]
  have e : s.absorb x t = (⟨s.perm, []⟩ : Fs).absorb x t := by
    simp only [Fs.absorb, h1, h2, ↓reduceIte, List.nil_append]
  exact (Fs.absorbAll_cons s x xs t).trans ((congrArg (fun s' ↦ Fs.absorbAll s' xs t) e).trans
    (Fs.absorbAll_cons _ x xs t).symm)

theorem slWords_cons (σ : Val) (b g : ℕ) :
    slWords σ b g = σ (.n (slB b (4 * g))) :: (List.range 3).map fun j ↦ σ (.n (slB b (4 * g + 1 + j))) := by
  simp [slWords, List.range_succ, Nat.add_assoc]

theorem range_map_take (f : ℕ → E) (g : ℕ) :
    (List.range (4 * (g + 1))).map f = (List.range (4 * g)).map f ++
      (List.range 4).map fun j ↦ f (4 * g + j) := by
  rw [show 4 * (g + 1) = 4 * g + 4 by ring, List.range_add, List.map_append, List.map_map]
  rfl

/-- A group's permutation reads its four words' cells. -/
theorem slGroup_rate {b g : ℕ}
    (hp : ∀ j < 4, FsPackOk σ (.n (slB b (4 * g + j))) (slB b (4 * g + j) + 1) dsObserve) :
    (slCells b g).map σ = rateOf ((slWords σ b g).map (·, dsObserve)) := by
  obtain ⟨a0, b0⟩ := hp 0 (by omega)
  obtain ⟨a1, b1⟩ := hp 1 (by omega)
  obtain ⟨a2, b2⟩ := hp 2 (by omega)
  obtain ⟨a3, b3⟩ := hp 3 (by omega)
  rw [rateOf_full (by simp [slWords]), show (slCells b g).map σ = [σ (.n (slB b (4 * g + 0) + 1)),
      σ (.n (slB b (4 * g + 0) + 1 + 1)), σ (.n (slB b (4 * g + 1) + 1)),
      σ (.n (slB b (4 * g + 1) + 1 + 1)), σ (.n (slB b (4 * g + 2) + 1)),
      σ (.n (slB b (4 * g + 2) + 1 + 1)), σ (.n (slB b (4 * g + 3) + 1)),
      σ (.n (slB b (4 * g + 3) + 1 + 1))] from rfl, a0, b0, a1, b1, a2, b2, a3, b3]
  rfl

/-- **The slices**: read at the cursor, stored, and absorbed four to a permutation, the first on
the five words loaded through the pointer `ptr` naming `S`, each later one on the run before's cells
`8..12`; the last run holds the state after the last full queue. -/
theorem slicesT_holds {cur dst ptr : V} {b : ℕ} {S : KeccakState} (ht : PtrOf rd (σ ptr) S)
    (hz : σ (.n 64) = 0 ∧ σ (.n (64 + 1)) = 0) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (slicesT cur dst ptr b) next kret) :
    ReadsAt rd (σ cur) ((List.range 64).map fun z ↦ σ (.n (slB b z))) ∧
      (∀ z < 64, LoadHolds rd (σ dst) z (σ (.n (slB b z)))) ∧
      ((⟨S, []⟩ : Fs).absorbAll ((List.range 64).map fun z ↦ σ (.n (slB b z)))
        dsObserve).pend.length = rateScalars ∧
      RunOf σ (vRun (slP b 15) 13) ((⟨S, []⟩ : Fs).absorbAll
        ((List.range 64).map fun z ↦ σ (.n (slB b z))) dsObserve).perm ∧ next := by
  rw [slicesT, holdsList_range_flatten _ _ (fun g ↦ by
    rw [noRetList_append, noRetList_append, noRetList_flatten_map _ (fun j ↦ rfl)]
    split <;> rfl)] at h
  obtain ⟨hg, hn⟩ := h
  -- each group
  have G : ∀ g < 16, (∀ j < 4, (LoadHolds rd (σ cur) (4 * g + j) (σ (.n (slB b (4 * g + j)))) ∧
        FsPackOk σ (.n (slB b (4 * g + j))) (slB b (4 * g + j) + 1) dsObserve) ∧
        LoadHolds rd (σ dst) (4 * g + j) (σ (.n (slB b (4 * g + j))))) ∧
      (g = 0 → StLoadOk rd σ ptr (b + 12)) ∧
      (Atom.keccak (slCells b g ++ slCap b g ++ zeroSlots 64) (vRun (slP b g) 13) fsFlags).Holds
        rd σ := by
    intro g hg16
    have hgg := hg g hg16
    rw [holdsList_append, holdsList_append, holdsList_range_flatten _ _ (fun j ↦ rfl)] at hgg
    obtain ⟨hr, hgg⟩ := hgg
    have R : ∀ j < 4, (LoadHolds rd (σ cur) (4 * g + j) (σ (.n (slB b (4 * g + j)))) ∧
        FsPackOk σ (.n (slB b (4 * g + j))) (slB b (4 * g + j) + 1) dsObserve) ∧
        LoadHolds rd (σ dst) (4 * g + j) (σ (.n (slB b (4 * g + j)))) := by
      intro j hj
      have hrj := hr j hj
      rw [holdsList_append, holds_fsNextT] at hrj
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hrj
      exact ⟨hrj.1, hrj.2⟩
    rcases Nat.eq_zero_or_pos g with rfl | hpos
    · simp only [↓reduceIte] at hgg
      obtain ⟨hst, hgg⟩ := (holds_stLoadT _ _ _ _).1 hgg
      simp only [permA, Stmt.HoldsList, Stmt.Holds, and_true] at hgg
      exact ⟨R, fun _ ↦ hst, hgg⟩
    · simp only [show g ≠ 0 by omega, ↓reduceIte, permA, Stmt.HoldsList, Stmt.Holds,
        and_true] at hgg
      exact ⟨R, fun h0 ↦ absurd h0 (by omega), hgg⟩
  set f : ℕ → E := fun z ↦ σ (.n (slB b z)) with hf'
  have hw : ∀ g, slWords σ b g = (List.range 4).map fun j ↦ f (4 * g + j) := fun g ↦ rfl
  -- the invariant: after group `g`, its four words wait on a state whose capacity group `g`'s
  -- permutation reads
  have inv : ∀ g < 16, ∃ X, (⟨S, []⟩ : Fs).absorbAll ((List.range (4 * (g + 1))).map f) dsObserve =
      ⟨X, (slWords σ b g).map (·, dsObserve)⟩ ∧ CapV σ (slCap b g) X := by
    intro g
    induction g with
    | zero =>
      intro _
      refine ⟨S, ?_, ?_⟩
      · rw [absorbAll_short _ _ _ (by simp)]
        rfl
      · exact capV_of_load ((G 0 (by omega)).2.1 rfl) ht
    | succ g ih =>
      intro hg1
      obtain ⟨X, hX, hc⟩ := ih (by omega)
      have hlen : ((⟨S, []⟩ : Fs).absorbAll ((List.range (4 * (g + 1))).map f) dsObserve).pend.length
          = 4 := by rw [hX]; simp [slWords]
      refine ⟨((⟨S, []⟩ : Fs).absorbAll ((List.range (4 * (g + 1))).map f) dsObserve).perm, ?_, ?_⟩
      · rw [range_map_take, absorbAll_append, ← hw, slWords_cons, absorbAll_full hlen,
          ← slWords_cons, absorbAll_short _ _ _ (by simp [slWords])]
        rfl
      · have hrun := permV (s := ⟨X, (slWords σ b g).map (·, dsObserve)⟩)
          (slGroup_rate fun j hj ↦ ((G g (by omega)).1 j hj).1.2) hc hz (G g (by omega)).2.2
        rw [← hX] at hrun
        have := (runOf_vRun hrun).2.2
        simpa [slCap] using this
  have hZ : ∀ z < 64, (LoadHolds rd (σ cur) z (f z) ∧ FsPackOk σ (.n (slB b z)) (slB b z + 1)
      dsObserve) ∧ LoadHolds rd (σ dst) z (f z) := by
    intro z hz
    have := (G (z / 4) (by omega)).1 (z % 4) (Nat.mod_lt _ (by norm_num))
    rwa [Nat.div_add_mod] at this
  obtain ⟨X, hX, hc⟩ := inv 15 (by omega)
  have hrun := permV (s := ⟨X, (slWords σ b 15).map (·, dsObserve)⟩)
    (slGroup_rate fun j hj ↦ ((G 15 (by omega)).1 j hj).1.2) hc hz (G 15 (by omega)).2.2
  rw [← hX] at hrun
  simp only [show 4 * (15 + 1) = 64 from rfl] at hX hrun
  refine ⟨fun z hz' ↦ ?_, fun z hz' ↦ (hZ z (by simpa using hz')).2, ?_, hrun, hn⟩
  · simp only [List.length_map, List.length_range] at hz'
    simpa using (hZ z hz').1.1
  · rw [hX]; simp [slWords, rateScalars]

end
end LeanVM.Guest.Functions.VerifySub
/-!
`verify_keccak`'s openings' lane weights (`keccak_slot_lanes`) and dot products.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset
open Common

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- **A dot product of values with loaded words.** -/
theorem dotLoadsT_holds {xs : List ℕ} {p : V} {off b : ℕ} {P : ℕ → E}
    (hP : ∀ k < xs.length, ∀ v, LoadHolds rd (σ p) (off + k) v → v = P k)
    (h2 : 2 ≤ xs.length) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (dotLoadsT xs p off b) next kret) :
    σ (.n (dotLoadsV b xs.length)) = ∑ k ∈ range xs.length, σ (.n (xs.getD k 0)) * P k ∧ next := by
  rw [dotLoadsT, holdsList_range_flatten _ _ (fun k ↦ by split <;> rfl)] at h
  obtain ⟨hall, hn⟩ := h
  have acc : ∀ k, 1 ≤ k → k < xs.length →
      σ (.n (b + 3 * k + 1)) = ∑ j ∈ range (k + 1), σ (.n (xs.getD j 0)) * P j := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      have hb := hall (k + 1) hk
      simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
        and_true] at hb
      obtain ⟨l1, m, a⟩ := hb
      rw [a, m, hP (k + 1) hk _ l1, Finset.sum_range_succ _ (k + 1)]
      congr 1
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have h0 := hall 0 (by omega)
        simp only [↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at h0
        obtain ⟨l1', m'⟩ := h0
        simp only [↓reduceIte, zero_add, Finset.sum_range_one]
        have e0 := hP 0 (by omega) _ (by simpa using l1')
        rw [m', e0]
      · simp only [show ¬ (k + 1 = 1) by omega, ↓reduceIte]
        rw [show b + 3 * (k + 1) - 2 = b + 3 * k + 1 by omega]
        exact ih (by omega) (by omega)
  refine ⟨?_, hn⟩
  simp only [dotLoadsV, show ¬ (xs.length = 1) by omega, ↓reduceIte]
  rw [show b + 3 * (xs.length - 1) + 1 = b + 3 * (xs.length - 1) + 1 from rfl,
    acc (xs.length - 1) (by omega) (by omega),
    show xs.length - 1 + 1 = xs.length by omega]

end
end LeanVM.Guest.Functions.VerifySub
