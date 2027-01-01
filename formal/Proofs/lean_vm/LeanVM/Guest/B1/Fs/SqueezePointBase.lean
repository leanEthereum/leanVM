/-
  LeanVM.Guest.B1.Fs.SqueezePointBase

  B1 for `squeeze_point_from`: a deployed function's condition as its rounds' is its meaning.
-/

module

public import LeanVM.Guest.B1.Fs.Message
public import LeanVM.Guest.B1.Fs.Steps
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.KernelRfl
import LeanVM.Core.Vc
import Mathlib.Tactic.FinCases

/-!
# `squeeze_point_from`

`squeeze_point_from__L{n}(fs0, first, point)` (`LeanVM/Guest/Program/`) stores `first` at
`point[0]`, then squeezes `n - 1` challenges from the sponge `fs0` points to (`squeeze(sp,
no_rate, 0)`: a permutation of the zero rate, the pad run's zeros), storing each at `point[x + 1]`,
and returns a pointer to the last state.

`vc` computes each deployed function's condition with each permutation's twelve output cells
left as words the permutation writes (`KeccakWrites`, the rule `keccakWrites_0` erased), so that
each permutation reads four words rather than the whole chain before it: `first` stored, the four
words loaded through `fs0`, then round by round the permutation of the zero rate over the four
cells `8..11` of the run before it (`runCap`) and its challenge stored, then the returned run.
`SpfR` is that condition for `n` rounds from round `k`, which the kernel compares with the computed
one (`kernel_rfl`); `spfR_succ` reads a round as `Fs.perm` (`kw_exists`) and `spfR_cellsList` the
rounds as `Fs.squeezeN`, by induction on `n`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Core.Value.Keccak (cellsOfState stateOfCells)

@[expose] public section

/-- The four cells `8..11` of a run of twelve, the capacity a permutation from it reads. -/
def runCap (ys : List E) : List E := [ys.getD 8 0, ys.getD 9 0, ys.getD 10 0, ys.getD 11 0]

/-- **The run a Fiat-Shamir permutation writes is its state's cells.** -/
theorem keccakWrites_fs (O : KeccakState) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : E) :
    KeccakWrites fsFlags O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] ↔
      [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] = cellsList O := by
  rw [keccakWrites_0 rfl]
  simp only [cellsList, List.cons.injEq, and_true]

/-- **The words a Fiat-Shamir permutation writes**, named by twelve existentials, are its state's
cells. -/
theorem kw_exists (O : KeccakState) (P : List E → Prop) :
    (∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11,
      KeccakWrites fsFlags O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] ∧
        P [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11]) ↔ P (cellsList O) := by
  simp only [keccakWrites_fs]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, hp⟩
    rwa [← h]
  · intro hp
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, hp⟩

/-- `n` squeezes from round `k`, from the run `ys` before them, returning `rets`, as `vc` writes
them: each round's permutation of the zero rate over `runCap` of the run before it, its output run
named, its challenge stored at `point[k + 1]`; then the returned run. -/
def SpfR (rd : Reader) (point : E) (rets : List E) : ℕ → ℕ → List E → Prop
  | _, 0, ys => ∃ x, IsInK x ∧ (∀ j < 12, ∀ w : E, rd (x.limb 0 * addressOfIndex j) = some w →
      w = ys.getD j 0) ∧ [x] = rets
  | k, n + 1, ys => reads0 [] (runCap ys)
      (∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11,
        KeccakWrites fsFlags (keccakF1600 (stateOfCells (cellsOf ([0, 0, 0, 0, 0, 0, 0, 0] ++ runCap ys)) false))
          [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] ∧
        LoadHolds rd point (k + 1) (y0 + y * y * y1) ∧
        SpfR rd point rets (k + 1) n [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11])

private theorem rateOf_nil : rateOf [] = [0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [rateOf_eq_cells [] (by simp)]
  rfl

private theorem cellsList_challenge (S : KeccakState) :
    (cellsList S).getD 0 0 + y * y * (cellsList S).getD 1 0 = challengeOf S :=
  (Keccak.challengeOf_cells S).symm

/-- **A round of `SpfR`** from a run whose capacity `c` permutes as `S0`'s sponge with nothing
waiting: the challenge of `Fs.perm` stored, the rest from its run. -/
private theorem spfR_succ (rd : Reader) (point : E) (rets : List E) (k n : ℕ) (ys c : List E)
    (S0 : KeccakState) (hc : runCap ys = c)
    (ht : CapHolds c)
    (h : permOf (rateOf [] ++ c) = (⟨S0, []⟩ : Fs).perm) :
    SpfR rd point rets k (n + 1) ys ↔ LoadHolds rd point (k + 1) (challengeOf (⟨S0, []⟩ : Fs).perm) ∧
      SpfR rd point rets (k + 1) n (cellsList (⟨S0, []⟩ : Fs).perm) := by
  have hO : keccakF1600 (stateOfCells (cellsOf ([0, 0, 0, 0, 0, 0, 0, 0] ++ runCap ys)) false) =
      (⟨S0, []⟩ : Fs).perm := by
    rw [← h, rateOf_nil, hc]
    rfl
  have hT : ∀ P : Prop, reads0 [] (runCap ys) P ↔ P := fun P ↦ by
    rw [reads0_iff, hc, and_iff_right (by simp), and_iff_right ht]
  rw [SpfR, hT]
  refine (kw_exists _ fun ys ↦ LoadHolds rd point (k + 1) (ys.getD 0 0 + y * y * ys.getD 1 0) ∧
    SpfR rd point rets (k + 1) n ys).trans ?_
  rw [hO, cellsList_challenge]

/-- **`SpfR` from a state's run is `Fs.squeezeN`**: `n` squeezes from round `k`, their challenges
stored from `point[k + 1]`, then the returned run of the last state. -/
private theorem spfR_cellsList (rd : Reader) (point : E) (rets : List E) :
    ∀ (n k : ℕ) (S : KeccakState), SpfR rd point rets k n (cellsList S) ↔
      ReadsAt rd (point * gen ^ (k + 1)) ((⟨S, []⟩ : Fs).squeezeN n).1 ∧
        RetRun rd ((⟨S, []⟩ : Fs).squeezeN n).2.state fun x ↦ [x] = rets
  | 0, k, S => by
    simp only [SpfR, Fs.squeezeN, readsAt_nil, true_and, RetRun]
  | n + 1, k, S => by
    rw [spfR_succ rd point rets k n (cellsList S) (capOf S) S rfl (capHolds_capOf S)
      (permOf_carried S []),
      spfR_cellsList rd point rets n (k + 1)]
    simp only [Fs.squeezeN_succ, Fs.squeeze]
    rw [readsAt_cons_pow, and_assoc]

/-- A deployed `squeeze_point_from__L{n}`'s condition as its rounds' is its meaning. -/
theorem spf_iff (n : ℕ) (hn : 2 ≤ n) (rd : Reader) (rets : List E) {fs0 first point : E}
    {C : Prop} (h : C ↔ LoadHolds rd point 0 first ∧ ∃ w0, LoadHolds rd fs0 8 w0 ∧
      ∃ w1, LoadHolds rd fs0 9 w1 ∧ ∃ w2, LoadHolds rd fs0 10 w2 ∧ ∃ w3, LoadHolds rd fs0 11 w3 ∧
      SpfR rd point rets 0 (n - 1) [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3]) :
    C ↔ MeaningSqueezePointFrom n rd [fs0, first, point] rets := by
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
  have hs : ∀ w0 w1 w2 w3 : E, CapHolds [w0, w1, w2, w3] →
      (SpfR rd point rets 0 (m + 1) [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3] ↔
      ReadsAt rd (point * gen ^ 1) ((Fs.ofWords [w0, w1, w2, w3]).squeezeN (m + 1)).1 ∧
        RetRun rd ((Fs.ofWords [w0, w1, w2, w3]).squeezeN (m + 1)).2.state fun x ↦ [x] = rets) := by
    intro w0 w1 w2 w3 hc
    rw [spfR_succ rd point rets 0 m _ [w0, w1, w2, w3] _ rfl hc (permOf_ofCap [w0, w1, w2, w3] []),
      spfR_cellsList rd point rets m 1]
    simp only [Fs.ofWords, Fs.squeezeN_succ, Fs.squeeze]
    rw [readsAt_cons_pow, and_assoc]
  rw [h, hm, MeaningSqueezePointFrom, hm]
  simp only [capAt_iff]
  constructor
  · rintro ⟨h0, w0, h8, w1, h9, w2, h10, w3, h11, hr⟩
    have hc : CapHolds [w0, w1, w2, w3] := by
      have h := hr
      rw [SpfR, reads0_iff] at h
      exact h.2.1
    obtain ⟨hr, hret⟩ := (hs w0 w1 w2 w3 hc).mp hr
    obtain ⟨p, hp, hret⟩ := retRun_iff.mp hret
    exact ⟨_, ⟨w0, w1, w2, w3, rfl, h8, h9, h10, h11, hc⟩,
      readsAt_cons_zero.mpr ⟨h0, by simpa using hr⟩, p, hp, hret.symm⟩
  · rintro ⟨_, ⟨w0, w1, w2, w3, rfl, h8, h9, h10, h11, hc⟩, hr, p, hp, hret⟩
    obtain ⟨h0, hr⟩ := readsAt_cons_zero.mp hr
    exact ⟨h0, w0, h8, w1, h9, w2, h10, w3, h11,
      (hs w0 w1 w2 w3 hc).mpr ⟨by simpa using hr, retRun_iff.mpr ⟨p, hp, hret.symm⟩⟩⟩

end
end LeanVM.Guest.B1
