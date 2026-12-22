/-
  LeanVM.Guest.B1.Fs.SqueezePoint

  B1 for `squeeze_point_from`: a run of challenges after a given first, nothing waiting.
-/

module

public import LeanVM.Guest.B1.Fs.Message
public import LeanVM.Guest.B1.Fs.Steps
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.KernelRfl
import LeanVM.Guest.Vc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
public meta import LeanVM.Guest.B1.Common.Spec

/-!
# `squeeze_point_from`

`squeeze_point_from__L{n}(fs0, first, point)` (`guests/lean_ethereum.py`) stores `first` at
`point[0]`, then squeezes `n - 1` challenges from the sponge `fs0` points to (`squeeze(sp,
no_rate, 0)`: a permutation of the zero rate, the pad run's zeros), storing each at `point[x + 1]`,
and returns a pointer to the last state.

`vc` computes each deployed function's condition with each permutation's thirteen output cells
left as words the permutation writes (`KeccakWrites`, the rule `keccakWrites_all` erased), so that
each permutation reads five words rather than the whole chain before it: `first` stored, the five
words loaded through `fs0`, then round by round the permutation of the zero rate over the five
cells `8..12` of the run before it (`runCap`) and its challenge stored, then the returned run.
`SpfR` is that condition for `n` rounds from round `k`, which the kernel compares with the computed
one (`kernel_rfl`); `spfR_succ` reads a round as `Fs.perm` (`kw_exists`) and `spfR_cellsList` the
rounds as `Fs.squeezeN`, by induction on `n`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The five cells `8..12` of a run of thirteen, the capacity a permutation from it reads. -/
def runCap (ys : List E) : List E := [ys.getD 8 0, ys.getD 9 0, ys.getD 10 0, ys.getD 11 0, ys.getD 12 0]

/-- **The run a Fiat-Shamir permutation writes is its state's cells.** -/
theorem keccakWrites_fs (O : KeccakState) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : E) :
    KeccakWrites fsFlags O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] ↔
      [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] = cellsList O := by
  change (∀ c : Fin 13, c.val < 13 → _ = cellsOfState O false c) ↔ _
  constructor
  · intro h
    simp only [cellsList, List.cons.injEq, and_true]
    exact ⟨h 0 (by native_decide), h 1 (by native_decide), h 2 (by native_decide), h 3 (by native_decide), h 4 (by native_decide),
      h 5 (by native_decide), h 6 (by native_decide), h 7 (by native_decide), h 8 (by native_decide), h 9 (by native_decide),
      h 10 (by native_decide), h 11 (by native_decide), h 12 (by native_decide)⟩
  · intro h c _
    rw [h]
    fin_cases c <;> rfl

/-- **The words a Fiat-Shamir permutation writes**, named by thirteen existentials, are its state's
cells. -/
theorem kw_exists (O : KeccakState) (P : List E → Prop) :
    (∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12,
      KeccakWrites fsFlags O [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] ∧
        P [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]) ↔ P (cellsList O) := by
  simp only [keccakWrites_fs]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, hp⟩
    rwa [← h]
  · intro hp
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hp⟩

/-- `n` squeezes from round `k`, from the run `ys` before them, returning `rets`, as `vc` writes
them: each round's permutation of the zero rate over `runCap` of the run before it, its output run
named, its challenge stored at `point[k + 1]`; then the returned run. -/
private def SpfR (rd : Reader) (point : E) (rets : List E) : ℕ → ℕ → List E → Prop
  | _, 0, ys => ∃ x, IsInK x ∧ (∀ j < 13, ∀ w : E, rd (x.limb 0 * addressOfIndex j) = some w →
      w = ys.getD j 0) ∧ [x] = rets
  | k, n + 1, ys => topsZero (runCap ys)
      (∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12,
        KeccakWrites fsFlags (keccakF1600 (stateOfCells (cells13 ([0, 0, 0, 0, 0, 0, 0, 0] ++ runCap ys)) false))
          [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] ∧
        LoadHolds rd point (k + 1) (y0 + y * y * y1) ∧
        SpfR rd point rets (k + 1) n [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12])

private theorem rateOf_nil : rateOf [] = [0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [rateOf_eq_cells [] (by simp)]
  rfl

private theorem cellsList_challenge (S : KeccakState) :
    (cellsList S).getD 0 0 + y * y * (cellsList S).getD 1 0 = challengeOf S :=
  (Keccak.challengeOf_cells S).symm

/-- **A round of `SpfR`** from a run whose capacity `c` permutes as `S0`'s sponge with nothing
waiting: the challenge of `Fs.perm` stored, the rest from its run. -/
private theorem spfR_succ (rd : Reader) (point : E) (rets : List E) (k n : ℕ) (ys c : List E)
    (S0 : KeccakState) (hc : runCap ys = c) (ht : ∀ w ∈ c, w.limb 2 = 0)
    (h : permOf (rateOf [] ++ c) = (⟨S0, []⟩ : Fs).perm) :
    SpfR rd point rets k (n + 1) ys ↔ LoadHolds rd point (k + 1) (challengeOf (⟨S0, []⟩ : Fs).perm) ∧
      SpfR rd point rets (k + 1) n (cellsList (⟨S0, []⟩ : Fs).perm) := by
  have hO : keccakF1600 (stateOfCells (cells13 ([0, 0, 0, 0, 0, 0, 0, 0] ++ runCap ys)) false) =
      (⟨S0, []⟩ : Fs).perm := by
    rw [← h, rateOf_nil, hc]
    rfl
  have hT : ∀ P : Prop, topsZero (runCap ys) P ↔ P := fun P ↦ by
    rw [topsZero_iff, hc]
    exact and_iff_right ht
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
    rw [spfR_succ rd point rets k n (cellsList S) (capOf S) S rfl
      (by simp only [capOf, List.mem_cons, List.not_mem_nil, or_false]; rintro w (rfl | rfl | rfl | rfl | rfl) <;> rfl)
      (permOf_carried S []),
      spfR_cellsList rd point rets n (k + 1)]
    simp only [Fs.squeezeN_succ, Fs.squeeze]
    rw [readsAt_cons_pow, and_assoc]

/-- A deployed `squeeze_point_from__L{n}`'s condition as its rounds' is its meaning. -/
private theorem spf_iff (n : ℕ) (hn : 2 ≤ n) (rd : Reader) (rets : List E) {fs0 first point : E}
    {C : Prop} (h : C ↔ LoadHolds rd point 0 first ∧ ∃ w0, LoadHolds rd fs0 8 w0 ∧
      ∃ w1, LoadHolds rd fs0 9 w1 ∧ ∃ w2, LoadHolds rd fs0 10 w2 ∧ ∃ w3, LoadHolds rd fs0 11 w3 ∧
      ∃ w4, LoadHolds rd fs0 12 w4 ∧ SpfR rd point rets 0 (n - 1) [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4]) :
    C ↔ MeaningSqueezePointFrom n rd [fs0, first, point] rets := by
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
  have hs : ∀ w0 w1 w2 w3 w4 : E, (w0.limb 2 = 0 ∧ w1.limb 2 = 0 ∧ w2.limb 2 = 0 ∧ w3.limb 2 = 0 ∧
      w4.limb 2 = 0) → (SpfR rd point rets 0 (m + 1) [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4] ↔
      ReadsAt rd (point * gen ^ 1) ((Fs.ofWords [w0, w1, w2, w3, w4]).squeezeN (m + 1)).1 ∧
        RetRun rd ((Fs.ofWords [w0, w1, w2, w3, w4]).squeezeN (m + 1)).2.state fun x ↦ [x] = rets) := by
    rintro w0 w1 w2 w3 w4 ⟨t0, t1, t2, t3, t4⟩
    rw [spfR_succ rd point rets 0 m _ [w0, w1, w2, w3, w4] _ rfl
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro w (rfl | rfl | rfl | rfl | rfl) <;> assumption)
      (permOf_ofCap [w0, w1, w2, w3, w4] []),
      spfR_cellsList rd point rets m 1]
    simp only [Fs.ofWords, Fs.squeezeN_succ, Fs.squeeze]
    rw [readsAt_cons_pow, and_assoc]
  rw [h, hm, MeaningSqueezePointFrom, hm]
  simp only [capAt_iff]
  constructor
  · rintro ⟨h0, w0, h8, w1, h9, w2, h10, w3, h11, w4, h12, hr⟩
    have ht : w0.limb 2 = 0 ∧ w1.limb 2 = 0 ∧ w2.limb 2 = 0 ∧ w3.limb 2 = 0 ∧ w4.limb 2 = 0 := by
      have h := hr
      rw [SpfR] at h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    obtain ⟨hr, hret⟩ := (hs w0 w1 w2 w3 w4 ht).mp hr
    obtain ⟨p, hp, hret⟩ := retRun_iff.mp hret
    exact ⟨_, ⟨w0, w1, w2, w3, w4, rfl, h8, h9, h10, h11, h12, ht⟩,
      readsAt_cons_zero.mpr ⟨h0, by simpa using hr⟩, p, hp, hret.symm⟩
  · rintro ⟨_, ⟨w0, w1, w2, w3, w4, rfl, h8, h9, h10, h11, h12, ht⟩, hr, p, hp, hret⟩
    obtain ⟨h0, hr⟩ := readsAt_cons_zero.mp hr
    exact ⟨h0, w0, h8, w1, h9, w2, h10, w3, h11, w4, h12,
      (hs w0 w1 w2 w3 w4 ht).mpr ⟨by simpa using hr, retRun_iff.mpr ⟨p, hp, hret.symm⟩⟩⟩

private theorem spf_holds_6 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 6) args rets ↔ MeaningSqueezePointFrom 6 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 6) (j := idx% «squeeze_point_from__L6»)
    (f := Fn.«squeeze_point_from__L6».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L6») + 1 = spfName 6; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 6 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_7 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 7) args rets ↔ MeaningSqueezePointFrom 7 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 7) (j := idx% «squeeze_point_from__L7»)
    (f := Fn.«squeeze_point_from__L7».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L7») + 1 = spfName 7; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 7 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_8 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 8) args rets ↔ MeaningSqueezePointFrom 8 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 8) (j := idx% «squeeze_point_from__L8»)
    (f := Fn.«squeeze_point_from__L8».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L8») + 1 = spfName 8; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 8 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_9 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 9) args rets ↔ MeaningSqueezePointFrom 9 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 9) (j := idx% «squeeze_point_from__L9»)
    (f := Fn.«squeeze_point_from__L9».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L9») + 1 = spfName 9; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 9 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_10 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 10) args rets ↔ MeaningSqueezePointFrom 10 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 10) (j := idx% «squeeze_point_from__L10»)
    (f := Fn.«squeeze_point_from__L10».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L10») + 1 = spfName 10; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 10 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_11 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 11) args rets ↔ MeaningSqueezePointFrom 11 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 11) (j := idx% «squeeze_point_from__L11»)
    (f := Fn.«squeeze_point_from__L11».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L11») + 1 = spfName 11; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 11 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_12 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 12) args rets ↔ MeaningSqueezePointFrom 12 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 12) (j := idx% «squeeze_point_from__L12»)
    (f := Fn.«squeeze_point_from__L12».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L12») + 1 = spfName 12; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 12 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_13 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 13) args rets ↔ MeaningSqueezePointFrom 13 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 13) (j := idx% «squeeze_point_from__L13»)
    (f := Fn.«squeeze_point_from__L13».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L13») + 1 = spfName 13; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 13 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_14 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 14) args rets ↔ MeaningSqueezePointFrom 14 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 14) (j := idx% «squeeze_point_from__L14»)
    (f := Fn.«squeeze_point_from__L14».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L14») + 1 = spfName 14; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 14 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_15 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 15) args rets ↔ MeaningSqueezePointFrom 15 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 15) (j := idx% «squeeze_point_from__L15»)
    (f := Fn.«squeeze_point_from__L15».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L15») + 1 = spfName 15; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 15 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_16 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 16) args rets ↔ MeaningSqueezePointFrom 16 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 16) (j := idx% «squeeze_point_from__L16»)
    (f := Fn.«squeeze_point_from__L16».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L16») + 1 = spfName 16; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 16 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_17 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 17) args rets ↔ MeaningSqueezePointFrom 17 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 17) (j := idx% «squeeze_point_from__L17»)
    (f := Fn.«squeeze_point_from__L17».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L17») + 1 = spfName 17; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 17 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_18 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 18) args rets ↔ MeaningSqueezePointFrom 18 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 18) (j := idx% «squeeze_point_from__L18»)
    (f := Fn.«squeeze_point_from__L18».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L18») + 1 = spfName 18; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 18 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_19 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 19) args rets ↔ MeaningSqueezePointFrom 19 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 19) (j := idx% «squeeze_point_from__L19»)
    (f := Fn.«squeeze_point_from__L19».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L19») + 1 = spfName 19; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 19 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_20 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 20) args rets ↔ MeaningSqueezePointFrom 20 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 20) (j := idx% «squeeze_point_from__L20»)
    (f := Fn.«squeeze_point_from__L20».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L20») + 1 = spfName 20; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 20 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_21 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 21) args rets ↔ MeaningSqueezePointFrom 21 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 21) (j := idx% «squeeze_point_from__L21»)
    (f := Fn.«squeeze_point_from__L21».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L21») + 1 = spfName 21; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 21 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_22 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 22) args rets ↔ MeaningSqueezePointFrom 22 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 22) (j := idx% «squeeze_point_from__L22»)
    (f := Fn.«squeeze_point_from__L22».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L22») + 1 = spfName 22; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 22 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_23 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 23) args rets ↔ MeaningSqueezePointFrom 23 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 23) (j := idx% «squeeze_point_from__L23»)
    (f := Fn.«squeeze_point_from__L23».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L23») + 1 = spfName 23; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 23 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_24 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 24) args rets ↔ MeaningSqueezePointFrom 24 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 24) (j := idx% «squeeze_point_from__L24»)
    (f := Fn.«squeeze_point_from__L24».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L24») + 1 = spfName 24; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 24 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_25 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 25) args rets ↔ MeaningSqueezePointFrom 25 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 25) (j := idx% «squeeze_point_from__L25»)
    (f := Fn.«squeeze_point_from__L25».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L25») + 1 = spfName 25; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 25 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_26 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 26) args rets ↔ MeaningSqueezePointFrom 26 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 26) (j := idx% «squeeze_point_from__L26»)
    (f := Fn.«squeeze_point_from__L26».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L26») + 1 = spfName 26; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 26 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_27 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 27) args rets ↔ MeaningSqueezePointFrom 27 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 27) (j := idx% «squeeze_point_from__L27»)
    (f := Fn.«squeeze_point_from__L27».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L27») + 1 = spfName 27; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 27 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem spf_holds_28 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 28) args rets ↔ MeaningSqueezePointFrom 28 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 28) (j := idx% «squeeze_point_from__L28»)
    (f := Fn.«squeeze_point_from__L28».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L28») + 1 = spfName 28; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 28 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

set_option maxHeartbeats 400000 in
private theorem spf_holds_29 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 29) args rets ↔ MeaningSqueezePointFrom 29 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 29) (j := idx% «squeeze_point_from__L29»)
    (f := Fn.«squeeze_point_from__L29».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L29») + 1 = spfName 29; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 29 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

set_option maxHeartbeats 400000 in
private theorem spf_holds_30 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (spfName 30) args rets ↔ MeaningSqueezePointFrom 30 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := spfName 30) (j := idx% «squeeze_point_from__L30»)
    (f := Fn.«squeeze_point_from__L30».core) (by kernel_rfl)
    (by change (idx% «squeeze_point_from__L30») + 1 = spfName 30; native_decide))]
  rcases args with _ | ⟨fs0, _ | ⟨first, _ | ⟨point, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, limb_zero, -keccakWrites_all] <;>
    first | exact spf_iff 30 (by native_decide) rd rets (by kernel_rfl) | exact Iff.rfl

/-- `squeeze_point_from__L{n}`'s core IR is its meaning, for every deployed `n`. -/
def squeeze_point_from_Spec : Prop := squeeze_point_from_SpecP coreProgram

/-- **`squeeze_point_from`'s core IR is its meaning**, at every deployed `n`. -/
theorem squeeze_point_from_holds : squeeze_point_from_Spec := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  rw [List.mem_range] at hi
  interval_cases i
  · exact spf_holds_6
  · exact spf_holds_7
  · exact spf_holds_8
  · exact spf_holds_9
  · exact spf_holds_10
  · exact spf_holds_11
  · exact spf_holds_12
  · exact spf_holds_13
  · exact spf_holds_14
  · exact spf_holds_15
  · exact spf_holds_16
  · exact spf_holds_17
  · exact spf_holds_18
  · exact spf_holds_19
  · exact spf_holds_20
  · exact spf_holds_21
  · exact spf_holds_22
  · exact spf_holds_23
  · exact spf_holds_24
  · exact spf_holds_25
  · exact spf_holds_26
  · exact spf_holds_27
  · exact spf_holds_28
  · exact spf_holds_29
  · exact spf_holds_30

end
end LeanVM.Guest.B1
