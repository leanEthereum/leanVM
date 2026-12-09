/-
  LeanVM.Guest.Value.KeccakDuplex

  The guest's Fiat-Shamir duplex step, one continued `KECCAK`, is the Spec's `duplex`; its
  challenge is the first output cell.
-/

module

import LeanVM.Guest.Value.KeccakLayout
public import Statement.Verifier.Transcript
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.KeccakEval
public import Statement.LeanIsa
import Mathlib.Tactic.Ring

/-!
# The duplex sponge in cells

The verifier's transcript (`Statement/Verifier/Transcript.lean`, `Sponge`, `duplex`, `absorb`,
`squeeze`) is a duplex over Keccak-f[1600]: up to four waiting scalars, each its two limbs, a zero
lane and its tag (`pendingLanes`), are added to the rate lanes `0..16`, and the other lanes are
kept (`duplexInput`). The guest holds the sponge as a token naming its last permutation's output;
a waiting scalar `x` with tag `t` is two rate cells, `x` itself and `y·t` (`scalarCells`); a
permutation is `keccak(a, b, out, tail=, state=tok)`, lowered as one `KECCAK` continuing the state
the token names (`.cont false`), in the even layout, whose cells `0..7` are the waiting cells (zeros
past them) and whose cell `8` is zero.

* `messageState_duplex`: that `KECCAK`'s input is `duplexInput ⟨S, pending⟩`;
* `squeeze_id`, `absorb_id_full`: the Spec's operations at `m = Id`, `F = keccakF1600`;
* `challengeOf_eq`: `challenge_from_state` reads `challengeOf`, the first output cell;
* `powLane_eq`: the proof of work, lane `2`, is the low limb of the second output cell.
-/

namespace LeanVM.Guest.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.KeccakEval

@[expose] public section

/-! ## The rate cells of waiting scalars -/

/-- Rate cell `c < 8` of the waiting scalars: lanes `2c` and `2c + 1` of `pendingLanes`, zero past
them. -/
def rateCell (pending : List (E × ℕ)) (c : ℕ) : E :=
  E.ofLimbs (K.ofLane ((Compile.pendingLanes pending).getD (2 * c) 0))
    (K.ofLane ((Compile.pendingLanes pending).getD (2 * c + 1) 0))

/-- The two rate cells of one waiting scalar `x` with tag `t`: `x` itself, then the zero lane and
the tag (`fs_pack`: `rate[2k] = x`, `rate[2k + 1] = Y_TOWER * tag`). -/
def scalarCells (x : E) (t : ℕ) : E × E := (x, E.ofLimbs 0 (K.ofBits t))

theorem length_pendingLanes (ps : List (E × ℕ)) :
    (Compile.pendingLanes ps).length = 4 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Compile.pendingLanes] at *; omega

/-- Lane `j < 4` of waiting scalar `k`. -/
theorem getD_pendingLanes (ps : List (E × ℕ)) {k : ℕ} (hk : k < ps.length) {j : ℕ} (hj : j < 4) :
    (Compile.pendingLanes ps).getD (4 * k + j) 0 =
      [(ps[k].1.limb 0).lane, (ps[k].1.limb 1).lane, 0, ps[k].2.toUInt64].getD j 0 := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
    simp only [Compile.pendingLanes, List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases k with
    | zero =>
      rw [List.getElem?_append_left (by simp; omega)]
      simp
    | succ k =>
      rw [List.getElem?_append_right (by simp; omega)]
      have := ih (k := k) (by simpa using hk)
      simp only [Compile.pendingLanes, List.getD_eq_getElem?_getD] at this
      simp only [List.length_cons, List.length_nil, List.getElem_cons_succ]
      rw [show 4 * (k + 1) + j - (0 + 1 + 1 + 1 + 1) = 4 * k + j by omega, this]

/-- **Waiting scalar `k` sits in rate cells `2k` and `2k + 1`** (`fs_pack(rate, k, x, tag)`). -/
theorem rateCell_scalar (ps : List (E × ℕ)) (k : ℕ) (hk : k < ps.length) :
    (rateCell ps (2 * k), rateCell ps (2 * k + 1)) = scalarCells ps[k].1 ps[k].2 := by
  have e0 : 2 * (2 * k) = 4 * k + 0 := by ring
  have e1 : 2 * (2 * k) + 1 = 4 * k + 1 := by ring
  have e2 : 2 * (2 * k + 1) = 4 * k + 2 := by ring
  have e3 : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by ring
  rw [rateCell, rateCell, e1, e0, e3, e2, getD_pendingLanes ps hk (show 0 < 4 by omega),
    getD_pendingLanes ps hk (show 1 < 4 by omega), getD_pendingLanes ps hk (show 2 < 4 by omega),
    getD_pendingLanes ps hk (show 3 < 4 by omega)]
  exact Prod.ext (ofLimbs_limb _) rfl

/-- Rate cells past the waiting scalars are zero. -/
theorem rateCell_past (ps : List (E × ℕ)) {c : ℕ} (hc : 2 * ps.length ≤ c) : rateCell ps c = 0 := by
  have h1 : (Compile.pendingLanes ps).length ≤ 2 * c := by rw [length_pendingLanes]; omega
  simp only [rateCell, List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
    List.getElem?_eq_none (show (Compile.pendingLanes ps).length ≤ 2 * c + 1 by omega),
    Option.getD_none, ofLane_zero]
  exact zero_eq_ofLimbs.symm

/-! ## The duplex step -/

/-- Lanes past the waiting scalars' are zero. -/
theorem getD_pendingLanes_past (ps : List (E × ℕ)) {i : ℕ} (h : 4 * ps.length ≤ i) :
    (Compile.pendingLanes ps).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (show (Compile.pendingLanes ps).length ≤ i by rw [length_pendingLanes]; omega),
    Option.getD_none]

/-- **The duplex step's input is `duplexInput`**: nine message cells in the even layout, cells
`0..7` the waiting scalars' rate cells (`rateCell`, at most four scalars) and cell `8` zero, added
to the state `S` a sponge block continues, are `duplexInput ⟨S, pending⟩`. -/
theorem messageState_duplex {S : KeccakState} {pending : List (E × ℕ)} {cells : Fin 9 → E}
    (hlen : pending.length ≤ 4) (hrate : ∀ c : Fin 9, c.val < 8 → cells c = rateCell pending c)
    (h8 : cells 8 = 0) :
    addStates (messageState cells false) S =
      Compile.duplexInput ⟨S, pending, none⟩ := by
  apply Vector.ext
  intro i hi
  have hl := lane_addStates (messageState cells false) S ⟨i, hi⟩
  have e := lane_fin (addStates (messageState cells false) S) ⟨i, hi⟩
  simp only [Fin.getElem_fin] at e
  rw [← e, hl, lane_messageState cells false ⟨i, hi⟩]
  simp only [Compile.duplexInput, Vector.getElem_ofFn]
  rw [UInt64.xor_comm (Keccak.lane S i)]
  refine congrArg (· ^^^ Keccak.lane S i) ?_
  by_cases h : i < 16
  · have hc : laneCellIdx false i < 8 := by simp only [laneCellIdx, Bool.false_eq_true, ↓reduceIte]; omega
    simp only [show i < 17 by omega, ↓reduceDIte]
    rw [hrate _ hc]
    simp only [rateCell, laneCellIdx, laneLimb, laneLimbIdx, Bool.false_eq_true, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · simp only [h2, Fin.zero_eta, limb_ofLimbs, Matrix.cons_val_zero, lane_ofLane,
        show 2 * (i / 2) = i by omega]
    · simp only [h2, Fin.mk_one, limb_ofLimbs, Matrix.cons_val_one, Matrix.cons_val_zero,
        lane_ofLane, show 2 * (i / 2) + 1 = i by omega]
  · rw [getD_pendingLanes_past pending (by omega)]
    by_cases h16 : i = 16
    · subst h16
      have h8' : cells ⟨laneCellIdx false 16, by decide⟩ = 0 := h8
      simp only [show (16 : ℕ) < 17 by omega, ↓reduceDIte, h8', limb_zero, lane_zero]
    · simp only [show ¬ i < 17 by omega, ↓reduceDIte]

/-- `squeeze` with Keccak-f and no ground challenge: a permutation, its challenge. -/
theorem squeeze_id (sp : Compile.Sponge) (hg : sp.ground = none) :
    Compile.squeeze (m := Id) keccakF1600 sp =
      (Compile.challengeOf (keccakF1600 (Compile.duplexInput sp)),
        ⟨keccakF1600 (Compile.duplexInput sp), [], none⟩) := by
  obtain ⟨st, p, g⟩ := sp
  subst hg
  rfl

/-- `absorb` at a full queue permutes first. -/
theorem absorb_id_full (sp : Compile.Sponge) (x : E) (t : ℕ) (h : sp.pending.length = 4) :
    Compile.absorb (m := Id) keccakF1600 sp x t =
      ⟨keccakF1600 (Compile.duplexInput sp), [(x, t)], sp.ground⟩ := by
  obtain ⟨st, p, g⟩ := sp
  simp only at h
  simp only [Compile.absorb, Compile.duplex, Compile.rateScalars, h, ↓reduceIte]
  rfl

/-! ## Reading a challenge, packing a scalar -/

/-- **`challenge_from_state`**: the challenge of a state is its first output cell. -/
theorem challengeOf_eq (S : KeccakState) : Compile.challengeOf S = firstOutputCell S := rfl

/-- **The proof of work** (`absorbNonce`'s lane `2`) is the low limb of the full second output
cell (`grind_check`). -/
theorem powLane_eq (S : KeccakState) :
    Keccak.lane S 2 =
      ((E.ofLimbs (K.ofLane (Keccak.lane S 2)) (K.ofLane (Keccak.lane S 3))).limb 0).lane := rfl

/-- A `K` literal's lane. -/
@[simp] theorem ofLane_toUInt64 (t : ℕ) : K.ofLane t.toUInt64 = K.ofBits t := rfl
end
end LeanVM.Guest.Value.Keccak
