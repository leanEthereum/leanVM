/-
  LeanVM.Guest.Value.KeccakDuplex

  The guest's Fiat-Shamir duplex step, one continued `KECCAK`, is the Spec's `duplex`; its
  challenge is the output's cell `0` plus `y²` times its cell `1`.
-/

module

public import Statement.Verifier.Transcript
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.KeccakEval
public import Statement.LeanIsa
public import LeanVM.Parameters.Field
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# The duplex sponge in cells

The verifier's transcript (`Statement/Verifier/Transcript.lean`, `Sponge`, `duplex`, `absorb`,
`squeeze`) is a duplex over Keccak-f[1600]: up to four waiting scalars, each its three limbs and
its tag (`pendingLanes`), are added to the rate lanes `0..16`, and the other lanes are kept
(`duplexInput`). A waiting scalar `x` with tag `t` is two rate cells, `x` less its top limb and
`x₂ + y·t` (`scalarCells`); a permutation is `keccak(a, b, out, tail=, state=sp)`, one `KECCAK` in the even
layout whose cells `0..7` are the waiting cells (zeros past them) and whose cells `8..12` are those
of the state it continues.

* `stateOfCells_duplex`: that `KECCAK`'s input is `duplexInput ⟨S, pending⟩`;
* `squeeze_id`, `absorb_id_full`: the Spec's operations at `m = Id`, `F = keccakF1600`;
* `challengeOf_cells`: `challenge_from_state` reads `challengeOf`, the output's cell `0` plus `y²`
  times its cell `1`;
* `powLane_cells`: the proof of work, lane `3`, is the high limb of the output's cell `1`.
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
    (K.ofLane ((Compile.pendingLanes pending).getD (2 * c + 1) 0)) 0

/-- The two rate cells of one waiting scalar `x` with tag `t`: `x` less its top limb, then the top
limb and the tag (`fs_pack`: `rate[2k] = x + Y_SQ * top`, `rate[2k + 1] = top + Y_TOWER * tag`). -/
def scalarCells (x : E) (t : ℕ) : E × E :=
  (E.ofLimbs (x.limb 0) (x.limb 1) 0, E.ofLimbs (x.limb 2) (K.ofBits t) 0)

theorem length_pendingLanes (ps : List (E × ℕ)) :
    (Compile.pendingLanes ps).length = 4 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Compile.pendingLanes] at *; omega

/-- Lane `j < 4` of waiting scalar `k`. -/
theorem getD_pendingLanes (ps : List (E × ℕ)) {k : ℕ} (hk : k < ps.length) {j : ℕ} (hj : j < 4) :
    (Compile.pendingLanes ps).getD (4 * k + j) 0 =
      [(ps[k].1.limb 0).lane, (ps[k].1.limb 1).lane, (ps[k].1.limb 2).lane, ps[k].2.toUInt64].getD j 0 := by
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
  rfl

/-- Rate cells past the waiting scalars are zero. -/
theorem rateCell_past (ps : List (E × ℕ)) {c : ℕ} (hc : 2 * ps.length ≤ c) : rateCell ps c = 0 := by
  have h1 : (Compile.pendingLanes ps).length ≤ 2 * c := by rw [length_pendingLanes]; omega
  simp only [rateCell, List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
    List.getElem?_eq_none (show (Compile.pendingLanes ps).length ≤ 2 * c + 1 by omega),
    Option.getD_none, show K.ofLane 0 = 0 from rfl]
  exact zero_eq_ofLimbs.symm

/-! ## The duplex step -/

/-- Lanes past the waiting scalars' are zero. -/
theorem getD_pendingLanes_past (ps : List (E × ℕ)) {i : ℕ} (h : 4 * ps.length ≤ i) :
    (Compile.pendingLanes ps).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (show (Compile.pendingLanes ps).length ≤ i by rw [length_pendingLanes]; omega),
    Option.getD_none]

/-- The thirteen cells of a duplex step: the rate cells of the waiting scalars, then the state's
cells `8..12`. -/
def duplexCells (S : KeccakState) (pending : List (E × ℕ)) (c : Fin 13) : E :=
  if c.val < 8 then rateCell pending c.val else cellsOfState S false c

theorem stateOfCells_duplexCells (S : KeccakState) (pending : List (E × ℕ)) :
    stateOfCells (duplexCells S pending) false = Compile.duplexInput ⟨S, pending, none⟩ := by
  kernel_rfl

/-- **The duplex step's input is `duplexInput`**: thirteen cells in the even layout, cells `0..7`
the waiting scalars' rate cells (`rateCell`) and cells `8..12` those of the state `S`, hold
`duplexInput ⟨S, pending⟩`. -/
theorem stateOfCells_duplex {S : KeccakState} {pending : List (E × ℕ)} {I : Fin 13 → E}
    (hrate : ∀ c : Fin 13, c.val < 8 → I c = rateCell pending c)
    (hcap : ∀ c : Fin 13, 8 ≤ c.val → I c = cellsOfState S false c) :
    stateOfCells I false = Compile.duplexInput ⟨S, pending, none⟩ := by
  have hI : I = duplexCells S pending := by
    funext c
    unfold duplexCells
    split
    · exact hrate c ‹_›
    · exact hcap c (by omega)
  rw [hI, stateOfCells_duplexCells]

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

/-- **`challenge_from_state`**: the challenge of a state is its cell `0` plus `y²` times its cell
`1`. -/
theorem challengeOf_cells (S : KeccakState) :
    Compile.challengeOf S = cellsOfState S false 0 + y * y * cellsOfState S false 1 := by
  have h0 : cellsOfState S false 0 = E.ofLimbs (K.ofLane (Keccak.lane S 0)) (K.ofLane (Keccak.lane S 1)) 0 := by
    simp [cellsOfState, cellLanes]
  have h1 : cellsOfState S false 1 = E.ofLimbs (K.ofLane (Keccak.lane S 2)) (K.ofLane (Keccak.lane S 3)) 0 := by
    simp [cellsOfState, cellLanes]
  rw [show Compile.challengeOf S = E.ofLimbs (K.ofLane (Keccak.lane S 0) + K.ofLane (Keccak.lane S 3))
      (K.ofLane (Keccak.lane S 1) + K.ofLane (Keccak.lane S 3)) (K.ofLane (Keccak.lane S 2)) from rfl,
    h0, h1, y_mul_y, mul_limbs, add_limbs, ofLimbs_inj]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **The proof of work** (`absorbNonce`'s lane `3`) is the high limb of cell `1` (`challenge_lanes`
reads it from `state[1]`). -/
theorem powLane_cells (S : KeccakState) : Keccak.lane S 3 = ((cellsOfState S false 1).limb 1).lane := by
  simp [cellsOfState, cellLanes]

/-- A `K` literal's lane. -/
@[simp] theorem ofLane_toUInt64 (t : ℕ) : K.ofLane t.toUInt64 = K.ofBits t := rfl
end
end LeanVM.Guest.Value.Keccak
