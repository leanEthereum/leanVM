/-
  Rv64mcFaithful.ProofF.Keccak.Open.ModelA

  **The Model's side of `keccak::open`'s loops and exits** (Env-free): the lanes of `weights.chunks(64)` (`chunk_len`,
  `left_zero_iff`, `chunk_succ_len`), a segment's row after its last lane (`rowSeg_succ`), the length of
  `sumcheck`'s point (`sumcheck_length`), the bound `slotBits ≤ 10`, and the slot kernel's length.

  ## Main results

  * `chunks_length`, `chunk_len`, `nl_le`, `left_zero_iff`, `chunk_succ_len`, `left_succ`
  * `rowSeg_succ`, `openRow_eq_rowLane`
  * `sumcheck_length`, `segments_le`, `slotBits_le`, `eqKernelRust_length`
  * `openRust_none`, `openRust_some`: `open`'s Model run after its `sumcheck`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Cuts

namespace Rv64mc.ProofF.Keccak.Open

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## The lanes -/

theorem chunks_length (W : List E) : (Model.chunksRust 64 W).length = (W.length + 63) / 64 := by
  simp [Model.chunksRust]

/-- **Lane `l`'s length**: `min 64 (|W| - 64 l)`. -/
theorem chunk_len (W : List E) {l : Nat} (hl : l < (Model.chunksRust 64 W).length) :
    ((Model.chunksRust 64 W).getD l []).length = min 64 (W.length - 64 * l) := by
  rw [chunks_length] at hl
  simp [Model.chunksRust, List.getD_eq_getElem?_getD, hl]

theorem nl_le {W : List E} (hW : W.length ≤ 1600) : (Model.chunksRust 64 W).length ≤ 25 := by
  rw [chunks_length]; omega

/-- **The weights left after lane `l` are none exactly at the last lane.** -/
theorem left_zero_iff (W : List E) {l : Nat} (hl : l < (Model.chunksRust 64 W).length) :
    W.length - 64 * l - ((Model.chunksRust 64 W).getD l []).length = 0 ↔
      l + 1 = (Model.chunksRust 64 W).length := by
  have h := hl
  rw [chunks_length] at h
  rw [chunk_len W hl, chunks_length]
  omega

/-- **The next lane's length** is the weights left, at most `64`. -/
theorem chunk_succ_len (W : List E) {l : Nat} (hl : l + 1 < (Model.chunksRust 64 W).length) :
    ((Model.chunksRust 64 W).getD (l + 1) []).length =
      min 64 (W.length - 64 * l - ((Model.chunksRust 64 W).getD l []).length) := by
  have h := hl
  rw [chunks_length] at h
  rw [chunk_len W hl, chunk_len W (by omega)]
  omega

/-- **The weights left after the next lane.** -/
theorem left_succ (W : List E) {l : Nat} (hl : l + 1 < (Model.chunksRust 64 W).length) :
    W.length - 64 * (l + 1) - ((Model.chunksRust 64 W).getD (l + 1) []).length =
      W.length - 64 * l - ((Model.chunksRust 64 W).getD l []).length -
        min 64 (W.length - 64 * l - ((Model.chunksRust 64 W).getD l []).length) := by
  have h := hl
  rw [chunks_length] at h
  rw [chunk_len W hl, chunk_len W (by omega)]
  omega

/-! ## The rows -/

/-- **A segment's row after all its lanes** is the next segment's start. -/
theorem rowSeg_succ (S T W : List E) (first seg : Nat) :
    rowSeg S T W first (seg + 1) = rowLane S T W first seg (Model.chunksRust 64 W).length := by
  rw [rowLane, ← List.length_zipIdx (l := Model.chunksRust 64 W), List.take_length, rowSeg, rowSeg,
    List.range_succ, List.foldl_append]
  rfl

/-- **The `Ok` exit's row** after the last lane of the last segment. -/
theorem openRow_eq_rowLane (S T W : List E) (first seg : Nat) :
    Model.openRow S T W first (seg + 1) = rowLane S T W first seg (Model.chunksRust 64 W).length := by
  rw [← rowSeg_eq, rowSeg_succ]

/-! ## `sumcheck`'s point and the slot kernel -/

/-- One round appends one coordinate. -/
theorem sumcheckRound_length {n : Nat} {acc : List E × E} {e : Option E} {t t' : Model.TState} {r : List E × E}
    (h : (Model.TM.sumcheckRound n acc e).run t = some (r, t')) : r.1.length = acc.1.length + 1 := by
  simp only [Model.TM.sumcheckRound, StateT.run_bind] at h
  rcases h1 : (Model.TM.sumcheckRoundPoly n acc.2 e).run t with _ | ⟨msg, t1⟩
  · simp [h1] at h
  · rcases h2 : Model.TM.sample.run t1 with _ | ⟨c, t2⟩
    · simp [h1, h2] at h
    · simp [h1, h2] at h
      obtain ⟨rfl, -⟩ := h
      simp

/-- **`sumcheck`'s point has one coordinate per equality.** -/
theorem sumcheck_length {c : E} {n : Nat} {eqs : List (Option E)} {t t' : Model.TState} {pt : List E} {v : E}
    (h : (Model.TM.sumcheck c n eqs).run t = some ((pt, v), t')) : pt.length = eqs.length := by
  suffices ∀ (eqs : List (Option E)) (acc : List E × E) t r t', (eqs.foldlM (Model.TM.sumcheckRound n) acc).run t =
      some (r, t') → r.1.length = acc.1.length + eqs.length by
    simpa using this eqs ([], c) t _ t' h
  intro eqs
  induction eqs with
  | nil => intro acc t r t' h; simp at h; obtain ⟨rfl, -⟩ := h; simp
  | cons e es ih =>
    intro acc t r t' h
    simp only [List.foldlM_cons, StateT.run_bind] at h
    rcases h1 : (Model.TM.sumcheckRound n acc e).run t with _ | ⟨a1, t1⟩
    · simp [h1] at h
    · simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
      rw [ih a1 t1 r t' h, sumcheckRound_length h1]
      simp; omega

/-- **At most `24` segments.** -/
theorem segments_le (s : Model.KeccakShape) : s.segments ≤ 24 := by
  unfold Model.KeccakShape.segments
  exact (List.takeWhile_sublist _).length_le.trans (by simp)

/-- **At most `10` slot bits**: `log2_ceil(25 · segments) ≤ log2_ceil(600)`. -/
theorem slotBits_le (s : Model.KeccakShape) : s.slotBits ≤ 10 := by
  unfold Model.KeccakShape.slotBits
  have h := segments_le s
  generalize s.segments = n at h ⊢
  interval_cases n <;> decide

/-- **The slot kernel's length**, `2^|slot|`. -/
theorem eqKernelRust_length {pt : List E} (h : pt.length < 64) : (Model.eqKernelRust pt).length = 2 ^ pt.length := by
  rw [Model.eqKernelRust_eq _ h, Model.eqKernel_length]

/-! ## `open`'s Model run -/

/-- **`open` fails where its `sumcheck` does.** -/
theorem openRust_none {s : Model.KeccakShape} {c : KeccakClaim} {first count : Nat} {v : E} {t : Model.TState}
    (h : (Model.TM.sumcheck v 3 (List.replicate s.slotBits none)).run t = none) :
    (Model.openRust s c first count v).run t = none := by
  simp [Model.openRust, h]

/-- **`open`'s value after its `sumcheck`**: the slot, the row and the value. -/
theorem openRust_some {s : Model.KeccakShape} {c : KeccakClaim} {first count : Nat} {v v' : E}
    {t t' : Model.TState} {slot : List E}
    (h : (Model.TM.sumcheck v 3 (List.replicate s.slotBits none)).run t = some ((slot, v'), t')) :
    (Model.openRust s c first count v).run t = some ((slot, Model.openRow (Model.eqKernelRust
      (c.point.drop s.packBits)) (Model.eqKernelRust slot) c.weights first count, v'), t') := by
  simp [Model.openRust, h]

end Rv64mc.ProofF.Keccak.Open
