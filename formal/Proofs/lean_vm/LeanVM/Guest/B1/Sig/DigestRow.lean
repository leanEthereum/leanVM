/-
  LeanVM.Guest.B1.Sig.DigestRow

  Either scheme's message digest as one fresh `KECCAK`: its row holds exactly when `R`'s word is a cell
  and it writes one permutation of the digest's padded input.
-/

module

public import LeanVM.Guest.B1.Sig.ClaimHint
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# A message digest's row

A message digest reads, in input layout `0` over a zero capacity, the nine words `digestWords` that `claim_cells`
builds: eight of sixteen bytes, then the block's last eight bytes, `CLOSE`. Their bytes are the digest's input
`R ‖ P ‖ root ‖ FRAME ‖ M ‖ tl`, `tl` what a scheme hashes after the message, and its padding (`digestRow_iff`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Core.Value.Keccak

@[expose] public section

/-- **A fresh row in input layout `0`**: eight cells and a word of eight bytes, and its output one permutation of the
bytes they hold. -/
theorem keccakHolds_fresh_0 {w : KeccakOutputLayout} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : E} {outs : List E} :
    KeccakHolds ⟨0, w⟩ [x0, x1, x2, x3, x4, x5, x6, x7, x8, 0, 0, 0, 0] outs ↔
      ((∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7], x.limb 2 = 0) ∧ WordHolds 8 x8) ∧
        KeccakWrites ⟨0, w⟩ (keccakF1600 (xorRate zeroState
          (cellsBytes [x0, x1, x2, x3, x4, x5, x6, x7] ++ firstBytes 8 x8))) outs := by
  refine (freshRow_iff (f := ⟨0, w⟩) (xs := [x0, x1, x2, x3, x4, x5, x6, x7, x8]) rfl).trans ?_
  refine and_congr ?_ (Iff.of_eq ?_)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      ← wordHolds_sixteen_iff]
    constructor
    · exact fun h ↦ ⟨⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩, h 8⟩
    · rintro ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ c
      fin_cases c <;> assumption
  · rw [absorbBlock_eq, KeccakInputLayout.rate, show List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, cellsBytes_cons, cellsBytes_nil,
      ← firstBytes_sixteen, List.append_assoc]
    rfl

/-- **The words a digest's row reads**: `R`'s first cell `r0`, the cells that `claim_cells` builds from the hint `hv`,
`R`'s last four bytes `r`, the frame's first four `f0` and the tail, the frame's other cell, and `CLOSE`. -/
def digestWords (hv : ℕ → E) (r0 r f0 frame tail : E) : List E :=
  [r0, gdg1 hv r, gdg2 hv, gdg3 hv f0, frame, gdg5 hv, gdg6 hv, gdg7 hv tail, word (2 ^ 63) 0]

/-- **A message digest's row**: it holds exactly when `R`'s first cell is one and it writes one permutation of the
padded block of `D`, the digest's input: `R`, `P`, the root, the frame, the message, then `tl`, which the tail's number
`T` holds with the padding's first byte. -/
theorem digestRow_iff {h : Hint} {hv : ℕ → E} {r : E} {rn : ℕ} (hw : h.Words hv r rn) (ho : h.Ok) (hrn : rn < 2 ^ 32)
    {w : KeccakOutputLayout} {outs : List E} {r0 frame : E} {f T : ℕ} (hf : f < 2 ^ 32) (hT : T < 2 ^ 64)
    (hframe : frame.limb 2 = 0) {tl D : List UInt8}
    (htl : leBytes T 8 = tl ++ 1 :: List.replicate (7 - tl.length) 0)
    (hD : D = cellBytes r0 ++ leBytes rn 4 ++ h.pBytes ++ h.rootBytes ++ (leBytes f 4 ++ cellBytes frame) ++
      h.msgBytes ++ tl) :
    KeccakHolds ⟨0, w⟩ (digestWords hv r0 r (word (2 ^ 32 * f) 0) frame (word T 0) ++ [0, 0, 0, 0]) outs ↔
      r0.limb 2 = 0 ∧ KeccakWrites ⟨0, w⟩ (keccakF1600 (xorRate zeroState (padBlock D))) outs := by
  have ht : tl.length ≤ 7 := by
    have := congrArg List.length htl
    simp only [length_leBytes, List.length_append, List.length_cons, List.length_replicate] at this
    omega
  have hlen : D.length = 120 + tl.length := by
    simp only [hD, List.length_append, length_cellBytes, length_leBytes, length_pBytes, length_rootBytes,
      length_msgBytes]
  obtain ⟨e1, e2, e3, e5, e6, e7⟩ := hw.gdg_eq ho hrn (f := f) (T := T)
  have hclose : WordHolds 8 (word (2 ^ 63) 0) ∧ firstBytes 8 (word (2 ^ 63) 0) = List.replicate 7 0 ++ [0x80] := by
    decide +kernel
  have hblock : xorRate zeroState (D ++ (1 :: List.replicate (7 - tl.length) 0 ++ (List.replicate 7 0 ++ [0x80]))) =
      xorRate zeroState (padBlock D) := by
    refine xorRate_pad (by omega) ?_
    rw [hlen]
    generalize tl.length = t at ht
    interval_cases t <;> rfl
  simp only [digestWords, e1, e2, e3, e5, e6, e7, List.cons_append, List.nil_append]
  rw [keccakHolds_fresh_0, digestCells_bytes ho r0 frame hrn hf hT, hclose.2, htl, ← hblock, hD]
  refine and_congr ?_ (Iff.of_eq (by simp only [List.append_assoc]))
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, hclose.1, hframe]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl, rfl, rfl, trivial, rfl, rfl, rfl⟩⟩

end
end LeanVM.Guest.B1.Sig
