module

public import LeanSphincs.Proof.Transfer.Prob
public import LeanSphincs.Proof.Transfer.Sponge
public import LeanSphincs.Proof.Transfer.Defs

@[expose] public section

/-! # The permutation calls of a hash -/

namespace leanSphincs.Transfer

open Model

theorem toBlocks_length (bs : List UInt8) (h : bs.length % 136 = 0) :
    (toBlocks bs).length = bs.length / 136 := by
  induction bs using toBlocks.induct with
  | case1 => simp [toBlocks]
  | case2 b bs ih =>
    rw [toBlocks, List.length_cons, ih (by simp only [List.length_drop]; omega)]
    simp only [List.length_drop, List.length_cons] at h ⊢
    have : 0 < bs.length + 1 := by omega
    omega

/-- A hash of `n` bytes, Keccak-256 or SHAKE256, calls the permutation `⌊n / 136⌋ + 1` times. -/
theorem dualPad_length (m : HashInput) :
    (dualPadding.pad m).length = m.bytes.length / 136 + 1 := by
  change (toBlocks (padBytes m.first m.bytes)).length = _
  rw [toBlocks_length _ (by rw [padBytes_length]; omega), padBytes_length]
  omega

/-- SHAKE256 read to `i + 1` blocks calls the permutation `i` more times. -/
theorem xofPad_length (m : XofInput) : (xofPadding.pad m).length = m.calls := by
  rcases m with msg | ⟨msg, i⟩
  · exact dualPad_length (.inl msg)
  · show (dualPad (.inr msg) ++ List.replicate i zeroBlock).length = _
    rw [List.length_append, List.length_replicate]
    exact congrArg (· + i) (dualPad_length (.inr msg))

theorem xofOuts_length_le (m : XofInput) : (xofPadding.outs m).length ≤ m.calls := by
  rcases m with msg | ⟨msg, i⟩
  · simp [xofPadding, xofOuts, XofInput.calls]
  · simp only [xofPadding, xofOuts, List.length_map, List.length_range, XofInput.calls]
    omega

end leanSphincs.Transfer
