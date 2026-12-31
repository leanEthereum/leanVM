/-
  LeanVM.Guest.B1.Sig.XmssHonestCells

  The words of `K` an honest prover hints for bytes (`lowBytesWord`), and a byte string's chunks.
-/

module

public import LeanVM.Guest.B1.Sig.Addr

/-!
# Honest words

A run of at most eight bytes is hinted as a word of `K`, the word of the number whose little-endian
bytes they are (`lowBytesWord_eq`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest
open LeanVM.Guest.Prover hiding valueWord
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Words of `K` -/

/-- The number of a short word: its bytes', little endian. -/
def lowNum (c : List UInt8) : ℕ := leNat c

/-- **A short word is a number**: the word of at most eight bytes is the word of the number whose
little-endian bytes they are. -/
theorem lowBytesWord_eq {c : List UInt8} (hc : c.length ≤ 8) :
    lowBytesWord c = word (lowNum c) 0 ∧ lowNum c < 256 ^ c.length ∧ leBytes (lowNum c) c.length = c :=
  ⟨by rw [sph_lowBytesWord_eq, List.take_of_length_le hc, lowNum], leNat_lt c, leBytes_leNat c⟩

/-! ## Chunks -/

/-- A list's first `k n` bytes are its `n` chunks of `k` bytes. -/
theorem take_eq_flatMap_chunks (bs : List UInt8) (k n : ℕ) :
    bs.take (k * n) = (List.range n).flatMap fun i ↦ (bs.drop (k * i)).take k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton,
      Nat.mul_succ k n, List.take_add]

end
end LeanVM.Guest.B1.Sig
