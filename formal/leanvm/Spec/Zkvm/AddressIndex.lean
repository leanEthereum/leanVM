module

public import Spec.Zkvm.Verifier.Lib
public import Spec.Zkvm.Limits
public import Spec.Zkvm.Encoding
public import Std.Data.HashMap

/-!
# The address indices and the public boundary, executable

A word's index among `2^κ` addresses, looked up in a hash map from the lane of `g^i` to `i`
(`powIndex`, `gLogIn`), and the public boundary decided (`boundaryOK`). The knowledge extractor
(`Zkvm/Extraction/Extractor.lean`, `Zkvm/Extraction/Fast/Address.lean`) and the honest prover's run
both read through them.
-/

@[expose] public section

namespace LeanVM.Extraction

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Common.Parameters

/-- Insert `g^i ↦ i` into `m`, keyed by the lane of `g^i`, for the `n` indices `i` from `i₀`,
where `x = g^i₀`: one multiplication and one insertion per index. -/
def powIndexFrom : Nat → Nat → K → Std.HashMap UInt64 Nat → Std.HashMap UInt64 Nat
  | 0, _, _, m => m
  | n + 1, i, x, m => powIndexFrom n (i + 1) (x * g) (m.insert x.lane i)

/-- **The index of the address space of `2^κ` words**: the lane of `g^i` ↦ `i`, for `i < 2^κ`. -/
def powIndex (κ : Nat) : Std.HashMap UInt64 Nat := powIndexFrom (2 ^ κ) 0 1 ∅

/-- The index of address `a` among `2^κ` words, looked up in `idx`: `some i` when `idx` maps the
lane of `a` to `i < 2^κ` (`addressIndex?`, computed). -/
def gLogIn (idx : Std.HashMap UInt64 Nat) (κ : Nat) (a : K) : Option (Fin (2 ^ κ)) :=
  match idx[a.lane]? with
  | some i => if h : i < 2 ^ κ then some ⟨i, h⟩ else none
  | none => none

/-- **The public boundary** (`HoldsPublicInput`) within the memory limits (`WithinLimits`), decided:
the memory has between `2^minLogMem` and `2^maxLogMem` words, and words `0` and `1` (at the
addresses `g^0`, `g^1`) hold the public input. -/
def boundaryOK {prog : LeanIsaProgram} (input : PublicInput) (t : Execution prog) : Bool :=
  if h : minLogMem ≤ t.logMemorySize ∧ t.logMemorySize ≤ maxLogMem then
    decide (t.memory ⟨0, Nat.two_pow_pos t.logMemorySize⟩ = input.word0) &&
      decide (t.memory ⟨1, Nat.one_lt_two_pow (by unfold minLogMem at h; omega)⟩ = input.word1)
  else false

end LeanVM.Extraction

end
