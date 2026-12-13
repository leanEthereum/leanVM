module

public import Spec.Pcs.Prover.Mle
public import Spec.Zkvm.Verifier.Lib

/-!
# Tables for the Keccak prover

The byte tables by which a sum of weights selected by the bits of a word is a few table
reads.
-/

@[expose] public section

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Pcs.Prover Common.Parameters

/-! ## Bits -/

/-- The booleans `f 0, …, f (n - 1)` as the bits of a number. -/
def packBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => packBits f n ||| (if f n then 1 <<< n else 0)

/-- The `256` subset sums of `v 0, …, v 7`: entry `b` is `Σ_{t < 8, bit t of b} v t`. -/
def byteSums (v : Nat → E) : Array E :=
  Array.ofFn (n := 256) fun b ↦
    (List.range 8).foldl (fun acc t ↦ if b.val.testBit t then acc + v t else acc) 0

/-- `Σ_{t < 64} [bit t of word]·v(t)` by eight reads of byte tables, `tabs[k]` the table of
`v(8k), …, v(8k + 7)`. -/
def wordDot (tabs : Array (Array E)) (word : Nat) : E :=
  sumRange 8 fun k ↦ (tabs.getD k #[]).getD ((word >>> (8 * k)) % 256) 0

/-- The byte tables of `v(64·l + ·)`, for `wordDot`. -/
def laneTabs (v : Nat → E) (l : Nat) : Array (Array E) :=
  Array.ofFn (n := 8) fun k ↦ byteSums fun t ↦ v (64 * l + 8 * k.val + t)

/-- `x` added to the entries of `acc` at the set bits of `g` below `n`. -/
def addBits (x : E) (g : Nat) : Nat → Array E → Array E
  | 0, acc => acc
  | n + 1, acc => addBits x g n (if g.testBit n then acc.modify n (· + x) else acc)

end LeanVM.Prover.KeccakGkr

end
