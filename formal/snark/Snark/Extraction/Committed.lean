module

public import Common.Statement.Field
public import Common.Statement.Keccak
public import Common.Statement.Verifier.Transcript
public import Snark.FiatShamir.RunWithHash

/-!
# The committed word and the answered keys

* `committedWord`: leaf `v` of the word a Merkle root commits to under `answers` is the leaf of an
  opening at position `v` that `openOneWithHash` accepts, if there is one (a classical choice), and
  zeros otherwise;
* `supportKeys`: the byte strings `answers` answers, when finitely many.

Both are reference definitions, not computable, that the extractors' proofs compare with.
-/

namespace LeanVM.Extraction

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

open Classical in
/-- The word a Merkle root of `2^height` leaves of `width` words commits to under `answers`:
leaf `v` is the leaf of an opening at position `v` that `openOne` accepts against the root, the
hash being `answers` (its climb reaches the root through answered queries), if there is one (a
classical choice), and `width` zeros otherwise. -/
noncomputable def committedWord (answers : Bytes → Option Digest256) (root : Digest256)
    (height width : ℕ) : ℕ → List K := fun v ↦
  if h : ∃ o : Opening, openOneWithHash answers root height width v o = some true then h.choose.leaf
  else List.replicate width 0

open Classical in
/-- The byte strings `answers` answers, when they are finitely many (a classical enumeration);
`[]` otherwise. The keys the random-oracle model's extractor is given (`LeanVM.extractor`). -/
noncomputable def supportKeys (answers : Bytes → Option Digest256) : List Bytes :=
  if h : {x | answers x ≠ none}.Finite then h.toFinset.toList else []

end

end LeanVM.Extraction
