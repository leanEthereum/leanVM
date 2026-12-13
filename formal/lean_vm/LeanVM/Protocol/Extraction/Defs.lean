/-
  LeanVM.Protocol.Extraction.Defs

  The extractor's reference definitions, proof side: what the computable extractor of
  `LeanVM/Protocol/Extraction/Extractor.lean` is proved against (the committed word as a classical choice over
  openings, the halting run as a least number of steps) and the per-call forms of its pieces.
-/

module

public import LeanVM.Protocol.Extraction.Extractor
public import LeanVM.Protocol.RunWithHash

/-!
# Reference definitions for the extractor

The knowledge extractor's pieces (`Extraction/Extractor.lean`) are computable. Their proofs
compare them with these definitions, which are not computable or not efficient, and are
not part of the statement:

* `committedWord`: leaf `v` of the word a Merkle root commits to under `answers` is the leaf of an
  opening at position `v` that `openOneWithHash` accepts, if there is one (a classical choice), and
  zeros otherwise; `committedWordC` is the extractor's computed word as a function
  (`leafAt (committedLeaves …)`), equal to it without collisions (`MerkleProofs.committedWordC_eq`);
* `haltingRun`: the run of a memory image for the least number of steps after which it is in the
  final state (`Nat.find`); `haltingRunC` is the extractor's capped search with fresh indices,
  equal to it when the cap is large enough (`Halting.haltingRunC_eq_haltingRun`);
* `candidateExecution`: a stack's execution with indices built per call.
-/

namespace LeanVM.Extraction

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Parameters.Whir

@[expose] public section

/-! ## The code and the candidates -/

/-- The normalized subspace polynomial `Ŵ_i(a) = W_i(a) / W_i(x_{2^i})`. -/
def normSubspacePoly (i : ℕ) (a : K) : K :=
  subspacePoly i a * (subspacePoly i (K.ofBits (2 ^ i)))⁻¹

/-- The novel basis polynomial `X_j(a) = ∏_{i < 64, bit i of j} Ŵ_i(a)`. -/
def novelBasis (j : ℕ) (a : K) : K :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normSubspacePoly i a else 1

/-- **The encoding of a stack** of `2^μ` words, at lane `u` and column `v`: with `κ = μ − 6`,
lane `u` is the message of the `2^κ` cells `j + 2^κ·u`, `j < 2^κ`, as coefficients of the novel
basis, evaluated at the domain point `x_v`: `Σ_j q[j + 2^κ·u] · X_j(x_v)`. -/
def encode {μ : ℕ} (q : Vector K (2 ^ μ)) (u v : ℕ) : K :=
  ∑ j ∈ Finset.range (2 ^ (μ - initialFold)),
    q.getD (j + 2 ^ (μ - initialFold) * u) 0 * novelBasis j (K.ofBits v)

/-! ## The committed word -/

open Classical in
/-- The word a Merkle root of `2^height` leaves of `width` words commits to under `answers`:
leaf `v` is the leaf of an opening at position `v` that `openOneWithHash` accepts against the root,
the hash being `answers` (its climb reaches the root through answered queries), if there is one (a
classical choice), and `width` zeros otherwise. -/
noncomputable def committedWord (answers : Bytes → Option Digest256) (root : Digest256)
    (height width : ℕ) : ℕ → List K := fun v ↦
  if h : ∃ o : Opening, openOneWithHash answers root height width v o = some true then h.choose.leaf
  else List.replicate width 0

/-- **The committed word, computed**, as a function of the position: leaf `v mod 2^height` of
`committedLeaves`. (Compiled, it would rebuild the leaves at every position; the extractor binds
`committedLeaves` once and reads it with `leafAt`, which is this by `rfl`.) -/
def committedWordC (answers : Bytes → Option Digest256) (keys : List Bytes) (root : Digest256)
    (height width : ℕ) : ℕ → List K :=
  leafAt (committedLeaves answers keys root height width) height width

open Classical in
/-- The byte strings `answers` answers, when they are finitely many (a classical enumeration);
`[]` otherwise. The keys the random-oracle model's extractor is given (`LeanVM.extractor`). -/
noncomputable def supportKeys (answers : Bytes → Option Digest256) : List Bytes :=
  if h : {x | answers x ≠ none}.Finite then h.toFinset.toList else []

/-! ## The halting run -/

open Classical in
/-- The execution of `prog` on a memory image: the image, run from the initial state
`(pcInitial, fpInitial)` for the least number of steps after which it halts in the final state
`(pcFinal, fpFinal)`; `none` if it never does. -/
noncomputable def haltingRun (prog : LeanIsaProgram) {κ : ℕ} (image : MemoryImage κ) : Option (Execution prog) :=
  if h : ∃ n, Semantics.run prog image n Registers.initial = some (Registers.final prog) then
    some ⟨κ, image, Nat.find h⟩
  else none

/-- **The capped halting run**, with the indices built per search. -/
def haltingRunC (prog : LeanIsaProgram) {κ : ℕ} (image : MemoryImage κ) (cap : ℕ) : Option (Execution prog) :=
  haltingRunIn (powIndex κ) (powIndex prog.logSize) prog image cap

/-- **The execution of a candidate**, with the indices built per call. -/
def candidateExecution (prog : LeanIsaProgram) (input : PublicInput) (layout : Layout) {μ : ℕ}
    (q : Vector K (2 ^ μ)) : Option (Execution prog) :=
  candidateExecutionIn (powIndex layout.logMemory) (powIndex prog.logSize) prog input layout q

end
end LeanVM.Extraction
