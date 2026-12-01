module

public import X86Bridge.WitMatchTop
public import X86Bridge.EndModel

/-!
# What remains of `NodeRel`

`NodeRel F c` (EndModel) asks the node model's `run` and `formal/`'s `formalOut` to fail together or to agree
(`OutRel`). With the node's hint stream proved to be `guestStreams` (`run_streams`), what remains is a short list of
obligations, each about one model:

1. **Success, one way** (`aggregate` returns `node` then `run` returns): every callee model defined where `formal/`'s
   function is, on the shape: `count`, `plan`, `sums` and `value` (`SumsPin`), `daDigest`, `digest`, the signer tasks
   (`witX`, `witS` exactly where `xmssHintsBuild`, `sphincsHintsBuild`), the child task (`witC` exactly where `childOf`
   accepts) and the batching (`batch_none`).
2. **Success, the other way** (`run` returns then `aggregate` returns): the checks `run` makes are `aggregate`'s
   (`RunTrace`'s `rate`, `nChildren`, `points`, `sortedCh`; the plan; the signers; the children; the batching).
3. **`ProveRel`**: the model's `prove` on the hints and the statement digest is `formal/`'s `guestProve` on the node,
   as proofs (`ProofRel`): the XL part (`Prove_2` and its phases).
4. **The claims**: `OutRel`'s first four fields (`outRel_of`) from the plan's signers (`rx.signers`, `rs.signers`),
   the DA
   root and the reduced claim's point, which `run` returns.
5. **The statement digest**: the `pi` `run` hands to `prove` is `statementDigest` of `node`'s statement, as elements
   (`sdV_eq` with the region's signers, the DA digest and the reduced claim's cells).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns Guest Out ProofV)
open X86Bridge.BatchAD (vE)
open X86Bridge.EndOut (OutRel)
open X86Bridge.Wire (openingOf)
open LeanVM.Semantics LeanVM.Protocol.Compile
open X86Bridge.Hash (eOf)

/-- **A model proof holds `formal/`'s proof**: the stream's elements, the phases' openings, each phase's paths reaching
the first path's height with 32-byte siblings. -/
structure ProofRel (pv : ProofV) (p : LeanVM.Protocol.Compile.Proof) : Prop where
  stream : pv.stream.map (fun e => eOf e.1 e.2) = p.stream
  openings : pv.phases.map (·.map openingOf) = p.openings
  height : ∀ ph ∈ pv.phases, ∀ q ∈ ph, (ph.head?.map fun r => r.sibs.length).getD 0 ≤ q.sibs.length
  sibs : ∀ ph ∈ pv.phases, ∀ q ∈ ph, ∀ s ∈ q.sibs, s.length = 32

/-- **`OutRel` from its parts**: the claims' fields and the proof's. -/
theorem outRel_of {o : Out} {c : AggregateClaims} {p : AggregateProof} (hx : o.xmss = c.leanXmss.map xmssKey)
    (hs : o.sphincs = c.leanSphincs.map sphincsKey) (hd : o.da = c.daCommitment.map digestBytes)
    (hp : o.point.map vE = p.bytecodePoint) (hpr : ProofRel o.proof p.proof) : OutRel o c p :=
  ⟨hx, hs, hd, hp, hpr.stream, hpr.openings, hpr.height, hpr.sibs⟩

/-- **`prove`'s model is `formal/`'s `guestProve`** (obligation 3): on hints whose streams are `guestStreams` of a node
and a statement digest that is the node's, it returns a proof exactly where `formal/` does, and then holds it. -/
def ProveRel (F : Fns) (G : Guest) : Prop :=
  ∀ (hints : List X86.Pilot.ADCallees.Strm) (pi : List X86.Model.V) (rate : ℕ) (s : NodeStatement) (w : NodeWitness),
    strmE hints = (LeanVM.Guest.guestStreams (bytecodeWords guestProgram) (deployedSeed guestProgram) s w).map
      (fun p => (X86.Pilot.NewCall0XModel.nm p.1, p.2)) →
    eV pi = digestCells (statementDigest (deployedSeed guestProgram) s) →
    ((F.prove G hints pi rate).isSome =
      (Id.run (LeanVM.Guest.guestProve (m := Id) keccakF1600 guestProgram s w rate (2 ^ 64 - 1))).isSome) ∧
    ∀ pv, F.prove G hints pi rate = some pv →
      ∃ p, Id.run (LeanVM.Guest.guestProve (m := Id) keccakF1600 guestProgram s w rate (2 ^ 64 - 1)) = some p ∧
        ProofRel pv p

end X86Bridge.Wit

end
