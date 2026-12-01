module

public import X86Bridge.WitRelProve

/-!
# `NodeRel` from the model's pins

`nodeRel_of`: the node's obligation `NodeRel F c` follows from `NodePins` (a choice of each callee model, tied to its
contract), the deployed limits, `hnz` (a Keccak non-preimage fact), the guest's values, and two obligations on the
prover: `ProveObl` (`Prove_2`'s phases) and `ChildrenVerified` (the guest rejects a child `formal/`'s `childOf` does).
Nothing else of `NodeRel` is assumed: where `aggregate` returns, the model's checks pass and its callees return
(`trace_of_agg`) and its hints, digest and claims are `formal/`'s (`hints_honest`, `trace_out`, `trace_claims`); where
`run` returns, `aggregate` does (`agg_of_trace`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.FvEntry LeanVM.Node LeanVM.Guest
open X86.Pilot.NodeAggModel (Fns run kbc)
open X86.Pilot.FvPModel (nodeIn progOf varsOf CompiledV InputW guestOfC decodeW)
open X86Bridge.EndModel (NodeRel formalOut)
open X86Bridge.EndOut (OutRel)

/-- **The deployed guest's stacked bytecode and seed** (`formal/`'s `aggregate` runs over them). -/
abbrev gTable : Array K := (bytecodeWords guestProgram).toArray

theorem gTable_toList : gTable.toList = bytecodeWords guestProgram := List.toList_toArray

/-- **The input's deployed limits** on every decoded input: the claim lists fit `u64`, each signer's element is in
some memory with the image loaded (`InputLimits`), and the node's counts are `u32` (`Small`; a decoded input of fewer
than `2^32` bytes has them). -/
structure NodeDeployed {hHost : XHost} (c : CompiledV) : Prop where
  input : ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i →
    InputLimits (hHost := hHost) i (EndDecode.inputOf i).toInput
  small : ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i → ∀ node,
    aggregate gTable.toList gTable (deployedSeed guestProgram) (EndDecode.inputOf i).toInput = .ok node →
    Small node.statement node.witness

/-- **`hnz`, a Keccak non-preimage fact**: no decodable child root's DA digest is the zero digest (`formal/`'s `daPick`
and the binary's `da_pick` differ there). -/
def NoZeroDa (c : CompiledV) : Prop :=
  ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i →
    ∀ r, some r ∈ (EndDecode.inputOf i).toInput.children.map (·.1.daCommitment) → daDigest (some r) ≠ zeroDigest

/-- **The guest verifies the children**: where the node model returns, `formal/`'s `childOf` accepts every child of the
input (`aggregate`'s `InvalidChild`, including its deferring verifier). The model's pool task replays a child
unchecked (`replay_unchecked`); the guest run inside `Prove_2` is what rejects a child that does not verify, so this is
the guest's soundness on the children, up to Keccak collisions. -/
def ChildrenVerified (F : Fns) (c : CompiledV) : Prop :=
  ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i →
    (run F (guestOfC c) (nodeIn (progOf c) i)).isSome →
    ∃ chs, firstError ((EndDecode.inputOf i).toInput.children.map
      (childOf gTable.toList gTable (deployedSeed guestProgram))) = .ok chs

/-- The node's limits from the deployed ones. -/
theorem nodeLimits_of {hHost : XHost} {c : CompiledV} (Lm : NodeDeployed (hHost := hHost) c) (hnz : NoZeroDa c)
    {input : List UInt8} {i : InputW} (hdec : decodeW (varsOf c) input = some i) {node : Node}
    (hagg : aggregate gTable.toList gTable (deployedSeed guestProgram) (EndDecode.inputOf i).toInput =
      .ok node) :
    NodeLimits (hHost := hHost) i (EndDecode.inputOf i).toInput node.statement node.witness :=
  ⟨Lm.small input i hdec node hagg, (Lm.input input i hdec).nX, (Lm.input input i hdec).nS,
    (Lm.input input i hdec).hexX, (Lm.input input i hdec).hexS, hnz input i hdec⟩

end X86Bridge.Wit

end
