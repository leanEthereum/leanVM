module

public import X86Bridge.WitRelProve

/-!
# `NodeRel` from the model's pins

`nodeRel_of`: the node's obligation `NodeRel F c` follows from `NodePins` (a choice of each callee model, tied to its
contract), the deployed limits, `NoZeroDa` (where `formal/`'s `daPick` is the binary's `da_pick`), the guest's values,
and two obligations on the prover: `ProveObl` (`Prove_2`'s phases) and `ChildrenVerified` (where the node model returns,
`formal/`'s `childOf` accepts every child).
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

/-- **The input's deployed limits** on every decoded input within `X86.End.maxInputBytes`: the claim lists fit `u64`,
each signer's element is in some memory with the image loaded (`InputLimits`), and the node's counts are `u32`
(`Small`). -/
structure NodeDeployed {hHost : XHost} (c : CompiledV) : Prop where
  input : ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i →
    input.length ≤ X86.End.maxInputBytes → InputLimits (hHost := hHost) i (EndDecode.inputOf i).toInput
  small : ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i →
    input.length ≤ X86.End.maxInputBytes → ∀ node,
    aggregate gTable.toList gTable (deployedSeed guestProgram) (EndDecode.inputOf i).toInput = .ok node →
    Small node.statement node.witness

/-- **`formal/`'s `daPick` is the binary's `da_pick`**: on a decoded input within the deployed limit that `formal/`
aggregates, the DA root the node publishes (the first child's root) does not have the zero DA digest. Exactly there the
two differ: the binary pushes that child's index, `formal/`'s `daPick` the children's count (it reads a zero digest as
no root). This is not a computational assumption: a 32-byte root whose digest is zero may well exist (a random function
has a preimage of zero with probability about `1 - 1/e`), and where a valid child with such a root exists the hypothesis
is false. It goes once the two picks agree on every input: `formal/`'s `daPick` follows the binary (the first child with
a root), or `__aggregate_with` picks the node's own slot where that root's digest is zero. -/
def NoZeroDa (c : CompiledV) : Prop :=
  ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i → input.length ≤ X86.End.maxInputBytes →
    ∀ node, aggregate gTable.toList gTable (deployedSeed guestProgram) (EndDecode.inputOf i).toInput = .ok node →
    ∀ r, ((EndDecode.inputOf i).toInput.children.find? fun x => x.1.daCommitment.isSome).bind (·.1.daCommitment) =
      some r → daDigest (some r) ≠ zeroDigest

/-- **Where the node model returns, `formal/`'s `childOf` accepts every child of the input** (no `InvalidChild` from
`aggregate`, its deferring verifier included). Assumed exactly as stated, a deterministic claim about the model `F`
on every decoded input; it is not "up to Keccak collisions" or any other computational qualification.

For a model faithful to today's binary it is false: the child's pool task replays the child unchecked
(`replay_unchecked`) and the guest run inside `Prove_2` accepts some child proofs the native verifier rejects (a
Merkle sibling above the cap that a later opening overwrites in `gen_verify`'s hints). Pending a decision to have the
task verify the child natively (`verify_execution`), when it follows from a pin on the child task alone
(`CVAcc.childrenVerified_of`, `CVEnd.fvEndStatementV`). -/
def ChildrenVerified (F : Fns) (c : CompiledV) : Prop :=
  ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i →
    (run F (guestOfC c) (nodeIn (progOf c) i)).isSome →
    ∃ chs, firstError ((EndDecode.inputOf i).toInput.children.map
      (childOf gTable.toList gTable (deployedSeed guestProgram))) = .ok chs

/-- The node's limits from the deployed ones. -/
theorem nodeLimits_of {hHost : XHost} {c : CompiledV} (Lm : NodeDeployed (hHost := hHost) c) (hnz : NoZeroDa c)
    {input : List UInt8} {i : InputW} (hdec : decodeW (varsOf c) input = some i)
    (hlen : input.length ≤ X86.End.maxInputBytes) {node : Node}
    (hagg : aggregate gTable.toList gTable (deployedSeed guestProgram) (EndDecode.inputOf i).toInput =
      .ok node) :
    NodeLimits (hHost := hHost) i (EndDecode.inputOf i).toInput node.statement node.witness :=
  ⟨Lm.small input i hdec hlen node hagg, (Lm.input input i hdec hlen).nX, (Lm.input input i hdec hlen).nS,
    (Lm.input input i hdec hlen).hexX, (Lm.input input i hdec hlen).hexS, hnz input i hdec hlen node hagg⟩

end X86Bridge.Wit

end
