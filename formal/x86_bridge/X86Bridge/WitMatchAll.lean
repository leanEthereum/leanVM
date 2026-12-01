module

public import X86Bridge.WitMatchIn10

/-!
# The node's hint stream is `guestStreams`, from the model's pins

`NodePins` are the choices of the model `Fns` that `NodeRel` needs of its callees (each a statement about one callee
model, as `CountOk` is): `count`, `plan`, the signer tasks, `DeferredBytecodeClaim::cells`, `da::digest`,
`statement_digest`, `bytecode_sums` and `from_sums`, the batching, the child task. `NodeLimits` are the input's:
the node's counts fit `u32`, the plan's claim list fits `u64`, a memory holds each signer's element, and the published
(first) child root's DA digest is not zeros (`hnz`, where `formal/`'s `daPick` is the binary's `da_pick`).

`hints_honest`: for a successful `run` on the input read from `i` and `aggregate` returning `node` on the same input,
the stream `run` hands to `prove` (`allHints` of its values, `run_hints`) read as `E` is `guestStreams` on `node`'s
statement and witness.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer item kbc)
open X86.Pilot.FvPModel (nodeIn xElem sElem)
open X86Bridge.BatchAD (vE)

/-- **The model's pins**: each is a choice of one callee model, tied to the binary by that callee's contract. -/
structure NodePins (hHost : XHost) (F : Fns) (table : Array K) (seed : Digest) (nT : ℕ) (iv : List UInt8) (kb : ℕ) :
    Prop where
  count : CountLt F
  plan : X86Bridge.Plan.PlanOk F
  wit : WitPin hHost F
  dcells : DcellsPin F
  da : X86Bridge.Digest.DaPin F
  digest : F.digest = X86Bridge.Digest.sdV F.daDigest
  sums : SumsPin F table
  batch : BatchPin F
  witC : WitCPin F table.toList table seed nT iv kb

/-- **The input's limits**. -/
structure NodeLimits {hHost : XHost} (i : X86.Pilot.FvPModel.InputW) (d : Input) (s : NodeStatement)
    (w : NodeWitness) : Prop where
  small : Small s w
  nX : (X86.Pilot.PBModel.allOf ((rawOf d.xmss).map xmssKey)
    ((d.children.map (·.1.leanXmss)).map (List.map xmssKey))).length < X86.Pilot.PBModel.umax
  nS : (X86.Pilot.PBModel.allOf ((rawOf d.sphincs).map sphincsKey)
    ((d.children.map (·.1.leanSphincs)).map (List.map sphincsKey))).length < X86.Pilot.PBModel.umax
  hexX : ∀ s ∈ i.xmss, ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧
    X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 2468 = xElem s
  hexS : ∀ s ∈ i.sphincs, ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧
    X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 7804 = sElem s
  hnz : ∀ r, (d.children.find? fun x => x.1.daCommitment.isSome).bind (·.1.daCommitment) = some r →
    daDigest (some r) ≠ zeroDigest

theorem pick_map_fun {α β : Type} (f : α → β) (l : List α) :
    ∀ order : List ℕ, pick (l.map f) order = (pick l order).map f
  | [] => rfl
  | o :: order => by
    have ih := pick_map_fun f l order
    simp only [pick, List.getElem?_map] at ih ⊢
    rw [List.filterMap_cons, List.filterMap_cons]
    cases l[o]? with
    | none => simpa using ih
    | some a => simp [ih]

end X86Bridge.Wit

end
