module

public import X86Bridge.WitMatchIn1

/-!
# `Match`'s region and length fields

`children_facts`: `aggregate`'s children are the input's children, pointwise. `region_match`: a region's fields from
`region_of` once `formal/`'s statement, signers and children are `declaredClaims`, `pick` and the input's.
`lens_of`: the children's claim counts.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV cells h2s)
open X86.Pilot.FvPModel (nodeIn childV signerClaim claimOf)

section
variable {bytecode : List K} {table : Array K} {seed : Digest} {input : Input} {node : Node}

/-- **`aggregate`'s children** are the input's children, pointwise (`childOf`). -/
theorem children_facts (hf : AggFacts bytecode table seed input node) :
    ∃ chs, List.Forall₂ (fun a b => childOf bytecode table seed a = .ok b) input.children chs ∧
      node.witness.children = chs.map (·.1) ∧
      node.witness.children.map (·.statement.claims.xmss) = input.children.map (·.1.leanXmss) ∧
      node.witness.children.map (·.statement.claims.sphincs) = input.children.map (·.1.leanSphincs) ∧
      node.witness.children.map (·.statement.claims.daDigest) = input.children.map (daDigest ·.1.daCommitment) ∧
      node.witness.children.map (·.statement.deferredClaim) =
        input.children.map (fun ch => Batch.claimFromSums ch.2.bytecodePoint
          (Batch.bytecodeSums table ch.2.bytecodePoint)) ∧
      (chs = [] → node.statement.deferredClaim = Batch.leafClaim table (Nat.log2 table.size)) ∧
      (chs ≠ [] → Batch.aggregateDeferredClaims table
        (chs.map fun x => ⟨statementDigest seed x.1.statement, x.1.freshClaim, x.1.statement.deferredClaim⟩)
        (chs.flatMap fun x => [x.2.1, x.2.2]) = some (node.witness.batchingHints, node.statement.deferredClaim)) := by
  obtain ⟨chs, hfe, hwc, hl, hb⟩ := hf.children
  have hf2 := firstError_forall₂ hfe
  refine ⟨chs, hf2, hwc, ?_, ?_, ?_, ?_, hl, hb⟩ <;> rw [hwc, List.map_map]
  · have := forall₂_map (g := fun x : Child × Array E × Array E => x.1.statement.claims.xmss)
      (h := fun a : AggregateClaims × AggregateProof => a.1.leanXmss) (fun a b hab => (childOf_ok hab).2.1) hf2
    simpa [Function.comp_def] using this
  · have := forall₂_map (g := fun x : Child × Array E × Array E => x.1.statement.claims.sphincs)
      (h := fun a : AggregateClaims × AggregateProof => a.1.leanSphincs) (fun a b hab => (childOf_ok hab).2.2.1) hf2
    simpa [Function.comp_def] using this
  · have := forall₂_map (g := fun x : Child × Array E × Array E => x.1.statement.claims.daDigest)
      (h := fun a : AggregateClaims × AggregateProof => daDigest a.1.daCommitment)
      (fun a b hab => (childOf_ok hab).2.2.2.1) hf2
    simpa [Function.comp_def] using this
  · have := forall₂_map (g := fun x : Child × Array E × Array E => x.1.statement.deferredClaim)
      (h := fun a : AggregateClaims × AggregateProof => Batch.claimFromSums a.2.bytecodePoint
        (Batch.bytecodeSums table a.2.bytecodePoint)) (fun a b hab => (childOf_ok hab).2.2.2.2.2.1) hf2
    simpa [Function.comp_def] using this

/-- **`aggregate`'s children** have DA roots where the input's children do. -/
theorem children_rooted (hf : AggFacts bytecode table seed input node) :
    node.witness.children.map (·.daRooted) = input.children.map (·.1.daCommitment.isSome) := by
  obtain ⟨chs, hfe, hwc, -, -⟩ := hf.children
  rw [hwc, List.map_map]
  have := forall₂_map (g := fun x : Child × Array E × Array E => x.1.daRooted)
    (h := fun a : AggregateClaims × AggregateProof => a.1.daCommitment.isSome)
    (fun a b hab => childOf_rooted hab) (firstError_forall₂ hfe)
  simpa [Function.comp_def] using this

end

/-- **A region's fields** from `region_of`, once `formal/`'s statement's claims, raw claims and children's claims are
`declaredClaims`, `pick` and the input's. -/
theorem region_match {F : Fns} (hF : X86Bridge.Plan.PlanOk F) {α : Type} [BEq α] [LawfulBEq α]
    (key : α → List UInt8) (hk : Function.Injective key) (cf : α → Entry) (hcf : ∀ c, eV (cells (key c)) = cf c)
    {raw : List α} {children : List (List α)}
    (hN : (X86.Pilot.PBModel.allOf (raw.map key) (children.map (List.map key))).length < X86.Pilot.PBModel.umax)
    {r : Region} (hr : F.plan (raw.map key) (children.map (List.map key)) = some r)
    {decl sigs : List α} (hdecl : decl = declaredClaims key raw children)
    (hsigs : sigs = pick raw (sortedFirsts key raw)) {nsig : ℕ} (hn : nsig = sigs.length) :
    r.signers.map (fun c => eV (cells c)) = decl.map cf ∧
      r.dups.map (fun c => eV (cells c)) = (coveragePlan decl sigs children).duplicates.map cf ∧
      r.rawOrder.length = nsig ∧
      r.slots = (coveragePlan decl sigs children).directSlots ++
        (coveragePlan decl sigs children).childSlots.flatten := by
  subst hdecl hsigs hn
  exact region_of hF key hk cf hcf hN hr

end X86Bridge.Wit

end
