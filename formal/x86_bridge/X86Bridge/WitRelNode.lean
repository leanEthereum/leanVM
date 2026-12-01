module

public import X86Bridge.WitRelTop

/-!
# `nodeRel_of`
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.FvEntry LeanVM.Node LeanVM.Guest
open X86.Pilot.NodeAggModel (Fns run kbc)
open X86.Pilot.FvPModel (nodeIn progOf varsOf CompiledV InputW guestOfC decodeW)
open X86Bridge.EndModel (NodeRel formalOut)
open X86Bridge.EndOut (OutRel)
open X86Bridge.BatchAD (vE)

/-- **`NodeRel` from the model's pins**: the node model on a decoded input within the deployed limit and `formal/`'s
`aggregate` and prove fail together or agree, given the pins on the callees, the deployed limits,
and the prover's obligations; where the model returns, `childOf` accepts every child (`childrenVerified_of`). -/
theorem nodeRel_of {hHost : XHost} {F : Fns} {c : CompiledV}
    (gf : GFacts c gTable (deployedSeed guestProgram))
    (P : NodePins hHost F gTable (deployedSeed guestProgram) (progOf c).nTable (progOf c).iv
      (X86.Pilot.NodeAggModel.tz (progOf c).nOps))
    (Lm : NodeDeployed (hHost := hHost) c) (PO : ProveObl F (guestOfC c)) : NodeRel F c := by
  have CV : ChildrenVerified F c := childrenVerified_of gf P.sums P.digest P.da P.witC
  intro input i hdec hlen
  have hD : Decode.decodeW (varsOf c) input = some (EndDecode.inputOf i) := by
    rw [EndDecode.decodeW_eq, hdec]
    rfl
  have hdl := Decode.decodeW_lens hD
  have h32 : ∀ ch ∈ i.children, ∀ r, ch.1.da = some r → r.length = 32 := fun ch hch r hr =>
    decodeW_da_len hD (EndDecode.childOf ch) (List.mem_map_of_mem hch) r hr
  have PR := proveRel_of PO
  have P' : NodePins hHost F gTable (deployedSeed guestProgram) (progOf c).nTable (progOf c).iv
      (kbc (nodeIn (progOf c) i)) := P
  have hagg_eq : aggregate (bytecodeWords guestProgram) (bytecodeWords guestProgram).toArray
      (deployedSeed guestProgram) (EndDecode.inputOf i).toInput =
      aggregate gTable.toList gTable (deployedSeed guestProgram) (EndDecode.inputOf i).toInput := by
    rw [gTable_toList]
  rcases hagg : aggregate gTable.toList gTable (deployedSeed guestProgram)
      (EndDecode.inputOf i).toInput with e | node
  · have hfo : formalOut (EndDecode.inputOf i).toInput = none := by
      unfold formalOut
      rw [hagg_eq, hagg]
    rw [hfo]
    cases hr : run F (guestOfC c) (nodeIn (progOf c) i) with
    | none => trivial
    | some o =>
      exfalso
      obtain ⟨rx, rs, csums, carried, pis, ws, das, bh, pick', defer, pi, ht, hg, -⟩ := run_hints' hr
      obtain ⟨chs, hchs⟩ := CV input i hdec (by simp [hr])
      obtain ⟨node, hn⟩ := agg_of_trace gf hdl P' (Lm.input input i hdec hlen) hchs ht hg
      rw [hagg] at hn
      cases hn
  · have hL := nodeLimits_of Lm hdec hlen hagg
    have hfo : formalOut (EndDecode.inputOf i).toInput =
        (guestProve (m := Id) keccakF1600 guestProgram node.statement node.witness
          (EndDecode.inputOf i).toInput.logInvRate (2 ^ 64 - 1)).map
          fun proof => (node.claims, ⟨node.statement.deferredClaim.bytecodePoint, proof⟩) := by
      unfold formalOut
      rw [hagg_eq, hagg]
    rw [hfo]
    generalize hGP : (guestProve (m := Id) keccakF1600 guestProgram node.statement node.witness
      (EndDecode.inputOf i).toInput.logInvRate (2 ^ 64 - 1) : Option Proof) = GP
    have hrate : (nodeIn (progOf c) i).rate = (EndDecode.inputOf i).toInput.logInvRate := rfl
    cases hr : run F (guestOfC c) (nodeIn (progOf c) i) with
    | none =>
      have T := trace_of_agg gf hdl hagg P' hL
      obtain ⟨rx, rs, csums, carried, pis, ws, das, bh, pick', defer, pi, ht, hg⟩ := T
      have hh := hints_honest gf.iv gf.tab gf.nT gf.pos gf.dims hdl hagg P' hL ht
      obtain ⟨hpi, -⟩ := trace_out gf hagg hdl P' hL ht
      rw [gTable_toList] at hh
      have PR' := PR _ pi (EndDecode.inputOf i).toInput.logInvRate node.statement node.witness hh hpi
      cases GP with
      | none => trivial
      | some p =>
        exfalso
        have h1 := PR'.1
        rw [hGP] at h1
        obtain ⟨proof, hproof⟩ := Option.isSome_iff_exists.mp (by rw [h1]; rfl)
        have := run_of_parts ht hg (hrate ▸ hproof)
        rw [hr] at this
        cases this
    | some o =>
      obtain ⟨rx, rs, csums, carried, pis, ws, das, bh, pick', defer, pi, ht, hg, hp, hxo, hso, hdo, hpo⟩ :=
        run_hints' hr
      have hh := hints_honest gf.iv gf.tab gf.nT gf.pos gf.dims hdl hagg P' hL ht
      obtain ⟨hpi, hpt⟩ := trace_out gf hagg hdl P' hL ht
      obtain ⟨hsx, hss, hda⟩ := trace_claims hagg hdl h32 P' hL ht.planX ht.planS
      rw [gTable_toList] at hh
      have PR' := PR _ pi (EndDecode.inputOf i).toInput.logInvRate node.statement node.witness hh hpi
      obtain ⟨hdef, hrel⟩ := PR'
      obtain ⟨p, hgp, hpr⟩ := hrel o.proof (hrate ▸ hp)
      rw [hGP] at hgp
      subst hgp
      show OutRel o node.claims ⟨node.statement.deferredClaim.bytecodePoint, p⟩
      exact outRel_of (hxo.trans hsx) (hso.trans hss)
        (by rw [hdo, ht.pickEq]; exact hda) (by rw [hpo]; exact hpt) hpr

end X86Bridge.Wit

end
