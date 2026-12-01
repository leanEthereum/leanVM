module

public import X86Bridge.WitDeployed
public import X86Bridge.WitChildOf
public import X86Bridge.PlanBridge

/-!
# `NodeDeployed` from `NodeDeployedB`

`nodeDeployed_of`: the plan's claim lists fit `u64` and the node's counts are `u32` where a decoded input is within
the deployed limit (`X86.End.maxInputBytes`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Guest LeanVM.Guest.Prover
open X86.Pilot.FvPModel (CompiledV InputW varsOf decodeW)

theorem sum_map_len {α β : Type} (l : List β) (f : β → List α) :
    ((l.map f).map List.length).sum = (l.map fun x => (f x).length).sum := by
  rw [List.map_map]
  rfl

theorem small_scheme {α : Type} [BEq α] (key : α → List UInt8) (rawC sigs : List α) (ch : List (List α))
    (declared : List α) (hd : declared = declaredClaims key rawC ch) (hs : sigs.length ≤ rawC.length)
    (hb : rawC.length + (ch.map List.length).sum ≤ 2 ^ 26) :
    declared.length + (coveragePlan declared sigs ch).duplicates.length < 2 ^ 32 := by
  have h1 := declaredClaims_length key rawC ch
  have h2 := coveragePlan_dups declared sigs ch
  rw [← hd] at h1
  omega

theorem allOf_lt {α : Type} (key : α → List UInt8) (raw : List α) (ch : List (List α))
    (h : raw.length + (ch.map List.length).sum ≤ 2 ^ 26) :
    (X86.Pilot.PBModel.allOf (raw.map key) (ch.map (List.map key))).length < X86.Pilot.PBModel.umax := by
  unfold X86.Pilot.PBModel.allOf
  rw [X86Bridge.Plan.firsts_eq, List.length_append, List.length_map, List.length_flatten, List.map_map]
  have h1 := sortedFirsts_length key raw
  have e : (ch.map ((List.length ∘ List.map key))).sum = (ch.map List.length).sum := by
    congr 1
    exact List.map_congr_left fun x _ => List.length_map _
  rw [e]
  unfold X86.Pilot.PBModel.umax
  omega

/-- **The node's counts are `u32`** where the decoded input is within the deployed limit. -/
theorem small_of {c : CompiledV} {input : List UInt8} {i : InputW} (hdec : decodeW (varsOf c) input = some i)
    (hb : input.length ≤ X86.End.maxInputBytes) {node : Node}
    (hagg : aggregate gTable.toList gTable (deployedSeed guestProgram) (EndDecode.inputOf i).toInput = .ok node) :
    Small node.statement node.witness := by
  have F := aggregate_ok hagg
  obtain ⟨chs, hch, hwc, -, -⟩ := F.children
  have hfa := firstError_forall₂ hch
  have cnt := counts_of hdec hb
  set d := (EndDecode.inputOf i).toInput with hd
  have hcx : node.witness.children.map (·.statement.claims.xmss) = d.children.map (·.1.leanXmss) := by
    rw [hwc, List.map_map]
    exact forall₂_map (R := fun a b => childOf gTable.toList gTable (deployedSeed guestProgram) a = .ok b)
      (g := fun b : Child × Array E × Array E => b.1.statement.claims.xmss) (h := fun a => a.1.leanXmss)
      (fun a b hab => (childOf_ok hab).2.1) hfa
  have hcs : node.witness.children.map (·.statement.claims.sphincs) = d.children.map (·.1.leanSphincs) := by
    rw [hwc, List.map_map]
    exact forall₂_map (R := fun a b => childOf gTable.toList gTable (deployedSeed guestProgram) a = .ok b)
      (g := fun b : Child × Array E × Array E => b.1.statement.claims.sphincs) (h := fun a => a.1.leanSphincs)
      (fun a b hab => (childOf_ok hab).2.2.1) hfa
  have hcxl : node.witness.children.map (fun c => c.statement.claims.xmss.length) =
      d.children.map (fun x => x.1.leanXmss.length) := by
    have := congrArg (List.map List.length) hcx
    simpa [List.map_map, Function.comp_def] using this
  have hcsl : node.witness.children.map (fun c => c.statement.claims.sphincs.length) =
      d.children.map (fun x => x.1.leanSphincs.length) := by
    have := congrArg (List.map List.length) hcs
    simpa [List.map_map, Function.comp_def] using this
  have hsx : node.witness.xmssSignatures.length ≤ d.xmss.length := by
    rw [F.sigX, List.length_map]
    exact le_trans (pick_length_le _ _) (le_trans (sortedFirsts_length _ _) (by simp [rawOf]))
  have hss : node.witness.sphincsSignatures.length ≤ d.sphincs.length := by
    rw [F.sigS, List.length_map]
    exact le_trans (pick_length_le _ _) (le_trans (sortedFirsts_length _ _) (by simp [rawOf]))
  have hr1 : (rawOf d.xmss).length = d.xmss.length := by simp [rawOf]
  have hr2 : (rawOf d.sphincs).length = d.sphincs.length := by simp [rawOf]
  have hn : node.witness.children.length ≤ 16 := by
    rw [hwc, List.length_map, forall₂_length hfa]
    exact F.nch
  refine ⟨?_, ?_, by omega, by omega, fun c hc => ?_, fun c hc => ?_, by omega⟩
  · have := small_scheme xmssKey (rawOf d.xmss) (node.witness.xmssSignatures.map (·.1))
      (d.children.map (·.1.leanXmss)) node.statement.claims.xmss F.statementX (by rw [List.length_map, hr1]; exact hsx)
      (by rw [hr1, sum_map_len]; omega)
    show _ + (coveragePlan _ _ (node.witness.children.map (·.statement.claims.xmss))).duplicates.length < _
    rw [hcx]
    exact this
  · have := small_scheme sphincsKey (rawOf d.sphincs) (node.witness.sphincsSignatures.map (·.1))
      (d.children.map (·.1.leanSphincs)) node.statement.claims.sphincs F.statementS
      (by rw [List.length_map, hr2]; exact hss)
      (by rw [hr2, sum_map_len]; omega)
    show _ + (coveragePlan _ _ (node.witness.children.map (·.statement.claims.sphincs))).duplicates.length < _
    rw [hcs]
    exact this
  · have := sum_ge_mem (l := d.children.map (fun x => x.1.leanXmss.length))
      (n := c.statement.claims.xmss.length) (by rw [← hcxl]; exact List.mem_map_of_mem hc)
    omega
  · have := sum_ge_mem (l := d.children.map (fun x => x.1.leanSphincs.length))
      (n := c.statement.claims.sphincs.length) (by rw [← hcsl]; exact List.mem_map_of_mem hc)
    omega

/-- **`NodeDeployed` from the room for the signers**, on the inputs within the deployed limit. -/
theorem nodeDeployed_of {hHost : XHost} {c : CompiledV} (h : NodeDeployedB (hHost := hHost) c) :
    NodeDeployed (hHost := hHost) c where
  input input i hdec hlen := by
    have cnt := counts_of hdec hlen
    refine ⟨allOf_lt xmssKey _ _ ?_, allOf_lt sphincsKey _ _ ?_, h.room.xmss input i hdec,
      h.room.sphincs input i hdec⟩
    · have hr : (rawOf (EndDecode.inputOf i).toInput.xmss).length = (EndDecode.inputOf i).toInput.xmss.length := by
        simp [rawOf]
      rw [hr, sum_map_len]
      omega
    · have hr : (rawOf (EndDecode.inputOf i).toInput.sphincs).length =
          (EndDecode.inputOf i).toInput.sphincs.length := by
        simp [rawOf]
      rw [hr, sum_map_len]
      omega
  small input i hdec hlen node hagg := small_of hdec hlen hagg

end X86Bridge.Wit

end
