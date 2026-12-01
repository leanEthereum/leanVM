module

public import X86.Pilot.FvPOutA

/-!
# `leanvm_fv_prove`: the output step

`outOk` (`FvPCuts.OutOk`): from the encodings' return (1547), the walk `wA` checks the output's capacity and the
claims' length: too small (or the length not a `u32`), the error's tail (`errStart`); else the length and the claims
written (`sB`), the proof copied (`s1631`), the success's tail (`okTail`). The model's answer is `encodeOutput` of the
encodings (`ans_eq`).
-/

namespace X86.Pilot.FvPOut

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit
open X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOutWalks
open X86.Pilot.DropCoord (szOf)
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

theorem claims_pos (o : NodeAggModel.Out) : 0 < (claimsBytes o).length := by
  unfold claimsBytes
  simp only [List.length_append, le8n, ByteVecKit.le8, List.length_map, List.length_range]
  omega

theorem proof_pos (o : NodeAggModel.Out) : 0 < (proofBytesO o).length := by
  unfold proofBytesO
  simp only [List.length_append, le8n, ByteVecKit.le8, List.length_map, List.length_range]
  omega

section
variable [XHostV] [AllocModel]
variable {k K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHostV] in
/-- A pending `free`'s block: not wrapping, not data memory at the entry. -/
theorem frP_facts {d : MachineData} {p : BitVec 64} (h : PdOk K m d (frP p)) :
    NoWrap p (szOf d.dmem p) ∧ ∀ i < szOf d.dmem p, m.dmem.get? (p + BitVec.ofNat 64 i) = none := by
  have hq := h.q
  have hb := h.blk
  have e1 : reg (vm m d (frP p)) .rdi = p := vm_rdi _ _ _
  have e2 : (vm m d (frP p)).dmem = d.dmem := vm_dmem _ _ _
  refine ⟨?_, fun i hi => hb (p, szOf d.dmem p) ?_ i hi⟩
  · have := hq.2.2.2.2.1
    rw [e1, e2] at this
    exact this
  · show (p, szOf d.dmem p) ∈ freeB (vm m d (frP p))
    unfold freeB
    rw [e1, e2]
    exact List.mem_singleton_self _

omit [XHostV] [AllocModel] in
theorem ans_eq {m : MachineData} {c : CompiledV} {i : InputW} {o : NodeAggModel.Out}
    (hc : compiledOf (guestOf m) = some c) (hd : decodeW (varsOf c) (inputOf m) = some i)
    (hr : NodeAggModel.run M.F (guestOfC c) (nodeIn (progOf c) i) = some o) :
    ans M m = encodeOutput (claimsBytes o) (proofBytesO o) (oN m) := by
  unfold ans fvModel
  simp only [hc, hd, hr]

end

end

end X86.Pilot.FvPOut
