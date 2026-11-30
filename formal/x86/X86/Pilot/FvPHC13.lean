module

public import X86.Pilot.FvPHC12

/-!
# `leanvm_fv_prove`'s guest: the new group's `RHint` stored (274 to 296)

`s274`: `w274` (the block nonnull), the record stored, the groups' `grow_one` if full, to `A296`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHCWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **The new group's `RHint` stored** (274 to 296). -/
theorem s274 (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat}
    {ops : List (List Nat)} {l : Nat} {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV}
    {rest2 : List UInt8} {d0 : MachineData} {st : MachineState}
    (hA : A274 k K m j hd ops l hs rest pc h rest2 d0 st) :
    Eventually stepX (A296 k K m j hd ops l hs rest pc h rest2) st := by
  have hB := hA.bd
  have hk := hB.kept
  obtain ⟨cap, ptr, -, hS⟩ := hA.vec
  have hR := hS.own (reg st.data .rax, 40)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hwf := E274_wf hpre hk hR (Host.addrOf (k + 296)).toBitVec
  have hm := m274 hB.rsp (Host.addrOf (k + 296)).toBitVec
  refine walk_then hp w274 hwf (by walk_ret) hA.pc' hm
    ⟨fun st1 hh1 => ?_, fun st1 hh1 => ?_, fun st1 hh1 => ?_, trivial⟩
  · have hc0 : cN.eval (E274 m st.data (Host.addrOf (k + 296)).toBitVec) = true := hh1.2.1.1
    rw [cN_eval, beq_iff_eq] at hc0
    exact absurd hc0 hR.1
  · exact .done _ (a296_room hpre hA hwf hh1.1 hh1.2.2 hh1.2.1.1)
  · obtain ⟨hm1, hcs, hpc1⟩ := hh1
    have c := c296_of hpre hA hwf hm1 hcs.1
    have K1 := c.K
    have hk1' : Kept m.dmem st1.data.dmem := hk.trans K1.kp
    obtain ⟨cap1, ptr1, hS1, -, -⟩ := K1.vec
    have hh1 := K1.hl.hints
    have hc32 : capAt st1.data.dmem (fa m 6384) < 2 ^ 32 := by rw [← c.full]; exact len32 K1.hl
    obtain ⟨hfit, hsp, hal, hwM, hwN, hwG, hvM, hvN, hvG, hvW, hbW⟩ := gG hpre hS1 hh1 hk1' c.sp hc32
    have pre := growPre c.di hh1.vec hfit hsp hal hwM hwN hwG hvM hvN hvG hvW hbW
      (by rw [c.df]; exact hB.df.trans hpre.stk.df)
    exact call_leaf hpc1 hc.gHint pre fun st2 hpc2 hsp2 hpost => .done _ (post296 hpre hA c hpc2 hsp2 hpost)

end

end

end X86.Pilot.FvPH
