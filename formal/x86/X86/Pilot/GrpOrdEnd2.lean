module

public import X86.Pilot.GrpOrdEnd

/-!
# `child::group_order`: `order` freed, the return

`fin`: from 180, the assertion holds (`runs` has one run per group), `order` freed when it has a block (`free`), the
return (`exitE`).
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Cfg
  X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

theorem memE0 {k : Nat} {m : MachineData} {ob rb : BitVec 64} {st : MachineState} (hA : At180 k m ob rb st)
    {d : MachineData} (hd : d.dmem = st.data.dmem) (hdf : d.df = st.data.df) (hn : nOf m = 0) : MemE m rb d := by
  obtain ⟨⟨z, nz, lv, -, -⟩, f, ⟨cw, cd, ck⟩, v⟩ := hA.mem
  refine ⟨z, fun hg => ?_, fun q hq => .inl ?_, by rw [hd]; exact f, ⟨by rw [hd]; exact cw, hdf.trans cd,
    by rw [hd]; exact ck⟩, fun p hp => ?_, by rw [hd]; exact hA.done⟩
  · obtain ⟨r0, hF, hl, -⟩ := nz hg
    exact ⟨r0, by rw [hd]; exact hF, by rw [hd]; exact hl⟩
  · rw [hd]; exact lv q hq (.inl hn)
  · rw [hd]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact v (16, _) (by simp)
    · exact v (32, _) (by simp)
    · exact v (40, _) (by simp)
    · exact hA.len

omit [AllocModel] [XHostV] in
theorem neq_r [Labels] (E : Env) (h : E.regs .r12 = E.regs .r8) :
    (SBool.not (.cmp .eq .W64 (.reg .r12) (.reg .r8))).eval E = false := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, h, beq_self_eq_true, Bool.not_true]

end

end

end X86.Pilot.GrpOrd
