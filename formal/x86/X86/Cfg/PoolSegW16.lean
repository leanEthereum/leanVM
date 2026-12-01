module

public import X86.Cfg.PoolSegW15
public import X86.Sym.FsOps

/-!
# The workers' segments: the boot's pushes

`pushV m v`: the machine after a push of `v`. `step_pushR` (`push %r`) and `step_callRel` (`callq l`) as one step.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

/-- The machine after a push of the 8 bytes `v`. -/
def pushV (m : MachineData) (v : BitVec 64) : MachineData :=
  { m with regs := m.regs.set64 .rsp (rspOf m - 8#64), dmem := Mem.storeInt m.dmem (rspOf m - 8#64) 8 v.toInt }

theorem pushV_rsp (m : MachineData) (v : BitVec 64) : (pushV m v).regs.get64 .rsp = rspOf m - 8#64 := by
  show (m.regs.set64 .rsp (rspOf m - 8#64)).get64 .rsp = _
  exact get64_set64_self _ _ _

theorem pushV_reg (m : MachineData) (v : BitVec 64) {r : Reg64} (hr : r ≠ .rsp) :
    (pushV m v).regs.get64 r = m.regs.get64 r := by
  show (m.regs.set64 .rsp (rspOf m - 8#64)).get64 r = _
  exact get64_set64_ne _ _ (Ne.symm hr)

theorem pushV_fs (m : MachineData) (v : BitVec 64) : (pushV m v).regs.fsBase = m.regs.fsBase := by
  show (m.regs.set64 .rsp (rspOf m - 8#64)).fsBase = _
  exact set64_fsBase _ _ _

theorem pushV_df (m : MachineData) (v : BitVec 64) : (pushV m v).df = m.df := rfl

theorem pushV_out (m : MachineData) (v : BitVec 64) :
    SameOutside m.dmem (pushV m v).dmem (InRange (rspOf m - 8#64) 8) := fun q hq ↦ by
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
  exact Classical.byContradiction fun hne ↦ hq (storeInt_ne (by decide) hne)

theorem pushV_dom {m : MachineData} {i : Int} (v : BitVec 64) (hl : Mem.loadInt m.dmem (rspOf m - 8#64) 8 = some i)
    (p : BitVec 64) : ((pushV m v).dmem.get? p).isSome = (m.dmem.get? p).isSome := dom_store hl p

variable [Host]

theorem step_pushR {k : Nat} {p : Program} {r : Reg64}
    (hdp : ((.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low r .W64))))) : Directive) :: p).IsInfixAt
      Host.prog k) {m : MachineData} (hmap : Mapped m.dmem (rspOf m - 8#64) 8) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ fun st ↦ st = ⟨pushV m (m.regs.get64 r), Host.addrOf (k + 1)⟩ := by
  refine step1_op hdp ?_
  have hl : (Mem.loadInt m.dmem (rspOf m - 8#64) 8).isSome := Sym.loadInt_isSome_of_get? _ _ _ fun i hi ↦ hmap i hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hl
  simp only [OpAll, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.store]
  rw [Effects.All_require_write_access]
  have hy' : Mem.loadInt m.dmem (m.regs.get64 Reg64.rsp - Width.W64.bytesv) Width.W64.bytes = some y := hy
  rw [hy']
  show _ = _
  rw [get_low64]
  rfl

theorem step_callRel {k : Nat} {p : Program} {l : Label}
    (hdp : ((.instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) : Directive) ::
      p).IsInfixAt Host.prog k) {m : MachineData} (hmap : Mapped m.dmem (rspOf m - 8#64) 8) :
    step1 Host.exe ⟨m, Host.addrOf k⟩
      fun st ↦ st = ⟨pushV m (Host.addrOf (k + 1)).toBitVec, Labels.label l⟩ := by
  refine step1_op hdp ?_
  have hl : (Mem.loadInt m.dmem (rspOf m - 8#64) 8).isSome := Sym.loadInt_isSome_of_get? _ _ _ fun i hi ↦ hmap i hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hl
  simp only [OpAll, Operation.interp, RelRegOrMem.interp, MachineData.store, ConstExpr.interp]
  rw [Effects.All_require_write_access]
  have hy' : Mem.loadInt m.dmem (m.regs.get64 Reg64.rsp - Width.W64.bytesv) Width.W64.bytes = some y := hy
  rw [hy']
  have e : Host.addrOf (k + 1) + (Labels.label l - Host.addrOf (k + 1)) = Labels.label l := by
    refine Int64.toBitVec_inj.mp ?_
    simp only [Int64.toBitVec_add, Int64.toBitVec_sub]
    bv_omega
  rw [e, Int64.ofBitVec_toBitVec]
  rfl

end

end X86.Conc.Rel
