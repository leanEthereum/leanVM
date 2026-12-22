module

public import NativeRustcVmArm.Ring.Target.Chain
public import NativeRustcVmArm.Ring.Target.Images

namespace NativeRustcVmArm.Ring.Target

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVmArm.Vm.RingTarget

@[expose] public section

abbrev regs3 (m : MachineData) (a b c : XReg) : EW :=
  ⟨m.regs.getXReg a, m.regs.getXReg b, m.regs.getXReg c⟩
abbrev accA (m : MachineData) := regs3 m .X21 .X22 .X23
abbrev accB (m : MachineData) := regs3 m .X24 .X25 .X26

end

public section

variable {m0 m : MachineData}

theorem prod_load {x : EW} (h : NativeRustcVm.EWAt m.dmem (atF m0 0) x) :
    (envT m0 m).load 0 0 8 = x.c0.toBitVec ∧ (envT m0 m).load 0 8 8 = x.c1.toBitVec ∧
      (envT m0 m).load 0 16 8 = x.c2.toBitVec := KeccakGkr.load_ew (env := envT m0 m) (r := 0) (o := 0) h

theorem result_eq : prod m0 0 + ((prod m0 1 + (prod m0 2 + prod m0 3)) +
    ((prod m0 4 + prod m0 5) + (prod m0 6 + prod m0 7))) = ringTarget (sl m0) (fl m0) (gl m0) := by
  rw [ringTarget_eq]
  change _ = 0 + prod m0 7 + prod m0 6 + prod m0 5 + prod m0 4 + prod m0 3 + prod m0 2 + prod m0 1 + prod m0 0
  rw [EW.zero_add']
  let _ : Std.Associative (fun a b : EW ↦ a + b) := ⟨EW.add_assoc'⟩
  let _ : Std.Commutative (fun a b : EW ↦ a + b) := ⟨EW.add_comm'⟩
  ac_rfl

theorem step_exit [Host] {k : Nat} (hp : Placed code k) (h : P m0) (b : EvalCtx m0 m)
    (hv : NativeRustcVm.EWAt m.dmem (atF m0 0) (prod m0 0))
    (ha : accA m = (prod m0 1 + (prod m0 2 + prod m0 3)) +
      ((prod m0 4 + prod m0 5) + (prod m0 6 + prod m0 7))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RingTargetPost m0 st.data) ⟨m,Host.addrOf (k+b35Offset)⟩ := by
  let env := Env.ofMachine m [(fb m0,1712),(oA m0,24)]
  have hap := apart_frame h.hN (by decide : 1712 ≤ ringTargetStack) h.os
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ b.fr.kept _ (h.frame.1 i hi),h.frame.2⟩,
    ⟨fun i hi ↦ b.fr.kept _ (h.o.1 i hi),h.o.2⟩,trivial⟩ (List.pairwise_pair.mpr hap.symm)
  have hm : Match env exitT m :=
    match_ofMachine ⟨rfl,fun _ ↦ frame_aligned h.st (by decide : 1712 ≤ ringTargetStack) (by native_decide),
      rfl,fun he ↦ False.elim (by contradiction),trivial⟩
      (by simpa [Sym.eval] using b.fr.sp) ⟨by simpa [Sym.eval,Env.ofMachine_regs] using b.x19,trivial⟩ trivial trivial trivial
  refine exec_then (hb b35_in_code (by native_decide) hp) run_b35 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hr,hs⟩ := b.fr.exit hm' hwf (by native_decide)
  refine .done _ ⟨hpc.trans hr,?_,?_,hs⟩
  · have hs := KeccakGkr.Match.ewAt_write hm' (r := 1) (o := 0) (b := oA m0) (sz := 24) rfl (by native_decide)
      (v0 := .bin .eor .W64 (.load 0 0 8) (.reg .X21))
      (v1 := .bin .eor .W64 (.load 0 8 8) (.reg .X22))
      (v2 := .bin .eor .W64 (.load 0 16 8) (.reg .X23))
      (fun i hi ↦ by interval_cases i <;> rfl) (fun i hi ↦ by interval_cases i <;> rfl)
      (fun i hi ↦ by interval_cases i <;> rfl)
    have hl := KeccakGkr.load_ew (env := env) (r := 0) (o := 0) hv
    have he : NativeRustcVm.EWAt st.data.dmem (oA m0) (prod m0 0 + accA m) := by
      have hreg (r : XReg) : env.regs r = (m.regs.getXReg r).toBitVec := rfl
      simpa only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, hreg, EW.add_def, accA, regs3,
        hl.1, hl.2.1, hl.2.2, NativeRustcVm.addr_add_zero, ← UInt64.toBitVec_xor,
        UInt64.ofBitVec_toBitVec] using hs
    rw [ha,result_eq] at he
    exact he
  · intro q hq
    rw [hm'.get?_mem0 hwf ?_]
    · exact b.fr.same q (fun hh ↦ hh.elim (fun h ↦ hq (.inr h)) False.elim)
    · rintro ⟨w, hw, a, sz, ha, hlo, hhi⟩
      have hw' : ∀ w ∈ ([⟨1,0,8,.bin .eor .W64 (.load 0 0 8) (.reg .X21)⟩,
          ⟨1,16,8,.bin .eor .W64 (.load 0 16 8) (.reg .X23)⟩,
          ⟨1,8,8,.bin .eor .W64 (.load 0 8 8) (.reg .X22)⟩] : List Write), w.r = 1 ∧ w.off+w.n ≤ 24 := by native_decide
      obtain ⟨hr,hb⟩ := hw' _ hw
      rw [hr] at ha
      change some (oA m0,24) = some (a,sz) at ha
      cases ha
      exact hq (.inl ((Sym.inRange_iff h.o.2).2 ⟨by omega,by omega⟩))

end

end NativeRustcVmArm.Ring.Target
