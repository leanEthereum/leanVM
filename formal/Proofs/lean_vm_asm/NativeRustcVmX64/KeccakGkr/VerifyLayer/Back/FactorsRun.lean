module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Factors

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.VerifyLayer

public section

variable [Host] {m : MachineData} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {k : Nat} {pt lp t : Array EW} {ch v : EW} {ss : TState} {d : MachineData}

/-- The memset call affects the lane buffer, not the retained verifier state. -/
private theorem clear_lanes (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hms : Spec (Labels.label "memset") MemsetPre MemsetPost)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (h : C4 m a c ch pt lp t v ss d) {st : MachineState} {env : Env}
    (hpc : PcOk env (.call "memset") (Host.addrOf (k + b50Offset)) st)
    (hb : Body m (wFront m) 0 st.data) (hdi : reg st.data .rdi = backLoc m 576)
    (hdx : (reg st.data .rdx).toNat = 768) (hbx : reg st.data .rbx = sliceAddr m)
    (ht : NativeRustcVm.Transcript.TStateAt st.data.dmem (tA m) a ss)
    (hlo : FrSame m d.dmem st.data.dmem 48 264) (hhi : FrSame m d.dmem st.data.dmem 1368 1376)
    (hreg : ∀ r ∈ [Reg64.r12, .r15, .r14], reg st.data r = reg d r)
    (cont : ∀ d', Factors m a c ch pt lp t v ss d' →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b54Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) st := by
  have g := geo_of hpre
  refine back_memset hpre (front_outs hpre) hms hpc hb (by native_decide) (by native_decide) hdi hdx fun d1 hb1 hs hz ↦ ?_
  have h1 := h.keep hb1 (back_tape_local hpre (by native_decide) hs.2 hz ht)
    (hlo.trans (keep_local g hz (by native_decide) (by native_decide) (by native_decide)))
    (hhi.trans (keep_local g hz (by native_decide) (by native_decide) (by native_decide)))
    (fun r hr ↦ (hs.1 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl)).trans (hreg r hr))
  exact slice_kernel hp hpre heq h1 ((hs.1 .rbx rfl).trans hbx) cont

omit [Host] in
/-- The immediate is the byte offset of the slice table. -/
private theorem slice_pointer (x : BitVec 64) :
    BinOp.apply .add .W64 x (BitVec.ofInt 64 161280) = x + BitVec.ofNat 64 161280 := by
  have he : BitVec.ofInt 64 161280 = BitVec.ofNat 64 161280 := by native_decide
  rw [he]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- Clear the lane buffer, then run the two actual `eq_kernel` calls and their success tests. -/
theorem factors (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hms : Spec (Labels.label "memset") MemsetPre MemsetPost)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (h : C4 m a c ch pt lp t v ss d)
    (cont : ∀ d', Factors m a c ch pt lp t v ss d' →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b54Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b49Offset)⟩ := by
  have g := geo_of hpre
  have hW := front_outs hpre
  obtain ⟨hwf, hm0⟩ := back_got_env hpre hW h.body (l := "memset") (by simp)
    (ret := (Host.addrOf (k + b49Offset + b49.length)).toBitVec)
  refine h.body.blk (o' := 0) g hwf (blk hp b49_in_code (by simp [b49])) e49 (fun _ _ ↦ rfl)
    hm0 (by native_decide) (hex0 (by native_decide)) fun st hm hpc hb _ ↦ ?_
  have hdi : reg st.data .rdi = backLoc m 576 := (hm.regs .rdi (.ptr 0 576) rfl).trans rfl
  have hdx : (reg st.data .rdx).toNat = 768 := congrArg BitVec.toNat (hm.regs .rdx (.lit 768) rfl)
  have hbx : reg st.data .rbx = sliceAddr m := by
    rw [show reg st.data .rbx = Sym.eval _ (.bin .add .W64 (.load 0 112 8) (.lit 161280)) from hm.regs .rbx _ rfl]
    simp only [Sym.eval, back_load h.live.args.scratch]
    exact slice_pointer (sA m)
  have htf := back_tape_blk hpre hwf hm (by native_decide) (by native_decide) h.tape
  exact clear_lanes hp hpre hms heq h hpc hb hdi hdx hbx htf
    (frSame_blk hwf hm (by native_decide) (by native_decide) (by native_decide))
    (frSame_blk hwf hm (by native_decide) (by native_decide) (by native_decide))
    (keep_value_regs hm rfl rfl rfl) cont

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
