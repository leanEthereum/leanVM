module

public import NativeRustcVmX64.Whir.GlueLevel.Second

namespace NativeRustcVmX64.Whir.GlueLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm.Transcript NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.GlueLevel NativeRustcVmX64.Whir.Levels
open NativeRustcVm (EWAt BufEWAt BufWordsAt WordAt ewOf InAny Region)
open NativeRustcVm.Layout (Same)
open NativeRustcVmX64.Arrays (inRange_add not_inRange_of_apart)

public section

variable [Host] {s : WhirStateW} {p : Array EW} {qs : Array UInt64}
  {m0 : MachineData} {k : Nat}

set_option linter.concreteInstances false in
/-- Store the final claim and return success, restoring every saved register. -/
theorem finish (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset))
    (c : Ctx s p qs m0) (h : H4 s p qs m0 st.data) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = retOf m0 ∧ rspOf d.data = rspOf m0 + 8#64 ∧
      GlueLevelPost s p qs m0 d.data) st := by
  let E := frameEnv m0 st.data 112 [(pOf m0,24)]
  have wf : E.WF := c.frame h.frame.kept (by
    intro x hx
    rw [List.mem_singleton] at hx
    subst x
    simpa [off] using WhirIn.sub (o := 0) (n := 24) c.stateIn (by native_decide)) (by simp)
  have hm : Match E t4 st.data := match_ofMachine ⟨rfl,rfl,trivial⟩
    ⟨h.frame.rsp_eval, by simpa [Sym.eval] using h.ptr, trivial⟩ trivial trivial trivial
  have hL := loads (env := E) (r := 0) (o := 40) (x := prod2 m0) h.prod
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 wf nofun hpc hm fun st' hm hpc ↦ ?_
  have fr : Fr m0 8 st'.data := h.frame.of_block wf hm (by native_decide) slots_le
  have hs : SameOutside st.data.dmem st'.data.dmem (InRange (pOf m0) 24) :=
    sameOutside_low wf hm (r := 1) rfl (by native_decide) (by native_decide)
  have hc : Changes m0 st'.data := fun q hq ↦ (hs _ (fun h' ↦ hq (.inl (out_range.mpr (inRange_mono h' (by native_decide)))))).trans (h.same q hq)
  have hpc' : st'.pc = Host.addrOf (k + b5Offset) := hpc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc,b4_next]))
  have hout : EWAt st'.data.dmem (pOf m0) (claim1 s m0 + prod2 m0) := by
    have he0 : E.regs .r13 = (claim1 s m0).c0.toBitVec := h.c0
    have he1 : E.regs .rbp = (claim1 s m0).c1.toBitVec := h.c1
    have he2 : E.regs .rbx = (claim1 s m0).c2.toBitVec := h.c2
    refine NativeRustcVm.ewAt_iff.mpr ⟨?_,?_,?_⟩
    · simpa [Sym.eval, BinOp.apply, low_W64, ext_W64, he0, hL.1, ew_xor, off] using
        wordAt_write hm (r := 1) (o := 0) (v := .bin .xor .W64 (.reg .r13) (.load 0 40 8)) rfl (by native_decide) (by native_decide)
    · simpa [Sym.eval, BinOp.apply, low_W64, ext_W64, he1, hL.2.1, ew_xor, off] using
        wordAt_write hm (r := 1) (o := 8) (v := .bin .xor .W64 (.reg .rbp) (.load 0 48 8)) rfl (by native_decide) (by native_decide)
    · simpa [Sym.eval, BinOp.apply, low_W64, ext_W64, he2, hL.2.2, ew_xor, off] using
        wordAt_write hm (r := 1) (o := 16) (v := .bin .xor .W64 (.reg .rbx) (.load 0 56 8)) rfl (by native_decide) (by native_decide)
  have hsuf : ∀ o n, 24 ≤ o → o + n ≤ stateBytes →
      Same st.data.dmem st'.data.dmem (off (pOf m0) o) n := by
    intro o n ho hn j hj
    apply hs
    rw [off_add]
    exact Arrays.not_inRange_above (by omega) (by
      have := c.stateIn.1.2
      change (pOf m0).toNat + stateBytes ≤ 2 ^ 64 at this
      omega)
  have hwork : WhirStateAt st'.data.dmem (pOf m0)
      (glueLevel s (lam m0) p (input m0 .rdx) qs (input m0 .rcx)) := by
    have hpos := c.pos_bound
    refine ⟨hout, NativeRustcVm.Layout.BufEWAt.of_same h.work.alphas (hsuf 24 728 (by native_decide) (by native_decide)) (by native_decide),
      h.work.glued_le, NativeRustcVm.Layout.WordAt.of_same h.work.glued_len (hsuf 752 8 (by native_decide) (by native_decide)) (by native_decide),
      fun i hi ↦ of_same_glued (h.work.glued i hi) ?_⟩
    have hi' : i ≤ s.glued.size := by simpa [glueLevel, Nat.lt_succ_iff] using hi
    exact hsuf (gluedOff + 8 + gluedBytes * i) gluedBytes (by simp [gluedOff]; omega)
      (by dsimp [pos, gluedOff, gluedBytes] at *; omega)
  let E' := frameEnv m0 st'.data 112 []
  have wf' : E'.WF := c.frame fr.kept (by simp) (by simp)
  have hm' : Match E' t5 st'.data := match_ofMachine ⟨rfl,trivial⟩ ⟨fr.rsp_eval,trivial⟩ trivial trivial trivial
  have hcount : reg st'.data .r12 = countW s := (hm.regs .r12 _ rfl).trans h.count
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 wf' nofun hpc' hm' fun d hm hpc ↦ ?_
  obtain ⟨sv, hrsp⟩ := fr.epilogue wf' hm (by native_decide)
  have hd := hm.dmem_eq wf' (by rfl)
  have hpc0 : d.pc = retOf m0 := hpc.trans (fr.load_ret c.stack (by native_decide))
  refine .done _ ⟨hpc0, hrsp, ?_, by rw [hd]; exact hwork, ?_, sv⟩
  swap
  · intro q hq
    rw [hd]
    exact hc q hq
  have hlt : (reg st'.data .r12).ult (5#64) = true := by
    rw [hcount, Whir.bv_ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · simpa [gluedCap] using c.room
    · have := c.room; unfold gluedCap at this; omega
  have he : E'.regs .r12 = reg st'.data .r12 := rfl
  change (d.data.regs.get64 .rax).toNat % 256 = 1
  rw [hm.regs .rax _ rfl]
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, he, hlt, ite_true]
  exact Transcript.merge_one_mod _

end
end NativeRustcVmX64.Whir.GlueLevel
