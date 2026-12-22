module

public import NativeRustcVmX64.Whir.InducedWeight.Fin
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public meta import NativeRustcVmX64.Whir.InducedWeight.Inv

namespace NativeRustcVmX64.Whir.InducedWeight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.InducedWeight NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (EWAt WordAt ewOf_of_ewAt)
open NativeRustcVm.Transcript (off)
open NativeRustcVmX64.Field (midS frameEnv)
open NativeRustcVmX64.Arrays (eval_load eval_xor eval_add eval_reg ewAt_of_writes)

public section

abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost

private theorem mul_le : F + ewMulStack ≤ N := by native_decide

private theorem sameEnd {n i : Nat} (hmax : 8 * n ≤ 2 ^ 64) (hlo : 0 < i) (hhi : i ≤ n) :
    BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * n) ↔ i = n := by
  constructor
  · intro h
    have he := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at he
    by_contra hn
    have hi : 8 * i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hi] at he
    by_cases h : 8 * n < 2 ^ 64
    · rw [Nat.mod_eq_of_lt h] at he; omega
    · rw [show 8 * n = 2 ^ 64 by omega, Nat.mod_self] at he; omega

  · rintro rfl; rfl

variable [Host] {k : Nat} {m : MachineData}

/-- Add one query product to the sum and advance the power of the batching scalar. -/
theorem accumulate (hp : Placed code k) (hmul : MulSpec) (p : Pre m) {st : MachineState} {j : Nat} {q : UInt64}
    (hpc : st.pc = Host.addrOf (k + b6Offset)) (h : ProdBase m j q st.data)
    (hptr : reg st.data .rbp = loc m 152) (hval : EWAt st.data.dmem (loc m 40) (prod m j q (len m)))
    (cont : ∀ s : MachineState, s.pc = Host.addrOf (k + b8Offset) → Outer m (j + 1) s.data →
      Eventually (step1 Host.exe) (Goal m) s) : Eventually (step1 Host.exe) (Goal m) st := by
  have hS := p.1.1
  have hLam := p.1.2.2.2.1
  have hf := h.fixed.fr
  have hstep : acc m (j + 1) = ((acc m j).1 + prod m j q (len m), (acc m j).2 * quantum m) := by
    change indTot (mu m) (qs m) (quantum m) (pt m) (j + 1) = _
    rw [indTot_succ _ _ _ _ h.hj, h.query]
    simp only [prod, len, what_size]
  let e := frameEnv m st.data F (fun _ ↦ 0) (Host.addrOf (k + b7Offset)).toBitVec
  have hwf : e.WF := hf.wf hS frame_le
  refine exec_at (b6_in_code.trans hp.1 (by simp [b6])) run_b6 hwf
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc, b6_next]) hpc hf.mid_match
    fun s1 hm hp1 ↦ ?_
  rw [Nat.add_assoc, b6_next] at hp1
  have hfoot : CallFoot (midS F) (after b6 (midS F)) := by unfold CallFoot; native_decide
  have hfoot1 := after_eq run_b6 ▸ hfoot
  have hsp := rsp_call hm hfoot1.2.1
  have hk := fun p h ↦ hm.kept hwf p (hf.kept p h)
  have keep (o n : Nat) (h8 : 8 ≤ o) (he : o + n ≤ F + 8) :=
    keepBlock hm hwf (o := o) (n := n) (rfl : e.regions[0]? = some (fb m, F + 8)) he
      (by intro w hw; have hh : w = ⟨0, 0, 8, .retAddr⟩ := List.mem_singleton.mp hw
          subst w; exact ⟨rfl, .inl h8⟩)
  have load {o w} (hw : WordAt st.data.dmem (loc m o) w) :=
    loadWord (show e.regions[0]? = some (fb m, F + 8) from rfl) hw
  have h0 : reg s1.data .rdi = loc m 152 := (hm.regs .rdi (.reg .rbp) rfl).trans hptr
  have h1 : reg s1.data .rsi = loc m 16 := hm.regs .rsi (.ptr 0 16) rfl
  have h2 : reg s1.data .rdx = reg m .r8 := (hm.regs .rdx (.load 0 104 8) rfl).trans (load h.fixed.lam)
  have hr15 : reg s1.data .r15 = off (reg m .rdx) (8 * (j + 1)) := by
    refine (hm.regs .r15 _ rfl).trans ?_
    rw [eval_add, eval_load, load h.cursor]
    change 8#64 + off (reg m .rdx) (8 * j) = _
    rw [BitVec.add_comm (8#64), show 8 * (j + 1) = 8 * j + 8 by omega]
    exact addr_add _ (8 * j) 8
  have hsum (C : Reg64) (a b : Nat) (f : EW → UInt64)
      (hc : (after b6 (midS F)).reg C = some (.bin .xor .W64 (.load 0 a 8) (.load 0 b 8)))
      (ha : WordAt st.data.dmem (loc m a) (f (acc m j).1))
      (hb : WordAt st.data.dmem (loc m b) (f (prod m j q (len m)))) :
      reg s1.data C = (f (acc m j).1 ^^^ f (prod m j q (len m))).toBitVec := by
    refine (hm.regs C _ (after_eq run_b6 ▸ hc)).trans ?_
    rw [eval_xor, eval_load, eval_load, load ha, load hb, UInt64.toBitVec_xor]
  obtain ⟨ha0, ha1, ha2⟩ := NativeRustcVm.ewAt_iff.mp h.tot
  obtain ⟨hb0, hb1, hb2⟩ := NativeRustcVm.ewAt_iff.mp hval
  have hf0 : reg s1.data .r13 = (acc m (j + 1)).1.c0.toBitVec := by
    rw [hstep]; exact hsum .r13 112 40 EW.c0 rfl ha0 hb0
  have hf1 : reg s1.data .r12 = (acc m (j + 1)).1.c1.toBitVec := by
    rw [hstep]; exact hsum .r12 120 48 EW.c1 rfl
      (by rw [show loc m 120 = loc m 112 + 8#64 from (addr_add _ 112 8).symm]; exact ha1)
      (by rw [show loc m 48 = loc m 40 + 8#64 from (addr_add _ 40 8).symm]; exact hb1)
  have hf2 : reg s1.data .rbx = (acc m (j + 1)).1.c2.toBitVec := by
    rw [hstep]; exact hsum .rbx 128 56 EW.c2 rfl
      (by rw [show loc m 128 = loc m 112 + 16#64 from (addr_add _ 112 16).symm]; exact ha2)
      (by rw [show loc m 56 = loc m 40 + 16#64 from (addr_add _ 40 16).symm]; exact hb2)
  have hpre : EWMulPre s1.data := by
    refine ⟨stackOk_callee hS hk hsp mul_le, ?_, ?_, ?_⟩
    · rw [h0]; exact ewArg (localIn hS hk hsp (by native_decide) (by native_decide) (by native_decide) mul_le)
    · rw [h1]; exact ewArg (localIn hS hk hsp (by native_decide) (by native_decide) (by native_decide) mul_le)
    · rw [h2]; exact ewArg (whirIn_callee hLam hS hk hsp mul_le)
  have hLam0 : EWAt m.dmem (reg m .r8) (quantum m) := NativeRustcVm.ewAt_of_mapped hLam.1.1
  have hLam1 : EWAt s1.data.dmem (reg m .r8) (quantum m) := fun i hi ↦ by
    have hj : i < 24 := by simpa only [NativeRustcVm.length_ewBytes] using hi
    have he := NativeRustcVmX64.Whir.Leaf.get?_of_frame hm hwf rfl
      (fun w h ↦ ⟨(hfoot1.2.2 w h).1, le_trans (hfoot1.2.2 w h).2 (by native_decide)⟩)
      hS frame_le hLam.2 hLam.1.2 i hj
    change _ = st.data.dmem.get? _ at he
    exact he.trans ((hf.get?_arg hS hLam (by simp) i hj).trans (hLam0 i hi))
  refine callLocal hmul hf hS mul_le (o := 152) (n := 24) (by native_decide) hwf hf.mid_match hm hp1 hfoot1 hpre
    (fun _ ⟨_, hs, hv⟩ ↦ ⟨hv, h0 ▸ hs⟩) fun s2 hp2 hfr2 ⟨hv, hs, hsv⟩ ↦ ?_
  rw [h0] at hs
  rw [h0, h1, h2, ewOf_of_ewAt (kEW (keep 16 24 (by native_decide) (by native_decide)) h.weight), ewOf_of_ewAt hLam1] at hv
  have hv : EWAt s2.data.dmem (loc m 152) (acc m (j + 1)).2 := by rw [hstep]; exact hv
  have kc (o n : Nat) (hle : o + n ≤ F + 8) (ha : 152 + 24 ≤ o ∨ o + n ≤ 152) :=
    keepCall hS hsp mul_le (o := o) (l := n) (by native_decide) (by native_decide) hle ha hs
  have fixed2 := h.fixed.keep hfr2 ((keep 64 48 (by native_decide) (by native_decide)).trans (kc 64 48 (by native_decide) (by native_decide)))
    ((keep 728 504 (by native_decide) (by native_decide)).trans (kc 728 504 (by native_decide) (by native_decide)))
  have rptr : reg s2.data .r15 = off (reg m .rdx) (8 * (j + 1)) := (hsv.1 .r15 rfl).trans hr15
  have r13 := (hsv.1 .r13 rfl).trans hf0
  have r12 := (hsv.1 .r12 rfl).trans hf1
  have rbx := (hsv.1 .rbx rfl).trans hf2
  let e2 := frameEnv m s2.data F
  have hwf2 : e2.WF := hfr2.wf hS frame_le
  refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) run_b7 hwf2 (by intro l h; cases h) hp2
    hfr2.mid_match fun s3 hm3 hp3 ↦ ?_
  have load2 {o w} (hw : WordAt s2.data.dmem (loc m o) w) :=
    loadWord (show e2.regions[0]? = some (fb m, F + 8) from rfl) hw
  have keep3 (o n : Nat) (h40 : 40 ≤ o) (he : o + n ≤ F + 8) :=
    keepBlock hm3 hwf2 (o := o) (n := n) (rfl : e2.regions[0]? = some (fb m, F + 8)) he
      (by intro w hw; have hh : w.r = 0 ∧ w.off + w.n ≤ 40 := by
            have ok : ∀ w ∈ (after b7 (midS F)).mem, w.r = 0 ∧ w.off + w.n ≤ 40 := by native_decide
            exact (after_eq run_b7 ▸ ok) w hw
          exact ⟨hh.1, .inl (hh.2.trans h40)⟩)
  have hf3 : Fr m s3.data := stepWrite hS hfr2 hfr2.mid_match hm3 hwf2 rfl rfl
    (by native_decide) (by native_decide)
  have fixed3 := fixed2.keep hf3 (keep3 64 48 (by native_decide) (by native_decide)) (keep3 728 504 (by native_decide) (by native_decide))
  have cmp : (SBool.cmp .eq .W64 (.reg .r15) (.load 0 88 8)).eval e2 = decide (j + 1 = (qs m).size) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, eval_reg, eval_load, load2 fixed2.endPtr]
    change (reg s2.data .r15 == off (reg m .rdx) (8 * (qs m).size)) = _
    rw [rptr, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    have hb := p.1.2.2.1.1.2
    have hmax : 8 * (qs m).size ≤ 2 ^ 64 := by rw [qs_size]; unfold NoWrap at hb; omega
    simp only [off, BitVec.add_right_inj]
    exact sameEnd hmax (Nat.succ_pos j) (Nat.succ_le_of_lt h.hj)
  simp only [PcOk, cmp] at hp3
  by_cases hj : j + 1 = (qs m).size
  · have hp19 : s3.pc = Host.addrOf (k + b19Offset) := by
      rw [show b19Offset = label_10Offset from rfl]
      simpa only [hj, decide_true, ↓reduceIte, hp.label label_10_at] using hp3
    refine finish hp p hp19 hf3 fixed3.out ?_ ?_ ?_ <;> rw [← hj]
    · exact (hm3.regs .r13 (.reg .r13) rfl).trans r13
    · exact (hm3.regs .r12 (.reg .r12) rfl).trans r12
    · exact (hm3.regs .rbx (.reg .rbx) rfl).trans rbx
  · have hp8 : s3.pc = Host.addrOf (k + b8Offset) := by
      simpa only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b7_next] using hp3
    obtain ⟨hv0, hv1, hv2⟩ := NativeRustcVm.ewAt_iff.mp hv
    have hpow : EWAt s3.data.dmem (loc m 16) (acc m (j + 1)).2 := by
      have hw := ewAt_of_writes hm3 (r := 0) (o := 16) (b := fb m) (sz := F + 8) rfl (by native_decide)
        (u := .load 0 152 8) (v := .load 0 160 8) (w := .load 0 168 8)
        (by native_decide) (by native_decide) (by native_decide)
      rw [eval_load, eval_load, eval_load, load2 hv0,
        load2 (show WordAt s2.data.dmem (loc m 160) _ from by rw [show loc m 160 = loc m 152 + 8#64 from (addr_add _ 152 8).symm]; exact hv1),
        load2 (show WordAt s2.data.dmem (loc m 168) _ from by rw [show loc m 168 = loc m 152 + 16#64 from (addr_add _ 152 16).symm]; exact hv2)] at hw
      generalize (acc m (j + 1)).2 = a at hw ⊢
      cases a; simpa [NativeRustcVmX64.ewArg] using hw
    exact cont s3 hp8 ⟨fixed3, by have := h.hj; omega,
      (hm3.regs .r15 (.reg .r15) rfl).trans rptr,
      (hm3.regs .rdx (.load 0 96 8) rfl).trans (load2 fixed2.tableLen),
      (hm3.regs .rbp (.reg .rbp) rfl).trans ((hsv.1 .rbp rfl).trans ((hm.regs .rbp (.reg .rbp) rfl).trans hptr)),
      hpow, (hm3.regs .r13 (.reg .r13) rfl).trans r13, (hm3.regs .r12 (.reg .r12) rfl).trans r12,
      (hm3.regs .rbx (.reg .rbx) rfl).trans rbx⟩

end
end NativeRustcVmX64.Whir.InducedWeight
