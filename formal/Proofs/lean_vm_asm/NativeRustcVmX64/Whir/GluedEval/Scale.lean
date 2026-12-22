module

public import NativeRustcVmX64.Whir.GluedEval.Tail
public import NativeRustcVmX64.Transcript.Glue
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWSquare.Names
public meta import NativeRustcVmX64.Whir.GluedEval.Frame

namespace NativeRustcVmX64.Whir.GluedEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GluedEval NativeVm.Model
open NativeRustcVm (EWAt WordAt ewOf ewOf_of_ewAt)
open NativeRustcVm.Whir (gluedBytes)
open NativeRustcVm.Transcript (OptEWAt off)
open NativeRustcVmX64.Field (midS frameEnv)
open NativeRustcVmX64.Arrays (eval_load eval_lit wordAt_congr ewAt_of_writes ew_add_comm)
open NativeRustcVmX64.Transcript (load4_of_tag)

public section

abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost
abbrev SqSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost

private theorem mul_le : F + ewMulStack ≤ N := by native_decide
private theorem sq_le : F + ewSquareStack ≤ N := by native_decide

variable [Host] {k : Nat} {m : MachineData}

private theorem final_mul (hp : Placed code k) (hmul : MulSpec) (hS : StackOk m N)
    (hout : WhirIn m (reg m .rdi) 32 N) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b5Offset)) (hf : Fr m s.data)
    (ho : WordAt s.data.dmem (loc m 24) (.ofBitVec (reg m .rdi)))
    (hr : reg s.data .r15 = loc m 32) {x y z : EW}
    (hx : EWAt s.data.dmem (loc m 32) x) (hy : EWAt s.data.dmem (loc m 64) y)
    (hz : EWAt s.data.dmem (loc m 88) z) : Eventually (step1 Host.exe) (Goal m (z + x * y)) s := by
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b6Offset)).toBitVec) hS frame_le
  refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) run_b5 hwf
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc, b5_next]) hpc hf.mid_match
    fun s1 hm hp1 ↦ ?_
  rw [Nat.add_assoc, b5_next] at hp1
  have hfoot := after_eq run_b5 ▸ b5_foot
  have hsp := rsp_call hm hfoot.2.1
  have hk := fun p h ↦ hm.kept hwf p (hf.kept p h)
  have h0 : reg s1.data .rdi = loc m 112 := hm.regs .rdi _ rfl
  have h1 : reg s1.data .rsi = loc m 32 := (hm.regs .rsi _ rfl).trans hr
  have h2 : reg s1.data .rdx = loc m 64 := hm.regs .rdx _ rfl
  have hpre : EWMulPre s1.data := by
    refine ⟨stackOk_callee hS hk hsp mul_le, ?_, ?_, ?_⟩
    all_goals first | rw [h0] | rw [h1] | rw [h2]
    all_goals exact ewArg (localIn hS hk hsp (by native_decide) (by native_decide) (by native_decide) mul_le)
  refine callLocal hmul hf hS mul_le (o := 112) (n := 24) (by native_decide) (by native_decide) hwf hf.mid_match
    hm hp1 hfoot hpre (fun _ ⟨_, hs, hv⟩ ↦ ⟨hv, h0 ▸ hs⟩) fun s2 hp2 hf2 ⟨hv, hs, _⟩ ↦ ?_
  rw [h0] at hs
  have kb (o n : Nat) (h8 : 8 ≤ o) (hle : o + n ≤ F + 8) :=
    blockKeep hm hwf (o := o) (n := n) hle (by
      intro w hw; have he : w = ⟨0, 0, 8, .retAddr⟩ := List.mem_singleton.mp hw
      subst w; exact ⟨rfl, .inl h8⟩)
  have kc (o n : Nat) (hle : o + n ≤ F + 8) (ha : 112 + 24 ≤ o ∨ o + n ≤ 112) :=
    localKeep hS hsp mul_le hs (o := o) (len := n) (by native_decide) (by native_decide) hle ha
  rw [h0, h1, h2, ewOf_of_ewAt (ewKeep hx (kb 32 24 (by native_decide) (by native_decide))),
    ewOf_of_ewAt (ewKeep hy (kb 64 24 (by native_decide) (by native_decide)))] at hv
  exact finish hp hS hout hp2 hf2
    (wordAt_congr ho fun i hi ↦ (kc 24 8 (by native_decide) (by native_decide) i hi).trans (kb 24 8 (by native_decide) (by native_decide) i hi))
    (ewKeep (ewKeep hz (kb 88 24 (by native_decide) (by native_decide))) (kc 88 24 (by native_decide) (by native_decide))) hv

private theorem square_call (hp : Placed code k) (hmul : MulSpec) (hsq : SqSpec) (hS : StackOk m N)
    (hin : WhirIn m (reg m .rsi) gluedBytes N) (hout : WhirIn m (reg m .rdi) 32 N)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b4Offset)) (hf : Fr m s.data)
    (ho : WordAt s.data.dmem (loc m 24) (.ofBitVec (reg m .rdi)))
    (hr : reg s.data .r14 = reg m .rsi) {a b l : EW} (hl : EWAt m.dmem (reg m .rsi) l)
    (ha : EWAt s.data.dmem (loc m 88) a) (hb : EWAt s.data.dmem (loc m 64) b) :
    Eventually (step1 Host.exe) (Goal m (a + l.square * b)) s := by
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b5Offset)).toBitVec) hS frame_le
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc, b4_next]) hpc hf.mid_match
    fun s1 hm hp1 ↦ ?_
  rw [Nat.add_assoc, b4_next] at hp1
  have hfoot := after_eq run_b4 ▸ b4_foot
  have hsp := rsp_call hm hfoot.2.1
  have hk := fun p h ↦ hm.kept hwf p (hf.kept p h)
  have h0 : reg s1.data .rdi = loc m 32 := hm.regs .rdi _ rfl
  have h1 : reg s1.data .rsi = reg m .rsi := (hm.regs .rsi _ rfl).trans hr
  have hlam : WhirIn m (reg m .rsi) 24 N := by
    simpa only [off, NativeRustcVm.addr_add_zero] using WhirIn.sub hin (o := 0) (n := 24) (by native_decide)
  have hpre : EWSquarePre s1.data := by
    refine ⟨stackOk_callee hS hk hsp sq_le, ?_, ?_⟩
    · rw [h0]; exact ewArg (localIn hS hk hsp (by native_decide) (by native_decide) (by native_decide) sq_le)
    · rw [h1]; exact ewArg (whirIn_callee hlam hS hk hsp sq_le)
  have hl1 : EWAt s1.data.dmem (reg m .rsi) l := ewKeep hl fun i hi ↦
    (NativeRustcVmX64.Whir.Leaf.get?_of_frame hm hwf rfl
      (fun w h ↦ have hw := hfoot.2.2 w h; ⟨hw.1, le_trans hw.2 (by native_decide)⟩) hS frame_le hlam.2 hlam.1.2 i hi).trans
      (hf.get?_arg hS hlam (by simp) i hi)
  refine callLocal hsq hf hS sq_le (o := 32) (n := 24) (by native_decide) (by native_decide) hwf hf.mid_match hm hp1
    hfoot hpre (fun _ ⟨_, hs, hv⟩ ↦ ⟨hv, h0 ▸ hs⟩) fun s2 hp2 hf2 ⟨hv, hs, hsv⟩ ↦ ?_
  rw [h0] at hs
  have kb (o n : Nat) (h8 : 8 ≤ o) (hle : o + n ≤ F + 8) :=
    blockKeep hm hwf (o := o) (n := n) hle (by
      intro w hw; have he : w = ⟨0, 0, 8, .retAddr⟩ := List.mem_singleton.mp hw
      subst w; exact ⟨rfl, .inl h8⟩)
  have kc (o n : Nat) (hle : o + n ≤ F + 8) (ha : 32 + 24 ≤ o ∨ o + n ≤ 32) :=
    localKeep hS hsp sq_le hs (o := o) (len := n) (by native_decide) (by native_decide) hle ha
  rw [h0, h1, ewOf_of_ewAt hl1] at hv
  exact final_mul hp hmul hS hout hp2 hf2
    (wordAt_congr ho fun i hi ↦ (kc 24 8 (by native_decide) (by native_decide) i hi).trans (kb 24 8 (by native_decide) (by native_decide) i hi))
    ((hsv.1 .r15 rfl).trans (hm.regs .r15 _ rfl)) hv
    (ewKeep (ewKeep hb (kb 64 24 (by native_decide) (by native_decide))) (kc 64 24 (by native_decide) (by native_decide)))
    (ewKeep (ewKeep ha (kb 88 24 (by native_decide) (by native_decide))) (kc 88 24 (by native_decide) (by native_decide)))

/-- The induced option is known to be present; scale both terms and combine them. -/
theorem scale (hp : Placed code k) (hmul : MulSpec) (hsq : SqSpec) (hS : StackOk m N)
    (hin : WhirIn m (reg m .rsi) gluedBytes N) (hout : WhirIn m (reg m .rdi) 32 N)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b2Offset)) (hf : Fr m s.data)
    (ho : WordAt s.data.dmem (loc m 24) (.ofBitVec (reg m .rdi)))
    (hr : reg s.data .r14 = reg m .rsi) {x y l : EW} (hl : EWAt m.dmem (reg m .rsi) l)
    (hx : EWAt s.data.dmem (loc m 136) x) (hy : OptEWAt s.data.dmem (loc m 32) (some y)) :
    Eventually (step1 Host.exe) (Goal m (l * x + l.square * y)) s := by
  let e := frameEnv m s.data F
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := 0) hS frame_le
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf (by intro l h; cases h)
    hpc hf.mid_match fun s1 hm1 hp1 ↦ ?_
  obtain ⟨htag, hy⟩ := hy
  have ht : (frameEnv m s.data F).load 0 32 4 = 1#64 := load4_of_tag (.inr rfl) htag
  simp only [PcOk, SBool.eval, eval_load, eval_lit, ht] at hp1
  change s1.pc = Host.addrOf (k + b2Offset + b2.length) at hp1
  rw [Nat.add_assoc, b2_next] at hp1
  have hd : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf rfl
  have hf1 := hf.of_block hf.mid_match hm1 hwf rfl (by native_decide)
  have hr1 : reg s1.data .r14 = reg m .rsi := (hm1.regs .r14 _ rfl).trans hr
  have hwf1 := hf1.wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b4Offset)).toBitVec) hS frame_le
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf1
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc, b3_next]) hp1 hf1.mid_match
    fun s2 hm hp2 ↦ ?_
  rw [Nat.add_assoc, b3_next] at hp2
  have hfoot := after_eq run_b3 ▸ b3_foot
  have hsp := rsp_call hm hfoot.2.1
  have hk := fun p h ↦ hm.kept hwf1 p (hf1.kept p h)
  have h0 : reg s2.data .rdi = loc m 88 := hm.regs .rdi _ rfl
  have h1 : reg s2.data .rsi = reg m .rsi := (hm.regs .rsi _ rfl).trans hr1
  have h2 : reg s2.data .rdx = loc m 136 := hm.regs .rdx _ rfl
  have hlam : WhirIn m (reg m .rsi) 24 N := by
    simpa only [off, NativeRustcVm.addr_add_zero] using WhirIn.sub hin (o := 0) (n := 24) (by native_decide)
  have hpre : EWMulPre s2.data := by
    refine ⟨stackOk_callee hS hk hsp mul_le, ?_, ?_, ?_⟩
    · rw [h0]; exact ewArg (localIn hS hk hsp (by native_decide) (by native_decide) (by native_decide) mul_le)
    · rw [h1]; exact ewArg (whirIn_callee hlam hS hk hsp mul_le)
    · rw [h2]; exact ewArg (localIn hS hk hsp (by native_decide) (by native_decide) (by native_decide) mul_le)
  have hl2 : EWAt s2.data.dmem (reg m .rsi) l := ewKeep hl fun i hi ↦
    (NativeRustcVmX64.Whir.Leaf.get?_of_frame hm hwf1 rfl
      (fun w h ↦ have hw := hfoot.2.2 w h; ⟨hw.1, le_trans hw.2 (by native_decide)⟩) hS frame_le hlam.2 hlam.1.2 i hi).trans
      (hf1.get?_arg hS hlam (by simp) i hi)
  have hcopy : EWAt s2.data.dmem (loc m 64) y := by
    obtain ⟨h0y, h1y, h2y⟩ := NativeRustcVm.ewAt_iff.mp hy
    have hl := fun {o w} (hw : WordAt s1.data.dmem (loc m o) w) ↦
      loadWord (show (frameEnv m s1.data F).regions[0]? = some (fb m, F + 8) from rfl) hw
    have h := ewAt_of_writes hm (r := 0) (o := 64) rfl (by native_decide)
      (u := .load 0 40 8) (v := .load 0 48 8) (w := .load 0 56 8)
      (by native_decide) (by native_decide) (by native_decide)
    have h0w : WordAt s1.data.dmem (loc m (32 + 8)) y.c0 := by
      rw [hd]; simpa only [loc, off, addr_add] using h0y
    have h1w : WordAt s1.data.dmem (loc m (32 + 8 + 8)) y.c1 := by
      rw [hd]; simpa only [loc, off, addr_add] using h1y
    have h2w : WordAt s1.data.dmem (loc m (32 + 8 + 16)) y.c2 := by
      rw [hd]; simpa only [loc, off, addr_add] using h2y
    change EWAt _ _ (NativeRustcVmX64.ewArg ((frameEnv m s1.data F).load 0 40 8)
      ((frameEnv m s1.data F).load 0 48 8) ((frameEnv m s1.data F).load 0 56 8)) at h
    rw [hl h0w, hl h1w, hl h2w] at h
    exact (by cases y; simpa [NativeRustcVmX64.ewArg] using h)
  have hx2 := ewKeep (d₀ := s1.data.dmem) (hd ▸ hx)
    (blockKeep hm hwf1 (o := 136) (n := 24) (by native_decide) (by native_decide))
  refine callLocal hmul hf1 hS mul_le (o := 88) (n := 24) (by native_decide) (by native_decide) hwf1 hf1.mid_match
    hm hp2 hfoot hpre (fun _ ⟨_, hs, hv⟩ ↦ ⟨hv, h0 ▸ hs⟩) fun s3 hp3 hf3 ⟨hv, hs, hsv⟩ ↦ ?_
  rw [h0] at hs
  rw [h0, h1, h2, ewOf_of_ewAt hl2, ewOf_of_ewAt hx2] at hv
  have ho2 := wordAt_congr (d' := s2.data.dmem) (hd ▸ ho)
    (blockKeep hm hwf1 (o := 24) (n := 8) (by native_decide) (by native_decide))
  exact square_call hp hmul hsq hS hin hout hp3 hf3
    (wordAt_congr ho2 (localKeep hS hsp mul_le hs (o := 24) (len := 8)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)))
    ((hsv.1 .r14 rfl).trans ((hm.regs .r14 _ rfl).trans hr1)) hl hv
    (ewKeep hcopy (localKeep hS hsp mul_le hs (o := 64) (len := 24)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)))

end
end NativeRustcVmX64.Whir.GluedEval
