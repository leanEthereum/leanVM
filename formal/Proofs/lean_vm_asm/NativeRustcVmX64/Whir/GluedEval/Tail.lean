module

public import NativeRustcVmX64.Whir.GluedEval.Frame

namespace NativeRustcVmX64.Whir.GluedEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GluedEval
open NativeVm.Model
open NativeRustcVm (EWAt WordAt)
open NativeRustcVm.Transcript (OptEWAt off)
open NativeRustcVmX64.Field (midS frameEnv)
open NativeRustcVmX64.Arrays (eval_load eval_xor wordAt_of_write ewAt_of_writes ewArg_xor wf_two
  apart_symm wordAt_congr ew_add_comm)
open NativeRustcVmX64.Whir.Leaf (out_one inAny_one apart_frame' frame_mono)

public section

abbrev Goal (m : MachineData) (x : EW) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
  OptEWAt st.data.dmem (reg m .rdi) (some x) ∧
  ChangesIn m st.data gluedEvalStack [⟨reg m .rdi, 32⟩] ∧ Saved m st.data

variable [Host] {k : Nat} {m : MachineData}

/-- Merge the two terms by XOR, set the `Some` tag, and restore the caller's frame. -/
theorem finish (hp : Placed code k) (hS : StackOk m N) (hout : WhirIn m (reg m .rdi) 32 N)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b6Offset)) (hf : Fr m st.data)
    (ho : WordAt st.data.dmem (loc m 24) (.ofBitVec (reg m .rdi)))
    {a b : EW} (ha : EWAt st.data.dmem (loc m 88) a) (hb : EWAt st.data.dmem (loc m 112) b) :
    Eventually (step1 Host.exe) (Goal m (a + b)) st := by
  let rs := [(fb m, F + 8), (reg m .rdi, 32)]
  let env := Env.ofMachine st.data rs
  have hwf : env.WF := wf_two (NativeRustcVmX64.Arrays.stackOk_mono hS frame_le) hf.kept
    (hf.readable hout.1) (apart_symm (apart_frame' hS frame_le hout.2))
  have he : env.load 0 24 8 = reg m .rdi := by
    rw [loadWord (show env.regions[0]? = some (fb m, F + 8) from rfl) ho]
  have hm : Match env outS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp, trivial⟩ trivial trivial
      ⟨by
        change env.load 0 24 8 = reg m .rdi + 0#64
        rw [BitVec.add_zero, he], trivial⟩
  refine exec_at (b6_in_code.trans hp.1 (by simp [b6])) run_b6 hwf (by intro l h; cases h)
    hpc hm fun s1 hm1 hp1 ↦ ?_
  have hpc1 : s1.pc = Host.addrOf (k + b8Offset) := by
    rw [show b8Offset = label_3Offset from rfl]
    simpa only [PcOk, hp.label label_3_at] using hp1
  obtain ⟨hregs, hw⟩ := after_eq run_b6 ▸ b6_foot
  have hslot (q : Nat × Reg64) (hq : q ∈ slots) (i : Nat) (hi : i < 8) :=
    not_inRange_frame hS frame_le hout.2 hout.1.2 (j := q.1 + i) (by have := (slots_ok q hq).2; omega)
  have hf1 : Frame m F N slots [⟨reg m .rdi, 32⟩] s1.data :=
    (frame_mono hf).of_write hm hm1 hwf rfl hregs (r := 1) rfl le_rfl hw
      (fun _ h ↦ .inl (inAny_one h)) (fun q hq i hi ↦ by rw [addr_add]; exact hslot q hq i hi)
  have hr : reg s1.data .rcx = reg m .rdi := (hm1.regs .rcx _ rfl).trans he
  have hval : EWAt s1.data.dmem (off (reg m .rdi) 8) (a + b) := by
    obtain ⟨a0, a1, a2⟩ := NativeRustcVm.ewAt_iff.mp ha
    obtain ⟨b0, b1, b2⟩ := NativeRustcVm.ewAt_iff.mp hb
    have hl := fun {o w} (hw : WordAt st.data.dmem (loc m o) w) ↦
      loadWord (show env.regions[0]? = some (fb m, F + 8) from rfl) hw
    have h := ewAt_of_writes hm1 (r := 1) (o := 8) (b := reg m .rdi) (sz := 32) rfl (by native_decide)
      (u := .bin .xor .W64 (.load 0 112 8) (.load 0 88 8))
      (v := .bin .xor .W64 (.load 0 120 8) (.load 0 96 8))
      (w := .bin .xor .W64 (.load 0 128 8) (.load 0 104 8))
      (by native_decide) (by native_decide) (by native_decide)
    rw [eval_xor, eval_xor, eval_xor, eval_load, eval_load, eval_load, eval_load, eval_load, eval_load,
      hl b0, hl a0,
      hl (show WordAt st.data.dmem (loc m (112 + 8)) b.c1 from by simpa only [loc, off, addr_add] using b1),
      hl (show WordAt st.data.dmem (loc m (88 + 8)) a.c1 from by simpa only [loc, off, addr_add] using a1),
      hl (show WordAt st.data.dmem (loc m (112 + 16)) b.c2 from by simpa only [loc, off, addr_add] using b2),
      hl (show WordAt st.data.dmem (loc m (88 + 16)) a.c2 from by simpa only [loc, off, addr_add] using a2),
      ewArg_xor] at h
    rw [ew_add_comm]
    have eta (v : EW) : NativeRustcVmX64.ewArg v.c0.toBitVec v.c1.toBitVec v.c2.toBitVec = v := by
      cases v; simp [NativeRustcVmX64.ewArg]
    rwa [eta, eta] at h
  have hsplit : b8a.IsInfixAt Host.prog (k + b8Offset) ∧
      b8b.IsInfixAt Host.prog (k + b8Offset + b8a.length) := by
    have h := b8_in_code.trans hp.1 (by simp [b8])
    rw [← List.take_append_drop 2 b8] at h
    exact h.append
  let e1 := Env.ofMachine s1.data [(reg m .rdi, 32)]
  have hrd := hf1.readable hout.1
  have hwf1 : e1.WF := Env.wf_of ⟨⟨hrd.1, hrd.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmT : Match e1 tagS s1.data := by
    change Match _ (init [32] [(.rcx, .ptr 0 0)]) _
    exact match_ofMachine ⟨rfl, trivial⟩
      ⟨by change reg s1.data .rcx = reg m .rdi + 0#64; rwa [BitVec.add_zero], trivial⟩
      trivial trivial trivial
  refine exec_at hsplit.1 run_b8a hwf1 (by intro l h; cases h) hpc1 hmT fun s2 hm2 hp2 ↦ ?_
  obtain ⟨hregs2, hw2⟩ := after_eq run_b8a ▸ b8a_foot
  have hf2 := hf1.of_write hmT hm2 hwf1 rfl hregs2 (r := 0) rfl le_rfl hw2
    (fun _ h ↦ .inl (inAny_one h)) (fun q hq i hi ↦ by rw [addr_add]; exact hslot q hq i hi)
  have htag : WordAt s2.data.dmem (reg m .rdi) 1 := by
    have h := wordAt_of_write hm2 (r := 0) (o := 0) (b := reg m .rdi) (sz := 32)
      rfl (by native_decide) (v := .reg .rax) (by native_decide)
    have heq : reg s1.data .rax = 1#64 := hm1.regs .rax _ rfl
    have hv : (Sym.reg .rax).eval e1 = 1#64 := heq
    rw [hv, NativeRustcVm.addr_add_zero] at h
    exact h
  have hval2 : EWAt s2.data.dmem (off (reg m .rdi) 8) (a + b) := ewKeep hval fun i hi ↦ by
    rw [addr_add]
    exact Match.keep hm2 hwf1 (r := 0) rfl (by decide : 8 + 24 ≤ 32)
      (by native_decide) i hi
  have hwf2 := hf2.wf (vars := fun _ ↦ 0) (ret := 0) hS frame_le
  refine exec_at hsplit.2 run_b8b hwf2 (by intro l h; cases h) hp2 hf2.mid_match fun s3 hm3 hp3 ↦ .done _ ?_
  obtain ⟨hp', hsp, hd, hsv⟩ := hf2.done hS frame_le (out_one hout) hm3 hp3
    (after_eq run_b8b ▸ b8b_restores).1 (after_eq run_b8b ▸ b8b_restores).2
  exact ⟨hp', hsp, hd ▸ ⟨htag, hval2⟩, fun p hp ↦ hd ▸ hf2.same p hp, hsv⟩

end
end NativeRustcVmX64.Whir.GluedEval
