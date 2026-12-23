module

public import NativeRustcVmX64.Whir.InducedWeight.Inv

namespace NativeRustcVmX64.Whir.InducedWeight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.InducedWeight NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (EWAt WordAt)
open NativeRustcVm.Transcript (OptEWAt off)
open NativeRustcVmX64.Field (midS frameEnv)
open NativeRustcVmX64.Arrays (stackOk_mono wf_two apart_symm ewAt_of_writes wordAt_of_write)
open NativeRustcVmX64.Whir.Leaf (apart_frame' frame_mono inAny_one out_one)

public section

variable [Host] {k : Nat} {m : MachineData}

/-- Write the three limbs, then the option tag, before restoring the saved registers. -/
theorem finish (hp : Placed code k) (hm : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b19Offset)) (hf : Fr m st.data)
    (ho : WordAt st.data.dmem (loc m 64) (.ofBitVec (reg m .rdi)))
    (hr13 : reg st.data .r13 = (acc m (qs m).size).1.c0.toBitVec)
    (hr12 : reg st.data .r12 = (acc m (qs m).size).1.c1.toBitVec)
    (hrbx : reg st.data .rbx = (acc m (qs m).size).1.c2.toBitVec) :
    Eventually (step1 Host.exe) (Goal m) st := by
  obtain ⟨⟨hS, _, _, _, _, hout, _, _⟩, hmu⟩ := hm
  let env := Env.ofMachine st.data [(fb m, F + 8), (reg m .rdi, 32)]
  have hwf : env.WF := wf_two (stackOk_mono hS frame_le) hf.kept (hf.readable hout.1)
    (apart_symm (apart_frame' hS frame_le hout.2))
  have he : env.load 0 64 8 = reg m .rdi := by
    rw [loadWord (show env.regions[0]? = some (fb m, F + 8) from rfl) ho]
  have hm0 : Match env outS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp, trivial⟩ trivial trivial
      ⟨by change env.load 0 64 8 = reg m .rdi + 0#64; rw [BitVec.add_zero, he], trivial⟩
  refine exec_at (b19_in_code.trans hp.1 (by simp [b19])) run_b19 hwf (by intro l h; cases h)
    hpc hm0 fun s1 hm1 hp1 ↦ ?_
  rw [Nat.add_assoc, b19_next] at hp1
  have hslot (q : Nat × Reg64) (hq : q ∈ slots) (i : Nat) (hi : i < 8) :=
    not_inRange_frame hS frame_le hout.2 hout.1.2 (j := q.1 + i) (by have := (slots_ok q hq).2; omega)
  have hf1 : Frame m F N slots [⟨reg m .rdi, 32⟩] s1.data :=
    (frame_mono hf).of_write hm0 hm1 hwf rfl (by native_decide) (r := 1) rfl (by native_decide)
      (by native_decide) (fun _ h ↦ .inl (inAny_one h))
      (fun q hq i hi ↦ by rw [addr_add]; exact hslot q hq i hi)
  have hr : reg s1.data .r14 = reg m .rdi := (hm1.regs .r14 _ rfl).trans he
  have hVal : EWAt s1.data.dmem (off (reg m .rdi) 8) (acc m (qs m).size).1 := by
    have h := ewAt_of_writes hm1 (r := 1) (o := 8) (b := reg m .rdi) (sz := 32) rfl (by native_decide)
      (u := .reg .r13) (v := .reg .r12) (w := .reg .rbx)
      (by native_decide) (by native_decide) (by native_decide)
    change EWAt _ _ (NativeRustcVmX64.ewArg (reg st.data .r13) (reg st.data .r12) (reg st.data .rbx)) at h
    rw [hr13, hr12, hrbx] at h
    generalize (acc m (qs m).size).1 = a at h ⊢
    cases a; simpa [NativeRustcVmX64.ewArg] using h
  have hsplit : (b20.take 2).IsInfixAt Host.prog (k + b20Offset) ∧
      (b20.drop 2).IsInfixAt Host.prog (k + b20Offset + (b20.take 2).length) := by
    have h := b20_in_code.trans hp.1 (by simp [b20])
    rw [← List.take_append_drop 2 b20] at h
    exact h.append
  let e1 := Env.ofMachine s1.data [(reg m .rdi, 32)]
  have hrd := hf1.readable hout.1
  have hwf1 : e1.WF := Env.wf_of ⟨⟨hrd.1, hrd.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmT : Match e1 tagS s1.data := by
    change Match _ (init [32] [(.r14, .ptr 0 0)]) _
    exact match_ofMachine ⟨rfl, trivial⟩
      ⟨by change reg s1.data .r14 = reg m .rdi + 0#64; rwa [BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_at hsplit.1 run_b20a hwf1 (by intro l h; cases h) hp1 hmT fun s2 hm2 hp2 ↦ ?_
  have hf2 := hf1.of_write hmT hm2 hwf1 rfl (by native_decide) (r := 0) rfl (by native_decide)
    (by native_decide) (fun _ h ↦ .inl (inAny_one h))
    (fun q hq i hi ↦ by rw [addr_add]; exact hslot q hq i hi)
  have htag : WordAt s2.data.dmem (reg m .rdi) 1 := by
    have h := wordAt_of_write hm2 (r := 0) (o := 0) (b := reg m .rdi) (sz := 32)
      rfl (by native_decide) (v := .reg .rax) (by native_decide)
    have heq : (Sym.reg .rax).eval e1 = 1#64 := hm1.regs .rax _ rfl
    rw [heq, NativeRustcVm.addr_add_zero] at h
    exact h
  have hVal2 : EWAt s2.data.dmem (off (reg m .rdi) 8) (acc m (qs m).size).1 := by
    intro i hi
    rw [addr_add, Match.keep hm2 hwf1 (r := 0) rfl (by decide : 8 + 24 ≤ 32)
      (by native_decide) i (by simpa only [NativeRustcVm.length_ewBytes] using hi), ← addr_add]
    exact hVal i hi
  have hwf2 := hf2.wf (vars := fun _ ↦ 0) (ret := 0) hS frame_le
  refine exec_at hsplit.2 run_b20b hwf2 (by intro l h; cases h) hp2 hf2.mid_match fun s3 hm3 hp3 ↦ .done _ ?_
  obtain ⟨hp', hsp, hd, hsv⟩ := hf2.done hS frame_le (out_one hout) hm3 hp3
    (by native_decide) rfl
  refine ⟨hp', hsp, ?_, fun p hp ↦ hd ▸ hf2.same p hp, hsv⟩
  rw [ite_eq_left hmu, inducedWeight_eq, hd]
  exact ⟨htag, hVal2⟩

end
end NativeRustcVmX64.Whir.InducedWeight
