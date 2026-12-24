module

public import ProverX64V3Clmul.Ntt.Replicate.Step

/-!
# `replicate`'s task loop: a task, from the head to the head

- `skip_then`: a skipped task (`in_place`, replica 0) leaves memory as it was (`memInv_skip`);
- `task_step`: from task `t`'s head, the tests, the `div` (`step_div`, 32-bit when `t` and `replicas`
  are below `2^32`, else 64-bit), then the copy (`copy_then`) or the skip, to `.L…_9`;
- `tail_then`: `b4`, the next task's head, or the epilogue after the last (`Fin`).
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0 ProverAsm.Runtime

namespace Run

@[expose] public section

/-- **After the tasks**, at the epilogue: RSP the frame's offset 8, the pushed registers in the
frame, memory as after `[lo, hi)`, the direction flag clear. -/
structure Fin [Kraken.Labels] (R : Run) (d : MachineData) : Prop where
  rsp : reg d .rsp = R.F + 8#64
  pushed : ∀ q ∈ pushedSlots, KeccakF.WordAt d.dmem (R.F + BitVec.ofNat 64 q.1) (reg R.m0 q.2)
  mem : R.MemInv R.hi d.dmem
  df : d.df = false

end

variable {R : Run}

public section

/-- **A skipped task** writes nothing. -/
theorem memInv_skip [Kraken.Labels] {t : Nat} {d : DataMem} (hmem : R.MemInv t d) (hs : R.c.Skip t) :
    R.MemInv (t + 1) d := by
  refine ⟨fun t' h1 h2 hns ↦ ?_, fun a ha ↦ hmem.same a fun hin ↦ ha ?_, hmem.kept⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
    · exact hmem.copies t' h1 h2 hns
    · exact absurd hs hns
  · rcases hin with ⟨t', h1, h2, hc⟩ | hin
    · exact .inl ⟨t', h1, Nat.lt_succ_of_lt h2, hc⟩
    · exact .inr hin

variable [Host] (h : R.Pre) {k : Nat} (hp : Placed code k)
include h hp

omit hp in
/-- The loop's registers of a state that keeps `headS`'s. -/
theorem loop_reg {t : Nat} {d0 : MachineData} (hd : R.Head t d0) {S : SState} {d : MachineData}
    (hm : Match (R.env k t d0) S d) (hk : keepsLoop S = true) {r : Reg64} (hr : r ∈ loopRegs) :
    reg d r = reg d0 r := by
  simp only [keepsLoop, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨v, hv⟩ : ∃ v, headS.reg r = some v := by
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  exact (hm.regs r v ((hk.1 r hr).trans hv)).trans ((match_headS h hd).regs r v hv).symm

omit hp in
/-- **A skipped task**, at `.L…_9`. -/
theorem skip_then {t : Nat} {d0 : MachineData} (hd : R.Head t d0) (hsk : R.c.Skip t) {S : SState}
    (hk : keepsLoop S = true) {st : MachineState} (hm : Match (R.env k t d0) S st.data) :
    R.Next t st.data := by
  have hwf := wf_env (k := k) h (Nat.le_of_lt hd.lt_hi) hd.mem
  have hmem : st.data.dmem = d0.dmem := hm.dmem_eq_ro hwf (by
    simp only [keepsLoop, Bool.and_eq_true, beq_iff_eq] at hk
    exact hk.2)
  have hr : ∀ r ∈ loopRegs, reg st.data r = reg d0 r := fun r hr ↦ loop_reg h hd hm hk hr
  refine ⟨hd.lo_le, hd.lt_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, memInv_skip ?_ hsk, hm.df.trans hd.df⟩
  · rw [hr .r14 (by simp [loopRegs])]; exact hd.r14
  · rw [hr .rbx (by simp [loopRegs])]; exact hd.rbx
  · rw [hr .r15 (by simp [loopRegs])]; exact hd.r15
  · rw [hr .r12 (by simp [loopRegs])]; exact hd.r12
  · rw [hr .r13 (by simp [loopRegs])]; exact hd.r13
  · rw [hr .rbp (by simp [loopRegs])]; exact hd.rbp
  · rw [hr .rsp (by simp [loopRegs])]; exact hd.rsp
  · rw [hmem]; exact hd.pushed
  · rw [hmem]; exact hd.mem

/-- **From the `div` on**: the remainder's test, then the copy (`copy_then`) or the skip, to `.L…_9`. -/
theorem after_div (hmc : MemcpySpec R.S) {t : Nat} {d0 : MachineData} (hd : R.Head t d0) {j : Nat}
    {pn pz ps : List (List Directive × Option Label)} {S0 : SState}
    {Sn Sz Ss Cn Cz : SState} {xn xz xs yn yz : Exit} {Ln : List (SBool × Bool)}
    (hn : pathPart pn S0 = some (Sn, xn)) (hxn : xn = .cond (condsB Ln) "")
    (hLn : ¬t % R.c.replicas = 0 → ∀ q ∈ Ln, q.1.eval (R.env k t d0) = q.2)
    (hz : pathPart pz S0 = some (Sz, xz)) (hs : pathPart ps S0 = some (Ss, xs))
    (hxz : xz = .cond (condsB [(remC, true), (inPlaceC, false)]) "" ∨
      xz = .cond (condsB [(.not remC, false), (inPlaceC, false)]) "")
    (hxs : xs = .cond (condsB [(remC, true), (inPlaceC, true)]) "" ∨
      xs = .cond (condsB [(.not remC, false), (inPlaceC, true)]) "")
    (hpn : (pathAt code pn j).map Prod.snd = some b3Offset) (hpz : (pathAt code pz j).map Prod.snd = some b3Offset)
    (hps : (pathAt code ps j).map Prod.snd = some b4Offset)
    (hcopyN : exec b3 Sn = some (Cn, yn)) (hokN : copyOk Cn yn = true)
    (hcopyZ : exec b3 Sz = some (Cz, yz)) (hokZ : copyOk Cz yz = true) (hkS : keepsLoop Ss = true)
    {st : MachineState} (hm : Match (R.env k t d0) S0 st.data) (hpc : st.pc = Host.addrOf (k + j)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b4Offset) ∧ R.Next t st'.data) st := by
  have hwf := wf_env (k := k) h (Nat.le_of_lt hd.lt_hi) hd.mem
  have hrem := remC_eval (k := k) (t := t) (d := d0) h
  have hin := inPlaceC_eval (k := k) h hd
  have hnot : (SBool.not remC).eval (R.env k t d0) = !decide (t % R.c.replicas = 0) := by
    simp only [SBool.eval, hrem]
  by_cases h0 : t % R.c.replicas = 0
  · by_cases hip : R.c.inPlace = true
    · -- Skipped.
      have hL : ∀ L ∈ [[(remC, true), (inPlaceC, true)], [(.not remC, false), (inPlaceC, true)]],
          ∀ q ∈ L, q.1.eval (R.env k t d0) = q.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro L (rfl | rfl) q hq <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
          rcases hq with rfl | rfl <;> simp [hrem, hnot, hin, h0, hip]
      rcases hxs with hxs | hxs <;>
      · refine part_then hp hwf hs hxs (hL _ (by simp)) hps hm hpc fun st1 hm1 hpc1 ↦ .done _ ⟨hpc1, ?_⟩
        exact skip_then h hd ⟨hip, h0⟩ hkS hm1
    · have hns : ¬R.c.Skip t := fun hsk ↦ hip hsk.1
      have hL : ∀ L ∈ [[(remC, true), (inPlaceC, false)], [(.not remC, false), (inPlaceC, false)]],
          ∀ q ∈ L, q.1.eval (R.env k t d0) = q.2 := by
        simp only [Bool.not_eq_true] at hip
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro L (rfl | rfl) q hq <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
          rcases hq with rfl | rfl <;> simp [hrem, hnot, hin, h0, hip]
      rcases hxz with hxz | hxz <;>
      · exact part_then hp hwf hz hxz (hL _ (by simp)) hpz hm hpc fun st1 hm1 hpc1 ↦
          copy_then h hp hmc hd hns hcopyZ hokZ hm1 hpc1
  · have hns : ¬R.c.Skip t := fun hsk ↦ h0 hsk.2
    exact part_then hp hwf hn hxn (hLn h0) hpn hm hpc fun st1 hm1 hpc1 ↦
      copy_then h hp hmc hd hns hcopyN hokN hm1 hpc1

omit [Host] h hp in
theorem slice_b7 : slice b7 2 1 = [divDir .W64 .rcx] := by decide
omit [Host] h hp in
theorem slice_b10 : slice b10 3 1 = [divDir .W32 .rcx] := by decide

/-- **A task**: from its head (`.L…_2`) to `.L…_9`, its copy done or skipped. -/
theorem task_step (hmc : MemcpySpec R.S) {t : Nat} {st : MachineState} (hd : R.Head t st.data)
    (hpc : st.pc = Host.addrOf (k + b5Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b4Offset) ∧ R.Next t st'.data) st := by
  have hwf := wf_env (k := k) h (Nat.le_of_lt hd.lt_hi) hd.mem
  have hm0 := match_headS (k := k) h hd
  have hrep := load_rep (k := k) h hd
  have hR := replicas_pos h
  have hRl := rep_lt h
  have htl := t_lt hd
  have hz := zeroC_eval (k := k) h hd
  have hsm := smallC_eval (k := k) h hd
  have hrem := remC_eval (k := k) (t := t) (d := st.data) h
  by_cases hs : t < 2 ^ 32 ∧ R.c.replicas < 2 ^ 32
  · -- The 32-bit `div`.
    have hok := pre32_ok
    simp only [preOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hrax, hrdx⟩, hrcx⟩, -⟩ := hok
    refine part_then hp hwf pre32.run pre32_exit (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl)
      · exact hz
      · rw [hsm]; exact decide_eq_true hs) paths_at.2.2.2.1 hm0 hpc fun ⟨m1, pc1⟩ hm1 hpc1 ↦ ?_
    simp only at hpc1 hm1
    subst hpc1
    have hk1 : [divDir .W32 .rcx].IsInfixAt Host.prog (k + (b10Offset + 3)) := by
      have := (b10_in_code.trans hp.1 (List.cons_ne_nil _ _)).slice' 3 1 (by decide)
      rwa [slice_b10, Nat.add_assoc] at this
    have hcx : m1.regs.get64 .rcx = BitVec.ofNat 64 R.c.replicas := (hm1.regs .rcx _ hrcx).trans hrep
    have hax : m1.regs.get64 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 t) :=
      (hm1.regs .rax _ hrax).trans (by simp only [Sym.eval]; rw [show (R.env k t st.data).regs .r14 = _ from hd.r14])
    obtain ⟨hq, hr⟩ := div32 (k := k) (d := st.data) hs.1 hs.2
    refine Eventually.bind (step_div (Or.inl rfl) hk1 hm1 (by rw [hm1.regs .rdx _ hrdx]; rfl) (by
        rw [hcx]
        intro h0
        have := congrArg BitVec.toNat h0
        simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
        change R.c.replicas % 2 ^ 64 % 2 ^ 32 = 0 at this
        omega)
      (by rw [hax, hcx, hq]) (by rw [hax, hcx, hr])) fun s2 hs2 ↦ ?_
    obtain ⟨hp2, hm2⟩ := hs2
    exact after_div h hp hmc hd p32n.run p32n_exit
      (fun h0 q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; simp [SBool.eval, hrem, h0])
      p32z.run p32s.run (.inr p32z_exit) (.inr p32s_exit) paths_at.2.2.2.2.2.2.2.1 paths_at.2.2.2.2.2.2.2.2.1
      paths_at.2.2.2.2.2.2.2.2.2 copy32n.run copy_ok.2.2.1 copy32z.run copy_ok.2.2.2
      to_skip_ok.2 hm2 (by rw [hp2]; congr 1)
  · -- The 64-bit `div`.
    have hok := pre64_ok
    simp only [preOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hrax, hrdx⟩, hrcx⟩, -⟩ := hok
    refine part_then hp hwf pre64.run pre64_exit (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl)
      · exact hz
      · rw [hsm]; exact decide_eq_false hs) paths_at.2.2.1 hm0 hpc fun ⟨m1, pc1⟩ hm1 hpc1 ↦ ?_
    simp only at hpc1 hm1
    subst hpc1
    have hk1 : [divDir .W64 .rcx].IsInfixAt Host.prog (k + (b7Offset + 2)) := by
      have := (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)).slice' 2 1 (by decide)
      rwa [slice_b7, Nat.add_assoc] at this
    have hcx : m1.regs.get64 .rcx = BitVec.ofNat 64 R.c.replicas := (hm1.regs .rcx _ hrcx).trans hrep
    have hax : m1.regs.get64 .rax = BitVec.ofNat 64 t := (hm1.regs .rax _ hrax).trans hd.r14
    obtain ⟨hq, hr⟩ := div64 (k := k) h hd
    refine Eventually.bind (step_div (Or.inr rfl) hk1 hm1 (by rw [hm1.regs .rdx _ hrdx]; rfl) (by
        rw [hcx]
        intro h0
        have := congrArg BitVec.toNat h0
        simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
        change R.c.replicas % 2 ^ 64 % 2 ^ 64 = 0 at this
        omega)
      (by rw [hax, hcx, hq]) (by rw [hax, hcx, hr])) fun s2 hs2 ↦ ?_
    obtain ⟨hp2, hm2⟩ := hs2
    exact after_div h hp hmc hd p64n.run p64n_exit
      (fun h0 q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; simp [hrem, h0])
      p64z.run p64s.run (.inl p64z_exit)
      (.inl p64s_exit) paths_at.2.2.2.2.1 paths_at.2.2.2.2.2.1 paths_at.2.2.2.2.2.2.1 copy64n.run copy_ok.1
      copy64z.run copy_ok.2.1 to_skip_ok.1 hm2 (by rw [hp2]; congr 1)

end

end Run

end ProverX64V3Clmul.Ntt.Replicate
