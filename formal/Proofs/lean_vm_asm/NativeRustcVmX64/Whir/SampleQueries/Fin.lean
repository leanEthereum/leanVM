module

public import NativeRustcVmX64.Whir.SampleQueries.Steps
public import NativeRustcVmX64.Whir.SampleQueries.Exit

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Frame frameEnv)

public section

variable [Host] {k : Nat} {m : MachineData} {a : NativeRustcVm.Region} {s0 : TState}

private abbrev env (m d : MachineData) := frameEnv m d 144 []

theorem noWrites (h : SampleQueriesPre a s0 m) {d d' : MachineData} {S : SState}
    (hb : Body m d) (hwf : (frameEnv m d 144 []).WF) (hm : Match (frameEnv m d 144 []) S d')
    (hmid : Transcript.MidOk 144 8 slots S = true) (hmem : S.mem = []) : Body m d' ∧ d'.dmem = d.dmem :=
  ⟨hb.block (context h) hwf hm hmid slots_le (fun q hw ↦ by
    obtain ⟨w, hw, _⟩ := hw; rw [hmem] at hw; cases hw), hm.dmem_eq hwf hmem⟩

omit [Host] in
private theorem uinj {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) : u n = u m ↔ n = m := by
  constructor
  · intro h
    have hh := congrArg BitVec.toNat h
    change n % 2 ^ 64 = m % 2 ^ 64 at hh
    rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at hh
  · intro h; rw [h]

omit [Host] in
private theorem uinc (j : Nat) : u j + 1#64 = u (j + 1) := (BitVec.ofNat_add ..).symm

omit [Host] in
private theorem usub {r n : Nat} (hn : n ≤ r) : u r - u n = u (r - n) := by
  have he : u r = u (r - n) + u n := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hn]
  rw [he]
  bv_omega

/-- The nonzero-chunk latch restores the outer loop's registers and accounts for every
word appended by the inner loop; the fallthrough jumps to success at the fuel limit. -/
theorem advanceChunk (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    {st : MachineState} {j r : Nat} {s : TState} {qs : List UInt64}
    (hh : Inner m a j r s qs (nOf m r) st.data) (hj : j < count m) (hr : r ≠ 0)
    (htot : qs.length + r = count m) (hmodel : ModelAt m s0 j r s qs)
    (hpc : st.pc = Host.addrOf (k + b12Offset)) :
    Eventually (step1 Host.exe) (fun d ↦
      d.pc = (if j + 1 = count m then Labels.label label_14 else Labels.label label_4) ∧
      Outer m a s0 (j + 1) (r - nOf m r) (sq s).2
        (qs ++ (chunk (depth m) (sq s).1 (nOf m r)).toList) d.data) st := by
  have hc := hh.ch
  have hwf : (env m st.data).WF := (context h).wf0 hc.body.fr.kept
  have hjl : (env m st.data).load 0 16 8 = u j := Transcript.load_ofMachine rfl hc.locJ
  have hrl : (env m st.data).load 0 24 8 = u r := Transcript.load_ofMachine rfl hc.locRem
  have hpl : (env m st.data).load 0 32 8 = u (per m) := Transcript.load_ofMachine rfl hc.locPer
  have htl : (env m st.data).load 0 40 8 = transcript m := Transcript.load_ofMachine rfl hc.locT
  have hfl : (env m st.data).load 0 48 8 = u (count m) := Transcript.load_ofMachine rfl hc.locFuel
  have hnl : (env m st.data).load 0 56 8 = u (nOf m r) := Transcript.load_ofMachine rfl hh.locN
  have hcnt : count m ≤ 226 := count_le h
  have hn : nOf m r ≤ r := Nat.min_le_right ..
  let qs' := qs ++ (chunk (depth m) (sq s).1 (nOf m r)).toList
  have hlen : qs'.length = qs.length + nOf m r := by simp [qs', chunk_size]
  refine exec_at (Transcript.infix_of b12_in_code (by native_decide) hp) run_b12 hwf (fun _ hl ↦ nomatch hl)
    hpc hc.body.mid fun d hm hpc' ↦ ?_
  rw [← after_eq run_b12] at hm
  obtain ⟨hb, hd⟩ := noWrites h hc.body hwf hm (by native_decide) (by native_decide)
  have vrcx : reg d.data .rcx = u (r - nOf m r) := by
    have he := hm.regs .rcx (.bin .sub .W64 (.load 0 24 8) (.load 0 56 8)) (by native_decide)
    change reg d.data .rcx = (env m st.data).load 0 24 8 - (env m st.data).load 0 56 8 at he
    rw [he, hrl, hnl, usub hn]
  have vrax : reg d.data .rax = u (j + 1) := by
    have he := hm.regs .rax (.bin .add .W64 (.load 0 16 8) (.lit 1)) (by native_decide)
    change reg d.data .rax = (env m st.data).load 0 16 8 + 1#64 at he
    rw [he, hjl, uinc]
  have vr14 : reg d.data .r14 = u qs'.length := by
    have he := hm.regs .r14 (.bin .sub .W64 (.reg .r14) (.lit 1)) (by native_decide)
    change reg d.data .r14 = reg st.data .r14 - 1#64 at he
    rw [he, hh.index, ← uinc, hlen]
    bv_omega
  have hh' : Outer m a s0 (j + 1) (r - nOf m r) (sq s).2 qs' d.data := by
    refine ⟨hb, ⟨(hm.regs _ (.reg .rbx) (by native_decide)).trans hc.out,
      (hm.regs _ (.reg .r15) (by native_decide)).trans hc.dep,
      (hm.regs _ (.load 0 32 8) (by native_decide)).trans hpl,
      (hm.regs _ (.load 0 48 8) (by native_decide)).trans hfl,
      (hm.regs _ (.load 0 40 8) (by native_decide)).trans htl,
      hd.symm ▸ hc.locPer, hd.symm ▸ hc.locT, hd.symm ▸ hc.locFuel⟩,
      vrax, vrcx, vr14, by omega, by omega, hd.symm ▸ hc.ts, ?_, auxP_next hmodel hj hr⟩
    rw [hd]
    simpa only [chunk_take_all] using hh.buf
  change d.pc = (if !((env m st.data).load 0 16 8 + 1#64 == (env m st.data).load 0 48 8) then
    Labels.label label_4 else Host.addrOf (k + b12Offset + b12.length)) at hpc'
  rw [hjl, hfl, uinc] at hpc'
  have he := uinj (n := j + 1) (m := count m) (by omega) (by omega)
  by_cases hj' : j + 1 = count m
  · have hfall : d.pc = Host.addrOf (k + b13Offset) := by
      simpa only [hj', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false,
        Nat.add_assoc, b12_next] using hpc'
    have hwf' : (env m d.data).WF := (context h).wf0 hb.fr.kept
    refine exec_at (Transcript.infix_of b13_in_code (by native_decide) hp) run_b13 hwf' (fun _ hl ↦ nomatch hl)
      hfall hb.mid fun e hm' hpe ↦ .done _ ?_
    rw [← after_eq run_b13] at hm'
    obtain ⟨hbe, hde⟩ := noWrites h hb hwf' hm' (by native_decide) (by native_decide)
    have keep : ∀ t ∈ [Reg64.rbx, .r15, .rbp, .r12, .r13, .rax, .rcx, .r14], reg e.data t = reg d.data t :=
      fun t ht ↦ hm'.regs _ _ (kept_spec (by native_decide) ht)
    have hpe' : e.pc = Labels.label label_14 := hpe
    exact ⟨by simpa only [hj', ite_true] using hpe', ⟨hbe,
      ⟨(keep .rbx (by simp)).trans hh'.static.out, (keep .r15 (by simp)).trans hh'.static.dep,
        (keep .rbp (by simp)).trans hh'.static.regPer, (keep .r12 (by simp)).trans hh'.static.fuel,
        (keep .r13 (by simp)).trans hh'.static.ts, hde.symm ▸ hh'.static.locPer,
        hde.symm ▸ hh'.static.locT, hde.symm ▸ hh'.static.locFuel⟩,
      (keep .rax (by simp)).trans hh'.idx, (keep .rcx (by simp)).trans hh'.rem,
      (keep .r14 (by simp)).trans hh'.len, hh'.fuel, hh'.total, hde.symm ▸ hh'.ts,
      hde.symm ▸ hh'.buf, hh'.model⟩⟩
  · exact .done _ ⟨by simpa only [hj', ite_false, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq, he, hj', not_false_eq_true, ite_true] using hpc', hh'⟩

/-- The zero-chunk latch consumes the squeeze and one unit of fuel, but leaves the
query buffer and positional remainder unchanged. -/
theorem advanceEmpty (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    {st : MachineState} {j r : Nat} {s : TState} {qs : List UInt64}
    (hh : EmptyChunk m a j r s qs st.data) (hj : j < count m) (hr : r ≠ 0) (hz : per m = 0)
    (htot : qs.length + r = count m) (hmodel : ModelAt m s0 j r s qs)
    (hpc : st.pc = Labels.label label_10) :
    Eventually (step1 Host.exe) (fun d ↦
      d.pc = (if j + 1 = count m then Labels.label label_14 else Labels.label label_4) ∧
      Outer m a s0 (j + 1) r (sq s).2 qs d.data) st := by
  have hc := hh.challenge
  have hwf : (env m st.data).WF := (context h).wf0 hc.body.fr.kept
  have hjl : (env m st.data).load 0 16 8 = u j := Transcript.load_ofMachine rfl hc.locJ
  have hnl : (env m st.data).load 0 56 8 = 0#64 := Transcript.load_ofMachine rfl hh.n
  have hcnt : count m ≤ 226 := count_le h
  refine exec_at (Transcript.infix_of b15_in_code (by native_decide) hp) run_b15 hwf (fun _ hl ↦ nomatch hl)
    (hpc.trans (hp.label label_10_at)) hc.body.mid fun d hm hpc' ↦ .done _ ?_
  rw [← after_eq run_b15] at hm
  obtain ⟨hb, hd⟩ := noWrites h hc.body hwf hm (by native_decide) (by native_decide)
  have vrcx : reg d.data .rcx = u r := by
    have he := hm.regs .rcx (.bin .sub .W64 (.reg .rcx) (.load 0 56 8)) (by native_decide)
    change reg d.data .rcx = reg st.data .rcx - (env m st.data).load 0 56 8 at he
    rw [he, hnl, BitVec.sub_zero, hh.rem]
  have vrax : reg d.data .rax = u (j + 1) := by
    have he := hm.regs .rax (.bin .add .W64 (.load 0 16 8) (.lit 1)) (by native_decide)
    change reg d.data .rax = (env m st.data).load 0 16 8 + 1#64 at he
    rw [he, hjl, uinc]
  refine ⟨?_, ⟨hb, ⟨(hm.regs _ (.reg .rbx) (by native_decide)).trans hc.out,
      (hm.regs _ (.reg .r15) (by native_decide)).trans hc.dep,
      (hm.regs _ (.reg .rbp) (by native_decide)).trans hh.rbp,
      (hm.regs _ (.reg .r12) (by native_decide)).trans hh.r12,
      (hm.regs _ (.reg .r13) (by native_decide)).trans hh.r13,
      hd.symm ▸ hc.locPer, hd.symm ▸ hc.locT, hd.symm ▸ hc.locFuel⟩,
    vrax, vrcx, (hm.regs _ (.reg .r14) (by native_decide)).trans hh.r14, by omega, htot,
    hd.symm ▸ hc.ts, hd.symm ▸ hh.buf, ?_⟩⟩
  · change d.pc = (if !((env m st.data).load 0 16 8 + 1#64 == reg st.data .r12) then
      Labels.label label_4 else Host.addrOf (k + b15Offset + b15.length)) at hpc'
    have he := uinj (n := j + 1) (m := count m) (by omega) (by omega)
    have hlabel : Labels.label label_14 = Host.addrOf (k + b16Offset) := hp.label label_14_at
    rw [hjl, hh.r12, uinc, Nat.add_assoc, b15_next, ← hlabel] at hpc'
    by_cases hj' : j + 1 = count m
    · simpa only [hj', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] using hpc'
    · simpa only [hj', ite_false, Bool.not_eq_true', beq_eq_false_iff_ne,
        ne_eq, he, hj', not_false_eq_true, ite_true] using hpc'
  · unfold ModelAt at hmodel ⊢
    rw [hmodel, show count m - j = count m - (j + 1) + 1 by omega, auxP_big hz _ _ _ hr]

end

end NativeRustcVmX64.Whir.SampleQueries
