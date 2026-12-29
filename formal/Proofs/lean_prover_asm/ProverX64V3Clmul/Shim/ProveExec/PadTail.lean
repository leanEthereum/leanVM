module

public import ProverX64V3Clmul.Shim.ProveExec.PadLoop
public import ProverX64V3Clmul.Trace.Common
import ProverAsm.Runtime.LibcWitness.Pool
import ProverX64V3Clmul.Shim.Drop.Run
import ProverAsm.Heavy

/-!
# The pad tail of `cpu::prove_execution` with `TOPOLOGY` detected (x86-64)

`pad_tail`, from directive 1038: the code writes the slice's record in the frame, sets `IN_TASK`, tests `TOPOLOGY`, and counts the chunks. With no word, at most one
chunk, or one thread, the run comes to 1552 with the slice zero. With more than one chunk and two threads or more it comes to 1066, where the job goes to the pool:
that route ends here.

- `pad_task`, 1050 to 1057: `IN_TASK` is set, and `TOPOLOGY`'s `Once` word says detected.
- `pad_count`, 1057 to `PadEnd`: the number of chunks, and which way the run goes.

The state at 1038 is a hypothesis. That state has `TOPOLOGY` detected and `IN_TASK` clear. The call of `TOPOLOGY`'s setup (1464) is not here.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Shim.Drop (wf_of_list)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

@[expose] public section

/-- The registers that the code from 1050 to 1178 keeps. -/
abbrev cutRegs : List Reg64 := [.rsp, .rbp, .r12, .r13, .r14]

/-- **Where the code from 1057 goes**, for `n` words and `T` threads: the loop's entry, the pool's publication, or past the tail. -/
def PadEnd [Host] (k n T : Nat) (s : MachineState) : Prop :=
  (s.pc = Host.addrOf (k + 1178) ∧ 0 < n ∧ (n ≤ 65536 ∨ T = 1) ∧ (reg s.data .rbx).toNat = (n + 65535) / 65536) ∨
    (s.pc = Host.addrOf (k + 1066) ∧ 65536 < n ∧ 2 ≤ T ∧ (reg s.data .rbx).toNat = (n + 65535) / 65536) ∨
    (s.pc = Host.addrOf (k + 1552) ∧ n = 0)

end

public section

/-- `1050` to `1053`: the test of `IN_TASK` (region 1), at the address in the frame's word 128. -/
theorem blk1050 : Runs (sl peCode 1050 3) (init [2208, 1] [(.rsp, .ptr 0 0)] [] [] [(.load 0 128 8, 1, 0)]) fun S' x =>
    x = .cond (.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0))) ".LCpuProveExecution_238" ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rax = some (.load 0 128 8) ∧ Keeps [.rbp, .r12, .r13, .r14] S' := by
  decide +kernel

/-- `1053` to `1057`: `IN_TASK` (region 0) set, and the test of `TOPOLOGY`'s `Once` word (region 1). -/
theorem blk1053 : Runs (sl peCode 1053 4) (init [1, 20] [(.rax, .ptr 0 0)] [(topologyLabel, 1)]) fun S' x =>
    x = .cond (.not (.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0))) ".LCpuProveExecution_239" ∧
    S'.mem = [⟨0, 0, 1, .lit 1⟩] ∧ Keeps cutRegs S' := by
  decide +kernel

/-- `1057` to `1062`: the chunks' count, and the test for more than one. -/
theorem blk1057 : Runs (sl peCode 1057 5) (init []) fun S' x =>
    x = .cond (.cmp .ult .W64 (.reg .r14) (.lit 65537)) ".LCpuProveExecution_190" ∧ S'.mem = [] ∧ Keeps cutRegs S' ∧
    S'.reg .rbx = some (.bin .shr .W64 (.bin .add .W64 (.reg .r14) (.lit 65535)) (.lit 16)) := by
  decide +kernel

/-- `1062` to `1066`: the test for more than one thread, on `TOPOLOGY` (region 0). -/
theorem blk1062 : Runs (sl peCode 1062 4) (init [20] [] [(topologyLabel, 0)]) fun S' x =>
    x = .cond (.or (.cmp .ult .W64 (.bin .add .W64 (.load 0 8 8) (.load 0 0 8)) (.lit 1))
      (.cmp .eq .W64 (.bin .add .W64 (.load 0 8 8) (.load 0 0 8)) (.lit 1))) ".LCpuProveExecution_190" ∧
    S'.mem = [] ∧ Keeps (.rbx :: cutRegs) S' := by
  decide +kernel

/-- `1175` to `1178`: the test for no word. -/
theorem blk1175 : Runs (sl peCode 1175 3) (init []) fun S' x =>
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)) ".LCpuProveExecution_250" ∧
    S'.mem = [] ∧ Keeps (.rbx :: cutRegs) S' := by
  decide +kernel

theorem cut_code : peCode[1175]? = some (.label ".LCpuProveExecution_190") := by
  decide +kernel

theorem one_iff {a q : BitVec 64} : InRange a 1 q ↔ q = a := by
  unfold InRange
  constructor
  · intro h
    have h0 : q - a = 0#64 := BitVec.eq_of_toNat_eq (by rw [Nat.lt_one_iff.1 h]; rfl)
    rw [← BitVec.sub_add_cancel q a, h0, BitVec.zero_add]
  · rintro rfl
    rw [BitVec.sub_self]
    decide

theorem noWrap_one (a : BitVec 64) : NoWrap a 1 := by
  unfold NoWrap
  have := a.isLt
  omega

/-- `TOPOLOGY`'s first 20 bytes are data memory once it is detected. -/
theorem topo_map [Kraken.Labels] {T : Nat} {d : DataMem} (h : TopologyAt T d) : Mapped d (addrOf topologyLabel) 20 := fun i hi => by
  obtain ⟨_, _, h1, h2, h3, -⟩ := h
  have e : ∀ (o j : Nat), addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 j = addrOf topologyLabel + BitVec.ofNat 64 (o + j) := fun o j => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rcases Nat.lt_or_ge i 8 with h' | h'
  · exact h1.1 i h'
  rcases Nat.lt_or_ge i 16 with h'' | h''
  · have := h2.1 (i - 8) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e, show 8 + (i - 8) = i by omega] at this
  · have := h3.1 (i - 16) (by omega)
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e, show 16 + (i - 16) = i by omega] at this

/-- `TOPOLOGY` outlasts writes elsewhere. -/
theorem topo_same [Kraken.Labels] {T : Nat} {d d' : DataMem} {W : BitVec 64 → Prop} (h : TopologyAt T d) (hs : SameOutside d d' W)
    (hw : ∀ q, InRange (addrOf topologyLabel) 20 q → ¬ W q) : TopologyAt T d' := by
  have key : ∀ {o i : Nat}, o + i < 20 → d'.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o i} hoi => hs _ (hw _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Runtime.inRange_add (by decide) hoi))
  obtain ⟨p, e, t1, t2, t3, t4⟩ := h
  refine ⟨p, e, t1.of_agree fun i hi => ?_, t2.of_agree fun i hi => key (o := 8) (by omega), t3.of_agree fun i hi => key (o := 16) (by omega), t4⟩
  have := key (o := 0) (i := i) (by omega)
  rwa [BitVec.add_zero] at this

section
variable [Host] {rt : Runtime} {S n T k : Nat} {σ : RtState} {base it : BitVec 64} {st : MachineState}

/-- **1050 to 1057**, with `it` the address of `IN_TASK`, from the frame's word 128: `IN_TASK` is set, and nothing else is written. -/
theorem pad_task (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 1050)) (hF : FrameOk st.data)
    (hfr : Apart (rspOf st.data) 2208 it 1) (hap : Apart it 1 (addrOf topologyLabel) 20) (hnt : NoWrap (addrOf topologyLabel) 20)
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 128#64) 8 it.toNat) (h0 : ProverAsm.Runtime.WordAt st.data.dmem it 1 0)
    (hT : TopologyAt T st.data.dmem) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1057) ∧ (∀ r ∈ cutRegs, reg s.data r = reg st.data r) ∧ s.data.df = st.data.df ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (InRange it 1) ∧ ProverAsm.Runtime.WordAt s.data.dmem it 1 1) st := by
  have hm := topo_map hT
  obtain ⟨_, _, -, -, hv, -⟩ := hT
  obtain ⟨S1, x1, hx1, rfl, hm1, hsp1, hax1, hk1⟩ := blk1050
  have hwf1 := wf_fr2 hF h0.1 (noWrap_one it) hfr
  have hld : (Env.ofMachine st.data [(rspOf st.data, 2208), (it, 1)] (fun _ => 0) 0).load 0 128 8 = it :=
    (load_at (r := 0) rfl hw).trans (ofNat_toNat64 _)
  refine blkE hp hx1 (by decide) (by decide) nofun hwf1 (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨hld.trans (BitVec.add_zero _).symm, trivial⟩) hpc fun s1 M1 hpc1 => ?_
  have e0 : (Env.ofMachine st.data [(rspOf st.data, 2208), (it, 1)] (fun _ => 0) 0).load 1 0 1 = BitVec.ofNat 64 0 :=
    ProverX64V3Clmul.Trace.eval_load (by rw [Env.base_ofMachine st.data _ (fun _ => 0) 0 (r := 1) rfl, BitVec.add_zero]; exact h0)
  have hc1 : (SBool.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0))).eval (Env.ofMachine st.data [(rspOf st.data, 2208), (it, 1)] (fun _ => 0) 0) =
      false := by
    show (!CmpOp.apply .eq .W8 (Env.load _ 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [e0]
    decide
  simp only [PcOk, hc1, Bool.false_eq_true, ite_false] at hpc1
  have hd1 : s1.data.dmem = st.data.dmem := M1.dmem_eq hwf1 hm1
  have hr1 : ∀ r ∈ cutRegs, s1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (M1.regs _ _ hsp1).trans (BitVec.add_zero _)
    · exact M1.regs _ _ (hk1 r hr)
  have hrax : s1.data.regs.get64 .rax = it := (M1.regs _ _ hax1).trans hld
  -- the store and the test of `TOPOLOGY`
  obtain ⟨S2, x2, hx2, rfl, hm2, hk2⟩ := blk1053
  have hwf2 : (Env.ofMachine s1.data [(it, 1), (addrOf topologyLabel, 20)] (fun _ => 0) 0).WF :=
    wf_of_list (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by rw [hd1]; exact h0.1, noWrap_one it⟩
      · exact ⟨by rw [hd1]; exact hm, hnt⟩) (List.pairwise_pair.mpr hap)
  refine blkE hp hx2 (by decide) (by decide) nofun hwf2 (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrax.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨rfl, trivial⟩ trivial trivial) hpc1 fun s2 M2 hpc2 => ?_
  have e1 : (Env.ofMachine s1.data [(it, 1), (addrOf topologyLabel, 20)] (fun _ => 0) 0).load 1 16 4 = BitVec.ofNat 64 0 :=
    ProverX64V3Clmul.Trace.eval_load (by
      rw [Env.base_ofMachine s1.data _ (fun _ => 0) 0 (r := 1) rfl]; show ProverAsm.Runtime.WordAt s1.data.dmem _ _ _; rw [hd1]; exact hv)
  have hc2 : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0))).eval
      (Env.ofMachine s1.data [(it, 1), (addrOf topologyLabel, 20)] (fun _ => 0) 0) = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (Env.load _ 1 16 4) (Env.load _ 1 16 4)) (BitVec.ofNat 64 0)) = _
    rw [e1]
    decide
  simp only [PcOk, hc2, Bool.false_eq_true, ite_false] at hpc2
  refine .done _ ⟨hpc2, fun r hr => (M2.regs _ _ (hk2 r hr)).trans (hr1 r hr), M2.df.trans M1.df, fun q hq => M2.kept hwf2 q (by
    show (s1.data.dmem.get? q).isSome
    rw [hd1]
    exact hq), fun q hq => ?_, ?_⟩
  · refine (M2.get?_mem0 hwf2 fun ⟨w, hw', b, sz, hb, h1, h2⟩ => hq ?_).trans (by show s1.data.dmem.get? q = _; rw [hd1])
    rw [hm2, List.mem_singleton] at hw'
    subst hw'
    cases hb
    rw [Runtime.inRange_iff (noWrap_one it)]
    simp only [Nat.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · have := wordAt_of_write M2 (r := 0) (o := 0) (n := 1) (v := .lit 1) (x := 1) rfl (by decide) (by rw [hm2]; decide) rfl
    rwa [BitVec.add_zero] at this

/-- **From 1057 to an end**: nothing is written. -/
theorem pad_count (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 1057)) (h14 : (reg st.data .r14).toNat = n) (hn : 8 * n ≤ 2 ^ 64)
    (hT : TopologyAt T st.data.dmem) (hT' : T < 2 ^ 64) (hnt : NoWrap (addrOf topologyLabel) 20) :
    Eventually (step1 Host.exe) (fun s => s.data.dmem = st.data.dmem ∧ s.data.df = st.data.df ∧ (∀ r ∈ cutRegs, reg s.data r = reg st.data r) ∧
      PadEnd k n T s) st := by
  obtain ⟨S1, x1, hx1, rfl, hm1, hk1, hbx1⟩ := blk1057
  refine blkE hp hx1 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) hpc fun s1 M1 hpc1 => ?_
  have hd1 : s1.data.dmem = st.data.dmem := M1.dmem_eq (Env.wf_nil _ _ _) hm1
  have hr1 : ∀ r ∈ cutRegs, s1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => M1.regs _ _ (hk1 r hr)
  have e14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 n := by rw [← h14]; exact (ofNat_toNat64 _).symm
  have hbx : (reg s1.data .rbx).toNat = (n + 65535) / 65536 := by
    rw [show reg s1.data .rbx = _ from M1.regs _ _ hbx1]
    have hs : shiftCount .W64 (BitVec.ofNat 64 16) = 16 := rfl
    show (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 65535)) (BitVec.ofNat 64 16)).toNat = _
    rw [e14]
    simp only [BinOp.apply, low_W64, ext_W64, hs]
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hc1 : (SBool.cmp .ult .W64 (.reg .r14) (.lit 65537)).eval (Env.ofMachine st.data [] (fun _ => 0) 0) = decide (n < 65537) := by
    show CmpOp.apply .ult .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 65537) = _
    rw [e14]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, BitVec.ult, decide_eq_true_iff, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  simp only [PcOk, hc1] at hpc1
  -- at 1175: no word, or the inline loop
  have fin : ∀ {s : MachineState}, s.pc = Host.addrOf (k + 1175) → s.data.dmem = st.data.dmem → s.data.df = st.data.df →
      (∀ r ∈ cutRegs, s.data.regs.get64 r = st.data.regs.get64 r) → (reg s.data .rbx).toNat = (n + 65535) / 65536 → (n ≤ 65536 ∨ T = 1) →
      Eventually (step1 Host.exe) (fun s => s.data.dmem = st.data.dmem ∧ s.data.df = st.data.df ∧ (∀ r ∈ cutRegs, reg s.data r = reg st.data r) ∧
        PadEnd k n T s) s := fun {s} hpcs hd hdf hr hb hsm => by
    obtain ⟨S3, x3, hx3, rfl, hm3, hk3⟩ := blk1175
    refine blkE hp hx3 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) hpcs fun s3 M3 hpc3 => ?_
    have hd3 : s3.data.dmem = st.data.dmem := (M3.dmem_eq (Env.wf_nil _ _ _) hm3).trans hd
    have hr3 : ∀ r ∈ cutRegs, reg s3.data r = reg st.data r := fun r hr' => (M3.regs _ _ (hk3 r (List.mem_cons_of_mem _ hr'))).trans (hr r hr')
    have hc3 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval (Env.ofMachine s.data [] (fun _ => 0) 0) =
        decide (n = 0) := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (s.data.regs.get64 .r14) (s.data.regs.get64 .r14)) (BitVec.ofNat 64 0) = _
      rw [hr .r14 (by simp), e14]
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    simp only [PcOk, hc3] at hpc3
    refine .done _ ⟨hd3, M3.df.trans hdf, hr3, ?_⟩
    by_cases h0 : n = 0
    · simp only [h0, decide_true, ite_true] at hpc3
      exact .inr (.inr ⟨hpc3.trans (hp.label loop_code.2), h0⟩)
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hpc3
      refine .inl ⟨hpc3, Nat.pos_of_ne_zero h0, hsm, ?_⟩
      rw [show reg s3.data .rbx = _ from M3.regs _ _ (hk3 .rbx (by simp))]
      exact hb
  by_cases hsm : n < 65537
  · simp only [hsm, decide_true, ite_true] at hpc1
    exact fin (hpc1.trans (hp.label cut_code)) hd1 M1.df hr1 hbx (.inl (by omega))
  simp only [hsm, decide_false, Bool.false_eq_true, ite_false] at hpc1
  -- the threads
  have hmt := topo_map hT
  obtain ⟨perf, eff, t1, t2, -, rfl, hpos⟩ := hT
  obtain ⟨S2, x2, hx2, rfl, hm2, hk2⟩ := blk1062
  have hwf2 : (Env.ofMachine s1.data [(addrOf topologyLabel, 20)] (fun _ => 0) 0).WF :=
    wf_of_list (fun x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨by rw [hd1]; exact hmt, hnt⟩) (List.pairwise_singleton _ _)
  refine blkE hp hx2 (by decide) (by decide) nofun hwf2 (match_ofMachine ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial) hpc1 fun s2 M2 hpc2 => ?_
  have hd2 : s2.data.dmem = st.data.dmem := (M2.dmem_eq hwf2 hm2).trans hd1
  have hr2 : ∀ r ∈ cutRegs, s2.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
    (M2.regs _ _ (hk2 r (List.mem_cons_of_mem _ hr))).trans (hr1 r hr)
  have hb2 : (reg s2.data .rbx).toNat = (n + 65535) / 65536 := by
    rw [show reg s2.data .rbx = _ from M2.regs _ _ (hk2 .rbx (by simp))]
    exact hbx
  have l1 : (Env.ofMachine s1.data [(addrOf topologyLabel, 20)] (fun _ => 0) 0).load 0 0 8 = BitVec.ofNat 64 perf :=
    load_at (r := 0) (o := 0) rfl (by rw [hd1, BitVec.add_zero]; exact t1)
  have l2 : (Env.ofMachine s1.data [(addrOf topologyLabel, 20)] (fun _ => 0) 0).load 0 8 8 = BitVec.ofNat 64 eff :=
    load_at (r := 0) (o := 8) rfl (by rw [hd1]; exact t2)
  have hc2 : (SBool.or (.cmp .ult .W64 (.bin .add .W64 (.load 0 8 8) (.load 0 0 8)) (.lit 1))
      (.cmp .eq .W64 (.bin .add .W64 (.load 0 8 8) (.load 0 0 8)) (.lit 1))).eval
      (Env.ofMachine s1.data [(addrOf topologyLabel, 20)] (fun _ => 0) 0) = decide (perf + eff = 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (Env.load _ 0 8 8) (Env.load _ 0 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (Env.load _ 0 8 8) (Env.load _ 0 0 8)) (BitVec.ofNat 64 1)) = _
    rw [l1, l2]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, BitVec.ult, decide_eq_true_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  simp only [PcOk, hc2] at hpc2
  by_cases h1 : perf + eff = 1
  · simp only [h1, decide_true, ite_true] at hpc2
    exact fin (hpc2.trans (hp.label cut_code)) hd2 (M2.df.trans M1.df) hr2 hb2 (.inr h1)
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hpc2
    exact .done _ ⟨hd2, M2.df.trans M1.df, hr2, .inr (.inl ⟨hpc2, by omega, by omega, hb2⟩)⟩

/-- **The pad tail** from 1038, for the slice of `n` words at `base`, with `TOPOLOGY` detected at `T` threads and `IN_TASK` clear at `it`: the slice is zero at
1552, or more than one chunk and two threads or more, at 1066. -/
theorem pad_tail (hp : NativeRustcX64.Placed peCode k) (hspec : MemsetSpec S) (hpc : st.pc = Host.addrOf (k + 1038)) (hF : FrameOk st.data)
    (hO : FrameOff σ st.data) (hrt : RtPre rt (S + 8) σ st.data) (h16 : (rspOf st.data).toNat % 16 = 0) (hdf : st.data.df = false)
    (hbx : reg st.data .rbx = base) (h14 : (reg st.data .r14).toNat = n) (hmap : Mapped st.data.dmem base (8 * n)) (hnw : NoWrap base (8 * n))
    (hoff : ∀ q, InRange base (8 * n) q → ¬ scratchRet st.data (S + 8) q ∧ ¬ InRange (rspOf st.data) 2208 q ∧ ¬ σ.own q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange base (8 * n) (gotAddr l + BitVec.ofNat 64 i))
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 128#64) 8 it.toNat) (h0 : ProverAsm.Runtime.WordAt st.data.dmem it 1 0)
    (hit : ¬ σ.own it ∧ ¬ InRange (rspOf st.data) 2208 it ∧ ¬ InRange base (8 * n) it ∧ ¬ scratchRet st.data (S + 8) it ∧
      ¬ InRange (addrOf topologyLabel) 20 it) (hig : ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ it)
    (hT : TopologyAt T st.data.dmem) (hT' : T < 2 ^ 64) (hnt : NoWrap (addrOf topologyLabel) 20)
    (htf : ∀ q, InRange (addrOf topologyLabel) 20 q → ¬ InRange (rspOf st.data) 2208 q) :
    Eventually (step1 Host.exe) (fun s => rspOf s.data = rspOf st.data ∧ ProverAsm.Runtime.WordAt s.data.dmem it 1 1 ∧
      (s.pc = Host.addrOf (k + 1552) ∧ (n ≤ 65536 ∨ T = 1) ∧ RtPre rt (S + 8) σ s.data ∧ s.data.df = false ∧
          (∀ i < 8 * n, s.data.dmem.get? (base + BitVec.ofNat 64 i) = some 0) ∨
        s.pc = Host.addrOf (k + 1066) ∧ 65536 < n ∧ 2 ≤ T ∧ PadMem rt S σ base n s.data)) st := by
  have hfw := hF.2
  have h8n := hnw
  unfold NoWrap at hfw h8n
  have fw : ∀ {o c : Nat} {q : BitVec 64}, o + c ≤ 2208 → InRange (rspOf st.data + BitVec.ofNat 64 o) c q → InRange (rspOf st.data) 2208 q := fun {o c q} ho hq => by
    have eq : q = rspOf st.data + BitVec.ofNat 64 (o + (q - (rspOf st.data + BitVec.ofNat 64 o)).toNat) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc, BitVec.add_comm, BitVec.sub_add_cancel]
    unfold InRange at hq
    rw [eq]
    exact Runtime.inRange_add (by omega) (by omega)
  refine Eventually.bind (pad_frame hp hpc hF) fun s1 ⟨hpc1, hr1, h141, w1, w2, w3, _, w5, w6, hdf1, hk1, hs1⟩ => ?_
  have hsF : SameOutside st.data.dmem s1.data.dmem (InRange (rspOf st.data) 2208) := hs1.mono fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact fw (o := 240) (by decide) hq
    · exact fw (o := 320) (by decide) hq
    · exact fw (o := 1344) (by decide) hq
    · exact fw (o := 2192) (by decide) hq
  have hF1 : FrameOk s1.data := ⟨by rw [hr1]; exact fun i hi => hk1 _ (hF.1 i hi), by rw [hr1]; exact hF.2⟩
  have hw1 : ProverAsm.Runtime.WordAt s1.data.dmem (rspOf st.data + 128#64) 8 it.toNat := hw.of_agree fun i hi => hs1 _ fun hx => by
    have ea : ∀ {o : Nat}, o < 2208 → (rspOf st.data + BitVec.ofNat 64 o).toNat = (rspOf st.data).toNat + o := fun ho => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have R : ∀ {o c : Nat}, 136 ≤ o → o + c ≤ 2208 → 0 < c → ¬ InRange (rspOf st.data + BitVec.ofNat 64 o) c (rspOf st.data + BitVec.ofNat 64 (128 + i)) :=
      fun h1 h2 h3 h => by
        have h := (Runtime.inRange_iff (by rw [ea (by omega)]; omega)).1 h
        rw [ea (by omega), ea (by omega)] at h
        omega
    rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx | hx
    · exact R (o := 240) (by decide) (by decide) (by decide) hx
    · exact R (o := 320) (by decide) (by decide) (by decide) hx
    · exact R (o := 1344) (by decide) (by decide) (by decide) hx
    · exact R (o := 2192) (by decide) (by decide) (by decide) hx
  have h01 : ProverAsm.Runtime.WordAt s1.data.dmem it 1 0 := h0.of_agree fun i hi => hsF _ (by
    rw [Nat.lt_one_iff.1 hi, BitVec.add_zero]
    exact hit.2.1)
  have hT1 : TopologyAt T s1.data.dmem := topo_same hT hsF htf
  have hap1 : Apart (rspOf s1.data) 2208 it 1 := by
    have := Drop.apart_of_off (noWrap_one it) hF.2 (by decide) (by decide) fun i hi => by
      rw [Nat.lt_one_iff.1 hi, BitVec.add_zero]
      exact hit.2.1
    rw [hr1]
    unfold Apart at this ⊢
    omega
  have hap2 : Apart it 1 (addrOf topologyLabel) 20 := Drop.apart_of_off (noWrap_one it) hnt (by decide) (by decide) fun i hi => by
    rw [Nat.lt_one_iff.1 hi, BitVec.add_zero]
    exact hit.2.2.2.2
  refine Eventually.bind (pad_task hp hpc1 hF1 hap1 hap2 hnt (by rw [hr1]; exact hw1) h01 hT1) fun s2 ⟨hpc2, hg2, hdf2, hk2, hs2, hi2⟩ => ?_
  have hT2 : TopologyAt T s2.data.dmem := topo_same hT1 hs2 fun q hq hx => hit.2.2.2.2 (by rw [← one_iff.1 hx]; exact hq)
  have h142 : (reg s2.data .r14).toNat = n := by rw [hg2 .r14 (by simp), h141]; exact h14
  refine Eventually.bind (pad_count hp hpc2 h142 (by omega) hT2 hT' hnt) fun s3 ⟨hd3, hdf3, hg3, hend⟩ => ?_
  have hr3 : rspOf s3.data = rspOf st.data := (hg3 .rsp (by simp)).trans ((hg2 .rsp (by simp)).trans hr1)
  have hdf3' : s3.data.df = false := hdf3.trans (hdf2.trans (hdf1.trans hdf))
  have hk3 : Kept st.data.dmem s3.data.dmem := by rw [hd3]; exact fun q hq => hk2 q (hk1 q hq)
  have hs3 : SameOutside st.data.dmem s3.data.dmem fun q => InRange (rspOf st.data) 2208 q ∨ q = it := by
    rw [hd3]
    exact fun q hq => (hs2 q fun hx => hq (.inr (one_iff.1 hx))).trans (hsF q fun hx => hq (.inl hx))
  have hrt3 : RtPre rt (S + 8) σ s3.data := RtPre.of_same hrt hr3 hk3 hs3 (fun q hq => hq.elim (hO.own q) fun hq => by rw [hq]; exact hit.1)
    fun l hl i hi hq => hq.elim (hO.got l hl i hi) (hig l hl i hi)
  have hi3 : ProverAsm.Runtime.WordAt s3.data.dmem it 1 1 := by rw [hd3]; exact hi2
  -- the frame's words outlast the store to `IN_TASK`
  have W : ∀ {o v : Nat}, o + 8 ≤ 2208 → ProverAsm.Runtime.WordAt s1.data.dmem (rspOf st.data + BitVec.ofNat 64 o) 8 v →
      ProverAsm.Runtime.WordAt s3.data.dmem (rspOf s3.data + BitVec.ofNat 64 o) 8 v := fun {o v} ho h => by
    rw [hr3, hd3]
    refine h.of_agree fun i hi => hs2 _ fun hx => hit.2.1 ?_
    rw [← one_iff.1 hx, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Runtime.inRange_add (by omega) (by omega)
  have PM : (reg s3.data .rbx).toNat = (n + 65535) / 65536 → PadMem rt S σ base n s3.data := fun hb =>
    { pre := hrt3
      al := by rw [hr3]; exact h16
      df := hdf3'
      fr := by rw [hr3]; exact hF.2
      ptr := W (o := 1344) (by decide) (by rw [← hbx]; exact w1)
      chunk := W (o := 1352) (by decide) w2
      len := W (o := 1360) (by decide) (by rw [← h14]; exact w3)
      pair := by
        have := W (o := 2200) (by decide) w5
        rwa [← hr3] at this
      rbx := by rw [← hb]; exact (ofNat_toNat64 _).symm
      map := fun i hi => hk3 _ (hmap i hi)
      wrap := hnw
      off := fun q hq => by
        have := hoff q hq
        refine ⟨fun hx => this.1 ?_, by rw [hr3]; exact this.2.1, this.2.2⟩
        unfold scratchRet at hx ⊢
        rwa [hr3] at hx
      got := hgot }
  rcases hend with ⟨hpc3, h0', hsm, hb⟩ | ⟨hpc3, h1, h2, hb⟩ | ⟨hpc3, h0'⟩
  · have hO3 : FrameOff σ s3.data := ⟨by rw [hr3]; exact hO.own, by rw [hr3]; exact hO.got⟩
    have hF3 : FrameOk s3.data := ⟨by rw [hr3]; exact fun i hi => hk3 _ (hF.1 i hi), by rw [hr3]; exact hF.2⟩
    have w6' := W (o := 320) (by decide) w6
    rw [← hr3] at w6'
    refine (pad_inline hp hspec hpc3 hF3 hO3 (PM hb) h0' w6').mono fun s ⟨a1, a2, a3, _, a5, _, a7⟩ =>
      ⟨a2.trans hr3, hi3.of_agree fun i hi => a7 _ fun hx => ?_, .inl ⟨a1, hsm, a3.pre, a3.df, a5⟩⟩
    rw [Nat.lt_one_iff.1 hi, BitVec.add_zero] at hx
    rcases hx with ⟨j, hj, h⟩ | hx
    · exact hit.2.2.1 (by
        rw [h]
        unfold InRange
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj)
    · exact hit.2.2.2.1 (by unfold scratchRet at hx ⊢; rwa [hr3] at hx)
  · exact .done _ ⟨hr3, hi3, .inr ⟨hpc3, h1, h2, PM hb⟩⟩
  · exact .done _ ⟨hr3, hi3, .inl ⟨hpc3, .inl (by omega), hrt3, hdf3', fun i hi => by omega⟩⟩

end

end

#guard_axioms topo_same
#guard_axioms pad_task
#guard_axioms pad_count
#guard_axioms pad_tail

end ProverX64V3Clmul.Shim.ProveExec
