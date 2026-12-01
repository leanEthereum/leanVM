module

public import X86.Pilot.ReplayScTurnA

/-!
# `transcript::replay_sumcheck`: the challenges' option tested

From `P25`: with no vector, the rounds' counter to the head (`H (t + 1)`) or the return; with one, the capacity's test
(`P27`).
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.ReplayScWalks X86.Code.F.Transcript_replay_sumcheck_d20929a6
open X86.Model.Sponge

@[expose] public section

theorem v_test [Labels] (E : Env) (v : BitVec 64) (hv : E.regs .r14 = v) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval E = decide (v.toNat = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .r14) (E.regs .r14)) (BitVec.ofNat 64 0) = _
  rw [hv, andZ, eqN]
  rfl

theorem n_test [Labels] (E : Env) {n : Nat} (hn : 1 ≤ n) (hlt : n < 2 ^ 64) (h : E.regs .r15 = BitVec.ofNat 64 n) :
    (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0))).eval E = !decide (n - 1 = 0) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.regs .r15) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
  rw [h, subN hn, eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

theorem n_dec [Labels] (E : Env) {n : Nat} (hn : 1 ≤ n) (h : E.regs .r15 = BitVec.ofNat 64 n) :
    (Sym.bin .sub .W64 (.reg .r15) (.lit 1)).eval E = BitVec.ofNat 64 (n - 1) := by
  show BinOp.apply .sub .W64 (E.regs .r15) (BitVec.ofNat 64 1) = _
  rw [h, subN hn]

variable [AllocModel]

/-- With no vector the challenges are unobserved. -/
theorem Mem.v0 {m : MachineData} {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))} {d : DataMem}
    (h : Mem m s o chs d) (hv : vOf m = 0) (chs' : List (List (BitVec 64))) : Mem m s o chs' d :=
  ⟨h.ground, h.sp, h.pend, h.off, h.olt, h.fr, h.ko, h.vec, fun h' => absurd hv h'⟩

omit [AllocModel] in
theorem rnd_lt (m : MachineData) : rndOf m < 2 ^ 64 := (reg m .rdx).isLt

variable [XHostV]

/-- At the capacity's test: `P25` with a vector. -/
structure P27 (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  hv : vOf m ≠ 0
  lt : t < rndOf m
  ok : (runRS m (t + 1)).err = false
  r15 : reg st.data .r15 = BitVec.ofNat 64 (rndOf m - t)
  chs : (runRS m (t + 1)).chs = (runRS m t).chs ++ [[reg st.data .rax, reg st.data .rdx]]
  pt : Pt m (runRS m (t + 1)).s (runRS m (t + 1)).off (runRS m t).chs st

/-- **The option's test**. -/
theorem turnB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState}
    (hA : P25 k m t st) : Eventually stepX (fun st' => Ret m st' ∨ H k m (t + 1) st' ∨ P27 k m t st') st := by
  have hP := hA.pt
  obtain ⟨hwf, hm⟩ := E1_ok hpre hP 0
  obtain ⟨hBm, hBn⟩ := B_ok hpre hP.mem
  ok_split wA_ok with ssp s15 sks smem sax spop ssp1 smem1 ssp2 sks2 smem2
  have hn1 : 1 ≤ rndOf m - t := by have := hA.lt; omega
  have hnlt : rndOf m - t < 2 ^ 64 := by have := rnd_lt m; omega
  have hv := v_test (E1 m st.data 0) (vOf m) hP.r14
  have hn := n_test (E1 m st.data 0) hn1 hnlt hA.r15
  refine walk_then hp wA hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · -- to the head
    have h1 := hc'.1
    have h2 := hc'.2.1
    dsimp only at h1 h2
    rw [hn] at h1
    rw [hv] at h2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
    have hv0 : vOf m = 0 := BitVec.eq_of_toNat_eq h2
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem
    refine .inr (.inl ⟨hpc', by omega, hA.ok, ?_, ?_⟩)
    · rw [show reg st'.data .r15 = _ from reg_of hm' s15, n_dec _ hn1 hA.r15,
        show rndOf m - t - 1 = rndOf m - (t + 1) by omega]
    · exact ⟨(reg_all hm' sks (by simp)).trans hP.r12, (reg_all hm' sks (by simp)).trans hP.r13,
        (reg_all hm' sks (by simp)).trans hP.r14, (reg_of hm' ssp).trans (eval_ptr rfl 8),
        by rw [hd]; exact hP.words, hm'.df.trans hP.df, by rw [hd]; exact hP.mem.v0 hv0 _⟩
  · -- the return
    have h1 := hc'.1
    have h2 := hc'.2.1
    dsimp only at h1 h2
    rw [hn] at h1
    rw [hv] at h2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1 h2
    have hv0 : vOf m = 0 := BitVec.eq_of_toNat_eq h2
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem1
    have hR : rndOf m = t + 1 := by have := hA.lt; omega
    refine exitRet (R := [(B m, 72)]) rfl hBm hP.words hm' spop ssp1 hpc' ?_ ?_ (hm'.df.trans hP.df)
    · rw [hR, hA.ok]
      exact reg_of hm' sax
    · rw [hR, hd]; exact hP.mem.v0 hv0 _
  · -- a vector
    have h2 := hc'.1
    dsimp only at h2
    rw [hv] at h2
    simp only [decide_eq_false_iff_not] at h2
    have hv0 : vOf m ≠ 0 := fun h => h2 (by rw [h]; rfl)
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem2
    have hax : reg st'.data .rax = reg st.data .rax := reg_all hm' sks2 (by simp)
    have hdx : reg st'.data .rdx = reg st.data .rdx := reg_all hm' sks2 (by simp)
    exact ⟨hpc', hv0, hA.lt, hA.ok, (reg_all hm' sks2 (by simp)).trans hA.r15, by rw [hax, hdx]; exact hA.chs,
      (reg_all hm' sks2 (by simp)).trans hP.r12, (reg_all hm' sks2 (by simp)).trans hP.r13,
      (reg_all hm' sks2 (by simp)).trans hP.r14, (reg_of hm' ssp2).trans (eval_ptr rfl 8),
      by rw [hd]; exact hP.words, hm'.df.trans hP.df, by rw [hd]; exact hP.mem⟩

end

end X86.Pilot.ReplaySc
