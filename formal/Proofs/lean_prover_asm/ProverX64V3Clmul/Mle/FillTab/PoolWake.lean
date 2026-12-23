module

public import ProverX64V3Clmul.Mle.FillTab.PoolLock
public meta import ProverX64V3Clmul.Mle.FillTab.Exec

/-!
# `fill_eq_table`'s pool path: the wake loop (x86-64)

From the wake loop's setup (directive 298, `AtLock`): R13 the workers' array, RBP `syscall`'s
address, RBX `0`, R15 `24 (T - 1)` (`wWake0`), then the generic wake loop (`WakeLoop.wake_loop`
with `fillWake`) to `drain`'s call (directive 199, `AtWoken`). Memory changes only at the started
workers' parker words and the futex wake's stack, so `PubMem` holds on (`PubMem.of_same`).
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCode WCtx WHead WDone wakeSt wake_loop)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

section
variable [Host]

/-- **At `drain`'s call** (directive 199): RSP `F`, R14 the `Pool`, R12 `CLOSED`; memory
`PubMem`. -/
structure AtWoken (k : Nat) (S : Nat) (m0 : MachineData) (X : Disp) (dz : DataMem) (data : BitVec 64)
    (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 199)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = X.p
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 63)
  mem : PubMem S m0 X dz data n st.data.dmem

/-- The wake loop's kept registers' values: R12 `CLOSED`, R14 the `Pool`. -/
def wakeV (X : Disp) : Reg64 → BitVec 64
  | .r12 => BitVec.ofNat 64 (2 ^ 63)
  | _ => X.p

end

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

omit [Host] in
/-- **`PubMem` holds on** across a change of memory at bytes `W` of `PB`, off the `Pool`,
`IN_TASK` and the frame's words for the join. -/
theorem PubMem.of_same [Kraken.Labels] {dz : DataMem} {data : BitVec 64} {n : Nat} {d d' : DataMem}
    (h : PubMem S m0 X dz data n d) (hFnw : (fb m0).toNat + 248 ≤ 2 ^ 64) (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ q, W q → PB S m0 X dz q ∧ ¬ InRange X.p poolBytes q ∧ q ≠ X.it ∧
      ¬ ((fb m0).toNat + 16 ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 32)) :
    PubMem S m0 X dz data n d' := by
  have hP : ∀ {o m v : Nat}, o + m ≤ poolBytes → WordAt d (X.p + BitVec.ofNat 64 o) m v →
      WordAt d' (X.p + BitVec.ofNat 64 o) m v := fun hom hw ↦ hw.of_agree fun i hi ↦
    hs _ fun hq ↦ (hW _ hq).2.1 (by
      rw [FillDbl.addr_ofNat_add]; exact Runtime.inRange_add (by decide) (by unfold poolBytes at *; omega))
  have hF : ∀ {o v : Nat}, 16 ≤ o → o + 8 ≤ 32 → WordAt d (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt d' (fb m0 + BitVec.ofNat 64 o) 8 v := fun h1 h2 hw ↦ hw.of_agree fun i hi ↦
    hs _ fun hq ↦ (hW _ hq).2.2.2 (by
      rw [FillDbl.addr_ofNat_add, EqTabSer.toNat_add (by omega)]; omega)
  exact ⟨fun q hq ↦ hk q (h.kept q hq), fun q hqi hq ↦ (hs q fun hw ↦ hq (hW q hw).1).trans (h.agree q hqi hq),
    fun j hj hn ↦ (hs _ fun hw ↦ (hW _ hw).2.1 (Runtime.inRange_add (by decide) hj)).trans (h.pool j hj hn),
    (hs _ fun hw ↦ (hW _ hw).2.2.1 rfl).trans h.it, hP (by decide) h.data, hP (by decide) h.vt,
    hP (by decide) h.tasks, hP (by decide) h.counter, hP (by decide) h.entry, hP (by decide) h.exited,
    hP (by decide) h.lock, hF (by decide) (by decide) h.itW, hF (by decide) (by decide) h.lockW⟩

omit [Host] in
/-- The futex wake's stack is the entry's stack, below the frame's lock words. -/
theorem wakeSt_pb [Kraken.Labels] (hpre : FillTabPre rt S Sc σ X lines r m0) {Sw : Nat} (hSw : Sw ≤ Sc)
    {q : BitVec 64} (h : wakeSt (fb m0 + 8#64) Sw q) :
    scratch m0 S q ∧ q.toNat < (fb m0).toNat + 8 := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hlt := (fb m0).isLt
  have hSw' : Sw ≤ (fb m0).toNat := by rw [hfb]; omega
  unfold wakeSt at h
  rw [BitVec.add_sub_cancel] at h
  have e : (fb m0 - BitVec.ofNat 64 Sw).toNat = (fb m0).toNat - Sw :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hSw'
  rw [Runtime.inRange_iff (by rw [e]; omega), e] at h
  refine ⟨?_, by omega⟩
  rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)]
  rw [hfb] at h
  omega

/-- **The wake loop**: from its setup (directive 298) to `drain`'s call (directive 199), the
started workers woken. -/
theorem pool_wake (hp : Placed code k) (hpre : FillTabPre rt S Sc σ X lines r m0) {σc : RtState}
    {linesc : Nat → BitVec 64 × Nat} {lo hi : BitVec 64} {R : Nat} {dz : DataMem}
    {st0 : MachineState} (h : AtDisp 159 k rt S σ X lines r m0 σc linesc lo hi R dz st0)
    (hT : 2 ≤ X.T) {Sw : Nat} (hSw : Sw ≤ Sc) (hwake : FutexWakeSpec Sw) {data : BitVec 64} {n : Nat}
    {st : MachineState} (hL : AtLock k S m0 X dz data n st) :
    Eventually (step1 Host.exe) (AtWoken k S m0 X dz data n) st := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFnw : (fb m0).toNat + 248 ≤ 2 ^ 64 := by rw [hfb]; omega
  have hmid := h.mid
  have hdisp := hmid.disp
  have hpp := hdisp.pool hT
  have hpz := hpp.pool
  have hM := hL.mem
  set d := st.data.dmem with hd
  have hsr : ∀ {q : BitVec 64}, scratch m0 S q → scratchRet m0 S q := fun hq ↦
    Trace.scratchRet_of_scratch hq
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (inRange_self _))))
  have hPMs : ∀ {q : BitVec 64}, PoolMem X.p X.wp X.T dz q → X.Shared linesc dz q := fun hq ↦
    .inl (.inl ⟨hT, hq⟩)
  -- The workers' array, as in `dz`.
  have harr : ∀ q, InRange X.wp (workerBytes * X.T) q → d.get? q = dz.get? q := fun q hq ↦
    hM.agree q (fun he ↦ hpp.itApart (.inr (.inl (he ▸ hq)))) fun hb ↦ hb.elim
      (fun ⟨hsc, _⟩ ↦ (hmid.stack hpre (hsr hsc)).2.2.1 (hPMs (.inr (.inl hq))))
      fun hpo ↦ by
        rcases hpo.2 with hin | ⟨j, hj, ho, hin⟩
        · exact not_inRange_of_apart hpp.workers (PoolAt.bytes hpz).2 (PoolAt.array hpz).2 hq hin
        · have := (hpp.parker j hj ho).2 (q - parkerOf dz X.wp j).toNat hin
          rw [addr_of_sub'] at this
          exact this.2 hq
  have hpk : ∀ q, Parkers X.wp X.T d q → Parkers X.wp X.T dz q := fun q ⟨i, hi, ho, hin⟩ ↦
    ⟨i, hi, once_congr hi (fun q hq ↦ (harr q hq).symm) ho, by rwa [parkerOf_congr hi harr] at hin⟩
  -- The GOT slot of `syscall`, as in `dz`.
  have hgs := hmid.frame.2.2.2.2.2
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot : WordAt d (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
    (hgs.1 _ hsys).1.of_agree fun i hi ↦ hM.agree _
      (fun he ↦ hdisp.pub.itGot _ hsys i hi (by rw [← he]; exact inRange_self _)) fun hb ↦ hb.elim
        (fun ⟨hsc, _⟩ ↦ (hmid.stack hpre (hsr hsc)).2.2.2 _ hsys i hi (inRange_self _))
        fun hpo ↦ hpp.got _ hsys i hi hpo.poolMem.2
  have hgnw := (hgs.1 _ hsys).2.1
  -- The setup's walk.
  let env : Env := { Env.ofMachine st.data [(X.p, poolBytes), (gotAddr "syscall", 8)] with
    roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ hM.kept _ ((PoolAt.bytes hpz).1 i hi),
      (PoolAt.bytes hpz).2⟩, ⟨hgot.1, hgnw⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hpp.got _ hsys i hi (.inl hin)
  have hm0 : Match env wake0S st.data := by
    have h0 := match_ofMachine_ro (m := st.data) (regions := [(X.p, poolBytes), (gotAddr "syscall", 8)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [1]) (sregions := [640, 8]) (known := [(.r14, .ptr 0 0)])
      (labels := []) (bounds := []) (aliases := [(.label "syscall@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .r14 = X.p + BitVec.ofInt 64 0; rw [hL.r14, Trace.add_ofInt_zero], trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "syscall") fun i hi ↦ ?_
    rw [show env.mem0 = st.data.dmem from rfl, show env.base 1 = gotAddr "syscall" from rfl,
      Nat.zero_add, hgot.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  have h24 : 24 * X.T < 2 ^ 64 :=
    mul24_lt (by have := (PoolAt.array hpz).2; unfold NoWrap workerBytes at this; omega)
  -- The loop's context.
  have hc : WCtx Sw (fb m0 + 8#64) X.p X.wp X.T d := by
    refine ⟨by rw [EqTabSer.toNat_add (by omega)]; omega,
      hpp.wakeOk.of_agree harr, fun i hi ↦ hM.kept _ ((PoolAt.array hpz).1 i hi),
      fun q hq ↦ hM.kept _ (hmid.stack hpre (hsr (wakeSt_pb hpre hSw hq).1)).1,
      fun q hq hw ↦ (hmid.stack hpre (hsr (wakeSt_pb hpre hSw hw).1)).2.2.1 (hPMs (.inr (.inl hq))),
      fun i hi ho j hj hw ↦ ?_, fun i hi ho j hj ↦ ?_, h24⟩
    · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
      rw [parkerOf_congr hi harr] at hw
      exact (hmid.stack hpre (hsr (wakeSt_pb hpre hSw hw).1)).2.2.1
        (hPMs (.inr (.inr ⟨i, hi, ho0, Runtime.inRange_add (by decide) hj⟩)))
    · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
      rw [parkerOf_congr hi harr]
      exact hM.kept _ (PoolAt.parkerMapped hpz hi ho0 j hj)
  obtain ⟨hbx, hbp, h13, h15, h14, hmem, hk⟩ := wake0Facts
  refine walk_then hp wWake0 hwf ⟨trivial, trivial⟩ hL.pc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
  have hd1 : d1.dmem = d := hm1.dmem_eq_ro hwf hmem
  have hkp : ∀ r ∈ [Reg64.rsp, .r12], reg d1 r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk hr
  have hhead : WHead k fillWake (fb m0 + 8#64) X.wp (wakeV X) X.T Sw 0 d ⟨d1, pc1⟩ := by
    refine ⟨hpc1, by omega, (hkp .rsp (by simp)).trans hL.rsp, hm1.df.trans hL.df,
      hm1.regs .rbx _ hbx, ?_, ?_, hm1.regs .rbp _ hbp, ?_, by rw [hd1]; exact Woken.refl _ _ _ _⟩
    · refine (hm1.regs .r15 _ h15).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data .r15) = _
      rw [hL.r15, Trace.add_apply]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · refine (hm1.regs .r13 _ h13).trans ?_
      show env.load 0 576 8 = X.wp
      have hw : WordAt d (X.p + BitVec.ofNat 64 576) 8 X.wp.toNat :=
        (PoolAt.workers hpz).1.of_agree fun i hi ↦ by
          rw [FillDbl.addr_ofNat_add]
          exact hM.pool (576 + i) (by unfold poolBytes; omega) (by unfold PubOff; omega)
      rw [Trace.eval_load (v := X.wp.toNat) hw, Trace.ofNat_toNat']
    · intro r hr
      simp only [fillWakeRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hkp .r12 (by simp)).trans hL.r12
      · exact (hm1.regs .r14 _ h14).trans (by
          show X.p + BitVec.ofInt 64 0 = X.p; rw [Trace.add_ofInt_zero])
  refine Eventually.bind (wake_loop hp fillWake hc hwake _ 0 rfl _ hhead) fun st2 h2 ↦ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hkeep2, hwk⟩ := h2
  refine .done _ ⟨hpc2, hrsp2, hdf2, hkeep2 .r14 (by simp [fillWakeRegs]),
    hkeep2 .r12 (by simp [fillWakeRegs]), hM.of_same hFnw hwk.1 hwk.2 fun q hq ↦ ?_⟩
  rcases hq with hpq | hw
  · have hpz' := hpk q hpq
    obtain ⟨i, hi, ho, hin⟩ := hpz'
    have hpm : PoolMem X.p X.wp X.T dz q := .inr (.inr ⟨i, hi, ho, hin⟩)
    have hpa := (hpp.parker i hi ho).2 (q - parkerOf dz X.wp i).toNat hin
    rw [addr_of_sub'] at hpa
    refine ⟨.inr ⟨hT, .inr ⟨i, hi, ho, hin⟩⟩, hpa.1, fun he ↦ hpp.itApart (he ▸ hpm), fun hr ↦ ?_⟩
    exact (hmid.stack hpre (hpre.fb_scratch (by
      rw [Runtime.inRange_iff (by omega)]; omega))).2.2.1 (hPMs hpm)
  · obtain ⟨hsc, hlt⟩ := wakeSt_pb hpre hSw hw
    have hns := (hmid.stack hpre (hsr hsc)).2.2.1
    exact ⟨.inl ⟨hsc, by omega⟩, fun hin ↦ hns (hPMs (.inl hin)), fun he ↦ hns (he ▸ hitS), by omega⟩

end

end ProverX64V3Clmul.Mle.FillTab
