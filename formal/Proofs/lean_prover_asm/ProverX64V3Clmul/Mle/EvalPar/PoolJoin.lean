module

public import ProverX64V3Clmul.Mle.EvalPar.PoolLock
public import ProverX64V3Clmul.Mle.EvalPar.Inline
public import ProverX64V3Clmul.Mle.FillTab.PoolJoin
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s pool path: the wake loop, `drain`, the join and the locks' release (x86-64)

`pool_wake`: from the wake loop's setup (directive 398, `AtLock`), R14 the workers' array, R15
`syscall`'s address, R12 `0`, RBX `24 (T - 1)` (`wWake0`), the generic wake loop
(`WakeLoop.wake_loop` with `mleWake`) to `drain`'s call (directive 259, `AtWoken`).

`pool_path`: from `POOL`'s test (directive 220, `AtGo`) with two rows and two threads, the lock and
the job's words (`pool_lock`), the wake loop, `drain(pool)` under the pool's contract for race-free
jobs (`DrainSpecRaceFree`, the trampoline's contract `mle_jobSpec`), then the join: `entry`'s read
(262), `CLOSED` set (264), both locks taken and released without a wake and no payload (280), to
the dispatch's end (340), and the combine and the tail (`claims_done`, `tail_spec`).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt PoolOwn region_byte wordAt_of_bytesAt_n
  unlockBad gpcU ppU plU l2U npU retOk_of_isAt cCas)
open ProverX64V3Clmul.Mle.EqTabSer (eq_add_of_inRange)
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCode WCtx WHead WDone wakeSt wake_loop)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Trace (eval_load wordAt_of_bytesAt apart_of_not_inRange apart_symm writesIn
  get?_of_unwritten)
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)

@[expose] public section

section
variable [Host]

/-- **At `drain`'s call** (directive 259): RSP `F`, R13 the `Pool`, RBP `CLOSED`; memory `PubMem`. -/
structure AtWoken (k : Nat) (S : Nat) (m0 : MachineData) (X : Disp) (dz : DataMem) (data : BitVec 64)
    (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 259)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  r13 : reg st.data .r13 = X.p
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ 63)
  mem : PubMem S m0 X dz data n st.data.dmem

/-- The wake loop's kept registers' values: RBP `CLOSED`, R13 the `Pool`. -/
def wakeV (X : Disp) : Reg64 → BitVec 64
  | .rbp => BitVec.ofNat 64 (2 ^ 63)
  | _ => X.p

end

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {table : List K} {pt : List E}

omit [Host] in
/-- **`PubMem` holds on** across a change of memory at bytes `W` of `PB`, off the `Pool`,
`IN_TASK` and the frame's words for the join. -/
theorem PubMem.of_same [Kraken.Labels] {dz : DataMem} {data : BitVec 64} {n : Nat} {d d' : DataMem}
    (h : PubMem S m0 X dz data n d) (hFnw : (fb m0).toNat + 312 ≤ 2 ^ 64) (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ q, W q → PB S m0 X dz q ∧ ¬ InRange X.p poolBytes q ∧ q ≠ X.it ∧
      ¬ ((fb m0).toNat + 16 ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 24) ∧
      ¬ ((fb m0).toNat + 56 ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 64)) :
    PubMem S m0 X dz data n d' := by
  have hP : ∀ {o m v : Nat}, o + m ≤ poolBytes → WordAt d (X.p + BitVec.ofNat 64 o) m v →
      WordAt d' (X.p + BitVec.ofNat 64 o) m v := fun hom hw ↦ hw.of_agree fun i hi ↦
    hs _ fun hq ↦ (hW _ hq).2.1 (by
      rw [FillDbl.addr_ofNat_add]; exact FillTab.inRange_add_of_lt (by unfold poolBytes at *; omega))
  have hF : ∀ {o v : Nat}, (o = 16 ∨ o = 56) → WordAt d (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt d' (fb m0 + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦
    hs _ fun hq ↦ by
      have h1 := (hW _ hq).2.2.2
      rw [FillDbl.addr_ofNat_add, EqTabSer.toNat_add (by omega)] at h1
      rcases ho with rfl | rfl
      · exact h1.1 ⟨by omega, by omega⟩
      · exact h1.2 ⟨by omega, by omega⟩
  exact ⟨fun q hq ↦ hk q (h.kept q hq), fun q hqi hq ↦ (hs q fun hw ↦ hq (hW q hw).1).trans (h.agree q hqi hq),
    fun j hj hn ↦ (hs _ fun hw ↦ (hW _ hw).2.1 (FillTab.inRange_add_of_lt hj)).trans (h.pool j hj hn),
    (hs _ fun hw ↦ (hW _ hw).2.2.1 rfl).trans h.it, hP (by decide) h.data, hP (by decide) h.vt,
    hP (by decide) h.tasks, hP (by decide) h.counter, hP (by decide) h.entry, hP (by decide) h.exited,
    hP (by decide) h.lock, hF (.inl rfl) h.itW, hF (.inr rfl) h.lockW⟩

omit [Host] in
/-- The futex wake's stack is the entry's stack, below the frame's base. -/
theorem wakeSt_pb [Kraken.Labels] {Sc : Nat} (hb0 : Base rt S Sc σ X lines m0) {Sw : Nat} (hSw : Sw ≤ Sc)
    {q : BitVec 64} (h : wakeSt (fb m0 + 8#64) Sw q) :
    scratch m0 S q ∧ q.toNat < (fb m0).toNat + 8 := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hlt := (fb m0).isLt
  have hSw' : Sw ≤ (fb m0).toNat := by rw [h5]; omega
  unfold wakeSt at h
  rw [BitVec.add_sub_cancel] at h
  have e : (fb m0 - BitVec.ofNat 64 Sw).toNat = (fb m0).toNat - Sw :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hSw'
  rw [Runtime.inRange_iff (by rw [e]; omega), e] at h
  refine ⟨?_, by omega⟩
  rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)]
  rw [h5] at h
  omega

/-- **The wake loop**: from its setup (directive 398) to `drain`'s call (directive 259), the
started workers woken. -/
theorem pool_wake (hp : Placed code k) (hb0 : Base rt S Sc σ X lines m0) {σc : RtState}
    {linesc : Nat → BitVec 64 × Nat} {p hi sl : BitVec 64} {dz : DataMem} {st0 : MachineState}
    (h : AtGo 220 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st0)
    (hT : 2 ≤ X.T) {Sw : Nat} (hSw : Sw ≤ Sc) (hwake : FutexWakeSpec Sw) {data : BitVec 64} {n : Nat}
    {st : MachineState} (hL : AtLock k S m0 X dz data n st) :
    Eventually (step1 Host.exe) (AtWoken k S m0 X dz data n) st := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw : (fb m0).toNat + 312 ≤ 2 ^ 64 := hb0.fb_noWrap
  have hmid := h.mid
  have hdisp := hmid.disp
  have hpp := hdisp.pool hT
  have hpz := hpp.pool
  have hM := hL.mem
  set d := st.data.dmem with hd
  have hsr : ∀ {q : BitVec 64}, scratch m0 S q → scratchRet m0 S q := fun hq ↦
    FillTab.scratchRet_of_scratch hq
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hPMs : ∀ {q : BitVec 64}, PoolMem X.p X.wp X.T dz q → X.Shared linesc dz q := fun hq ↦
    .inl (.inl ⟨hT, hq⟩)
  -- The workers' array, as in `dz`.
  have harr : ∀ q, InRange X.wp (workerBytes * X.T) q → d.get? q = dz.get? q := fun q hq ↦
    hM.agree q (fun he ↦ hpp.itApart (.inr (.inl (he ▸ hq)))) fun hb ↦ hb.elim
      (fun ⟨hsc, _⟩ ↦ (hmid.stack hb0 (hsr hsc)).2.2.1 (hPMs (.inr (.inl hq))))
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
      (fun he ↦ hdisp.pub.itGot _ hsys i hi (by rw [← he]; exact FillTab.inRange_self _)) fun hb ↦ hb.elim
        (fun ⟨hsc, _⟩ ↦ (hmid.stack hb0 (hsr hsc)).2.2.2 _ hsys i hi (FillTab.inRange_self _))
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
      (vars := fun _ ↦ 0) (ret := 0) (ro := [1]) (sregions := [640, 8]) (known := [(.r13, .ptr 0 0)])
      (labels := []) (bounds := []) (aliases := [(.label "syscall@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .r13 = X.p + BitVec.ofInt 64 0; rw [hL.r13, Trace.add_ofInt_zero], trivial⟩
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
      fun q hq ↦ hM.kept _ (hmid.stack hb0 (hsr (wakeSt_pb hb0 hSw hq).1)).1,
      fun q hq hw ↦ (hmid.stack hb0 (hsr (wakeSt_pb hb0 hSw hw).1)).2.2.1 (hPMs (.inr (.inl hq))),
      fun i hi ho j hj hw ↦ ?_, fun i hi ho j hj ↦ ?_, h24⟩
    · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
      rw [parkerOf_congr hi harr] at hw
      exact (hmid.stack hb0 (hsr (wakeSt_pb hb0 hSw hw).1)).2.2.1
        (hPMs (.inr (.inr ⟨i, hi, ho0, FillTab.inRange_add_of_lt hj⟩)))
    · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
      rw [parkerOf_congr hi harr]
      exact hM.kept _ (PoolAt.parkerMapped hpz hi ho0 j hj)
  obtain ⟨h12, h15, h14, hbx, h13, hmem, hk⟩ := wake0Facts
  refine walk_then hp wWake0 hwf ⟨trivial, trivial⟩ hL.pc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
  have hd1 : d1.dmem = d := hm1.dmem_eq_ro hwf hmem
  have hkp : ∀ r ∈ [Reg64.rsp, .rbp], reg d1 r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk hr
  have hhead : WHead k mleWake (fb m0 + 8#64) X.wp (wakeV X) X.T Sw 0 d ⟨d1, pc1⟩ := by
    refine ⟨hpc1, by omega, (hkp .rsp (by simp)).trans hL.rsp, hm1.df.trans hL.df,
      hm1.regs .r12 _ h12, ?_, ?_, hm1.regs .r15 _ h15, ?_, by rw [hd1]; exact Woken.refl _ _ _ _⟩
    · refine (hm1.regs .rbx _ hbx).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data .rbx) = _
      rw [hL.rbx, Trace.add_apply]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · refine (hm1.regs .r14 _ h14).trans ?_
      show env.load 0 576 8 = X.wp
      have hw : WordAt d (X.p + BitVec.ofNat 64 576) 8 X.wp.toNat :=
        (PoolAt.workers hpz).1.of_agree fun i hi ↦ by
          rw [FillDbl.addr_ofNat_add]
          exact hM.pool (576 + i) (by unfold poolBytes; omega) (by unfold PubOff; omega)
      rw [Trace.eval_load (v := X.wp.toNat) hw, Trace.ofNat_toNat']
    · intro r hr
      simp only [mleWakeRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hkp .rbp (by simp)).trans hL.rbp
      · exact (hm1.regs .r13 _ h13).trans (by
          show X.p + BitVec.ofInt 64 0 = X.p; rw [Trace.add_ofInt_zero])
  refine Eventually.bind (wake_loop hp mleWake hc hwake _ 0 rfl _ hhead) fun st2 h2 ↦ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hkeep2, hwk⟩ := h2
  refine .done _ ⟨hpc2, hrsp2, hdf2, hkeep2 .r13 (by simp [mleWakeRegs]),
    hkeep2 .rbp (by simp [mleWakeRegs]), hM.of_same hFnw hwk.1 hwk.2 fun q hq ↦ ?_⟩
  rcases hq with hpq | hw
  · have hpz' := hpk q hpq
    obtain ⟨i, hi, ho, hin⟩ := hpz'
    have hpm : PoolMem X.p X.wp X.T dz q := .inr (.inr ⟨i, hi, ho, hin⟩)
    have hpa := (hpp.parker i hi ho).2 (q - parkerOf dz X.wp i).toNat hin
    rw [addr_of_sub'] at hpa
    have hnf : ∀ {a b : Nat}, 8 ≤ a → b ≤ 312 → ¬ ((fb m0).toNat + a ≤ q.toNat ∧ q.toNat < (fb m0).toNat + b) :=
      fun ha hb hr ↦ (hmid.stack hb0 (hb0.fb_scratch (by
        rw [Runtime.inRange_iff (by omega)]; omega))).2.2.1 (hPMs hpm)
    exact ⟨.inr ⟨hT, .inr ⟨i, hi, ho, hin⟩⟩, hpa.1, fun he ↦ hpp.itApart (he ▸ hpm),
      hnf (by decide) (by decide), hnf (by decide) (by decide)⟩
  · obtain ⟨hsc, hlt⟩ := wakeSt_pb hb0 hSw hw
    have hns := (hmid.stack hb0 (hsr hsc)).2.2.1
    exact ⟨.inl ⟨hsc, .inl (by omega)⟩, fun hin ↦ hns (hPMs (.inl hin)), fun he ↦ hns (he ▸ hitS),
      by omega, by omega⟩

/-- **`drain`'s precondition**, at its call from the frame's base with RDI the `Pool`: the job
published (`PubMem`), its invariant, the runtime's state and the workers' scratches, the job's bytes
off the runtime's state and its stack. -/
theorem drain_pre (hb0 : Base rt S Sc σ X lines m0) (he : Ent rt S Sc σ X lines m0 table pt)
    (hj : EntJ S σ X lines m0) {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {p hi sl : BitVec 64}
    {dz : DataMem} {st : MachineState} (hT : 2 ≤ X.T)
    (h : AtGo 220 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st) {Sd : Nat}
    (hSd : Sd + drainFrame ≤ Sc) {m : MachineData} (hrspm : rspOf m = fb m0) (hrdi : reg m .rdi = X.p)
    (hdf : m.df = false)
    (hM1 : PubMem S m0 X dz (mleY m0 pt table.length p hi sl X.T).data (mleY m0 pt table.length p hi sl X.T).rows
      m.dmem) :
    DrainPre Sd X.T (mleJob (mleY m0 pt table.length p hi sl X.T) (addrOf vtLabel)) X.cell 0 X.w0 m ∧
      MleInv (mleY m0 pt table.length p hi sl X.T) m.dmem ∧
      AllReady X.T (mleJob (mleY m0 pt table.length p hi sl X.T) (addrOf vtLabel)) 0 (fun _ _ ↦ True) m.dmem ∧
      HeapPre (Sd + drainFrame) σc X.T X.tbs X.off linesc (fun _ ↦ []) m ∧
      RtAt rt σc m.dmem ∧ TlsScratch σc X.T X.tbs X.off linesc m.dmem ∧
      (∀ q, MleJ (mleY m0 pt table.length p hi sl X.T) X.cell q ∨ scratchRet m (Sd + drainFrame) q →
        OffRt σc X.T X.tbs X.off linesc q) ∧
      ∀ q, scratchRet m (Sd + drainFrame) q → ¬ MleJ (mleY m0 pt table.length p hi sl X.T) X.cell q := by
  set y := mleY m0 pt table.length p hi sl X.T with hy
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hfbW : (fb m0).toNat + 312 ≤ 2 ^ 64 := hFnw
  have hTd : Sd + drainFrame + 304 ≤ S := by omega
  have hmid := h.mid
  have hdisp := hmid.disp
  have hpp := hdisp.pool hT
  have hpz := hpp.pool
  have hok : MleOk y := h.mleOk he
  have hsr : ∀ {q : BitVec 64}, scratch m0 S q → scratchRet m0 S q := fun hq ↦
    FillTab.scratchRet_of_scratch hq
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hPMs : ∀ {q : BitVec 64}, PoolMem X.p X.wp X.T dz q → X.Shared linesc dz q := fun hq ↦
    .inl (.inl ⟨hT, hq⟩)
  -- A shared byte off the pool's memory is none of `PB`.
  have hnPB : ∀ q, X.Shared linesc dz q → ¬ PoolMem X.p X.wp X.T dz q → ¬ PB S m0 X dz q :=
    fun q hs hnp hb ↦ hb.elim (fun ⟨hsc, _⟩ ↦ (hmid.stack hb0 (hsr hsc)).2.2.1 hs) fun hpo ↦
      hnp hpo.poolMem.2
  have hitA := hdisp.apart _ (.inr (.inl (FillTab.inRange_self _)))
  have hStat : ∀ {q : BitVec 64}, Statics q → X.Shared linesc dz q ∧ ¬ PoolMem X.p X.wp X.T dz q ∧
      q ≠ X.it := fun {q} hq ↦
    ⟨.inr (.inl (.inl hq)), fun hm ↦ hpp.not_statics hm hq, fun he ↦ hdisp.pub.itStatics (he ▸ hq)⟩
  set M1 := m.dmem with hM1d
  have hblkNS : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ {q}, InRange a n q →
      ¬ X.Shared linesc dz q ∧ ¬ scratchRet m0 S q := fun hb q hq ↦ by
    obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
    exact ⟨hmid.gf_not_shared hb0 (hb.gf j hj') fun ⟨i', hi', hl⟩ ↦ hb.offLines i' hi' j hj' hl,
      hb0.gf_not_stack (hb.gf j hj')⟩
  have hareaNS : ∀ {a : BitVec 64} {n : Nat}, FillTab.Area S σ X lines m0 a n → ∀ {q}, InRange a n q →
      ¬ X.Shared linesc dz q ∧ ¬ scratchRet m0 S q := fun ha q hq ↦ by
    obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
    obtain ⟨o1, o2, o3⟩ := FillTab.Area.off ha hj'
    exact ⟨hmid.not_shared o1 o2 o3, ha.2.2.1 j hj'⟩
  have hag1 : ∀ q, X.Shared linesc dz q → ¬ PoolMem X.p X.wp X.T dz q → q ≠ X.it →
      M1.get? q = dz.get? q := fun q hs hnp hqi ↦ hM1.agree q hqi (hnPB q hs hnp)
  -- A byte off the stack and not shared is `dz`'s at `M1`.
  have hagNS : ∀ q, ¬ X.Shared linesc dz q → ¬ scratchRet m0 S q → M1.get? q = dz.get? q :=
    fun q hns hs ↦ hM1.agree q (fun he ↦ hns (he ▸ hitS)) fun hb ↦ hb.elim
      (fun ⟨hsc, _⟩ ↦ hs (hsr hsc)) fun hpo ↦ hns (hPMs hpo.poolMem.2)
  have hkd1 : Kept dz M1 := hM1.kept
  have hscD : ∀ {q : BitVec 64}, scratchRet m (Sd + drainFrame) q → scratchRet m0 S q := fun hq ↦
    (hb0.callee_scratchRet hrspm hTd hq).1
  have hvt0 : WordAt M1 (addrOf mleEvalVtableLabel + BitVec.ofNat 64 vtableCall) 8
      (Kraken.label! mleTrampoline).toBitVec.toNat := hj.vt.1.of_agree fun i hi' ↦ by
    have hn := hareaNS hj.vtA (FillTab.inRange_add_of_lt hi')
    rw [hagNS _ hn.1 hn.2]
    exact hmid.area_keep hj.vtA hj.outVt i hi'
  have hDP : DrainPre Sd X.T (mleJob y (addrOf vtLabel)) X.cell 0 X.w0 m := by
    refine ⟨⟨by rw [hrspm, h5]; omega, by rw [hrspm, h5]; omega, fun i hi' ↦ ?_⟩, by
      rw [hrspm, h5]; have := he.rsp16; omega, ?_, by rw [hrdi]; exact (PoolAt.bytes hpz).2,
      by rw [hrdi]; exact hM1.counter, ?_, ?_, hdisp.pub.w0, hdf⟩
    · exact hkd1 _ (hmid.stack hb0 (hscD (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi'))).1
    · exact TopologyAt.of_agree hdisp.pub.topo fun i hi' ↦ by
        obtain ⟨h1'', h2'', h3''⟩ := hStat (.inl (FillTab.inRange_add_of_lt hi'))
        exact hag1 _ h1'' h2'' h3''
    · rw [hrdi]
      refine ⟨fun h0' ↦ ?_, hM1.data, hM1.vt, hM1.tasks, ⟨hvt0, hj.vt.2⟩⟩
      have := congrArg BitVec.toNat (show y.data = 0 from h0')
      rw [show y.data = fb m0 + BitVec.ofNat 64 184 from rfl, fb_off hb0 (by decide)] at this
      simp at this
    · refine hdisp.pub.cellW.of_agree fun i hi' ↦ ?_
      have hin : InRange X.cell 8 (X.cell + BitVec.ofNat 64 i) := FillTab.inRange_add_of_lt hi'
      exact hag1 _ (.inr (.inl (.inr (.inr hin)))) (fun hm ↦ hpp.cellApart i hi' hm)
        fun he ↦ hdisp.pub.itCell (he ▸ hin)
  have hsoz : SameOutside dz M1 (fun q ↦ PB S m0 X dz q ∨ q = X.it) := fun q hq ↦
    hM1.agree q (fun he ↦ hq (.inr he)) fun hb ↦ hq (.inl hb)
  have hPBown : ∀ q, PB S m0 X dz q → ¬ σc.own q ∧ GotApart q 1 := fun q hq ↦ hq.elim
    (fun ⟨hsc, _⟩ ↦ ⟨(hmid.stack hb0 (hsr hsc)).2.1, (hmid.stack hb0 (hsr hsc)).2.2.2⟩)
    fun hpo ↦ hdisp.own_W (.inl ⟨hT, hpo.poolMem.2⟩)
  have hrt1 : RtAt rt σc M1 :=
    RtAt.of_same (d := dz) ⟨hmid.frame.2.1, hmid.frame.2.2.1, hmid.frame.2.2.2.2.2⟩ hkd1 hsoz
      (fun q hq ↦ hq.elim (fun hb ↦ (hPBown q hb).1) fun he ↦ he ▸ (hdisp.own _ hitS).1)
      fun l hl i hi hq ↦ hq.elim (fun hb ↦ (hPBown _ hb).2 l hl i hi (FillTab.inRange_self _))
        fun he ↦ hdisp.pub.itGot l hl i hi (by rw [← he]; exact FillTab.inRange_self _)
  have hcells : ∀ i < X.T, ∀ q, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q →
      ¬ (PB S m0 X dz q ∨ q = X.it) := fun i hi q hq h' ↦ by
    have hs : X.Shared linesc dz q := .inr (.inr (.inr (.inl ⟨i, hi, hq⟩)))
    rcases h' with hb | he
    · exact hnPB q hs (fun hm ↦ (hdisp.apart q (.inl ⟨hT, hm⟩)).2.2.2.1 i hi hq) hb
    · exact hitA.2.2.2.1 i hi (he ▸ hq)
  have htls1 : TlsScratch σc X.T X.tbs X.off linesc M1 :=
    FillTab.TlsScratch.of_sameOutside hdisp.tls hkd1 hsoz hcells
  -- The frame from `F + 24` to `F + 48` and from `F + 56`: `dz`'s at `M1`.
  have hfrA : ∀ q, InRange (fb m0) 312 q → ((fb m0).toNat + 32 ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 56 ∨
      (fb m0).toNat + 64 ≤ q.toNat) → M1.get? q = dz.get? q := fun q hq hr ↦ by
    have hq0 := hb0.fb_scratch hq
    have hns := (hmid.stack hb0 hq0).2.2.1
    refine hM1.agree q (fun he ↦ hns (he ▸ hitS)) fun hb ↦ hb.elim (fun ⟨_, hlt⟩ ↦ by omega)
      fun hpo ↦ hns (hPMs hpo.poolMem.2)
  have hfrW : ∀ {o v : Nat}, (32 ≤ o ∧ o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 312) →
      WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt M1 (fb m0 + BitVec.ofNat 64 o) 8 v :=
    fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      have he' := fb_off hb0 (o := o + i) (by omega)
      exact hfrA _ (FillTab.inRange_add_of_lt (by omega)) (by rw [he']; omega)
  have hinv1 : MleInv y M1 := (h.mleInv he hj hb0).of_agree hkd1 fun q hq ↦ by
    rcases hq with ⟨w, hw, hq⟩ | hq | hq | hq
    · obtain ⟨o, ho1, ho2, he'⟩ := mleY_word_frame hw
      rw [he'] at hq
      obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
      rw [FillDbl.addr_ofNat_add]
      have he'' := fb_off hb0 (o := o + j) (by omega)
      exact hfrA _ (FillTab.inRange_add_of_lt (by omega)) (by rw [he'']; omega)
    · have hq72 : InRange (fb m0 + BitVec.ofNat 64 72) 8 q := by
        unfold InRange at hq ⊢; simp only [mleY] at hq; omega
      obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq72
      rw [FillDbl.addr_ofNat_add]
      have he'' := fb_off hb0 (o := 72 + j) (by omega)
      exact hfrA _ (FillTab.inRange_add_of_lt (by omega)) (by rw [he'']; omega)
    · have hn := hareaNS hj.cA hq; exact hagNS q hn.1 hn.2
    · have hn := hareaNS hj.wtA hq; exact hagNS q hn.1 hn.2
  exact ⟨hDP, hinv1, allReady_true _ _ _ _, heapPre_nil, hrt1, htls1,
    fun q hq ↦ h.offRt he hj hb0 (hq.imp_right hscD), fun q hq ↦ h.stack_not_J he hj hb0 hrspm hTd hq⟩

/-- **The pool's path**: from `POOL`'s test with two rows and two threads, to the tail's end. -/
theorem pool_path (hp : Placed code k) {kt kE St : Nat}
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE)
    (htlsT : TlsGetAddrSpec rt St X.tb) (hpltT : PltJmp "__tls_get_addr") (h24 : 24 ≤ St)
    (hfree : FreeSpec rt Sc) {Sd Sw : Nat} (hd : DrainSpecRaceFree rt Sd X.cell X.off)
    (hSd : Sd + drainFrame ≤ Sc) (hSt : St + 152 ≤ Sd) (hwake : FutexWakeSpec Sw) (hSw : Sw ≤ Sc)
    (hb0 : Base rt S Sc σ X lines m0) (he : Ent rt S Sc σ X lines m0 table pt) (hj : EntJ S σ X lines m0)
    {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {p hi sl : BitVec 64} {dz : DataMem} {st : MachineState}
    (hT : 2 ≤ X.T) (h : AtGo 220 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st) :
    Eventually (step1 Host.exe) (TailGoal rt S σ X lines table pt m0) st := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hfbW : (fb m0).toNat + 312 ≤ 2 ^ 64 := hFnw
  have hTd : Sd + drainFrame + 304 ≤ S := by omega
  have hmid := h.mid
  have hdisp := hmid.disp
  have hpp := hdisp.pool hT
  have hpz := hpp.pool
  set y := mleY m0 pt table.length p hi sl X.T with hy
  have hok : MleOk y := h.mleOk he
  have hsr : ∀ {q : BitVec 64}, scratch m0 S q → scratchRet m0 S q := fun hq ↦
    FillTab.scratchRet_of_scratch hq
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hPMs : ∀ {q : BitVec 64}, PoolMem X.p X.wp X.T dz q → X.Shared linesc dz q := fun hq ↦
    .inl (.inl ⟨hT, hq⟩)
  -- A shared byte off the pool's memory is none of `PB`.
  have hnPB : ∀ q, X.Shared linesc dz q → ¬ PoolMem X.p X.wp X.T dz q → ¬ PB S m0 X dz q :=
    fun q hs hnp hb ↦ hb.elim (fun ⟨hsc, _⟩ ↦ (hmid.stack hb0 (hsr hsc)).2.2.1 hs) fun hpo ↦
      hnp hpo.poolMem.2
  have hitA := hdisp.apart _ (.inr (.inl (FillTab.inRange_self _)))
  have hStat : ∀ {q : BitVec 64}, Statics q → X.Shared linesc dz q ∧ ¬ PoolMem X.p X.wp X.T dz q ∧
      q ≠ X.it := fun {q} hq ↦
    ⟨.inr (.inl (.inl hq)), fun hm ↦ hpp.not_statics hm hq, fun he ↦ hdisp.pub.itStatics (he ▸ hq)⟩
  -- The frame's return slot is `PB`'s.
  have hslot : ∀ q, InRange (fb m0) 8 q → scratch m0 S q ∧ q.toNat < (fb m0).toNat + 32 :=
    fun q hq ↦ ⟨hb0.fb_scratch' (by unfold InRange at hq ⊢; omega), by
      rw [Runtime.inRange_iff (by omega)] at hq; omega⟩
  -- A byte of the run's blocks or the table: not shared at `dz`, off the stack.
  have hblkNS : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ {q}, InRange a n q →
      ¬ X.Shared linesc dz q ∧ ¬ scratchRet m0 S q := fun hb q hq ↦ by
    obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
    exact ⟨hmid.gf_not_shared hb0 (hb.gf j hj') fun ⟨i', hi', hl⟩ ↦ hb.offLines i' hi' j hj' hl,
      hb0.gf_not_stack (hb.gf j hj')⟩
  have hareaNS : ∀ {a : BitVec 64} {n : Nat}, FillTab.Area S σ X lines m0 a n → ∀ {q}, InRange a n q →
      ¬ X.Shared linesc dz q ∧ ¬ scratchRet m0 S q := fun ha q hq ↦ by
    obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
    obtain ⟨o1, o2, o3⟩ := FillTab.Area.off ha hj'
    exact ⟨hmid.not_shared o1 o2 o3, ha.2.2.1 j hj'⟩
  -- The cell is apart from the slots and the tables.
  have hcell : ∀ i < 8, ¬ y.Slots (X.cell + BitVec.ofNat 64 i) ∧ ¬ y.Reads (X.cell + BitVec.ofNat 64 i) := by
    intro i hi'
    have hs : X.Shared linesc dz (X.cell + BitVec.ofNat 64 i) :=
      .inr (.inl (.inr (.inr (FillTab.inRange_add_of_lt hi'))))
    refine ⟨fun hsl ↦ (hblkNS h.slots hsl).1 hs, fun hrd ↦ ?_⟩
    rcases hrd with hrd | hrd | hrd
    · exact (hblkNS h.high hrd).1 hs
    · exact (hblkNS h.low hrd).1 hs
    · exact (hareaNS he.tbA hrd).1 hs
  -- The lock and the wake loop, to `drain`'s call.
  refine Eventually.bind (pool_lock hp hb0 he hT h) fun st0 h0 ↦ ?_
  refine Eventually.bind (pool_wake hp hb0 h hT hSw hwake h0) fun st1 h1' ↦ ?_
  have hM0 := h1'.mem
  set M0 := st1.data.dmem with hM0d
  have hfm : Mapped M0 (fb m0) 312 := fun i hi' ↦ hM0.kept _ (hmid.fb_mapped hb0 i hi')
  obtain ⟨hdi1, hsp1, hmem1, hkeep1⟩ := callFacts
  refine fr_then hp wCall h1'.pc h1'.rsp hfm hFnw (fun _ ↦ 0) (Host.addrOf (k + 262)).toBitVec
    ⟨rfl, trivial⟩ ⟨fun st2 h2' hk2 hu2 ↦ ?_, trivial⟩
  obtain ⟨hm2, -, hpc2, hret2⟩ := h2'
  set m := st2.data with hmd
  set M1 := m.dmem with hM1d
  have hrspm : rspOf m = fb m0 := by
    show m.regs.get64 .rsp = _
    rw [hm2.regs _ _ hsp1]
    exact Trace.add_ofInt_zero _
  have hrdi : reg m .rdi = X.p := (hm2.regs _ _ hdi1).trans h1'.r13
  have hs01 : SameOutside M0 M1 (InRange (fb m0) 8) := fun q hq ↦
    hu2 q (not_written_below (N := 8) rfl (by rw [hmem1]; decide) (by decide) hfbW hq)
  -- `PubMem` after the call's push.
  have hM1 : PubMem S m0 X dz y.data y.rows M1 := hM0.of_same hFnw hk2 hs01 fun q hq ↦ by
    have hsc := hslot q hq
    have hns := (hmid.stack hb0 (hsr hsc.1)).2.2.1
    rw [Runtime.inRange_iff (by omega)] at hq
    exact ⟨.inl ⟨hsc.1, .inl hsc.2⟩, fun hin ↦ hns (hPMs (.inl hin)), fun he ↦ hns (he ▸ hitS),
      by omega, by omega⟩
  -- A shared byte off the pool's memory and `IN_TASK` is `dz`'s at `M1`.
  have hag1 : ∀ q, X.Shared linesc dz q → ¬ PoolMem X.p X.wp X.T dz q → q ≠ X.it →
      M1.get? q = dz.get? q := fun q hs hnp hqi ↦ hM1.agree q hqi (hnPB q hs hnp)
  -- A byte off the stack and not shared is `dz`'s at `M1`.
  have hagNS : ∀ q, ¬ X.Shared linesc dz q → ¬ scratchRet m0 S q → M1.get? q = dz.get? q :=
    fun q hns hs ↦ hM1.agree q (fun he ↦ hns (he ▸ hitS)) fun hb ↦ hb.elim
      (fun ⟨hsc, _⟩ ↦ hs (hsr hsc)) fun hpo ↦ hns (hPMs hpo.poolMem.2)
  have hkd1 : Kept dz M1 := hM1.kept
  -- `drain`'s precondition.
  have hjob := ProverX64V3Clmul.Pool.MleEvalPar.mle_jobSpec (S := Sd) (y := y) (vt := addrOf vtLabel)
    (tbs := X.tbs) (off := X.off) hpT htlsT hpltT hj.cellE hj.cellNW (fun i hi' ↦ (hcell i hi').1) hSt hpE h24
    rfl
  have hev := mleEv_local hok
  have hcm := mle_commute (mleEv y) hev hcell hok
  have hscD : ∀ {q : BitVec 64}, scratchRet m (Sd + drainFrame) q → scratchRet m0 S q := fun hq ↦
    (hb0.callee_scratchRet hrspm hTd hq).1
  have hfrA : ∀ q, InRange (fb m0) 312 q → ((fb m0).toNat + 32 ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 56 ∨
      (fb m0).toNat + 64 ≤ q.toNat) → M1.get? q = dz.get? q := fun q hq hr ↦ by
    have hq0 := hb0.fb_scratch hq
    have hns := (hmid.stack hb0 hq0).2.2.1
    refine hM1.agree q (fun he ↦ hns (he ▸ hitS)) fun hb ↦ hb.elim (fun ⟨_, hlt⟩ ↦ by omega)
      fun hpo ↦ hns (hPMs hpo.poolMem.2)
  have hfrW : ∀ {o v : Nat}, (32 ≤ o ∧ o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 312) →
      WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt M1 (fb m0 + BitVec.ofNat 64 o) 8 v :=
    fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      have he' := fb_off hb0 (o := o + i) (by omega)
      exact hfrA _ (FillTab.inRange_add_of_lt (by omega)) (by rw [he']; omega)
  obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8⟩ :=
    drain_pre hb0 he hj hT h hSd hrspm hrdi (hm2.df.trans h1'.df) hM1
  have hspec := hd X.T _ 0 X.w0 _ Eq _ _ _ _ _ _ _ _ _ σc X.tbs linesc _ (fun _ ↦ True) (upToBlocks_eq _)
    (hjob.in (fun _ ↦ rfl) _)
    (fun _ _ _ ↦ rfl) (mle_confined (mleEv y) hev hcell hok) (mle_invFrame y) (readyFrame_true _)
    (invSame_eq _) (readySame_eq _) (freeFrame_none _ _ _) (mle_raceFree hok) (fun _ h ↦ h.elim)
    hcm.upTo m ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, fun _ _ ↦ trivial⟩
  obtain ⟨dm, pcm⟩ := st2
  simp only at hpc2 hmd
  subst hpc2
  refine Eventually.bind hspec fun st3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, hrsp3, hpost⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  -- After `drain`.
  set M2 := st3.data.dmem with hM2d
  have hcsub : ∀ q, InRange (X.p + BitVec.ofNat 64 poolCounter) 8 q → InRange X.p poolBytes q :=
    fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      rw [FillDbl.addr_ofNat_add]
      exact FillTab.inRange_add_of_lt (by unfold poolCounter poolBytes; omega)
  have hpnw := (PoolAt.bytes hpz).2
  have hpoff : ∀ {i : Nat}, i < poolBytes → (X.p + BitVec.ofNat 64 i).toNat = X.p.toNat + i :=
    fun hi ↦ EqTabSer.toNat_add (by unfold NoWrap poolBytes at *; omega)
  have hncnt : ∀ i < poolBytes, (i < 128 ∨ 136 ≤ i) →
      ¬ InRange (X.p + BitVec.ofNat 64 poolCounter) 8 (X.p + BitVec.ofNat 64 i) := fun i hi hi' hin ↦ by
    unfold InRange at hin
    rw [BitVec.toNat_sub, hpoff hi, hpoff (i := poolCounter) (by decide)] at hin
    unfold poolCounter at hin
    have hnw := hpnw
    unfold NoWrap poolBytes at hnw
    unfold poolBytes at hi
    omega
  -- What `drain` leaves.
  have hkD : ∀ q, (M1.get? q).isSome → ¬ σc.own q →
      (¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q) →
      ¬ scratch m (Sd + drainFrame) q → ¬ InRange (X.p + BitVec.ofNat 64 poolCounter) 8 q →
      ¬ y.Slots q → M2.get? q = M1.get? q := fun q hm ho hl hns hc hsl ↦
    DrainPost.get?_eq (upToBlocks_eq _) (mle_confined (mleEv y) hev hcell hok).1 hpost
      (fun hf ↦ by
        rcases hf with hf | hf | hf | hf | hf
        · exact hns hf
        · rw [hrdi] at hf; exact hc hf
        · exact ho hf
        · exact KeccakGkr.not_isNone_of_isSome hm hf
        · exact hl hf) (fun h ↦ h) (fun c hc' ↦ hsl (slot_in hok hc'.1 hc'.2)) (fun _ h ↦ h) (fun h ↦ h)
  have hnSl : ∀ q, X.Shared linesc dz q → ¬ y.Slots q := fun q hs hsl ↦ (hblkNS h.slots hsl).1 hs
  have hnscD : ∀ q, scratchRet m0 S q → ¬ X.Shared linesc dz q := fun q hq ↦ (hmid.stack hb0 hq).2.2.1
  have hkDs : ∀ q, X.Fixed dz q → ¬ InRange (X.p + BitVec.ofNat 64 poolCounter) 8 q →
      M2.get? q = M1.get? q := fun q hf hc ↦ by
    have hs : X.Shared linesc dz q := Disp.shared_iff.mpr (.inl hf)
    exact hkD q (hkd1 _ (hdisp.mapped q hs)) (hdisp.own q hs).1
      (fun ⟨i, hi, hl⟩ ↦ hdisp.linesApart i hi q hl hf)
      (fun hsc ↦ hnscD q (hscD (FillTab.scratchRet_of_scratch hsc)) hs) hc (hnSl q hs)
  have hkDf : ∀ q, scratchRet m0 S q → (fb m0).toNat ≤ q.toNat → M2.get? q = M1.get? q :=
    fun q hq hle ↦ by
      obtain ⟨hmq, hoq, hsq, -⟩ := hmid.stack hb0 hq
      refine hkD q (hkd1 _ hmq) hoq (fun hl ↦ hsq (Disp.shared_iff.mpr (.inr hl))) (fun hsc ↦ ?_)
        (fun hc ↦ hsq (hPMs (.inl (hcsub q hc)))) fun hsl ↦ (hblkNS h.slots hsl).2 hq
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hrspm, h5]; omega), hrspm] at hsc
      omega
  have hgpcF : ∀ i < 8, X.Fixed dz (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) ∧
      ¬ InRange (X.p + BitVec.ofNat 64 poolCounter) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦
      have hst : Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
        .inr (.inr (FillTab.inRange_add_of_lt hi))
      ⟨.inr (.inr (.inl (.inl hst))), fun hc ↦ hpp.not_statics (.inl (hcsub _ hc)) hst⟩
  have hJ1 : JoinAt X.p M1 := JoinAt.of_lock hpz hkd1 (fun i hi hn ↦ hM1.pool i hi hn)
    (fun i hi ↦ by
      obtain ⟨a, b, c⟩ := hStat (.inr (.inr (FillTab.inRange_add_of_lt hi)))
      exact hag1 _ a b c) hdisp.pub.panicNw hM1.entry hM1.exited hM1.lock
  obtain ⟨hran, hsv3, hdf3⟩ := DrainPost.ranInOrder (upToBlocks_eq _) hcm.upTo hpost
  have hJ2 : JoinAt X.p M2 := hJ1.of_agree hsv3.2
    (fun i h1' h2' ↦ hkDs _ (.inl ⟨hT, .inl (FillTab.inRange_add_of_lt h2')⟩)
      (hncnt i h2' (.inr (by unfold poolEntry at h1'; omega))))
    fun i hi ↦ hkDs _ (hgpcF i hi).1 (hgpcF i hi).2
  -- The trampoline keeps the live blocks, so `drain` leaves none newly live but the lines.
  obtain ⟨⟨-, -, -, σ', lines', -, -, -, -, hstep, -, hkeep, -⟩, -⟩ := hpost
  have hnew : NewLiveIn σc σ' X.T linesc lines' [] :=
    hkeep (ProverX64V3Clmul.Pool.MleEvalPar.mle_jobSpec_live (S := Sd) (y := y) (vt := addrOf vtLabel)
      (tbs := X.tbs) (off := X.off) hpT htlsT hpltT hj.cellE hj.cellNW (fun i hi' ↦ (hcell i hi').1) hSt hpE
      h24 rfl)
  -- The callee-saved registers.
  have hkm : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m r = reg st1.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hkeep1 hr
  have hr13_3 : reg st3.data .r13 = X.p := (hsv3.1 .r13 rfl).trans ((hkm .r13 (by simp)).trans h1'.r13)
  have hrbp_3 : reg st3.data .rbp = BitVec.ofNat 64 (2 ^ 63) :=
    (hsv3.1 .rbp rfl).trans ((hkm .rbp (by simp)).trans h1'.rbp)
  have hrsp3' : rspOf st3.data = fb m0 + 8#64 := by rw [hrsp3]; exact congrArg (· + 8#64) hrspm
  -- `entry`'s read (262).
  have hwfP : ∀ (d : MachineData), d.dmem = M2 → (Env.ofMachine d [(X.p, poolBytes)]).WFRo := fun d hd ↦
    (Env.wf_of (env := Env.ofMachine d [(X.p, poolBytes)])
      ⟨⟨by show Mapped d.dmem _ _; rw [hd]; exact hJ2.mapped, hJ2.nw⟩, trivial⟩
      (List.pairwise_singleton _ _)).toWFRo
  have hmP : ∀ (d : MachineData), reg d .r13 = X.p → Match (Env.ofMachine d [(X.p, poolBytes)]) joinS d :=
    fun d h13 ↦ match_ofMachine ⟨rfl, trivial⟩
      ⟨by show reg d .r13 = X.p + BitVec.ofInt 64 0; rw [h13, Trace.add_ofInt_zero], trivial⟩
      trivial trivial trivial
  have hL256 : ∀ (d : MachineData), d.dmem = M2 →
      (Env.ofMachine d [(X.p, poolBytes)]).load 0 256 8 = BitVec.ofNat 64 0 := fun d hd ↦
    eval_load (by show WordAt d.dmem _ _ _; rw [hd]; exact hJ2.entry)
  have hL384 : ∀ (d : MachineData), d.dmem = M2 →
      (Env.ofMachine d [(X.p, poolBytes)]).load 0 384 8 = BitVec.ofNat 64 0 := fun d hd ↦
    eval_load (by show WordAt d.dmem _ _ _; rw [hd]; exact hJ2.exited)
  obtain ⟨hax4, hmem4, h13_4, hk4⟩ := join0Facts
  refine walk_then hp wJoin0 (hwfP st3.data rfl) ⟨trivial, trivial⟩ (hpc3.trans hret2)
    (hmP st3.data hr13_3) ⟨fun st4 h4 ↦ ?_, trivial⟩
  obtain ⟨hm4, -, hpc4⟩ := h4
  have hd4 : st4.data.dmem = M2 := hm4.dmem_eq_ro (hwfP st3.data rfl) hmem4
  have hk4' : ∀ r ∈ [Reg64.rsp, .rbp], reg st4.data r = reg st3.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hk4 hr
  have hrax4 : reg st4.data .rax = BitVec.ofNat 64 0 := (hm4.regs _ _ hax4).trans (hL256 _ rfl)
  have hr13_4 : reg st4.data .r13 = X.p :=
    (hm4.regs _ _ h13_4).trans (by show X.p + BitVec.ofInt 64 0 = X.p; rw [Trace.add_ofInt_zero])
  -- `CLOSED` set (264).
  refine walk_cases hp wClose (hwfP st4.data hd4)
    (fun lf hlf ↦ retOk_of_isAt (closeLeaves _ wClose lf hlf).1) hpc4 (hmP st4.data hr13_4)
    fun lf hlf st5 h5' ↦ ?_
  obtain ⟨hm5, hcs5, hpc5⟩ := h5'
  rcases (closeLeaves _ wClose lf hlf).2 with ⟨hst5, hmem5, hwi5, h13_5, hk5⟩ | hb | hb
  rotate_left
  · have hev' := mem_of_allOf hcs5 hb
    revert hev'
    simp only [SBool.eval, Sym.eval]
    show CmpOp.apply .eq .W64 (reg st4.data .rax) ((Env.ofMachine st4.data _).load 0 256 8) = false → _
    rw [hrax4, hL256 _ hd4]
    intro hev'
    exact absurd hev' (by decide)
  · have hev' := mem_of_allOf hcs5 hb
    revert hev'
    simp only [SBool.eval, Sym.eval]
    show CmpOp.apply .eq .W64 ((Env.ofMachine st4.data _).load 0 384 8)
      (BinOp.apply .bzhi .W64 (reg st4.data .rax) (BinOp.apply .merge .W8
        (BinOp.apply .or .W64 (reg st4.data .rax) (reg st4.data .rbp)) (BitVec.ofNat 64 63))) = false → _
    rw [hrax4, hL384 _ hd4, (hk4' .rbp (by simp)).trans hrbp_3]
    intro hev'
    exact absurd hev' (by decide)
  rw [hst5] at hpc5
  have hwf4 := hwfP st4.data hd4
  have hd5o : ∀ q, ¬ InRange X.p poolBytes q → st5.data.dmem.get? q = M2.get? q := fun q hq ↦ by
    rw [get?_of_unwritten hm5 hwf4 hwi5 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq hin]
    show st4.data.dmem.get? q = _
    rw [hd4]
  have hd5p : ∀ i < poolBytes, (i < 256 ∨ 264 ≤ i) →
      st5.data.dmem.get? (X.p + BitVec.ofNat 64 i) = M2.get? (X.p + BitVec.ofNat 64 i) := fun i hi hi' ↦ by
    rw [region_byte hm5 (r := 0) rfl hi (by rw [hmem5]; simp only [findWrite]; split <;> first | rfl | omega)]
    show st4.data.dmem.get? _ = _
    rw [hd4]
  have hk25 : Kept M2 st5.data.dmem := fun q hq ↦ hm5.kept_ro hwf4 q (by
    show (st4.data.dmem.get? q).isSome; rw [hd4]; exact hq)
  set M5 := st5.data.dmem with hM5d
  have hrsp5 : reg st5.data .rsp = fb m0 + 8#64 :=
    (reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hk5 (by simp)).trans
      ((hk4' .rsp (by simp)).trans hrsp3')
  have hr13_5 : reg st5.data .r13 = X.p :=
    (hm5.regs _ _ h13_5).trans (by show X.p + BitVec.ofInt 64 0 = X.p; rw [Trace.add_ofInt_zero])
  -- Words of the frame and the `Pool` at `M5`.
  have hFW : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 312 → WordAt M1 (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt M5 (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h1' h2' hw ↦ hw.of_agree fun j hj ↦ by
    rw [FillDbl.addr_ofNat_add]
    have hin : InRange (fb m0) 312 (fb m0 + BitVec.ofNat 64 (o + j)) := FillTab.inRange_add_of_lt (by omega)
    have hq0 := hb0.fb_scratch hin
    rw [hd5o _ fun hp' ↦ hnscD _ hq0 (hPMs (.inl hp')), hkDf _ hq0 (by rw [fb_off hb0 (by omega)]; omega)]
  have hPW : ∀ {o n v : Nat}, 264 ≤ o → o + n ≤ poolBytes → WordAt M2 (X.p + BitVec.ofNat 64 o) n v →
      WordAt M5 (X.p + BitVec.ofNat 64 o) n v := fun {o n v} h1' h2' hw ↦ hw.of_agree fun j hj ↦ by
    rw [FillDbl.addr_ofNat_add]
    exact hd5p _ (by omega) (.inr (by omega))
  have hgpcS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (FillTab.inRange_add_of_lt hi))
  have hgpcM5 : NoPanic M5 := hJ2.noPanic.of_agree fun i hi ↦
    hd5o _ fun hp' ↦ hpp.not_statics (.inl hp') (hgpcS i hi)
  -- The release's walk (280).
  let env5 : Env := { Env.ofMachine st5.data [(fb m0, 312), (X.p, poolBytes),
    (addrOf globalPanicCountLabel, 8)] with roRegions := [2] }
  have hfm5 : Mapped M5 (fb m0) 312 := fun i hi ↦ hk25 _ (hsv3.2 _ (hk2 _ (hfm i hi)))
  have hwf5 : env5.WFRo := by
    refine Env.wf_of_ro (env := env5) ⟨⟨hfm5, hFnw⟩,
      ⟨fun i hi ↦ hk25 _ (hJ2.mapped i hi), hJ2.nw⟩,
      ⟨hgpcM5.1, hJ2.panicNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1' h2'
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1').1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2').1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env5, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (fb m0) 312 X.p poolBytes :=
      EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
        hnscD _ (hb0.fb_scratch hin) (hPMs (.inl (FillTab.inRange_add_of_lt hj)))
    have h02 : Apart (fb m0) 312 (addrOf globalPanicCountLabel) 8 :=
      EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
        hnscD _ (hb0.fb_scratch hin) (hStat (hgpcS j hj)).1
    have h12 : Apart X.p poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hpp.not_statics (.inl hin) (hgpcS i hi)
    rcases hr01 with rfl | rfl <;> cases h1'
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2'
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2'
      · exact apart_symm h01
      · exact h12
  have hw32 : WordAt M1 (fb m0 + BitVec.ofNat 64 32) 8 sl.toNat :=
    hfrW (.inl ⟨by decide, by decide⟩) (h.words (fb m0 + BitVec.ofNat 64 32, sl.toNat) (by simp [goWords, tlsWords]))
  have hw40 : WordAt M1 (fb m0 + BitVec.ofNat 64 40) 8 X.T :=
    hfrW (.inl ⟨by decide, by decide⟩) (h.words (fb m0 + BitVec.ofNat 64 40, X.T) (by simp [goWords, tlsWords]))
  have hL56 : env5.load 0 56 8 = X.p + BitVec.ofNat 64 poolDispatchLock := by
    rw [eval_load (hFW (o := 56) (by decide) (by decide) hM1.lockW), Trace.ofNat_toNat']
  have hL16 : env5.load 0 16 8 = X.it := by
    rw [eval_load (hFW (o := 16) (by decide) (by decide) hM1.itW), Trace.ofNat_toNat']
  have hL32 : env5.load 0 32 8 = sl := by
    rw [eval_load (hFW (o := 32) (by decide) (by decide) hw32), Trace.ofNat_toNat']
  have hL40 : env5.load 0 40 8 = BitVec.ofNat 64 X.T := eval_load (hFW (o := 40) (by decide) (by decide) hw40)
  have hLg : env5.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt M5 (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
                  rw [BitVec.add_zero]; exact hgpcM5)
  have hL544 : env5.load 1 544 4 = BitVec.ofNat 64 0 := eval_load (hPW (by decide) (by decide) hJ2.panicFutex)
  have hL548 : env5.load 1 548 1 = BitVec.ofNat 64 0 := eval_load (hPW (by decide) (by decide) hJ2.panicPoison)
  have hL536 : env5.load 1 536 4 = BitVec.ofNat 64 1 := eval_load (hPW (by decide) (by decide) hJ2.lock)
  have hL552 : env5.load 1 552 8 = BitVec.ofNat 64 0 := eval_load (hPW (by decide) (by decide) hJ2.payload)
  have hm5' : Match env5 unlockS st5.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · exact hrsp5
    · show reg st5.data .r13 = X.p + BitVec.ofInt 64 0
      rw [hr13_5, Trace.add_ofInt_zero]
    · show env5.load 0 56 8 = X.p + BitVec.ofInt 64 536
      rw [hL56]; rfl
  have c_g : gpcU.eval env5 = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env5.load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env5.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLg]; decide
  have c_pp : ppU.eval env5 = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env5.load 1 548 1))
      (UnOp.apply (.zext .W8) .W32 (env5.load 1 548 1))) (BitVec.ofNat 64 0)) = false
    rw [hL548]; decide
  have c_pl : plU.eval env5 = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env5.load 1 544 4) = true
    rw [hL544]; decide
  have c_l2 : l2U.eval env5 = false := by
    show CmpOp.apply .eq .W32 (env5.load 1 536 4) (BitVec.ofNat 64 2) = false
    rw [hL536]; decide
  have c_np : npU.eval env5 = true := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env5.load 1 552 8) (env5.load 1 552 8))
      (BitVec.ofNat 64 0) = true
    rw [hL552]; decide
  refine walk_cases hp wUnlock hwf5
    (fun lf hlf ↦ retOk_of_isAt (unlockLeaves _ wUnlock lf hlf).1) hpc5 hm5' fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  rcases (unlockLeaves _ wUnlock lf hlf).2 with ⟨hst6, hsp6, hbx6, h13_6, h14_6, hmem6, hwi6⟩ | ⟨c, hc, hcin⟩
  swap
  · have hev' := mem_of_allOf hcs6 hcin
    simp only [unlockBad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [c_g] at hev'; cases hev'
    · rw [c_pp] at hev'; cases hev'
    · rw [c_pl] at hev'; cases hev'
    · rw [c_l2] at hev'; cases hev'
    · rw [c_np] at hev'; cases hev'
  rw [hst6] at hpc6
  -- At the dispatch's end (340).
  set M6 := st6.data.dmem with hM6d
  have hb1 : env5.regions[1]? = some (X.p, poolBytes) := rfl
  have hd6o : ∀ q, ¬ InRange X.p poolBytes q → M6.get? q = M5.get? q := fun q hq ↦
    get?_of_unwritten hm6 hwf5 hwi6 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb; cases hb; exact hq hin
  have hd6p : ∀ i < poolBytes, ¬ JoinOff i →
      M6.get? (X.p + BitVec.ofNat 64 i) = M5.get? (X.p + BitVec.ofNat 64 i) := fun i hi hj ↦ by
    unfold JoinOff at hj
    exact region_byte hm6 hb1 hi (by
      rw [hmem6]
      simp only [findWrite, true_and, show ¬ (536 ≤ i ∧ i < 536 + 4) by omega,
        show ¬ (544 ≤ i ∧ i < 544 + 4) by omega, show ¬ (552 ≤ i ∧ i < 552 + 8) by omega, ite_false])
  have hk26 : Kept M2 M6 := fun q hq ↦ hm6.kept_ro hwf5 q (hk25 q hq)
  have hw6 : ∀ {o n : Nat}, o + n ≤ poolBytes → n ≤ 8 → wroteAt 1 o n (.lit 0) lf.S.mem = true →
      WordAt M6 (X.p + BitVec.ofNat 64 o) n 0 := fun ho hn hw ↦ by
    have := wordAt_of_bytesAt_n (x := BitVec.ofNat 64 0) (n := _)
      (hm6.bytesAt_write hb1 ho (v := .lit 0) (wroteAt_get hw)) (Nat.pow_pos (by decide))
    exact this
  -- Off the pool, `M6` is `M2`.
  have h26o : ∀ q, ¬ InRange X.p poolBytes q → M6.get? q = M2.get? q := fun q hq ↦
    (hd6o q hq).trans (hd5o q hq)
  have hpool6 : 2 ≤ X.T → PoolAt X.p X.wp X.T M6 := fun _ ↦ by
    refine PoolAt.of_join hpz (fun q hq ↦ hk26 q (hsv3.2 q (hkd1 q hq))) (fun i hi hp' hj ↦ ?_)
      (fun q hq ↦ ?_) (fun q hq ↦ ?_) (hw6 (by decide) (by decide) (by rw [hmem6]; decide))
      (hw6 (by decide) (by decide) (by rw [hmem6]; decide))
      (hw6 (by decide) (by decide) (by rw [hmem6]; decide))
    · unfold PubOff at hp'
      unfold JoinOff at hj
      rw [hd6p i hi (by unfold JoinOff; omega), hd5p i hi (by omega),
        hkDs _ (.inl ⟨hT, .inl (FillTab.inRange_add_of_lt hi)⟩) (hncnt i hi (by omega))]
      exact hM1.pool i hi (by unfold PubOff; omega)
    · have hnp : ¬ InRange X.p poolBytes q := fun hin ↦
        not_inRange_of_apart hpp.workers (PoolAt.bytes hpz).2 (PoolAt.array hpz).2 hq hin
      rw [h26o q hnp, hkDs q (.inl ⟨hT, .inr (.inl hq)⟩) fun hc ↦ hnp (hcsub q hc)]
      refine hM1.agree q (fun he ↦ hpp.itApart (.inr (.inl (he ▸ hq)))) fun hb ↦ hb.elim
        (fun ⟨hsc, _⟩ ↦ hnscD q (hsr hsc) (hPMs (.inr (.inl hq)))) fun hpo ↦ ?_
      rcases hpo.2 with hin | ⟨j, hj, ho, hin⟩
      · exact hnp hin
      · have := (hpp.parker j hj ho).2 (q - parkerOf dz X.wp j).toNat hin
        rw [addr_of_sub'] at this
        exact this.2 hq
    · obtain ⟨a, b, c⟩ := hStat hq
      have hnp : ¬ InRange X.p poolBytes q := fun hin ↦ b (.inl hin)
      rw [h26o q hnp, hkDs q (.inr (.inr (.inl (.inl hq)))) fun hc ↦ hnp (hcsub q hc)]
      exact hag1 q a b c
  have hrsp6 : rspOf st6.data = fb m0 + 8#64 := by
    show st6.data.regs.get64 .rsp = _
    rw [hm6.regs _ _ hsp6]
    rfl
  have hdf6 : st6.data.df = false :=
    hm6.df.trans (hm5.df.trans (hm4.df.trans hdf3))
  have hdone := claims_done hb0 he h (B := PB S m0 X dz)
    (fun q hq ↦ hq.imp_left fun ⟨hsc, hlt⟩ ↦ ⟨hsc, by omega⟩) (d1 := m) (d2 := st3.data)
    (fun q hqi hb ↦ hM1.agree q hqi hb) hkd1 (fun q hq ↦ ?_) hran hstep hnew hsv3.2 (st2 := st6)
    (fun q hqi hb ↦ h26o q fun hin ↦ hb (.inr ⟨hT, .inl hin⟩)) hk26 hpool6 hpc6 hrsp6 hdf6
    ((hm6.regs _ _ h14_6).trans hL16) ((hm6.regs _ _ hbx6).trans hL40) ((hm6.regs _ _ h13_6).trans hL32)
  · exact tail_spec hp hfree hb0 he.rsp16 hdone
  · rcases hq with ((hsc | hc | hrm) | hf)
    · have hq0 := hscD (FillTab.scratchRet_of_scratch hsc)
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hrspm, h5]; omega), hrspm] at hsc
      refine .inl ⟨?_, hsc.2⟩
      rw [hb0.scratchRet_iff] at hq0
      rw [hb0.scratch_iff']
      rw [h5] at hsc
      omega
    · rw [hrdi] at hc
      exact .inr (.inl ⟨hT, .inl (hcsub q hc)⟩)
    · exact .inr (.inr hrm)
    · exact hf.elim

end

end ProverX64V3Clmul.Mle.EvalPar
