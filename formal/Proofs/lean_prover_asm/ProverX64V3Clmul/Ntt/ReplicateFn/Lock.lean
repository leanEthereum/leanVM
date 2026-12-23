module

public import ProverX64V3Clmul.Ntt.ReplicateFn.Inline

/-!
# `replicate`'s pool path: the dispatch lock and the wake loop (x86-64)

From `POOL`'s test (directive 68, `AtGo`) with two tasks and two threads (`pool_lock`): `POOL` initialized,
the dispatch lock taken, no panic, the lock not poisoned, the job's words written (the environment
`fb + 48`, the vtable, the tasks), the counters `0`, the generation incremented; to the wake loop's setup
(238). Then (`pool_wake`) R13 the workers' array, RBX `0`, R15 `24 (T - 1)` (`wWake0`), and the wake loop
through `syscall`'s GOT slot (`wake_loopG` with `replWake`) to `drain`'s call (105). Along both, memory is the
entry's but at the `Pool`'s publication offsets, the started workers' parker words and the futex wake's
stack (`AtPub`).
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of)
open ProverAsm.Commit.X64.Absorb (and_self_apply)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_apply shl_apply eq_apply wordAt_of_bytesAt apart_of_not_inRange
  apart_symm)
open ProverX64V3Clmul.Runtime.WakeLoop (WCtx GotCtx WHeadG WDoneG wakeSt wakeSt_toNat wake_loopG)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

section
variable [Host]

/-- **On the pool's path** (directive `i`): RSP `fb + 8`, R14 the `Pool`, R12 `CLOSED`, RBP the "was
panicking" flag `0`; the run's invariant with the runtime at `σ1`; the frame, `IN_TASK`'s address at
`fb + 24`; the window as at the entry; the `Pool` the entry's but at the publication's offsets, the workers'
array the entry's; the job's words (the environment `fb + 48`, the vtable, the tasks), the counters `0`, the
dispatch lock taken. -/
structure AtPub (i k : Nat) (rt : Runtime) (X : RX) (σ1 : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = X.fb + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = X.pool
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 63)
  rbp : reg st.data .rbp = BitVec.ofNat 64 0
  inv : RInv rt X σ1 X.sc.lines st.data.dmem
  frame : FrameAt X st.data.dmem
  itSlot : KeccakF.WordAt st.data.dmem (X.fb + BitVec.ofNat 64 24) X.it
  win : ∀ q, InRange X.w X.winB q → st.data.dmem.get? q = X.m0.dmem.get? q
  pool : ∀ j < poolBytes, ¬ PubOff j →
    st.data.dmem.get? (X.pool + BitVec.ofNat 64 j) = X.m0.dmem.get? (X.pool + BitVec.ofNat 64 j)
  arr : ∀ q, InRange X.wp (workerBytes * X.T) q → st.data.dmem.get? q = X.m0.dmem.get? q
  data : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolJob) 8 X.env.toNat
  vt : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf replicateVtableLabel).toNat
  tasks : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 (poolJob + 16)) 8 (ntask X.cap)
  counter : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolCounter) 8 0
  entry : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolEntry) 8 0
  exited : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolDispatchLock) 4 1

end

end

/-! ## A walk's bytes -/

public section

/-- A byte of a walk's region that no write covers is as before. -/
theorem region_byte [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {i : Nat} (hi : i < sz)
    (hn : findWrite r i S'.mem = none) : d'.dmem.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (b + BitVec.ofNat 64 i) := by
  have := hm.mem r b sz hb i hi
  unfold memByte at this
  rw [hn] at this
  exact this

/-- A write of `n` bytes of a value below `256 ^ n` leaves the word. -/
theorem wordAt_of_bytesAt_n {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (Sym.byteOf x))) (hx : x.toNat < 256 ^ n) :
    WordAt d a n x.toNat := by
  refine wordAt_of_digits hx fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

end

/-! ## The pool's memory along the run -/

public section

variable [Kraken.Labels] {rt : Runtime} {X : RX}

/-- A byte a dispatch reads off the pool's memory is the entry's along the run. -/
theorem RInv.reads {σc : RtState} {lc : Nat → BitVec 64 × Nat} {d : DataMem} (h : X.Pre rt)
    (hi : RInv rt X σc lc d) {q : BitVec 64} (hq : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q)
    (hnp : ¬ PoolMem X.pool X.wp X.T X.m0.dmem q) (hm : (X.m0.dmem.get? q).isSome) : d.get? q = X.m0.dmem.get? q :=
  hi.same q (h.reads_not_chg hq hnp hm)

/-- A word a dispatch reads off the pool's memory is the entry's along the run. -/
theorem RInv.readsW {σc : RtState} {lc : Nat → BitVec 64 × Nat} {d : DataMem} (h : X.Pre rt)
    (hi : RInv rt X σc lc d) {a : BitVec 64} {n v : Nat}
    (hr : ∀ i < n, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (a + BitVec.ofNat 64 i) ∧
      ¬ PoolMem X.pool X.wp X.T X.m0.dmem (a + BitVec.ofNat 64 i)) (hw : WordAt X.m0.dmem a n v) :
    WordAt d a n v :=
  hw.of_agree fun i hi' ↦ hi.reads h (hr i hi').1 (hr i hi').2 (hw.1 i hi')

omit [Kraken.Labels] in
theorem inRange_add_of {a : BitVec 64} {N i : Nat} (hi : i < N) : InRange a N (a + BitVec.ofNat 64 i) :=
  inRange_add_lt hi

/-- **The pool between two dispatches, along the run** where the pool's memory is the entry's. -/
theorem RInv.poolAt {σc : RtState} {lc : Nat → BitVec 64 × Nat} {d : DataMem} (h : X.Pre rt)
    (hi : RInv rt X σc lc d) (hpm : ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → d.get? q = X.m0.dmem.get? q) :
    PoolAt X.pool X.wp X.T d :=
  ProverAsm.Runtime.PoolAt.of_agree h.poolAt fun q hq hm ↦ by
    by_cases hp : PoolMem X.pool X.wp X.T X.m0.dmem q
    · exact hpm q hp
    · refine hi.reads h ?_ hp hm
      rcases hq with hq | hq | hq
      · exact absurd hq hp
      · exact .inr (.inr (.inl (by unfold poolStaticBytes; exact hq)))
      · exact .inr (.inr (.inr (.inr hq)))

/-- The frame is apart from the bytes a dispatch reads. -/
theorem fb_apart_reads (h : X.Pre rt) (hS : 176 ≤ X.S) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hr : ∀ i < n, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (a + BitVec.ofNat 64 i)) : Apart X.fb 184 a n := by
  obtain ⟨-, -, -, -, hFnw⟩ := h.geo hS
  exact ProverX64V3Clmul.Mle.EqTabSer.apart_of_out (by decide) hn hFnw fun j hj hin ↦
    (h.reads (hr j hj)).1 (h.fb_scratchRet hS hin)

omit [Kraken.Labels] in
/-- The frame's bytes `FrameAt` reads are the frame's. -/
theorem frameBytes_fb (hFnw : NoWrap X.fb 184) {q : BitVec 64} (hq : FrameBytes X q) : InRange X.fb 184 q := by
  unfold NoWrap at hFnw
  have := frameBytes_toNat hFnw hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff hFnw]
  omega

/-- `IN_TASK` is no byte of the `Pool`. -/
theorem it_not_pool (h : X.Pre rt) : ¬ InRange X.pool poolBytes X.it := fun hin ↦ h.poolPre.itApart (.inl hin)

/-- A byte of the frame is no byte a dispatch reads. -/
theorem fb_not_reads (h : X.Pre rt) (hS : 176 ≤ X.S) {q : BitVec 64} (hq : InRange X.fb 184 q) :
    ¬ DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q := fun hr ↦ (h.reads hr).1 (h.fb_scratchRet hS hq)

end

/-! ## The lock -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

/-- **The dispatch lock and the job's words**: from `POOL`'s test with two tasks and two threads, to the
wake loop's setup, R15 the workers' bytes. -/
theorem pool_lock (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) {σ1 : RtState}
    {st : MachineState} (hA : AtGo 68 k rt X σ1 st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtPub 238 k rt X σ1 st' ∧ reg st'.data .r15 = BitVec.ofNat 64 (24 * X.T)) st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  set d := st.data.dmem with hd
  have hpm : ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → d.get? q = X.m0.dmem.get? q :=
    fun q hq ↦ hA.pool q ⟨hT, hq⟩
  have hpa : PoolAt X.pool X.wp X.T d := hA.inv.poolAt h hpm
  have PP := h.poolPre
  have hPS : ∀ i < poolStaticBytes, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (addrOf poolLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inl (inRange_add_lt hi)))
  have hGS : ∀ i < 8, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inr (.inr (inRange_add_lt hi))))
  have hPm : ∀ i < poolBytes, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (X.pool + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inl (.inl (inRange_add_lt hi))
  have hgnw : NoWrap (addrOf globalPanicCountLabel) 8 := by rw [← panicCountAddr_eq]; exact h.panicFree.1.1
  let env : Env := { Env.ofMachine st.data [(X.fb, 184), (addrOf poolLabel, poolStaticBytes),
    (addrOf globalPanicCountLabel, 8), (X.pool, poolBytes)] with roRegions := [1, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨NativeRustcX64.Mapped.of_kept hFmap hA.inv.kept, hFnw⟩,
      ⟨ProverX64V3Clmul.Runtime.PoolAt.staticMapped hpa, h.shared.2.2.1⟩,
      ⟨hpa.2.2.2.2.2.2.2.2.2.2.2.2.1, hgnw⟩,
      ⟨(ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).1, (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne e1 e2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp e1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp e2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 := fb_apart_reads h hS (by decide) hPS
    have h02 := fb_apart_reads h hS (by decide) hGS
    have h03 := fb_apart_reads h hS (by decide) hPm
    have h31 : Apart X.pool poolBytes (addrOf poolLabel) poolStaticBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (PP.statics _ (.inl hin)).1
        (.inr (.inl (inRange_add_lt (by unfold poolStaticBytes at hi; omega))))
    have h32 : Apart X.pool poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (PP.statics _ (.inl hin)).2 (inRange_add_lt hi)
    rcases hr03 with rfl | rfl <;> cases e1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases e2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases e2
      · exact apart_symm h03
      · exact h31
      · exact h32
  have hLp : env.load 1 0 8 = X.pool := by
    rw [eval_load (v := X.pool.toNat) (by
      show WordAt d (addrOf poolLabel + BitVec.ofNat 64 0) 8 X.pool.toNat
      rw [BitVec.add_zero]; exact hpa.1), Trace.ofNat_toNat']
  have hm0 : Match env lockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = X.fb + BitVec.ofInt 64 8
      exact hA.rsp
    · show env.load 1 0 8 = X.pool + BitVec.ofInt 64 0
      rw [hLp, Trace.add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 := eval_load hpa.2.1
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by
      show WordAt d (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
      rw [BitVec.add_zero]; exact ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa)
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (ProverX64V3Clmul.Runtime.PoolAt.lock hpa)
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 := eval_load (ProverX64V3Clmul.Runtime.PoolAt.poison hpa)
  have hLlen : env.load 3 584 8 = BitVec.ofNat 64 X.T := eval_load (ProverX64V3Clmul.Runtime.PoolAt.workers hpa).2
  have h24 : 24 * X.T < 2 ^ 64 :=
    mul24_lt (by have := (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  have hTlt : X.T < 2 ^ 64 := by omega
  have c_once : ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 1 8 4) (.load 1 8 4)) (.lit 0)).not).eval env =
      false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
      (BitVec.ofNat 64 0)) = false
    rw [hLonce]; decide
  have c_lock : (SBool.cmp .eq .W32 (.lit 0) (.load 3 536 4)).eval env = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 3 536 4) = true
    rw [hLlock]; decide
  have c_panic : ((SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
      (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpanic]; decide
  have c_poison : ((SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 3 540 1))
      (.un (.zext .W8) .W32 (.load 3 540 1))) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpoison]; decide
  have c_len : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 3 584 8) (.load 3 584 8)) (.lit 0)).eval env =
      decide (X.T = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 3 584 8) (env.load 3 584 8))
      (BitVec.ofNat 64 0) = _
    rw [hLlen, and_self_apply, eq_apply hTlt (by decide)]
  have e24 : wBytesS.eval env = BitVec.ofNat 64 (24 * X.T) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 2)) = _
    rw [hLlen, shl_apply _ _ (by decide), ProverX64V3Clmul.Trace.mul_apply, add_ofNat_apply]
    congr 1
    omega
  have c_24 : ((SBool.cmp .eq .W64 wBytesS (.lit 24)).not).eval env = !decide (X.T = 1) := by
    show (!CmpOp.apply .eq .W64 (wBytesS.eval env) (BitVec.ofNat 64 24)) = _
    rw [e24, eq_apply h24 (by decide)]
    simp only [Bool.not_inj_iff, decide_eq_decide]
    omega
  refine walk_then hp wLock hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    hA.pc hm0 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_once] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_panic] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poison] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_len] at hc1
    have := of_decide_eq_true hc1; omega
  · rintro st' ⟨hm', -, hpc'⟩
    obtain ⟨hsp, h14, h12, h15, hbp, hwi⟩ := lockFacts
    have hb3 : env.regions[3]? = some (X.pool, poolBytes) := rfl
    obtain ⟨hpw, w512, w520, w528, w128, w256, w384, w536⟩ := lockWrites
    set d' := st'.data.dmem with hd'
    -- Off the `Pool` memory is as before; in the `Pool`, but at the publication's offsets.
    have hoff : ∀ q, ¬ InRange X.pool poolBytes q → d'.get? q = d.get? q := fun q hq ↦
      Trace.get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb3] at hb; cases hb; exact hq hin
    have hpool : ∀ j < poolBytes, ¬ PubOff j →
        d'.get? (X.pool + BitVec.ofNat 64 j) = d.get? (X.pool + BitVec.ofNat 64 j) := fun j hj hn ↦
      region_byte hm' hb3 hj (keepsOff_none hpw hj (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        unfold PubOff at hn
        rintro ab (rfl | rfl | rfl | rfl | rfl) <;> simp only <;> omega))
    have hk : Kept d d' := hm'.kept_ro hwf
    have hsame : SameOutside d d' fun q ↦ InRange X.pool poolBytes q := fun q hq ↦ hoff q hq
    have hinv : RInv rt X σ1 X.sc.lines d' :=
      hA.inv.writes h hk fun q hq ↦ hoff q fun hin ↦ hq (.inr (.inr (.inr ⟨hT, .inl hin⟩)))
    have hnfb : ∀ q, InRange X.fb 184 q → ¬ InRange X.pool poolBytes q := fun q hq hin ↦
      fb_not_reads h hS hq (.inl (.inl hin))
    have hw8 : ∀ {o : Nat} {v : Sym}, o + 8 ≤ poolBytes → wroteAt 3 o 8 v wLock.S4.mem = true →
        WordAt d' (X.pool + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
      fun ho hw ↦ wordAt_of_bytesAt (hm'.bytesAt_write hb3 ho (wroteAt_get hw))
    have htn := (ntask_lt h).1
    refine .done _ ⟨⟨hpc', (hm'.regs .rsp _ hsp).trans (by show X.fb + BitVec.ofInt 64 8 = _; rfl),
      hm'.df.trans hA.df, (hm'.regs .r14 _ h14).trans hLp, hm'.regs .r12 _ h12, hm'.regs .rbp _ hbp, hinv,
      hA.frame.of_agree fun q hq ↦ hoff q (hnfb q ?_), fun j hj ↦ ?_, fun q hq ↦ ?_, fun j hj hn ↦ ?_, fun q hq ↦ ?_,
      hw8 (o := 512) (v := .ptr 0 48) (by decide) w512, hw8 (o := 520) (by decide) w520, ?_,
      hw8 (o := 128) (v := .lit 0) (by decide) w128, hw8 (o := 256) (v := .lit 0) (by decide) w256,
      hw8 (o := 384) (v := .lit 0) (by decide) w384,
      wordAt_of_bytesAt_n (x := BitVec.ofNat 64 1) (n := 4)
        (hm'.bytesAt_write hb3 (o := 536) (v := .lit 1) (by decide) (wroteAt_get w536)) (by decide)⟩,
      (hm'.regs .r15 _ h15).trans e24⟩
    · exact frameBytes_fb hFnw hq
    · refine bytesAt_fb (fun i hi ↦ ?_) hA.itSlot j hj
      have hi8 : i < 8 := by simpa using hi
      exact hoff _ (hnfb _ (inRange_add_lt (by omega)))
    · exact (hoff q fun hin ↦ (h.reads (.inl (.inl hin))).2.2.2
        ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩).trans (hA.win q hq)
    · exact (hpool j hj hn).trans (hpm _ (.inl (inRange_add_lt hj)))
    · exact (hoff q fun hin ↦ not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2
          (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2 hq hin).trans (hpm q (.inr (.inl hq)))
    · have := hw8 (o := 528) (v := .reg .r15) (by decide) w528
      rwa [show (Sym.reg .r15).eval env = BitVec.ofNat 64 (ntask X.cap) from hA.r15, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt htn] at this
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_24] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    omega
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1; cases hc1

end

/-! ## The wake loop -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

omit [Host] in
/-- The futex wake's stack, below the frame's `fb + 8`, is the entry's stack. -/
theorem wakeSt_stack [Kraken.Labels] (h : X.Pre rt) {Sw : Nat} (hSw : Sw + 176 ≤ X.S) {q : BitVec 64}
    (hq : wakeSt (X.fb + 8#64) Sw q) : scratch X.m0 X.S q ∧ q.toNat < X.fb.toNat + 8 := by
  obtain ⟨hfb, h1, h2, -, -⟩ := h.geo (by omega)
  have hst := h.stackOk
  have hsb : (rspOf X.m0 - BitVec.ofNat 64 X.S).toNat = (rspOf X.m0).toNat - X.S := toNat_sub_of hst.1
  have hS1 := hst.1
  have hF : (X.fb + 8#64).toNat = X.fb.toNat + 8 := toNat_add (by omega)
  have e := wakeSt_toNat (F := X.fb + 8#64) (Sw := Sw) (by rw [hF]; omega)
  unfold wakeSt at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e, hF]; omega), e, hF] at hq
  refine ⟨?_, by omega⟩
  unfold scratch
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb]
  omega

/-- **The wake loop**: from its setup (238) to `drain`'s call (105), the started workers woken. -/
theorem pool_wake (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) {Sw : Nat}
    (hSw : Sw + 176 ≤ X.S) (hwake : FutexWakeSpec Sw) {σ1 : RtState} {st : MachineState}
    (hA : AtPub 238 k rt X σ1 st) (h15 : reg st.data .r15 = BitVec.ofNat 64 (24 * X.T)) :
    Eventually (step1 Host.exe) (AtPub 105 k rt X σ1) st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  set d := st.data.dmem with hd
  have PP := h.poolPre
  have hpa0 := h.poolAt
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa0).2
  have hk0 : Kept X.m0.dmem d := hA.inv.kept
  have h24 : 24 * X.T < 2 ^ 64 :=
    mul24_lt (by have := (ProverX64V3Clmul.Runtime.PoolAt.array hpa0).2; unfold NoWrap workerBytes at this; omega)
  -- The setup's walk.
  let env : Env := Env.ofMachine st.data [(X.pool, poolBytes)]
  have hwf : env.WFRo := (Env.wf_of (env := env)
    ⟨⟨fun i hi ↦ hk0 _ ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa0).1 i hi), hpnw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env wake0S st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨by show reg st.data .r14 = X.pool + BitVec.ofInt 64 0; rw [hA.r14, Trace.add_ofInt_zero], trivial⟩
    trivial trivial trivial
  have hwpW : WordAt d (X.pool + BitVec.ofNat 64 poolWorkers) 8 X.wp.toNat :=
    wordAt_pool (X := PubOff) hA.pool (by decide) (fun j _ ↦ by unfold PubOff poolWorkers; omega)
      (ProverX64V3Clmul.Runtime.PoolAt.workers hpa0).1
  obtain ⟨hbx, h13, hr15, h14, hmem, hk⟩ := wake0Facts
  refine walk_then hp wWake0 hwf ⟨trivial, trivial⟩ hA.pc hm0 ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh
  have hd1 : st1.data.dmem = d := hm1.dmem_eq_ro hwf hmem
  have hkp : ∀ r ∈ [Reg64.rsp, .r12, .rbp], reg st1.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk hr
  -- The loop's context.
  have hsr : ∀ q, wakeSt (X.fb + 8#64) Sw q → scratchRet X.m0 X.S q := fun q hq ↦
    Trace.scratchRet_of_scratch (wakeSt_stack h hSw hq).1
  have hpkm : ∀ i < X.T, WordAt d (onceAddr X.wp i) 4 0 → ∀ j < 4,
      PoolMem X.pool X.wp X.T X.m0.dmem (parkerOf d X.wp i + BitVec.ofNat 64 j) := fun i hi ho j hj ↦
    .inr (.inr ⟨i, hi, once_congr hi (fun q hq ↦ (hA.arr q hq).symm) ho, by
      rw [parkerOf_congr hi hA.arr]; exact inRange_add_lt hj⟩)
  have hc : WCtx Sw (X.fb + 8#64) X.pool X.wp X.T d := by
    have hS1 := h.stackOk.1
    refine ⟨by rw [toNat_add (by omega)]; omega, PP.wakeOk.of_agree hA.arr,
      fun i hi ↦ hk0 _ ((ProverX64V3Clmul.Runtime.PoolAt.array hpa0).1 i hi),
      fun q hq ↦ hk0 _ (RX.Pre.mapped_at h.stackOk.2.2 (hsr q hq)),
      fun q hq hw ↦ (h.reads (.inl (.inr (.inl hq)))).1 (hsr q hw),
      fun i hi ho j hj hw ↦ (h.reads (.inl (hpkm i hi ho j hj))).1 (hsr _ hw),
      fun i hi ho ↦ ?_, h24⟩
    rw [parkerOf_congr hi hA.arr]
    exact Mapped.of_kept (ProverX64V3Clmul.Runtime.PoolAt.parkerMapped hpa0 hi
      (once_congr hi (fun q hq ↦ (hA.arr q hq).symm) ho)) hk0
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hgot, hgnw, -⟩ := hA.inv.rtAt.2.2.1 _ hsys
  have hg : GotCtx Sw (X.fb + 8#64) X.wp X.T d :=
    ⟨hgot, hgnw, fun j hj hw ↦ h.rtPre.2.2.2.2.2 _ hsys j hj (hsr _ hw),
      fun i hi ho j hj hin ↦ PP.got _ hsys j hj (by
        obtain ⟨jj, hjj, he⟩ := eq_add_of_inRange' hin
        rw [he]; exact hpkm i hi ho jj hjj)⟩
  have hhead : WHeadG k replWake (X.fb + 8#64) X.wp (fun r ↦ reg st1.data r) X.T Sw 0 d st1 := by
    refine ⟨hpc1, by omega, (hkp .rsp (by simp)).trans hA.rsp, hm1.df.trans hA.df, hm1.regs .rbx _ hbx, ?_,
      ?_, fun _ _ ↦ rfl, by rw [hd1]; exact Woken.refl _ _ _ _⟩
    · refine (hm1.regs .r15 _ hr15).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data .r15) = _
      rw [h15, Trace.add_apply]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · refine (hm1.regs .r13 _ h13).trans ?_
      show env.load 0 576 8 = X.wp
      rw [Trace.eval_load (v := X.wp.toNat) hwpW, Trace.ofNat_toNat']
  refine Eventually.bind (wake_loopG hp replWake hc hg hwake _ 0 rfl _ hhead) fun st2 h2 ↦ .done _ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hkeep2, hwk⟩ := h2
  set d2 := st2.data.dmem with hd2
  have hkr : ∀ r ∈ [Reg64.r12, .r14, .rbp], reg st2.data r = reg st.data r := fun r hr ↦ by
    rw [hkeep2 r (by simp [replWakeRegs]; simpa using hr)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hkp .r12 (by simp)
    · exact (hm1.regs .r14 _ h14).trans (by show X.pool + BitVec.ofInt 64 0 = _; rw [Trace.add_ofInt_zero, hA.r14])
    · exact hkp .rbp (by simp)
  -- What the loop changed: the started workers' parker words and the futex wake's stack.
  have hch : ∀ q, (Parkers X.wp X.T d q ∨ wakeSt (X.fb + 8#64) Sw q) →
      (PoolMem X.pool X.wp X.T X.m0.dmem q ∧ ¬ InRange X.pool poolBytes q ∧
        ¬ InRange X.wp (workerBytes * X.T) q) ∨ (scratch X.m0 X.S q ∧ q.toNat < X.fb.toNat + 8) := by
    rintro q (⟨i, hi, ho, hin⟩ | hw)
    · obtain ⟨jj, hjj, rfl⟩ := eq_add_of_inRange' hin
      have ho0 := once_congr hi (fun q hq ↦ (hA.arr q hq).symm) ho
      have hpk := (PP.parker i hi ho0).2 jj hjj
      rw [parkerOf_congr hi hA.arr]
      exact .inl ⟨.inr (.inr ⟨i, hi, ho0, inRange_add_lt hjj⟩), hpk⟩
    · exact .inr (wakeSt_stack h hSw hw)
  have hsame : SameOutside d d2 fun q ↦ Parkers X.wp X.T d q ∨ wakeSt (X.fb + 8#64) Sw q := hwk.2
  -- A byte off the pool's memory and below `fb + 8` is kept.
  have hkeep : ∀ q, (¬ PoolMem X.pool X.wp X.T X.m0.dmem q ∨ InRange X.pool poolBytes q ∨
      InRange X.wp (workerBytes * X.T) q) → (¬ scratch X.m0 X.S q ∨ X.fb.toNat + 8 ≤ q.toNat) →
      d2.get? q = d.get? q := fun q h1' h2' ↦ hsame q fun hx ↦ by
    rcases hch q hx with ⟨hp', hnp, hna⟩ | ⟨hs, hlt⟩
    · rcases h1' with h1' | h1' | h1'
      · exact h1' hp'
      · exact hnp h1'
      · exact hna h1'
    · rcases h2' with h2' | h2'
      · exact h2' hs
      · omega
  have hpool : ∀ j < poolBytes, d2.get? (X.pool + BitVec.ofNat 64 j) = d.get? (X.pool + BitVec.ofNat 64 j) :=
    fun j hj ↦ hkeep _ (.inr (.inl (inRange_add_lt hj)))
      (.inl fun hs ↦ (h.reads (.inl (.inl (inRange_add_lt hj)))).1 (Trace.scratchRet_of_scratch hs))
  have hPW : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d (X.pool + BitVec.ofNat 64 o) n v →
      WordAt d2 (X.pool + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_off]; exact hpool _ (by omega)
  have hfr : ∀ q, InRange X.fb 184 q → X.fb.toNat + 8 ≤ q.toNat → d2.get? q = d.get? q := fun q hq hle ↦
    hkeep q (.inl fun hp' ↦ fb_not_reads h hS hq (.inl hp')) (.inr hle)
  have hfr16 : ∀ q, FrameBytes X q → d2.get? q = d.get? q := fun q hq ↦
    hfr q (frameBytes_fb hFnw hq) (by have := frameBytes_toNat hFnw hq; omega)
  refine ⟨hpc2, by show reg st2.data .rsp = _; rw [hrsp2], hdf2, (hkr .r14 (by simp)).trans hA.r14,
    (hkr .r12 (by simp)).trans hA.r12, (hkr .rbp (by simp)).trans hA.rbp,
    hA.inv.writes h hwk.1 fun q hq ↦ hsame q fun hx ↦ hq (by
      rcases hch q hx with ⟨hp', -, -⟩ | ⟨hs, -⟩
      · exact .inr (.inr (.inr ⟨hT, hp'⟩))
      · exact .inl hs),
    hA.frame.of_agree hfr16, fun j hj ↦ ?_, fun q hq ↦ ?_, fun j hj hn ↦ (hpool j hj).trans (hA.pool j hj hn),
    fun q hq ↦ ?_, hPW (by decide) hA.data, hPW (by decide) hA.vt, hPW (by decide) hA.tasks,
    hPW (by decide) hA.counter, hPW (by decide) hA.entry, hPW (by decide) hA.exited, hPW (by decide) hA.lock⟩
  · refine bytesAt_fb (fun i hi ↦ ?_) hA.itSlot j hj
    have hi8 : i < 8 := by simpa using hi
    exact hfr _ (inRange_add_lt (by omega)) (by rw [toNat_add (by omega)]; omega)
  · refine (hkeep q (.inl fun hp' ↦ (h.reads (.inl hp')).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩)
      (.inl fun hs ↦ (h.region_byte RX.Pre.win_mem hq).1 (Trace.scratchRet_of_scratch hs))).trans (hA.win q hq)
  · exact (hkeep q (.inr (.inr hq)) (.inl fun hs ↦ (h.reads (.inl (.inr (.inl hq)))).1
      (Trace.scratchRet_of_scratch hs))).trans (hA.arr q hq)

end

end ProverX64V3Clmul.Ntt.ReplicateFn
