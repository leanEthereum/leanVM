module

public import ProverAsm.Runtime.ClaimIn
public import ProverX64V3Clmul.Pool.FinishCall.PassCtx
public import ProverX64V3Clmul.Pool.FinishCall.Window
public import ProverAsm.Runtime.PoolCarry
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Runtime.TaskRegions

/-!
# A dispatch of `segments::run`, from the lock to the release (x86-64)

All three sites dispatch by the same proof. A site gives its code (`PassCode`), its job (`PassJob`, with `JobPre`: the job's bytes against the memory where
the site starts), and `JobRuns`: the job's dispatch theorem, from `ClaimDrains` and its trampoline's confined walk, to an end `End` that the site names:
`SiteG.Effect` for the passes of `finish`, whose tasks are effects on memory (`Pub.effect`, `PoolOut.effect`).

- `SiteG.Pub`: the memory with the job published, from the store that opens the dispatch to `drain`'s call;
- `SiteG.Pub.since`, `SiteG.Pub.jobOk`, `SiteG.Pub.drainPre`: what the pool's one contract asks of the site's memory;
- `SiteG.pool_run`: from the opening to the end of the site's wait: the window up to `drain`'s call by its certificate, the wait by `Window.quiet`;
- `SiteG.pool_release`: from there, the locks released;
- `SiteG.pool_pass`: the whole, from `POOL`'s test to the pass's end (`PoolOut`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-- **A pass's dispatch code**: its lock, its window and wait, its release, one after the other. -/
structure PassCode where
  lock : LockCode
  win : Window
  unlock : UnlockCode
  opn : lock.opn = win.opn
  fin : win.ret + 17 = unlock.start
  lo : unlock.lo = lock.lo
  kb : unlock.kb = win.kb

/-- **A site's job**: the vtable, the trampoline, `n` tasks, its data at the frame's word `ed`; its bytes `J`, those that a claim reads (`Rd`) or writes
(`W`), and all that it writes (`Wr`), but for blocks that it allocates. -/
structure PassJob where
  vt : Kraken.Label
  entry : Kraken.Label
  n : Nat
  ed : Nat
  J : BitVec 64 → Prop
  Rd : BitVec 64 → Prop
  Wr : BitVec 64 → Prop
  W : Claim → BitVec 64 → Prop

namespace SiteG

section
variable [Kraken.Labels] (F : SiteG)

/-- The job that the site publishes: its data are the frame's words from `ed`. -/
abbrev jobOf (j : PassJob) : Job := ⟨F.R + BitVec.ofNat 64 j.ed, addrOf j.vt, j.n, Kraken.label! j.entry⟩

/-- **The job's bytes, against the memory where the pass starts**: the environment is in `run`'s frame, from `448` on; all else is `Still` and none
of the pool's bytes; what the job writes is none of the statics' or the threads' words; the vtable's `call` slot holds the trampoline; fewer than `2 ^ 55`
tasks. -/
structure JobPre (j : PassJob) : Prop where
  at_ : ∀ q, j.J q → InRange (F.R + BitVec.ofNat 64 448) 2000 q ∨ F.Still q
  free : 2 ≤ F.T → ∀ q, j.J q → F.Still q → ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q
  rd : ∀ q, j.Rd q → j.J q
  wr : ∀ c q, j.W c q → j.Wr q
  wrJ : ∀ q, j.Wr q → j.J q ∧ F.Still q ∧ ¬ (Statics q ∨ InRange F.cell 8 q) ∧ (2 ≤ F.T → ¬ ThreadRo q)
  vt : WordAt F.d (addrOf j.vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! j.entry).toBitVec.toNat
  vtNw : NoWrap (addrOf j.vt) (vtableCall + 8)
  vtOff : ∀ q, InRange (addrOf j.vt + BitVec.ofNat 64 vtableCall) 8 q → F.Still q ∧ ¬ j.Wr q ∧ ¬ scratchRet F.m0 F.S0 q
  tasks : j.n < 2 ^ 55
  ed : j.ed < 2448

/-- **`JobPre` with the environment anywhere above the lock's word**: in `run`'s frame, from `24` on. Every other field is `JobPre`'s. -/
structure JobPreWide (j : PassJob) : Prop where
  at_ : ∀ q, j.J q → InRange (F.R + BitVec.ofNat 64 24) 2424 q ∨ F.Still q
  free : 2 ≤ F.T → ∀ q, j.J q → F.Still q → ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q
  rd : ∀ q, j.Rd q → j.J q
  wr : ∀ c q, j.W c q → j.Wr q
  wrJ : ∀ q, j.Wr q → j.J q ∧ F.Still q ∧ ¬ (Statics q ∨ InRange F.cell 8 q) ∧ (2 ≤ F.T → ¬ ThreadRo q)
  vt : WordAt F.d (addrOf j.vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! j.entry).toBitVec.toNat
  vtNw : NoWrap (addrOf j.vt) (vtableCall + 8)
  vtOff : ∀ q, InRange (addrOf j.vt + BitVec.ofNat 64 vtableCall) 8 q → F.Still q ∧ ¬ j.Wr q ∧ ¬ scratchRet F.m0 F.S0 q
  tasks : j.n < 2 ^ 55
  ed : j.ed < 2448

/-- **The memory `d` with the job published**, `Pool::entry` aside: a memory of the pass (`Near`); the frame as in `e`, where the lock starts, but for the
word at `lo`, which now holds the dispatch lock's address; the `Pool` as at the pass's start but at the publication's offsets, and there the job, the
counter and `Pool::exited` `0`, the dispatch lock taken. -/
structure Pub (j : PassJob) (lo : Nat) (e d : DataMem) : Prop where
  near : F.Near d
  fr : ∀ o < 2448, o < lo ∨ lo + 8 ≤ o → d.get? (F.R + BitVec.ofNat 64 o) = e.get? (F.R + BitVec.ofNat 64 o)
  pool : ∀ i < poolBytes, ¬ PubOff i → d.get? (F.p + BitVec.ofNat 64 i) = F.d.get? (F.p + BitVec.ofNat 64 i)
  data : WordAt d (F.p + BitVec.ofNat 64 poolJob) 8 (F.R + BitVec.ofNat 64 j.ed).toNat
  vt : WordAt d (F.p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf j.vt).toNat
  tasks : WordAt d (F.p + BitVec.ofNat 64 (poolJob + 16)) 8 j.n
  counter : WordAt d (F.p + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt d (F.p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt d (F.p + BitVec.ofNat 64 poolDispatchLock) 4 1
  lockAddr : WordAt d (F.R + BitVec.ofNat 64 lo) 8 (F.p + BitVec.ofNat 64 poolDispatchLock).toNat

/-- `segments::run` at the opening `o`, for the check of the window. -/
def openCtx (cert : Open.Cert) (o : MachineData) : Open.Ctx where
  p := F.p
  wp := F.wp
  F := F.R
  T := F.T
  N := F.Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem F.p 8)
  thr := F.σ.thr
  C := cert
  m := o

/-- **What a dispatch leaves, for any job**, from the sequential view `m` of `drain`'s call to the memory `d` at the end of the wait, with the runtime at `σ'`
and the scratches' lines `l'`: the runtime's step, what is not its memory still mapped, and a byte that neither the pool's code, the threads, the runtime nor
the job writes as in the view. -/
structure JobStep (rt : Runtime) (j : PassJob) (m : MachineData) (d : DataMem) (σ' : RtState) (l' : Nat → BitVec 64 × Nat) : Prop where
  step : RtStep rt F.T F.tbs F.off F.σ F.lines σ' l' m { m with dmem := d }
  kept : KeptOff (RtMem F.σ F.T F.lines m.dmem) m.dmem d
  same : ∀ q, ¬ scratchRet m (F.Sd + drainFrame) q → ¬ (InRange (F.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts F.p q) →
    ¬ LateFree F.σ F.wp F.T F.tbs q → ¬ RtMem F.σ F.T F.lines F.d q → ¬ j.Wr q → d.get? q = m.dmem.get? q

/-- **The end of a job whose tasks have the effects `f`** and allocate nothing: but for what the pool's code, the threads and the runtime write, memory is
the `n` tasks run in order from the view's. -/
def Effect (f : Nat → DataMem → DataMem) (n : Nat) (m : MachineData) (d : DataMem) (_ : RtState) (_ : Nat → BitVec 64 × Nat) : Prop :=
  ∀ q, ¬ scratchRet m (F.Sd + drainFrame) q → ¬ (InRange (F.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts F.p q) →
    ¬ LateFree F.σ F.wp F.T F.tbs q → ¬ RtMem F.σ F.T F.lines F.d q → d.get? q = (tasksRun f n m.dmem).get? q

/-- **What a dispatch leaves** in the state `st`, from the memory `e` where its lock started, for a job that ends as `End` says: RSP, the direction flag
clear, RBX `b` if the site needs it (`kb`), the frame but for the word at `lo`, and each `Still` byte that the job does not write; the runtime and the pool since the site's start (`RtReach`); and, but for the `Pool`'s bytes, memory is the one at
the end of the wait, `d`, where `End` holds of a view `m` of `drain`'s call. -/
def PoolOut (rt : Runtime) (j : PassJob) (lo : Nat) (e : DataMem) (kb : Bool) (b : BitVec 64) (End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) (st : MachineData) : Prop :=
  reg st .rsp = F.R ∧ st.df = false ∧ (kb = true → reg st .rbx = b) ∧ (∀ o < 2448, o < lo ∨ lo + 8 ≤ o → st.dmem.get? (F.R + BitVec.ofNat 64 o) = e.get? (F.R + BitVec.ofNat 64 o)) ∧
    (∀ q, F.Still q → ¬ j.Wr q → st.dmem.get? q = F.d.get? q) ∧ ∃ σ' l' m d, RtReach F.T F.p F.wp F.σ F.lines F.d σ' l' st.dmem ∧ RtAt rt σ' st.dmem ∧ TlsScratch σ' F.T F.tbs F.off l' st.dmem ∧ F.Near m.dmem ∧
      rspOf m = F.R - 8#64 ∧ End m d σ' l' ∧ Kept d st.dmem ∧ SameOutside d st.dmem (InRange F.p poolBytes)

end

/-- **The job's dispatch theorem** at a memory with the job published: from the pool's one contract and the trampoline's confined walk, to an end as `End`
says. -/
def JobRuns [Host] (F : SiteG) (rt : Runtime) (j : PassJob) (lo : Nat) (e : DataMem)
    (End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) : Prop :=
  ∀ {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}, F.Pub j lo e m.dmem →
    rspOf m = F.R - 8#64 → reg m .rdi = F.p →
    DispatchAt rt F.Sd F.T F.tbs F.off (F.jobOf j) F.cell F.σ F.lines F.wp o m slot priv out J₀ I AtStop →
    (∀ stk mem, JobOk (dispOf rt F.Sd F.T F.tbs F.off (F.jobOf j) F.cell F.σ F.lines 0 m slot priv AtStop stk mem) j.J (fun _ ↦ j.Rd) j.W) →
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ st.pc = out ∧ I st ∧ (∃ i, Waited (reg m .rdi) i st.data.dmem) ∧
      (∃ σ' lines', F.JobStep rt j m st.data.dmem σ' lines' ∧ End m st.data.dmem σ' lines') ∧ Woken F.T F.wp F.σ.thr m.dmem st.data.dmem) o

end SiteG

end

namespace SiteG

public section

section
variable [Kraken.Labels] {F : SiteG} {rt : Runtime} {j : PassJob} {lo : Nat} {e d d' : DataMem}

/-! ## The published job -/

/-- **From the publication to the opening.** -/
theorem Pub.of_lock (h : F.PassCtx rt) (hT : 2 ≤ F.T) (hlo8 : lo + 8 ≤ 448) {m : MachineData} (N : F.Near e)
    (hp : ∀ i < poolBytes, e.get? (F.p + BitVec.ofNat 64 i) = F.d.get? (F.p + BitVec.ofNat 64 i)) (hL : LockOut F.R F.p lo j.ed j.vt j.n e m) :
    F.Pub j lo e m.dmem := by
  have hP := h.sitePlace hT
  refine ⟨N.trans hL.kept fun q hq ↦ hL.same q fun hq' ↦ hq (hq'.elim (fun hq' ↦ .inl (h.stack.frame.win_stk (by omega) (by decide) hq'))
      fun hq' ↦ .inr (.inr ⟨hT, hq'⟩)), fun o ho hd ↦ ?_, fun i hi hn ↦ (hL.pool i hi (.inl hn)).trans (hp i hi), hL.data, hL.vt, hL.tasks, hL.counter,
    hL.exited, hL.lock, hL.lockAddr⟩
  obtain ⟨he, hs⟩ := h.frame_byte ho
  refine hL.same _ (fun hq ↦ hq.elim (fun hq ↦ ?_) fun hin ↦ (hP.pool _ hin).1 hs)
  have hhi := h.stack.frame.hi
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.stack.frame.off_toNat (by omega)]; omega), h.stack.frame.off_toNat (by omega), he] at hq
  omega

/-- A byte of the environment's window is above the calls' stack and the return slot. -/
theorem PassCtx.win_above (h : F.PassCtx rt) {q : BitVec 64} (hq : InRange (F.R + BitVec.ofNat 64 24) 2424 q) :
    F.R.toNat + 24 ≤ q.toNat ∧ q.toNat < F.R.toNat + 2448 := by
  have hh := h.stack.frame.hi
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.stack.frame.off_toNat (by decide)]; omega), h.stack.frame.off_toNat (by decide)] at hq
  omega

/-- **From the opening to `drain`'s call.** -/
theorem Pub.window (P : F.Pub j lo e d) (h : F.PassCtx rt) (hT : 2 ≤ F.T) (hlo8 : lo + 8 ≤ 448) (hk : Kept d d') (hs : SameOutside d d' F.WinW) : F.Pub j lo e d' := by
  have hP := h.sitePlace hT
  have hnw := h.pool_nw hT
  have hF := h.stack.frame
  have hhi := hF.hi
  have hlo := hF.lo
  have hret : ∀ q, InRange (F.R - 8#64) 8 q → stk F.R F.S q := fun q hq ↦ hF.stk_of_frame (by unfold InRange at hq ⊢; omega)
  have hpr : ∀ q, InRange F.p poolBytes q → ¬ InRange (F.R - 8#64) 8 q := fun q hq hr ↦ (hP.pool q hq).1 (hret q hr)
  have hwp : ∀ q, F.WinW q → InRange (F.R - 8#64) 8 q ∨ InRange F.p poolBytes q := fun q hq ↦ hq.imp_right fun hq ↦ by
    rcases hq with hq | hq
    · unfold InRange poolBytes at *; omega
    · exact BarFix.sub hq (show 256 + 8 ≤ poolBytes by decide) (by decide)
  have hfr : ∀ o < 2448, d'.get? (F.R + BitVec.ofNat 64 o) = d.get? (F.R + BitVec.ofNat 64 o) := fun o ho ↦ by
    obtain ⟨e, hst⟩ := h.frame_byte ho
    refine hs _ fun hq ↦ (hwp _ hq).elim (fun hq ↦ ?_) fun hq ↦ (hP.pool _ hq).1 hst
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.fb]; omega), hF.fb, e] at hq
    omega
  have hpw : ∀ {o n v : Nat}, 8 ≤ o ∧ o + n ≤ poolBytes ∧ (o + n ≤ 256 ∨ 264 ≤ o) → WordAt d (F.p + BitVec.ofNat 64 o) n v →
      WordAt d' (F.p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hs _ (win_pool hnw hpr (by omega) (by omega) (by omega))
  refine ⟨P.near.trans hk fun q hq ↦ hs q fun hw ↦ hq ((hwp q hw).elim (fun hw ↦ .inl (hret q hw)) fun hw ↦ .inr (.inr ⟨hT, hw⟩)),
    fun o ho hl ↦ (hfr o ho).trans (P.fr o ho hl), fun i hi hp ↦ (hs _ (win_pool hnw hpr hi ?_ ?_)).trans (P.pool i hi hp),
    hpw (by decide) P.data, hpw (by decide) P.vt, hpw (by decide) P.tasks, hpw (by decide) P.counter, hpw (by decide) P.exited, hpw (by decide) P.lock,
    P.lockAddr.of_agree fun i hi ↦ ?_⟩
  · unfold PubOff at hp; omega
  · unfold PubOff at hp; omega
  · rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hfr _ (by omega)

/-- The workers' array is as at the pass's start. -/
theorem Pub.arr (P : F.Pub j lo e d) (h : F.PassCtx rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : InRange F.wp (workerBytes * F.T) q) : d.get? q = F.d.get? q := by
  have hc := h.pool_clean hT ⟨hT, .inr (.inl hq)⟩
  exact P.near.same q fun hn ↦ hn.elim hc.2.1 fun hn ↦ hn.elim hc.2.2 fun hn ↦ h.arr_not_pool hT hq hn.2

/-- **From the pass's start to the published job**: the pass gave the runtime nothing, and no worker's thread started. -/
theorem Pub.since (P : F.Pub j lo e d) (h : F.PassCtx rt) (hT : 2 ≤ F.T) : CallSince F.T F.p F.wp [] F.σ F.lines F.d F.σ F.lines d := by
  refine .write P.near.kept (PoolAt.array (h.poolPre hT).pool).2 fun q hq ↦ hq.elim (fun hq ↦ ?_) (P.arr h hT)
  have e : q = F.p + BitVec.ofNat 64 (poolWorkers + (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat) := by
    rw [← ProverAsm.Runtime.add_ofNat_add_ofNat, BarFix.at_off]
  have hlt : (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat < 8 := hq
  rw [e]
  generalize (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat = j at hlt ⊢
  exact P.pool _ (by unfold poolWorkers poolBytes; omega) (by unfold PubOff poolWorkers; omega)

/-- A job whose environment lies from `448` on is one whose environment lies from `24` on. -/
theorem JobPre.wide (hx : F.JobPre j) : F.JobPreWide j where
  at_ q hq := (hx.at_ q hq).imp_left fun h ↦ by
    unfold InRange at h ⊢
    have := (q - F.R).isLt
    bv_omega
  free := hx.free
  rd := hx.rd
  wr := hx.wr
  wrJ := hx.wrJ
  vt := hx.vt
  vtNw := hx.vtNw
  vtOff := hx.vtOff
  tasks := hx.tasks
  ed := hx.ed

/-- **`EntryOk` for the job's vtable**, with no region that the pass gives back. -/
theorem JobPreWide.entry (hx : F.JobPreWide j) (h : F.PassCtx rt) (hT : 2 ≤ F.T) :
    EntryOk rt F.S0 F.σ F.T F.p F.wp F.cell F.sc [] (addrOf j.vt) F.m0 := by
  obtain ⟨_, E⟩ := h.ex hT
  refine ⟨E.rt, E.ready, E.shared, E.scr, E.given, E.ro, fun q hq ↦ ?_⟩
  obtain ⟨hs, -, h0⟩ := hx.vtOff q hq
  refine ⟨hs.m, hs.off.1, h0, ?_⟩
  rintro ⟨r, hr, hin⟩
  rw [List.append_nil] at hr
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hs.off.2.2 i (List.mem_range.1 hi) (.inl hin)
  · exact hs.off.2.2 i (List.mem_range.1 hi) (.inr hin)

/-- **`drain`'s precondition**, at its call. -/
theorem Pub.drainPre (P : F.Pub j lo e d) (h : F.PassCtx rt) (hx : F.JobPreWide j) (hT : 2 ≤ F.T) {m : MachineData} (hd : m.dmem = d)
    (hrsp : rspOf m = F.R - 8#64) (hrdi : reg m .rdi = F.p) (hdf : m.df = false) : DrainPre F.Sd F.T (F.jobOf j) F.cell 0 0 m := by
  subst hd
  have hF := h.stack.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have h1 := h.stack.sd
  have hal := h.stack.align
  refine ⟨⟨by rw [hrsp, hF.fb]; omega, by rw [hrsp, hF.fb]; omega, fun i hi ↦ ?_⟩, by rw [hrsp, hF.fb]; omega, P.near.topo h, by rw [hrdi]; exact h.pool_nw hT,
    by rw [hrdi]; exact P.counter, ?_, ?_, by omega, hdf⟩
  · exact P.near.kept _ (h.stk_off (h.drain_stk hrsp (inRange_add (by omega) hi))).1
  · rw [hrdi]
    refine ⟨fun h0 ↦ ?_, P.data, P.vt, P.tasks, P.near.word (fun i hi ↦ (hx.vtOff _ (inRange_ofLt hi)).1) hx.vt, hx.vtNw⟩
    have h0 : F.R + BitVec.ofNat 64 j.ed = 0 := h0
    have := congrArg BitVec.toNat h0
    rw [hF.off_toNat hx.ed] at this
    simp at this
    omega
  · have hc := h.cellW
    exact P.near.word (fun i hi ↦ h.stat (.inr (inRange_ofLt hi))) hc

/-- The site's place on the stack of the call that the pool's precondition is stated for. -/
theorem Pub.siteOn (P : F.Pub j lo e d) (h : F.PassCtx rt) (hx : F.JobPreWide j) (hT : 2 ≤ F.T) {m : MachineData} (hd : m.dmem = d) (hrsp : rspOf m = F.R - 8#64)
    (hrdi : reg m .rdi = F.p) (hdf : m.df = false) {slot : BitVec 64 → Prop} (hs : ∀ q, ¬ slot q) :
    SiteOn F.m0 m F.S0 F.Sd F.p slot (fun _ ↦ False) :=
  ⟨hrdi, (P.drainPre h hx hT hd hrsp hrdi hdf).1, fun q hq ↦ h.stack.low q (h.drain_stk hrsp hq), fun q hq ↦ hq.elim (fun hq ↦ absurd hq (hs q)) False.elim⟩

/-- A byte of the job is none that the pool's code uses. -/
theorem JobPreWide.job_free (hx : F.JobPreWide j) (h : F.PassCtx rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : j.J q) :
    ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q := by
  rcases hx.at_ q hq with hq' | hq'
  · exact fun hp ↦ ((h.ex hT).choose_spec.shared.2.2.2.1 q hp).1 (h.stack.low q (h.stack.frame.win_stk (by decide) (by decide) hq'))
  · exact hx.free hT q hq hq'

/-- A byte of the job is data memory where the pass starts, and none of the runtime's or a scratch's. -/
theorem JobPreWide.job_off (hx : F.JobPreWide j) (h : F.PassCtx rt) {q : BitVec 64} (hq : j.J q) :
    (F.d.get? q).isSome ∧ OffRt F.σ F.T F.tbs F.off F.lines q :=
  (hx.at_ q hq).elim (fun hq ↦ h.stk_off (h.stack.frame.win_stk (by decide) (by decide) hq)) fun hq ↦ ⟨hq.m, hq.off⟩

/-- **The job's bytes at the dispatch.** -/
theorem Pub.jobOk (P : F.Pub j lo e d) (h : F.PassCtx rt) (hx : F.JobPreWide j) (hT : 2 ≤ F.T) {m : MachineData} (hd : m.dmem = d) (hrsp : rspOf m = F.R - 8#64)
    (hrdi : reg m .rdi = F.p) {slot : BitVec 64 → Prop} (hs : ∀ q, ¬ slot q) (stop : MachineState → Prop)
    (stk' : Nat → BitVec 64) (mem : DataMem) :
    JobOk (dispOf rt F.Sd F.T F.tbs F.off (F.jobOf j) F.cell F.σ F.lines 0 m slot (fun _ ↦ False) stop stk' mem) j.J
      (fun _ ↦ j.Rd) j.W := by
  have E := hx.entry h hT
  have L : CallSince F.T F.p F.wp [] F.σ F.lines F.d F.σ F.lines m.dmem := hd ▸ P.since h hT
  refine ⟨fun q hq ↦ by rw [hd]; exact P.near.kept q (hx.job_off h hq).1, fun q hq ↦ ?_, fun _ q _ hq ↦ .inl (hx.rd q hq), fun c q hc hq ↦ ?_⟩
  · have ho := (hx.job_off h hq).2
    obtain ⟨h1, h2⟩ := free_byte (sc := F.sc) (job := F.jobOf j) (S' := F.Sd) (c0 := 0) (stk := stk') (mem := mem) (slot := slot) (stop := stop)
      (priv := fun _ ↦ False) hT E L hrdi (hx.job_free h hT hq) ho.2.1 id
    refine ⟨fun hs ↦ ?_, h2, h1, ho⟩
    have hsr := BarFix.toRet hs
    rcases hx.at_ q hq with hq | hq
    · have := h.drain_below hrsp hsr
      have := h.win_above hq
      omega
    · exact hq.stk (h.drain_stk hrsp hsr)
  · have hw := hx.wr c q hq
    obtain ⟨hq, hstill, -, hro⟩ := hx.wrJ q hw
    refine ⟨hq, free_write (rt := rt) (S' := F.Sd) (σ := F.σ) (sc := F.sc) (md := m) (job := F.jobOf j) (lines := F.lines) (c0 := 0) (stk := stk')
      (mem := mem) (slot := slot) (priv := fun _ ↦ False) (stop := stop) (hx.job_free h hT hq) hstill.off.2.1
      (fun hv ↦ (hx.vtOff q hv).2.1 hw) (fun hr ↦ hstill.stk (h.drain_stk hrsp (BarFix.ret ?_ hr).1)) (hs q) (hro hT)⟩
    have hF := h.stack.frame
    have hlo := hF.lo
    have hhi := hF.hi
    have h1 := h.stack.sd
    exact ⟨by rw [hrsp, hF.fb]; omega, by rw [hrsp, hF.fb]; omega, fun i hi ↦ by
      rw [hd]
      exact P.near.kept _ (h.stk_off (h.drain_stk hrsp (inRange_add (by omega) hi))).1⟩

/-- **A job of effects, from its `DrainEnd`**: `JobStep`, and the end `Effect`. `hoff`: the tasks write only `j.Wr`. -/
theorem Pub.effect {m : MachineData} {σ' : RtState} {l' : Nat → BitVec 64 × Nat} {f : Nat → DataMem → DataMem} (P : F.Pub j lo e m.dmem)
    (hrdi : reg m .rdi = F.p) (hoff : ∀ d q, ¬ j.Wr q → (tasksRun f j.n d).get? q = d.get? q)
    (hE : DrainEnd F.Sd F.T (F.jobOf j) 0 (regionsEff f j.n)
      (LateFree F.σ F.wp F.T F.tbs) rt F.σ F.tbs F.off F.lines m { m with dmem := d } σ' l') :
    F.JobStep rt j m d σ' l' ∧ F.Effect f j.n m d σ' l' := by
  have h : F.Effect f j.n m d σ' l' := fun q h1 h2 h3 h4 ↦ by
    obtain ⟨cs, ht, hs⟩ := hE.run
    have hr : runClaims (regionsEff f j.n) cs m.dmem = tasksRun f j.n m.dmem := runClaims_regions (n := j.n) ht m.dmem
    rw [← hr]
    refine hs q fun hq ↦ ?_
    rw [hrdi] at hq
    rcases hq with hq | hq | hq | hq
    · exact h1 (BarFix.toRet hq)
    · exact h2 hq
    · exact h3 hq
    · exact h4 (P.near.rtMem hq.1)
  exact ⟨⟨hE.step, hE.saved.2, fun q h1 h2 h3 h4 h5 ↦ (h q h1 h2 h3 h4).trans (hoff _ q h5)⟩, h⟩

end

/-! ## The dispatch -/

section
variable [Host] {k : Nat} {F : SiteG} {rt : Runtime} {j : PassJob} {lo : Nat} {e : DataMem}
  {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}

/-- **A pass's dispatch**, from the store that opens it to the end of the site's wait, under the pool's one contract (`JobRuns`): a claim stopped, or the
wait is over, RSP, RBP, R13 and, where the site needs it, RBX are as at the opening, and memory is as `JobStep`, `End` and `Woken` say of a sequential view `m` of `drain`'s call. -/
theorem pool_run (W : Window) (hp : NativeRustcX64.Placed code k)
    (hbud : rt.budget ≤ F.Sd) (h : F.PassCtx rt) (hx : F.JobPreWide j) (hT : 2 ≤ F.T)
    (hlo8 : lo + 8 ≤ 448)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + W.opn)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hrbp : reg st.data .rbp = F.p)
    (hr13 : reg st.data .r13 = 0#64) (P0 : F.Pub j lo e st.data.dmem)
    (hrun : F.JobRuns rt j lo e End)
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (F.p + BitVec.ofNat 64 poolEntry) 8 v) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + (W.ret + 17)) ∧ reg st'.data .rsp = F.R ∧ reg st'.data .rbp = F.p ∧
      reg st'.data .r13 = 0#64 ∧ (W.kb = true → reg st'.data .rbx = reg st.data .rbx) ∧ st'.data.df = false ∧ ∃ m : MachineData, F.Pub j lo e m.dmem ∧ rspOf m = F.R - 8#64 ∧ reg m .rdi = F.p ∧
        (∃ j, Waited F.p j st'.data.dmem) ∧ Woken F.T F.wp F.σ.thr m.dmem st'.data.dmem ∧
        ∃ σ' lines', F.JobStep rt j m st'.data.dmem σ' lines' ∧ End m st'.data.dmem σ' lines')) st := by
  have hpp := h.poolPre hT
  have hpz := hpp.pool
  have hF := h.stack.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have h1 := h.stack.sd
  have hpnw := h.pool_nw hT
  have hanw := (PoolAt.array hpz).2
  have no : ∀ {o : Nat} {P : Prop}, o ∈ W.cert.own → P := fun {o P} ho ↦ by
    rw [Open.Cert.own, W.rd, W.wr] at ho
    exact absurd ho List.not_mem_nil
  have nr : ∀ {o : Nat} {P : Prop}, o ∈ W.cert.rd → P := fun ho ↦ no (List.mem_append_left _ ho)
  have nw : ∀ {o : Nat} {P : Prop}, o ∈ W.cert.wr → P := fun ho ↦ no (List.mem_append_right _ ho)
  -- The sequential view of `drain`'s call.
  let KO := F.openCtx W.cert st.data
  set m := KO.view W.fin (Host.addrOf (k + W.cert.call + 1)) st.data with hm
  have hvr := Open.viewRegs_get (K := KO) (fin := W.fin) st.data.regs
  have hrspm : rspOf m = F.R - 8#64 := hvr.2.1
  have hrdi : reg m .rdi = F.p := hvr.1
  have hret1 : retOf m = Host.addrOf (k + W.ret) := by
    rw [← W.call]
    exact Open.view_ret
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → W.fin.regs.lookup r = some v → reg m r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hrbpm : reg m .rbp = F.p := hmr .rbp (.var 1) (by simp [Open.callee]) W.regs.1
  have hrbxm : W.kb = true → reg m .rbx = reg st.data .rbx := fun hb ↦ (hmr .rbx (.var 21) (by simp [Open.callee]) (W.regs.2.2 hb)).trans
    (Open.v_reg (K := KO) (t := 0) (w := 1#64) (i := 1) (by decide))
  have hr13m : reg m .r13 = 0#64 := (hmr .r13 (.var 33) (by simp [Open.callee]) W.regs.2.1).trans
    ((Open.v_reg (K := KO) (t := 0) (w := 1#64) (i := 13) (by decide)).trans hr13)
  have hdfm : m.df = false := by
    rw [hm, Open.view_df]
    exact hdf
  have hP1 : F.Pub j lo e m.dmem := P0.window h hT hlo8 (fun q hq ↦ Open.view_kept hq) fun q hq ↦ Open.viewMem_off fun hs ↦ by
    rcases hs with ⟨o, ho, -⟩ | hs | hs | hs
    · exact nw ho
    · exact hq (.inr (.inr hs))
    · exact hq (.inr (.inl hs))
    · exact hq (.inl hs)
  clear_value m
  have hDP := hP1.drainPre h hx hT rfl hrspm hrdi hdfm
  have E := hx.entry h hT
  have hL := hP1.since h hT
  have hL0 := P0.since h hT
  let K := waitCtx F.p m
  have hKS : ∀ q, ¬ K.Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hSO : SiteOn F.m0 m F.S0 F.Sd F.p K.Slot (fun _ ↦ False) := hP1.siteOn h hx hT rfl hrspm hrdi hdfm hKS
  have hloc : ∀ q, scratchRet m (F.Sd + drainFrame) q → OffRt F.σ F.T F.tbs F.off F.lines q := fun q hq ↦ (h.stk_off (h.drain_stk hrspm hq)).2
  have hword : ∀ {o v : Nat} {d : DataMem}, F.Pub j lo e d → 560 ≤ o ∧ o + 8 ≤ poolBytes → WordAt F.d (F.p + BitVec.ofNat 64 o) 8 v →
      WordAt d (F.p + BitVec.ofNat 64 o) 8 v := fun P ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact P.pool _ (by omega) (by unfold PubOff; omega)
  have hwp := (PoolAt.workers hpz).1
  have hwl := (PoolAt.workers hpz).2
  have hthere : PoolThere F.Sd F.T F.tbs F.off F.cell F.σ F.lines (F.jobOf j) F.wp m :=
    poolThere_of_since (sc := F.sc) hT E hL hSO (fun q hq ↦ (hx.vtOff q hq).1.pool hT) (fun _ hb _ _ ↦ hb) (hword hP1 (by decide) hwp)
      (hword hP1 (by decide) hwl) fun q hq ↦ hP1.near.still (h.ro hT hq)
  -- The site at the opening.
  have hrt0 := P0.near.rtAt h
  have hKOk : KO.Ok := Open.ctx_ok_of (K := KO) hrt0 hthere hrdi hrspm rfl rfl hpp.workers (fun q hq ↦ (hloc q hq).2.1)
    (by show F.Sd + drainFrame + 8 ≤ F.R.toNat; omega) (fun _ ho ↦ no ho) (fun _ ho ↦ no ho)
    fun q ⟨_, ho, _⟩ ↦ no ho
  have hentry1 : WordAt m.dmem (F.p + BitVec.ofNat 64 poolEntry) 8 0 := by
    rw [hm]
    exact (Open.view_entry hKOk).wordAt (by decide)
  have hTb : 24 * F.T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hanw; omega
  have hMem : Open.Mem KO st.data.dmem := Open.mem_of hrt0 (since_facts (sc := F.sc) hT E hL0 (fun _ hb _ _ ↦ hb)).live rfl hTb
    (hword P0 (by decide) hwp) (hword P0 (by decide) hwl) (fun q ⟨_, ho, _⟩ ↦ no ho) fun q hq ↦ by
      have hq : InRange (F.R - 8#64 - BitVec.ofNat 64 (F.Sd + drainFrame)) (F.Sd + drainFrame + 8) q := hq
      refine P0.near.kept q (h.stk_off (h.drain_stk hrspm ?_)).1
      unfold scratchRet
      rw [hrspm]
      exact hq
  have hgen : Open.Bytes st.data.dmem F.p 8 KO.g0 := by
    have hw : WordAt st.data.dmem F.p 8 (wordOf st.data.dmem F.p 8) :=
      ⟨fun i hi ↦ P0.near.kept _ ((PoolAt.bytes hpz).1 i (by unfold poolBytes; omega)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt .rbp [] W.cert) st.data :=
    Open.sat_open (K := KO) (pR := .rbp) (ps := []) hMem hrsp hrbp rfl hgen (fun _ ho ↦ nr ho) (fun _ ho ↦ absurd ho List.not_mem_nil) hdf
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  let JO : MachineState → Prop := fun st' ↦ ∃ r, Open.Pos (KO.seen W.fin (Host.addrOf (k + W.cert.call + 1)) st.data) W.fin code k (headOf W.cert W.opn) 60 r st'
  have hopen : QuietOpen Host.exe rt F.Sd F.T F.wp F.σ K.Slot (fun _ ↦ False) st m JO
      (Open.bound (KO.seen W.fin (Host.addrOf (k + W.cert.call + 1)) st.data) W.fin code k (headOf W.cert W.opn) 60) := by
    rw [hm]
    exact Open.quietOpen_view (K := KO) hfrag hKOk W.check W.fixed hpc hSat rfl rfl (by omega) hpp.align (fun q ⟨_, ho, _⟩ ↦ nr ho)
      (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ nw ho⟩) hshut
  have hKok : K.Ok := ⟨hrbpm, show Reg64.rbp ≠ .rsp from nofun, by
    show F.p.toNat + (poolExited + 8) ≤ 2 ^ 64
    unfold NoWrap poolBytes at hpnw
    unfold poolExited
    omega, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil⟩
  have hroom : CounterRoom F.T (F.jobOf j).tasks 0 := by
    have h3 : (F.jobOf j).tasks < 2 ^ 55 := hx.tasks
    have h5 := h.T59
    refine ⟨Nat.zero_le _, ?_⟩
    rcases Nat.le_total F.T ((F.jobOf j).tasks / 4) with hle | hle
    · rw [Nat.max_eq_right hle]; omega
    · rw [Nat.max_eq_left hle]; omega
  have hDA : DispatchAt rt F.Sd F.T F.tbs F.off (F.jobOf j) F.cell F.σ F.lines F.wp st m K.Slot (fun _ ↦ False)
      (Host.addrOf (k + (W.ret + 17))) JO (Quiet.Inv K (k + W.ret) (waitTable W.ret)) AtStop := {
    pre := hDP
    cellEq := E.ready.1.2.2.2.2.1
    rtAt := hP1.near.rtAt h
    tls := hP1.near.tls h
    cells := E.ready.2.1
    loc := hloc
    there := hthere
    room := hroom
    entry0 := by rw [hrdi]; exact hentry1
    exited0 := by rw [hrdi]; exact hP1.exited
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hrdi]
      refine W.quiet hp ?_ hKok hret1
      have hal : (reg (KO.view W.fin (Host.addrOf (k + W.cert.call + 1)) st.data) .rdi).toNat % 128 = 0 := by
        rw [show reg (KO.view W.fin (Host.addrOf (k + W.cert.call + 1)) st.data) .rdi = F.p from hvr.1]
        exact hpp.align
      rw [hm]
      exact Open.saved_of (K := KO.seen W.fin (Host.addrOf (k + W.cert.call + 1)) st.data) hal hvr.1 hvr.2.1
    stops := atStop_ok
    slots := fun _ _ q hq ↦ hq.elim (fun h ↦ (hKS q h).elim) False.elim
    pool := fun _ _ ↦ barFix_of_since (sc := F.sc) hT E hL hSO }
  refine (hrun hP1 hrspm hrdi hDA fun stk' mem ↦ hP1.jobOk h hx hT rfl hrspm hrdi hKS AtStop stk' mem).mono fun st3 h3 ↦ ?_
  rcases h3 with hstop | ⟨hpc3, hI3, hwait, hend, hwoken⟩
  · exact .inl hstop
  obtain ⟨hrsp3, hrbp3, hr133, hrbx3, hdf3⟩ := W.out hp hI3 hpc3
  rw [hrdi] at hwait
  exact .inr ⟨hpc3, by show rspOf st3.data = _; rw [hrsp3, hrspm, BitVec.sub_add_cancel], hrbp3.trans hrbpm, hr133.trans hr13m, fun hb ↦ hrbx3.trans (hrbxm hb), hdf3, m, hP1, hrspm, hrdi,
    hwait, hwoken, hend⟩

/-- **From the end of the wait to the pass's end.** -/
theorem pool_release (U : UnlockCode) (hU : U.lo = lo) (hp : NativeRustcX64.Placed code k) (h : F.PassCtx rt) (hx : F.JobPreWide j) (hT : 2 ≤ F.T) {st : MachineState} {m : MachineData}
    {σ' : RtState} {l' : Nat → BitVec 64 × Nat} (hpc : st.pc = Host.addrOf (k + U.start)) (hrsp : reg st.data .rsp = F.R) (hrbp : reg st.data .rbp = F.p)
    (hr13 : reg st.data .r13 = 0#64) (hdf : st.data.df = false) (P : F.Pub j lo e m.dmem) (hrspm : rspOf m = F.R - 8#64)
    (hwait : ∃ j, Waited F.p j st.data.dmem) (hwoken : Woken F.T F.wp F.σ.thr m.dmem st.data.dmem)
    (hE : F.JobStep rt j m st.data.dmem σ' l') (hend : End m st.data.dmem σ' l') :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + U.out) ∧ F.PoolOut rt j lo e U.kb (reg st.data .rbx) End st'.data) st := by
  have hpp := h.poolPre hT
  have hnw := h.pool_nw hT
  have hanw := (PoolAt.array hpp.pool).2
  have hF := h.stack.frame
  obtain ⟨_, E⟩ := h.ex hT
  have hSP := h.sitePlace hT
  have hidle0 := PoolIdle.of_pre hpp
  obtain ⟨hrt2, htls2, hnl2, hlv2, hown2, hnew2, hthr2⟩ := id hE.step
  have hcnt : ∀ {q}, InRange (F.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts F.p q → InRange F.p poolBytes q := fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact BarFix.sub hq (by decide) (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
  have hlateP : ∀ {q}, LateMem F.σ F.T F.tbs q → ¬ InRange F.p poolBytes q := fun hq ↦ (E.ready.2.2.1 hT _ hq).1
  -- Memory at the end of the wait: a byte that no thread and no claim writes.
  have hbyte : ∀ {q}, ¬ scratchRet m (F.Sd + drainFrame) q → ¬ (InRange (F.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts F.p q) →
      ¬ LateFree F.σ F.wp F.T F.tbs q → ¬ RtMem F.σ F.T F.lines F.d q → ¬ j.Wr q → st.data.dmem.get? q = m.dmem.get? q :=
    fun h1 h2 h3 h4 h5 ↦ hE.same _ h1 h2 h3 h4 h5
  have hstill : ∀ {q}, F.Still q → ¬ j.Wr q → st.data.dmem.get? q = F.d.get? q := fun {q} hq hw ↦
    (hbyte (fun hs ↦ hq.stk (h.drain_stk hrspm hs)) (fun hc ↦ (hq.pool hT).1 ⟨hT, .inl (hcnt hc)⟩)
      (fun hl ↦ (lateFree_pool h hT hl).2.elim (hq.pool hT).1 (hq.pool hT).2) hq.notRt hw).trans (P.near.still hq)
  have hfr : ∀ o < 2448, st.data.dmem.get? (F.R + BitVec.ofNat 64 o) = m.dmem.get? (F.R + BitVec.ofNat 64 o) := fun o ho ↦ by
    obtain ⟨e, hst⟩ := h.frame_byte ho
    exact hbyte (fun hs ↦ by have := h.drain_below hrspm hs; omega) (fun hc ↦ (hSP.pool _ (hcnt hc)).1 hst)
      (fun hl ↦ (h.poolBytes_clean hT (lateFree_pool h hT hl).1).2 hst) (offRt_not_rtMem (h.stk_off hst).2 (h.stk_off hst).1)
      fun hw ↦ (hx.wrJ _ hw).2.1.stk hst
  have hpb : ∀ i < poolBytes, ¬ (128 ≤ i ∧ i < 136 ∨ 256 ≤ i ∧ i < 264 ∨ 384 ≤ i ∧ i < 392) →
      st.data.dmem.get? (F.p + BitVec.ofNat 64 i) = m.dmem.get? (F.p + BitVec.ofNat 64 i) := fun i hi hn ↦ by
    have hin : InRange F.p poolBytes (F.p + BitVec.ofNat 64 i) := inRange_add (by decide) hi
    have hm : PoolMem F.p F.wp F.T F.d (F.p + BitVec.ofNat 64 i) := ⟨hT, .inl hin⟩
    refine hbyte (fun hs ↦ (hSP.pool _ hin).1 (h.drain_stk hrspm hs)) (fun hc ↦ hn ?_) (fun hl ↦ ?_) (h.pool_clean hT hm).1
      fun hw ↦ ((hx.wrJ _ hw).2.1.pool hT).1 hm
    · rcases hc with hc | hc | hc
      · have := (pool_in hnw hi (by decide) (by decide)).1 hc
        unfold poolCounter at this
        omega
      · have := (pool_in hnw hi (by decide) (by decide)).1 hc
        unfold poolEntry at this
        omega
      · have := (pool_in hnw hi (by decide) (by decide)).1 hc
        unfold poolExited at this
        omega
    · rcases hl with hl | ⟨w, h0, hw, hl⟩
      · exact hlateP hl hin
      · refine h.arr_not_pool hT (inRange_sub hl ?_ (by have := h.T59; unfold workerBytes; omega)) hin
        have := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hw)
        rw [Nat.mul_succ] at this
        exact this
  have hkm : ∀ {q}, ¬ RtMem F.σ F.T F.lines F.d q → (F.d.get? q).isSome → (st.data.dmem.get? q).isSome := fun {q} hn hq ↦
    hE.kept q (fun hr ↦ hn (P.near.rtMem hr)) (P.near.kept q hq)
  -- The `Pool`'s words at `L567`, at the end of the wait.
  have hw0 : ∀ {o n v : Nat}, 540 ≤ o ∧ o + n ≤ poolBytes → WordAt F.d (F.p + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (F.p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact (hpb _ (by omega) (by omega)).trans (P.pool _ (by omega) (by unfold PubOff; omega))
  have hstk : ∀ {q}, stk F.R F.S q → (st.data.dmem.get? q).isSome := fun hq ↦
    hkm (offRt_not_rtMem (h.stk_off hq).2 (h.stk_off hq).1) (h.stk_off hq).1
  have hnp := PoolAt.noPanic hpp.pool
  have hla : WordAt m.dmem (F.R + BitVec.ofNat 64 U.lo) 8 (F.p + BitVec.ofNat 64 poolDispatchLock).toNat := by rw [hU]; exact P.lockAddr
  refine (U.run hp hSP (P.lock.of_agree fun i hi ↦ ?_) (hw0 (by decide) hidle0.panicLock) (hw0 (by decide) hidle0.payload) (fun i hi ↦ ?_) hnw
    (hnp.of_agree fun i hi ↦ ?_) (hla.of_agree fun i hi ↦ ?_) (fun i hi ↦ hstk (hF.frame_stk hi)) hpc hrsp hrbp hr13).mono fun st4 h4 ↦ ?_
  · rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hpb _ (by unfold poolDispatchLock poolBytes; omega) (by unfold poolDispatchLock; omega)
  · have hm : PoolMem F.p F.wp F.T F.d (F.p + BitVec.ofNat 64 i) := ⟨hT, .inl (inRange_add (by decide) hi)⟩
    exact hkm (h.pool_clean hT hm).1 ((PoolAt.bytes hpp.pool).1 i hi)
  · have hs := h.stat (q := addrOf globalPanicCountLabel + BitVec.ofNat 64 i) (.inl (.inr (.inr (inRange_add (by decide) hi))))
    exact hstill hs fun hw ↦ (hx.wrJ _ hw).2.2.1 (.inl (.inr (.inr (inRange_add (by decide) hi))))
  · rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hfr _ (by have := U.low; omega)
  obtain ⟨hpc4, hrsp4, hdf4, hk4, hs4, hpool4, hl4, hpl4, hpay4, hrbx4⟩ := h4
  have hfr4 : ∀ o < 2448, o < lo ∨ lo + 8 ≤ o → st4.data.dmem.get? (F.R + BitVec.ofNat 64 o) = e.get? (F.R + BitVec.ofNat 64 o) := fun o ho hl ↦
    ((hs4 _ fun hin ↦ (hSP.pool _ hin).1 (h.frame_byte ho).2).trans (hfr _ ho)).trans (P.fr o ho hl)
  have hrtm : ∀ {q}, RtMem F.σ F.T F.lines m.dmem q → RtMem F.σ F.T F.lines F.d q := fun hq ↦ P.near.rtMem hq
  have hp4 : ∀ {o n v : Nat}, 540 ≤ o ∧ o + n ≤ poolBytes ∧ (o + n ≤ 544 ∨ 548 ≤ o ∧ o + n ≤ 552 ∨ 560 ≤ o) → WordAt F.d (F.p + BitVec.ofNat 64 o) n v →
      WordAt st4.data.dmem (F.p + BitVec.ofNat 64 o) n v := fun ho hw ↦ (hw0 (by omega) hw).of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hpool4 _ (by omega) (by omega)
  have hpd : ∀ {o : Nat}, WordAt st4.data.dmem (F.p + BitVec.ofNat 64 o) 4 0 → WordAt F.d (F.p + BitVec.ofNat 64 o) 5 0 →
      540 ≤ o + 4 ∧ (o + 5 ≤ 544 ∨ 548 ≤ o + 4 ∧ o + 5 ≤ 552) → WordAt st4.data.dmem (F.p + BitVec.ofNat 64 o) 5 0 := fun {o} h1 h2 ho ↦ by
    refine WordAt.zero_append (n := 4) (m := 1) h1 ?_
    have h3 := WordAt.zero_sub (o := 4) (m := 1) h2 (by decide)
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat] at h3 ⊢
    exact hp4 (by unfold poolBytes; omega) h3
  -- The workers' array: threads may have started.
  have hentry0 : ∀ q, InRange F.wp workerBytes q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
    have ha : InRange F.wp (workerBytes * F.T) q := Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega))
    have hm : PoolMem F.p F.wp F.T F.d q := ⟨hT, .inr (.inl ha)⟩
    refine hbyte (fun hs ↦ (h.pool_clean hT hm).2.1 (h.drain_stk hrspm hs)) (fun hc ↦ h.arr_not_pool hT ha (hcnt hc)) (fun hl ↦ ?_)
      (h.pool_clean hT hm).1 fun hw ↦ ((hx.wrJ _ hw).2.1.pool hT).1 hm
    rcases hl with hl | ⟨i, h0, hi, hl⟩
    · exact (E.ready.2.2.1 hT q hl).2.1 ha
    · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at hq hl
      unfold workerBytes at h1
      bv_omega
  have hwords : ∀ i < 8, st.data.dmem.get? (F.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) =
      m.dmem.get? (F.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hpb _ (by unfold poolWorkers poolBytes; omega) (by unfold poolWorkers; omega)
  have hsince : CallSince F.T F.p F.wp [] F.σ F.lines F.d σ' l' st4.data.dmem := by
    refine ((P.since h hT).trans (CallSince.dispatch hE.step hE.kept (wordOf_congr hwords) fun i hi ho ↦ hwoken.started hentry0 hi ho)).trans
      (.write hk4 hanw fun q hq ↦ ?_)
    rcases hq with hq | hq
    · have e : q = F.p + BitVec.ofNat 64 (poolWorkers + (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat) := by
        rw [← ProverAsm.Runtime.add_ofNat_add_ofNat, BarFix.at_off]
      have hlt : (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat < 8 := hq
      rw [e]
      generalize (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat = j at hlt ⊢
      exact hpool4 _ (by unfold poolWorkers poolBytes; omega) (by unfold poolWorkers; omega)
    · exact hs4 q (h.arr_not_pool hT hq)
  have hidle : PoolIdle F.p F.wp F.T st4.data.dmem := by
    obtain ⟨j, hj, -⟩ := hwait
    refine ⟨hpd hl4 hidle0.lock (by decide), hpd hpl4 hidle0.panicLock (by decide), hpay4, ⟨_, Nat.le_add_right _ j, hj.of_agree fun i hi ↦ ?_⟩,
      hp4 (by decide) hidle0.workers, hp4 (by decide) hidle0.len⟩
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hpool4 _ (by unfold poolEntry poolBytes; omega) (by unfold poolEntry; omega)
  have hpoff : ∀ q, InRange F.p poolBytes q → ¬ σ'.own q ∧ OffRt F.σ F.T F.tbs F.off F.lines q := fun q hq ↦
    ⟨fun ho ↦ (h.pool_clean hT ⟨hT, .inl hq⟩).1 (hrtm (hown2 q ho)), (h.near_off (.inr (.inr ⟨hT, hq⟩))).2⟩
  refine ⟨hpc4, hrsp4, hdf4.trans hdf, hrbx4, hfr4,
    fun q hq hw ↦ (hs4 q fun hin ↦ (hq.pool hT).1 ⟨hT, .inl hin⟩).trans (hstill hq hw), σ', l', m, st.data.dmem, ⟨fun q hn hm ↦ hk4 q (hkm hn hm), fun q hq ↦ hrtm (hown2 q hq),
    fun i hi q hq ↦ hrtm (hnl2 i hi q hq), fun b hb hn q hq ↦ hrtm (hnew2 b hb hn q hq), hlv2, hthr2, fun _ ↦ ⟨hsince, hidle⟩⟩, ?_, ?_, P.near, hrspm, hend, hk4, hs4⟩
  · exact RtAt.of_same hrt2 hk4 hs4 (fun q hq ↦ (hpoff q hq).1) fun l hl i hi hq ↦ (hpoff _ hq).2.2.1 l hl i hi (BarFix.self _)
  · intro i hi
    obtain ⟨h1, h2, h3, h5, h6, h7, h8⟩ := htls2 i hi
    exact ⟨scratchAt_keep h1 (fun q hq ↦ hs4 q fun hin ↦ (hpoff q hin).2.2.2 i hi (.inl hq))
      fun q hq ↦ hk4 q (live_mapped hrt2.2.1 (h2 (linePos hq)) hq), h2, h3, h5, h6, fun q hq ↦ ⟨hk4 q (h7 q hq).1, (h7 q hq).2⟩, h8⟩

/-- **A dispatched pass**: from `POOL`'s test, with two threads or more, the pass's memory `Near` and the `Pool` as at the pass's start, the pinned code
reaches a stop entry (a claim's), or the pass's end with `PoolOut`. -/
theorem pool_pass (C : PassCode) (hvt : C.lock.vt = j.vt) (hed : C.lock.ed = j.ed) (hp : NativeRustcX64.Placed code k) (hbud : rt.budget ≤ F.Sd) (h : F.PassCtx rt)
    (hx : F.JobPreWide j) (hT : 2 ≤ F.T) {st : MachineState} (hpc : st.pc = Host.addrOf (k + C.lock.start)) (hrsp : reg st.data .rsp = F.R)
    (hdf : st.data.df = false) (hcount : (C.lock.nS = .reg .rbx ∧ reg st.data .rbx = BitVec.ofNat 64 j.n) ∨
      ∃ o, C.lock.nS = .load 0 (o + 8) 8 ∧ WordAt st.data.dmem (F.R + BitVec.ofNat 64 o) 8 j.n) (N : F.Near st.data.dmem)
    (hpool : ∀ i < poolBytes, st.data.dmem.get? (F.p + BitVec.ofNat 64 i) = F.d.get? (F.p + BitVec.ofNat 64 i))
    (hrun : F.JobRuns rt j C.lock.lo st.data.dmem End) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + C.unlock.out) ∧
      F.PoolOut rt j C.lock.lo st.data.dmem C.win.kb (reg st.data .rbx) End st'.data)) st := by
  have hlow := C.lock.low
  have hpp : PoolPre F.p F.wp F.T F.it F.cell F.σ st.data.dmem := by
    refine (h.poolPre hT).of_agree hT (fun q hq ↦ hq.elim (fun hq ↦ ?_) fun hq ↦ N.still (h.stat (.inl hq))) fun q hq ho ↦
      (h.pool_clean hT hq).1 (.inl ho)
    by_cases hin : InRange F.p poolBytes q
    · have := hpool (q - F.p).toNat hin
      rwa [BarFix.at_off] at this
    · have hc := h.pool_clean hT hq
      exact N.same q fun hn ↦ hn.elim hc.2.1 fun hn ↦ hn.elim hc.2.2 fun hn ↦ hin hn.2
  refine (C.lock.run hp (h.sitePlace hT) (n := j.n) (by have := hx.tasks; omega) hpp
    (fun i hi ↦ N.kept _ (h.stk_off (h.stack.frame.frame_stk hi)).1) hpc hrsp hdf hcount).bind fun st1 ⟨hpc1, L1, hrbx1⟩ ↦ ?_
  have P : F.Pub j C.lock.lo st.data.dmem st1.data.dmem := .of_lock h hT hlow N hpool (hvt ▸ hed ▸ L1)
  have hshut : ∃ v, entryClosed ≤ v ∧ WordAt st1.data.dmem (F.p + BitVec.ofNat 64 poolEntry) 8 v := by
    obtain ⟨v, hv, hw⟩ := hpp.closed
    refine ⟨v, hv, hw.of_agree fun i hi ↦ ?_⟩
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact L1.pool _ (by unfold poolEntry poolBytes; omega) (.inr (by unfold poolEntry; omega))
  refine (pool_run C.win hp hbud h hx hT hlow (by rw [hpc1, C.opn]) L1.rsp L1.df L1.rbp L1.r13 P hrun hshut).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, hrsp2, hrbp2, hr132, hrbx2, hdf2, m, hPm, hrspm, -, hwait, hwoken, σ', l', hE, hend⟩
  · exact .done _ (.inl h2)
  · exact (pool_release C.unlock C.lo hp h hx hT (by rw [hpc2, C.fin]) hrsp2 hrbp2 hr132 hdf2 hPm hrspm hwait hwoken hE hend).mono
      fun _ ⟨hpc3, hrsp3, hdf3, hrbx3, ho⟩ ↦
        .inr ⟨hpc3, hrsp3, hdf3, fun hb ↦ (hrbx3 (C.kb.trans hb)).trans ((hrbx2 hb).trans hrbx1), ho⟩

#guard_axioms pool_pass

/-- **After a job of effects**: but for what a dispatch leaves unstated (`FixG`), memory is the tasks run in order from a memory of the site. -/
theorem PoolOut.effect {f : Nat → DataMem → DataMem} {n : Nat} {st : MachineData} (h : F.PassCtx rt) (hT : 2 ≤ F.T)
    {kb : Bool} {b : BitVec 64} (ho : F.PoolOut rt j lo e kb b (F.Effect f n) st) :
    ∃ σ' l' dm, RtReach F.T F.p F.wp F.σ F.lines F.d σ' l' st.dmem ∧ RtAt rt σ' st.dmem ∧ TlsScratch σ' F.T F.tbs F.off l' st.dmem ∧ F.Near dm ∧
      ∀ q, ¬ F.FixG F.σ F.lines F.d q → st.dmem.get? q = (tasksRun f n dm).get? q := by
  obtain ⟨-, -, -, -, -, σ', l', m, d, hr, hrt, htl, hN, hrspm, hE, -, hs⟩ := ho
  refine ⟨σ', l', m.dmem, hr, hrt, htl, hN, fun q hq ↦ ?_⟩
  have hcnt : InRange (F.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts F.p q → InRange F.p poolBytes q := fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact BarFix.sub hq (by decide) (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
  have hnp : ¬ InRange F.p poolBytes q := fun hin ↦ hq (.inr (.inr (.inl ⟨hT, .inl ⟨hT, .inl hin⟩⟩)))
  refine (hs q hnp).trans (hE q (fun hs ↦ hq (.inl (h.drain_stk hrspm hs))) (fun hc ↦ hnp (hcnt hc))
    (fun hl ↦ hq (.inr (.inr (.inl ⟨hT, (lateFree_pool h hT hl).2⟩)))) fun hr ↦ hq (.inr (.inr (.inr ?_))))
  rcases hr with hr | hr | ⟨i, hi, hr⟩
  · exact .inr (.inl hr)
  · exact .inr (.inr hr)
  · exact .inl ⟨i, hi, .inr hr⟩

end

end

end SiteG

end ProverX64V3Clmul.Pool.FinishCall
