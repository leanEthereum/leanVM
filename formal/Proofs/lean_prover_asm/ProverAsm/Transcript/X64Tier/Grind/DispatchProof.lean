module

public import ProverAsm.Transcript.X64Tier.Grind.DispatchLock
public import ProverAsm.Transcript.X64Tier.Grind.DispatchCall
public import ProverAsm.Transcript.X64Tier.Grind.DispatchJoin
import ProverAsm.Heavy
import ProverAsm.Runtime.DispatchRt

/-!
# `grind`'s window dispatch meets its interface (x86-64)

`dispatch_spec`: `DispatchSpec`, from `DispatchPre` at directive 153 to `DispatchPost` at directive
259, given `drain`'s contract for race-free jobs, the closure's and the futex wake's. The segments,
in order:

- the lock and the job's words (`Lock.lock_spec`, 153 to 280): memory changed only in the lock
  guard's slots at `F + 12` and the `Pool`;
- the wake loop (`Wake.wake_run`, 280 to 191): the started workers' parker words and the futex
  wake's stack below `F` (`wctx` gives its context);
- `drain`'s call (`DispCall.call_drain`, 191) and `drain` on the window's job (`grind_drain`, its
  precondition by `DispCall.drain_pre`): `best` holds the claims' scans (`word_runClaims`), memory
  changed but there only in `drain`'s frame (its stack, the counter, the runtime's memory);
- the join (`Join.join_spec`, 195 to 259): the `Pool` at the join's offsets.

Every byte off the stack below `F`, the lock guard's slots, `best`, the `Pool`, the parker words,
the runtime's memory and the scratches' lines is as at the dispatch (`keep05`): the frame, the
workers' array, the statics, `IN_TASK` and `WORKER_ID` among them.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
  ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Keccak
open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit.X64 (Scratches DispatchMem DispatchRt)
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverX64V3Clmul.Runtime (inRange_add Parkers Woken parkerOf_congr once_congr mul24_lt RtAt.of_same
  PoolAt.bytes PoolAt.array PoolAt.parkerMapped PoolAt.staticMapped PoolAt.noPanic TopologyAt.mapped
  TopologyAt.of_agree JoinAt JoinAt.of_lock JoinAt.of_agree PoolAt.of_join PubOff JoinOff poolEntry
  addr_of_sub' poolMem_congr worker_inRange not_inRange_of_apart WakeOk.of_agree Statics)
open ProverX64V3Clmul.Runtime.WakeLoop (wakeSt slot_wakeSt)
open DispCall (inRange_toNat inArea wakeSt_iff frame_in toNat_addN toNat_subN rebase tlsScratch_rebase)

@[expose] public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A byte of `n` mapped bytes from `a` is mapped. -/
theorem mapped_of {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have := hm _ hq
  rwa [addr_of_sub'] at this

omit [Kraken.Labels] in
/-- `a + x + y` is `a + (x + y)`. -/
theorem add_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {cell : BitVec 64} {σ : RtState} {T : Nat}
  {p wp : BitVec 64} {sc : Scratches} {it : BitVec 64} {tmpl : KeccakState} {pos bits w : Nat}
  {st : MachineState}

/-- **The bytes the dispatch reads are off the dispatch's area**, none of the scratches' lines and
not the runtime's. -/
theorem reads_off (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) {q : BitVec 64}
    (hq : DispatchReads p wp T cell st.data.dmem q ∨
      InRange (addrOf grindVtableLabel + BitVec.ofNat 64 vtableCall) 8 q ∨ InRange it 1 q) :
    ¬ InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q ∧ ¬ σ.own q ∧
      ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := by
  obtain ⟨hr, ho, ha⟩ := h.shared q hq
  exact ⟨ha, ho, fun i hi hl ↦ hr ⟨lineBlock (sc.lines i), List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩), hl⟩⟩

/-- No byte of a scratch's cell is the `Pool`'s. -/
theorem cell_notPool (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) {i : Nat} (hi : i < T)
    {q : BitVec 64} (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) :
    ¬ InRange p poolBytes q := fun hp ↦
  (h.shared q (.inl (.inl (.inl hp)))).1 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩), hq⟩

/-- The workers' array is as at the dispatch after the lock. -/
theorem arr_lock (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) {m1 : MachineData}
    (hl : Lock.GLockOut (rspOf st.data) p wp T st.data.dmem m1) :
    ∀ q, InRange wp (workerBytes * T) q → m1.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
  have hfb : frameBytes = 672 := rfl
  hl.same q fun hc ↦ hc.elim
    (fun h12 ↦ (reads_off h (.inl (.inl (.inr (.inl hq))))).1 (inArea h.lo h.hi
      (by have := frame_in (o := 12) (n := 12) h.hi (by decide) (by decide) h12; omega)
      (by have := frame_in (o := 12) (n := 12) h.hi (by decide) (by decide) h12; omega)))
    (fun hp ↦ not_inRange_of_apart h.pool.workers (PoolAt.bytes h.pool.pool).2 (PoolAt.array h.pool.pool).2 hq hp)

/-- **The wake loop's context** after the lock, the futex wake's stack the `S` bytes below the return
slot `F - 8`. -/
theorem wctx (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) {m1 : MachineData}
    (hl : Lock.GLockOut (rspOf st.data) p wp T st.data.dmem m1) :
    Wake.WCtx S (rspOf st.data) p wp T m1.dmem := by
  set F := rspOf st.data with hF
  set d0 := st.data.dmem with hd0
  have PP := h.pool
  have hpool := PP.pool
  have h1 : dispatchStack S ≤ F.toNat := h.lo
  have h2 : F.toNat + frameBytes ≤ 2 ^ 64 := h.hi
  have hds : dispatchStack S = S + drainFrame + 8 := rfl
  have hdr : drainFrame = 128 := rfl
  have hfb : frameBytes = 672 := rfl
  have harr := arr_lock h hl
  have hst : ∀ q, wakeSt F S q → InRange (dispatchArea S F).1 (dispatchArea S F).2 q := fun q hq ↦ by
    rw [wakeSt_iff (by omega)] at hq
    exact inArea h1 h2 (by omega) (by omega)
  have hpk : ∀ q, Parkers wp T m1.dmem q → Parkers wp T d0 q := fun q ⟨i, hi, ho, hin⟩ ↦
    ⟨i, hi, once_congr hi (fun q hq ↦ (harr q hq).symm) ho, by rwa [parkerOf_congr hi harr] at hin⟩
  have hs : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := h.rtAt.2.2.1 "syscall" hs
  have gotA : ∀ i < 8, ¬ InRange (dispatchArea S F).1 (dispatchArea S F).2
      (gotAddr "syscall" + BitVec.ofNat 64 i) := fun i hi hA ↦
    (h.off _ (.inl hA)).1.2.1 "syscall" hs i hi (by simp [InRange])
  -- The stack below `F`, the return slot with it, is data memory.
  have hstM : ∀ q, wakeSt F S q → (d0.get? q).isSome := fun q hq ↦ by
    rw [wakeSt_iff (by omega)] at hq
    have e := toNat_subN (a := F) h1
    exact mapped_of h.stack.2.2 ((inRange_toNat (dispatchStack S + 8) e (by omega)).mpr ⟨by omega, by omega⟩)
  refine ⟨⟨by omega, PP.wakeOk.of_agree harr, fun i hi ↦ hl.kept _ ((PoolAt.array hpool).1 i hi),
    fun q hq ↦ hl.kept _ (hstM q hq),
    fun q hq hw ↦ (reads_off h (.inl (.inl (.inr (.inl hq))))).1 (hst q hw),
    fun i hi ho j hj hw ↦ ?_, fun i hi ho j hj ↦ ?_,
    mul24_lt (by have := (PoolAt.array hpool).2; unfold NoWrap workerBytes at this; omega)⟩,
    hgot.1.of_agree fun i hi ↦ hl.same _ fun hc ↦ hc.elim
      (fun h12 ↦ gotA i hi (inArea h1 h2
        (by have := frame_in (o := 12) (n := 12) h2 (by decide) (by decide) h12; omega)
        (by have := frame_in (o := 12) (n := 12) h2 (by decide) (by decide) h12; omega)))
      (fun hp ↦ PP.got "syscall" hs i hi (.inl hp)),
    hgot.2.1, fun i hi hw ↦ gotA i hi (hst _ hw),
    fun i hi hk ↦ PP.got "syscall" hs i hi (hpk _ hk).poolMem⟩
  · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
    rw [parkerOf_congr hi harr] at hw
    exact (reads_off h (.inl (.inl (.inr (.inr ⟨i, hi, ho0, inRange_add (by decide) hj⟩))))).1 (hst _ hw)
  · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
    rw [parkerOf_congr hi harr]
    exact hl.kept _ (PoolAt.parkerMapped hpool hi ho0 j hj)

/-- **`grind`'s window dispatch meets its interface**: from directive 153 with `DispatchPre`, given
`drain`'s contract for race-free jobs (with `SCRATCH` at any `@DTPOFF` `off`), the closure's
contract with a stack of `S ≥ grindClaimStack` bytes and the futex wake's on `S` bytes, the machine
reaches directive 259 with `DispatchPost`, or a stop entry. -/
theorem dispatch_spec (hp : Placed code k) {off : Nat} (hd : DrainSpecRaceFree rt S cell off)
    (hcl : GrindClaimSpec) (hS : grindClaimStack ≤ S) (hwake : FutexWakeSpec S) :
    DispatchSpec k rt S cell := by
  intro σ T p wp sc it tmpl pos bits w st h
  set F := rspOf st.data with hF
  set d0 := st.data.dmem with hd0
  have PP := h.pool
  have hpool := PP.pool
  have h1 : dispatchStack S ≤ F.toNat := h.lo
  have h2 : F.toNat + frameBytes ≤ 2 ^ 64 := h.hi
  have hfb : frameBytes = 672 := rfl
  have hds : dispatchStack S = S + drainFrame + 8 := rfl
  have hdr : drainFrame = 128 := rfl
  have hpb := PoolAt.bytes hpool
  have hpnw : p.toNat + 640 ≤ 2 ^ 64 := hpb.2
  have hpB : poolBytes = 640 := rfl
  have hctr : poolCounter = 128 := rfl
  -- The stack below `F`, the dispatch's area, the lock guard's slots and `best`, as `toNat`s.
  let Lo : BitVec 64 → Prop := fun q ↦ F.toNat - dispatchStack S ≤ q.toNat ∧ q.toNat < F.toNat
  let Ar : BitVec 64 → Prop := fun q ↦ InRange (dispatchArea S F).1 (dispatchArea S F).2 q
  have loA : ∀ q, Lo q → Ar q := fun q ⟨a, b⟩ ↦ inArea h1 h2 a (by omega)
  have b12 : ∀ q, InRange (F + 12#64) 12 q → F.toNat + 12 ≤ q.toNat ∧ q.toNat < F.toNat + 24 :=
    fun q hq ↦ frame_in (o := 12) (n := 12) h2 (by decide) (by decide) hq
  have bB : ∀ q, InRange (F + 80#64) 8 q → F.toNat + 80 ≤ q.toNat ∧ q.toNat < F.toNat + 88 :=
    fun q hq ↦ frame_in (o := 80) (n := 8) h2 (by decide) (by decide) hq
  have a12 : ∀ q, InRange (F + 12#64) 12 q → Ar q := fun q hq ↦
    have := b12 q hq; inArea h1 h2 (by omega) (by omega)
  have aB : ∀ q, InRange (F + 80#64) 8 q → Ar q := fun q hq ↦
    have := bB q hq; inArea h1 h2 (by omega) (by omega)
  have stLo : ∀ q, wakeSt F S q → Lo q := fun q hq ↦ by
    rw [wakeSt_iff (by omega)] at hq
    exact ⟨by omega, hq.2⟩
  have slotLo : ∀ q, InRange (F - 8#64) 8 q → Lo q := fun q hq ↦ stLo q (slot_wakeSt (by omega) hq)
  -- Frame bytes: the dispatch's area, data memory.
  have frA : ∀ o, o < 672 → Ar (F + BitVec.ofNat 64 o) := fun o ho ↦ by
    have := toNat_addN (a := F) (x := o) (by omega)
    exact inArea h1 h2 (by omega) (by omega)
  have frM : ∀ o, o < 672 → (d0.get? (F + BitVec.ofNat 64 o)).isSome := fun o ho ↦ h.frameMapped o ho
  have frT : ∀ o, o < 672 → (F + BitVec.ofNat 64 o).toNat = F.toNat + o := fun o ho ↦
    toNat_addN (by omega)
  -- The `Pool`'s bytes.
  have pT : ∀ i, i < 640 → (p + BitVec.ofNat 64 i).toNat = p.toNat + i := fun i hi ↦ toNat_addN (by omega)
  have pIn : ∀ i, i < 640 → InRange p poolBytes (p + BitVec.ofNat 64 i) := fun i hi ↦
    inRange_add (by decide) hi
  have pNotA : ∀ q, InRange p poolBytes q → ¬ Ar q := fun q hq ↦
    (reads_off h (.inl (.inl (.inl hq)))).1
  have ctrP : ∀ q, InRange (p + BitVec.ofNat 64 poolCounter) 8 q → InRange p poolBytes q := fun q hq ↦ by
    have e : (p + BitVec.ofNat 64 poolCounter).toNat = p.toNat + 128 := pT 128 (by decide)
    rw [inRange_toNat 8 e (by omega)] at hq
    exact (inRange_toNat poolBytes rfl (by omega)).mpr ⟨by omega, by omega⟩
  -- 1. The lock.
  refine Eventually.bind (Lock.lock_spec hp h) fun st1 ⟨hw1, hl1⟩ ↦ ?_
  have harr1 := arr_lock h hl1
  have hpk : ∀ q, Parkers wp T st1.data.dmem q → Parkers wp T d0 q := fun q ⟨i, hi, ho, hin⟩ ↦
    ⟨i, hi, once_congr hi (fun q hq ↦ (harr1 q hq).symm) ho, by rwa [parkerOf_congr hi harr1] at hin⟩
  have hc := wctx h hl1
  -- 2. The wake loop.
  refine Eventually.bind (Wake.wake_run hp hw1 hc hwake) fun st2 ⟨hpc2, hrsp2, hdf2, hr12_2, hkeep2, hwk⟩ ↦ ?_
  -- 3. `drain`'s call.
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := toNat_subN (a := F) (x := 8) (by omega)
  have hfm2 : Mapped st2.data.dmem (F - 8#64) 8 := fun i hi ↦ hwk.1 _ (hl1.kept _ (by
    have e := toNat_subN (a := F) h1
    refine mapped_of h.stack.2.2 ((inRange_toNat (dispatchStack S + 8) e (by omega)).mpr ?_)
    rw [toNat_addN (by omega), hF8]
    omega))
  refine Eventually.bind (DispCall.call_drain hp hpc2 hrsp2 hfm2 (by unfold NoWrap; rw [hF8]; omega))
    fun ⟨d3, pc3⟩ ⟨hpc3, hret3, hrsp3, hrdi3, hkeep3, hdf3, hk23, hs23⟩ ↦ ?_
  subst hpc3
  have hrdi : reg d3 .rdi = p := hrdi3.trans hr12_2
  have hk03 : Kept d0 d3.dmem := fun q hq ↦ hk23 q (hwk.1 q (hl1.kept q hq))
  -- Memory at `drain`'s entry, from the lock's end and from the dispatch.
  have keep01 : ∀ q, ¬ InRange (F + 12#64) 12 q → ¬ InRange p poolBytes q →
      st1.data.dmem.get? q = d0.get? q := fun q h12 hP ↦ hl1.same q fun hc ↦ hc.elim h12 hP
  have keep13 : ∀ q, ¬ Lo q → ¬ Parkers wp T d0 q → d3.dmem.get? q = st1.data.dmem.get? q :=
    fun q hLo hK ↦ by
      rw [hs23 q fun h' ↦ hLo (slotLo q h')]
      exact hwk.2 q fun hc ↦ hc.elim (fun hk ↦ hK (hpk q hk)) fun hs ↦ hLo (stLo q hs)
  have hP13 : ∀ q, InRange p poolBytes q → d3.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦ by
    rw [hs23 q fun h' ↦ pNotA q hq (loA q (slotLo q h'))]
    exact hwk.pool hc.loop.wake (fun q hs hq' ↦ pNotA q hq' (loA q (stLo q hs))) q hq
  have hPw : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt st1.data.dmem (p + BitVec.ofNat 64 o) n v →
      WordAt d3.dmem (p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_add]; exact hP13 _ (pIn _ (by omega))
  have hs03 : SameOutside d0 d3.dmem (DispCall.PreW S F p wp T d0) := fun q hq ↦ by
    have h12 : ¬ InRange (F + 12#64) 12 q := fun h' ↦ hq (.inl h')
    have hPM : ¬ PoolMem p wp T d0 q := fun h' ↦ hq (.inr (.inl h'))
    have hst : ¬ wakeSt F S q := fun h' ↦ hq (.inr (.inr h'))
    rw [hs23 q fun h' ↦ hst (slot_wakeSt (by omega) h'),
      hwk.2 q fun hc ↦ hc.elim (fun hk ↦ hPM (hpk q hk).poolMem) hst]
    exact keep01 q h12 fun h' ↦ hPM (.inl h')
  -- 4. `drain` on the window's job.
  obtain ⟨w0, hw0, hlt⟩ := h.w0
  have hpre := DispCall.drain_pre h off hw0 hlt hrsp3 hrdi (hdf3.trans hdf2) hk03 hs03
    (hPw (by decide) hl1.data) (hPw (by decide) hl1.vt) (hPw (by decide) hl1.tasks)
    (hPw (by decide) hl1.counter)
  refine Eventually.bind (grind_drain hd hcl hS (DispCall.best_align h) (DispCall.cell_notJ h)
    (σ := σ) (tbs := rebase sc off) (lines := sc.lines) d3 hpre) fun st4 h4 ↦ ?_
  rcases h4 with ⟨hpc4, hrsp4, hpost⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  obtain ⟨⟨cs, π, dd, σ', lines', hti, hre, hdd, hso, hrs, -⟩, hsv, hdf4⟩ := hpost
  subst hdd
  set pred := windowPred tmpl pos bits w
  set d4 := st4.data.dmem with hd4
  have hrsp4' : rspOf st4.data = F := by rw [hrsp4, hrsp3, BitVec.sub_add_cancel]
  have hk34 : Kept d3.dmem d4 := hsv.2
  have hrc := word_runClaims pred (frameEnv F).best π d3.dmem
    (fun i hi ↦ hk03 _ (frM (80 + i) (by omega) |> fun h' ↦ by rwa [← add_add] at h'))
  -- `drain`'s frame: its stack, the counter, the runtime's memory.
  have keepD : ∀ q, ¬ Lo q → ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q → ¬ σ.own q →
      (d0.get? q).isSome → (∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) →
      d4.get? q = (runClaims (grindEff pred (frameEnv F).best) π d3.dmem).get? q :=
    fun q hLo hC hO hM hL ↦ hso q fun hc ↦ by
      rcases hc with hs | hc | hf | ⟨hr, -⟩
      · refine hLo ?_
        have e : (rspOf d3 - BitVec.ofNat 64 (S + drainFrame)).toNat = F.toNat - 8 - (S + drainFrame) := by
          rw [toNat_subN (by rw [hrsp3, hF8]; omega), hrsp3, hF8]
        have := (inRange_toNat (S + drainFrame) e (by omega)).mp hs
        exact ⟨by omega, by omega⟩
      · rw [hrdi] at hc; exact hC hc
      · exact hf
      · rcases hr with ho | hn | ⟨i, hi, hl⟩
        · exact hO ho
        · have := hk03 q hM
          rw [Option.isNone_iff_eq_none] at hn
          rw [hn] at this
          cases this
        · exact hL i hi hl
  have keep34 : ∀ q, ¬ Lo q → ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q →
      ¬ InRange (F + 80#64) 8 q → ¬ σ.own q → (d0.get? q).isSome →
      (∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) →
      d4.get? q = d3.dmem.get? q := fun q hLo hC hB hO hM hL ↦
    (keepD q hLo hC hO hM hL).trans (hrc.2.1 q hB)
  -- 5. The join.
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (inRange_add (by decide) hi))
  have gpcSh : ∀ i < 8, DispatchReads p wp T cell d0 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inr (.inr (inRange_add (by decide) hi))))
  have gpcKeep3 : ∀ i < 8, d3.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) =
      d0.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hA := (reads_off h (.inl (gpcSh i hi))).1
    rw [keep13 _ (fun h' ↦ hA (loA _ h')) (fun hk ↦ PP.not_statics hk.poolMem (hGS i hi))]
    exact keep01 _ (fun h' ↦ hA (a12 _ h')) (fun hp' ↦ PP.not_statics (.inl hp') (hGS i hi))
  have gpcM : ∀ i < 8, (d0.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i)).isSome :=
    (PoolAt.noPanic hpool).1
  have gpcKeep4 : ∀ i < 8, d4.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) =
      d3.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦ by
    obtain ⟨hA, hO, hL⟩ := reads_off h (.inl (gpcSh i hi))
    exact keep34 _ (fun h' ↦ hA (loA _ h')) (fun hc ↦ PP.not_statics (.inl (ctrP _ hc)) (hGS i hi))
      (fun h' ↦ hA (aB _ h')) hO (gpcM i hi) hL
  -- A byte of the `Pool` from `entry` on, outside the counter, is as at `drain`'s entry.
  have poolKeep4 : ∀ i, i < poolBytes → (i < 128 ∨ 136 ≤ i) →
      d4.get? (p + BitVec.ofNat 64 i) = d3.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi hic ↦ by
    obtain ⟨hA, hO, hL⟩ := reads_off h (.inl (.inl (.inl (pIn i hi))))
    refine keep34 _ (fun h' ↦ hA (loA _ h')) (fun hc ↦ ?_) (fun h' ↦ hA (aB _ h')) hO
      (mapped_of hpb.1 (pIn i hi)) hL
    have e : (p + BitVec.ofNat 64 poolCounter).toNat = p.toNat + 128 := pT 128 (by decide)
    rw [inRange_toNat 8 e (by omega), pT i hi] at hc
    omega
  have hj3 : JoinAt p d3.dmem := JoinAt.of_lock hpool hk03
    (fun i hi hP ↦ by rw [hP13 _ (pIn i hi)]; exact hl1.poolKeep i hi hP) gpcKeep3 h.panicNw
    (hPw (by decide) hl1.entry) (hPw (by decide) hl1.exited) (hPw (by decide) hl1.lock)
  have hj4 : JoinAt p d4 := hj3.of_agree hk34
    (fun i hi1 hi2 ↦ poolKeep4 i hi2 (by unfold poolEntry at hi1; omega)) gpcKeep4
  -- Frame bytes below `best` or above it: as after the lock.
  have frKeep : ∀ o, o < 672 → (o < 80 ∨ 88 ≤ o) →
      d4.get? (F + BitVec.ofNat 64 o) = st1.data.dmem.get? (F + BitVec.ofNat 64 o) := fun o ho hob ↦ by
    have hA := frA o ho
    obtain ⟨⟨hO, -, hL⟩, hPM, -⟩ := h.off _ (.inl hA)
    have hT := frT o ho
    rw [keep34 _ (fun h' ↦ by have := h'.2; omega) (fun hc ↦ pNotA _ (ctrP _ hc) hA)
      (fun h' ↦ by have := bB _ h'; omega) hO (frM o ho) fun i hi hl ↦ hL i hi (.inr hl)]
    exact keep13 _ (fun h' ↦ by have := h'.2; omega) fun hk ↦ hPM hk.poolMem
  have hla : WordAt d4 (F + 16#64) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat :=
    hl1.lockAddr.of_agree fun i hi ↦ by rw [add_add]; exact frKeep _ (by omega) (by omega)
  have hit : WordAt d4 (F + 56#64) 8 it.toNat := h.itSlot.of_agree fun i hi ↦ by
    rw [add_add, frKeep _ (by omega) (by omega)]
    exact keep01 _ (fun h' ↦ by have := b12 _ h'; rw [frT _ (by omega)] at this; omega)
      (fun hp' ↦ pNotA _ hp' (frA _ (by omega)))
  have hfm4 : Mapped d4 (F - 8#64) 680 := fun i hi ↦ hk34 _ (hk03 _ (by
    by_cases h8 : i < 8
    · have e := toNat_subN (a := F) h1
      refine mapped_of h.stack.2.2 ((inRange_toNat (dispatchStack S + 8) e (by omega)).mpr ?_)
      rw [toNat_addN (by omega), hF8]
      omega
    · have := frM (i - 8) (by omega)
      rwa [show F - 8#64 + BitVec.ofNat 64 i = F + BitVec.ofNat 64 (i - 8) by
        rw [show i = 8 + (i - 8) by omega, ← add_add, show BitVec.ofNat 64 8 = 8#64 from rfl,
          BitVec.sub_add_cancel, show 8 + (i - 8) - 8 = i - 8 by omega]]))
  have hfnw : NoWrap (F - 8#64) 680 := by unfold NoWrap; rw [hF8]; omega
  have hPap : Apart (F - 8#64) 680 p poolBytes :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have := (inRange_toNat 680 hF8 (by omega)).mp hin
      exact pNotA _ (pIn i hi) (inArea h1 h2 (by omega) (by omega))
  have hGap : Apart (F - 8#64) 680 (addrOf globalPanicCountLabel) 8 :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have := (inRange_toNat 680 hF8 (by omega)).mp hin
      have gNotA : ¬ Ar (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
        (reads_off h (.inl (gpcSh i hi))).1
      exact gNotA (inArea h1 h2 (by omega) (by omega))
  have hPG : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      PP.not_statics (.inl hin) (hGS i hi)
  have hsave : ∀ r, calleeSaved r = true → reg st4.data r = reg d3 r := hsv.1
  have hr12 : reg st4.data .r12 = p :=
    (hsave .r12 rfl).trans ((hkeep3 .r12 (by simp)).trans hr12_2)
  have hv : ∀ r ∈ Wake.keep, reg d3 r = reg st.data r := fun r hr ↦
    (hkeep3 r (by simp [Wake.keep] at hr; rcases hr with rfl | rfl <;> simp)).trans (hkeep2 r hr)
  have hrbp : reg st4.data .rbp = BitVec.ofNat 64 (2 ^ 63) :=
    (hsave .rbp rfl).trans ((hv .rbp (by simp [Wake.keep])).trans h.rbp)
  refine Eventually.mono (Join.join_spec hp hj4 hla hit hfm4 hfnw hPap hGap hPG (hpc4.trans hret3)
    hrsp4' hr12 hrbp rfl) fun st5 ⟨hpc5, hrsp5, hr14_5, hr15_5, hrbp5, hdf5, hk45, hs45, hj5, hl5,
      hpl5, hpay5⟩ ↦ .inl ?_
  set d5 := st5.data.dmem with hd5
  -- **Every byte off what the dispatch writes is as at the dispatch.**
  have keep05 : ∀ q, ¬ Lo q → ¬ InRange (F + 12#64) 12 q → ¬ InRange p poolBytes q →
      ¬ Parkers wp T d0 q → ¬ InRange (F + 80#64) 8 q → ¬ σ.own q → (d0.get? q).isSome →
      (∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) →
      d5.get? q = d0.get? q := fun q hLo h12 hP hK hB hO hM hL ↦ by
    rw [hs45 q hP, keep34 q hLo (fun hc ↦ hP (ctrP q hc)) hB hO hM hL, keep13 q hLo hK]
    exact keep01 q h12 hP
  have keepFar : ∀ q, ¬ Ar q → ¬ InRange p poolBytes q → ¬ Parkers wp T d0 q → ¬ σ.own q →
      (d0.get? q).isSome →
      (∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) →
      d5.get? q = d0.get? q := fun q hA hP hK hO hM hL ↦
    keep05 q (fun h' ↦ hA (loA q h')) (fun h' ↦ hA (a12 q h')) hP hK (fun h' ↦ hA (aB q h')) hO hM hL
  -- The workers' array.
  have harr5 : ∀ q, InRange wp (workerBytes * T) q → d5.get? q = d0.get? q := fun q hq ↦ by
    obtain ⟨hA, hO, hL⟩ := reads_off h (.inl (.inl (.inr (.inl hq))))
    refine keepFar q hA (fun hp' ↦ not_inRange_of_apart PP.workers hpb.2 (PoolAt.array hpool).2 hq hp')
      (fun ⟨i, hi, ho, hin⟩ ↦ ?_) (PP.own q (.inr (.inl hq))) (mapped_of (PoolAt.array hpool).1 hq) hL
    have := (PP.parker i hi ho).2 (q - parkerOf d0 wp i).toNat hin
    rw [addr_of_sub'] at this
    exact this.2 hq
  -- The statics.
  have statM : ∀ q, Statics q → (d0.get? q).isSome := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact mapped_of (TopologyAt.mapped h.ready.1) hq
    · exact mapped_of (PoolAt.staticMapped hpool) hq
    · exact mapped_of (PoolAt.noPanic hpool).1 hq
  have statSh : ∀ q, Statics q → DispatchReads p wp T cell d0 q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inr hq)))
  have hst5 : ∀ q, Statics q → d5.get? q = d0.get? q := fun q hq ↦ by
    obtain ⟨hA, hO, hL⟩ := reads_off h (.inl (statSh q hq))
    exact keepFar q hA (fun hp' ↦ PP.not_statics (.inl hp') hq) (fun hk ↦ PP.not_statics hk.poolMem hq) hO
      (statM q hq) hL
  -- `WORKER_ID`.
  have hcell5 : ∀ j < 8, d5.get? (cell + BitVec.ofNat 64 j) = d0.get? (cell + BitVec.ofNat 64 j) :=
    fun j hj ↦ by
      obtain ⟨hA, hO, hL⟩ := reads_off h (.inl (.inr (.inr (.inr (.inl (inRange_add (by decide) hj))))))
      exact keepFar _ hA (fun hp' ↦ PP.cellApart j hj (.inl hp')) (fun hk ↦ PP.cellApart j hj hk.poolMem)
        hO (hw0.1 j hj) hL
  -- The runtime's state after `drain`.
  obtain ⟨hrt4, htls4, hln, hlive, hown, hnew⟩ := hrs
  have none03 : ∀ q, (d3.dmem.get? q).isNone → (d0.get? q).isNone := fun q hn ↦ by
    cases h0 : d0.get? q with
    | none => rfl
    | some v =>
      have := hk03 q (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none] at hn
      rw [hn] at this
      cases this
  have rtMem03 : ∀ q, RtMem σ T sc.lines d3.dmem q → RtMem σ T sc.lines d0 q := fun q hr ↦
    hr.imp_right (Or.imp_left (none03 q))
  -- The scratches' cells are none of the `Pool`'s bytes.
  have htls5 : TlsScratch σ' T sc.tbs sc.off lines' d5 := by
    have ht := (tlsScratch_rebase sc off lines' d4).mp htls4
    intro i hi
    obtain ⟨hsa, hl, hdj, ho⟩ := ht i hi
    exact ⟨hsa.of_sameOutside hk45 hs45 fun j hj _ hp' ↦ cell_notPool h hi (inRange_add (by decide) hj) hp',
      hl, hdj, ho⟩
  refine ⟨hpc5, hrsp5, hr15_5.trans ((hsave .r15 rfl).trans ((hv .r15 (by simp [Wake.keep])).trans h.r15)),
    hr14_5, hrbp5, hdf5.trans hdf4, ?_, ⟨cs, π, hti, hre, ?_⟩, ⟨σ', lines', ?_⟩,
    fun q hq ↦ hk45 q (hk34 q (hk03 q hq)), ?_, ?_, hcell5⟩
  · -- `IN_TASK`.
    refine h.inTask.of_agree fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    obtain ⟨hA, hO, hL⟩ := reads_off h (.inr (.inr (inRange_add (by decide) hi)))
    rw [BitVec.add_zero] at hA hO hL ⊢
    exact keepFar it hA (fun hp' ↦ PP.itApart (.inl hp')) (fun hk ↦ PP.itApart hk.poolMem) hO
      (h.inTask.1 0 (by decide) |> fun h' ↦ by rwa [BitVec.add_zero] at h') hL
  · -- `best`.
    have hb3 : WordAt d3.dmem (frameEnv F).best 8 usizeMax := h.best.of_agree fun i hi ↦ by
      rw [add_add]
      have hA := frA (80 + i) (by omega)
      rw [keep13 _ (fun h' ↦ by have := h'.2; rw [frT _ (by omega)] at this; omega)
        fun hk ↦ (h.off _ (.inl hA)).2.1 hk.poolMem]
      exact keep01 _ (fun h' ↦ by have := b12 _ h'; rw [frT _ (by omega)] at this; omega)
        (fun hp' ↦ pNotA _ hp' hA)
    have hw := hrc.1
    rw [hb3.2] at hw
    refine hw.of_agree fun i hi ↦ ?_
    rw [show (frameEnv F).best = F + 80#64 from rfl, add_add]
    have hA := frA (80 + i) (by omega)
    obtain ⟨⟨hO, -, hL⟩, -⟩ := h.off _ (.inl hA)
    rw [hs45 _ (pNotA _ · hA)]
    exact keepD _ (fun h' ↦ by have := h'.2; rw [frT _ (by omega)] at this; omega)
      (fun hc ↦ pNotA _ (ctrP _ hc) hA) hO (frM _ (by omega)) fun j hj hl ↦ hL j hj (.inr hl)
  · -- The runtime and the pool: the runtime after `drain` owns none of the pool's memory.
    have hpown : ∀ q, PoolMem p wp T d0 q → ¬ σ'.own q := fun q hq ho' ↦ by
      obtain ⟨-, hO, hL⟩ := reads_off h (.inl (.inl hq))
      rcases hown q ho' with ho | hn | ⟨i, hi, hl⟩
      · exact hO ho
      · have := hk03 q (hpool.2.2.2.2.2.2.2.2.2.2.2.1 q hq)
        rw [Option.isNone_iff_eq_none] at hn
        rw [hn] at this
        cases this
      · exact hL i hi hl
    -- A block `drain` handed out holds no pool byte: those were neither the runtime's, unmapped, nor
    -- in an old line, which was live and so off the pool's memory (`PoolOffLive`).
    have hpoff : PoolOffLive p wp T σ' d5 :=
      PoolOffLive.of_new h.ready.2.2.2.2 PP.own (fun q hq ↦ hpool.2.2.2.2.2.2.2.2.2.2.2.1 q hq)
        (fun q hq ↦ (poolMem_congr harr5 q).mp hq) fun b hb hnb q hq hin ↦ by
          rcases rtMem03 q (hnew b hb hnb q hin) with ho | hn | ⟨i, hi, hl⟩
          · exact .inl ho
          · exact .inr hn
          · exact absurd hl (h.ready.2.2.2.2 q hq _
              ((h.ready.2.2.2.1 i hi).2.1 (by
                have : 0 < (lineBlock (sc.lines i)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
                unfold lineBlock at this
                exact Nat.pos_of_mul_pos_left this)))
    refine ⟨RtAt.of_same hrt4 hk45 hs45 (fun q hq ↦ hpown q (.inl hq))
      (fun l hl i hi hq ↦ PP.got l hl i hi (.inl hq)),
      fun b hb hnb _ ↦ hlive b hb fun i hi he ↦ hnb (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩),
      ⟨TopologyAt.of_agree h.ready.1 fun i hi ↦ hst5 _ (.inl (inRange_add (by decide) hi)),
        PoolPre.of_pool h.ready.2.1 (PoolAt.of_join hpool (fun q hq ↦ hk45 q (hk34 q (hk03 q hq)))
          (fun i hi hP hJ ↦ by
            rw [hj5 i hi hJ, poolKeep4 i hi (by unfold PubOff at hP; omega), hP13 _ (pIn i hi)]
            exact hl1.poolKeep i hi hP)
          harr5 hst5 hl5 hpl5 hpay5) harr5 hpown,
        ⟨w0, hw0.of_agree hcell5, hlt⟩, htls5, hpoff⟩,
      fun q hq ↦ (poolMem_congr harr5 q).mp hq,
      fun i hi q hq ↦ .inl (rtMem03 q (hln i hi q hq)),
      fun b hb hnb q hq ↦ .inl (rtMem03 q (hnew b hb hnb q hq)),
      fun q hq ↦ (hown q hq).imp_right (Or.imp (none03 q) fun ⟨i, hi, hin⟩ ↦
        ⟨lineBlock (sc.lines i), List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩),
          hin⟩)⟩
  · -- Memory changed only where code that dispatches may write and in the frame's slots.
    intro q hq
    have hLo : ¬ Lo q := fun h' ↦ hq (.inl (.inl (by
      have e := toNat_subN (a := F) h1
      exact (inRange_toNat (dispatchStack S) e (by omega)).mpr ⟨h'.1, by omega⟩)))
    have hO : ¬ σ.own q := fun h' ↦ hq (.inl (.inr (.inl h')))
    have hM : (d0.get? q).isSome := by
      cases h0 : d0.get? q with
      | none => exact absurd (.inl (.inr (.inr (.inl (by rw [h0]; rfl))))) hq
      | some v => rfl
    have hPM : ¬ PoolMem p wp T d0 q := fun h' ↦ hq (.inl (.inr (.inr (.inr (.inl h')))))
    exact keep05 q hLo (fun h' ↦ hq (.inr (.inl h'))) (fun h' ↦ hPM (.inl h'))
      (fun hk ↦ hPM hk.poolMem) (fun h' ↦ hq (.inr (.inr h'))) hO hM
      fun i hi hl ↦ hq (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩))))))
  · -- The workers' array.
    exact harr5

end

end

#guard_axioms dispatch_spec

end ProverAsm.Transcript.X64Tier.Grind
