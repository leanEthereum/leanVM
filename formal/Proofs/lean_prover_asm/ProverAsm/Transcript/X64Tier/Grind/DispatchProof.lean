module

public import ProverAsm.Transcript.X64Tier.Grind.ClaimDispatch
public import ProverAsm.Transcript.X64Tier.Grind.DispatchSite
public import ProverAsm.Transcript.X64Tier.Grind.DispatchJoin
import ProverAsm.Heavy

/-!
# `grind`'s window dispatch meets its interface (x86-64)

`dispatch_spec`: from directive 153 (`DispatchPre`), the lock and the job's words (`Lock.lock_spec`) to the store that opens the dispatch
(182); from there to the end of the site's wait (213) the pool's one contract (`DrainSpecMachine`, `grind_dispatch`), the window to
`drain`'s call by its check (`open_check`), the wait by `grind_quiet`; then the locks' release (`Join.release_spec`) to directive 259.

Two facts that `GrindPre` does not state are hypotheses: `StaticsGot`, and that `IN_TASK` is none of the words that only the threads' code
reads.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
  ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit.X64 (Scratches DispatchMem)
open ProverX64V3Clmul.Transcript
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverX64V3Clmul.Runtime (inRange_add RtAt.of_same PoolAt.bytes PoolAt.array PoolAt.workers PoolAt.noPanic PoolAt.staticMapped
  TopologyAt.mapped PubOff JoinAt JoinAt.of_lock not_inRange_of_apart Statics wordAt_pool)
open ProverX64V3Clmul.Trace (apart_of_not_inRange)
open ProverAsm.Transcript.X64Tier.Grind.DispCall (toNat_addN toNat_subN inRange_toNat frame_in inArea wakeSt_iff PreW)

@[expose] public section

/-- The site at the opening `o`, for the check of the window (`DispatchOpen.lean`): the frame at `F`, no slot of its own. -/
def openCtx [Kraken.Labels] (S : Nat) (F p wp : BitVec 64) (T : Nat) (thr : Nat → BitVec 64) (o : MachineData) : Open.Ctx where
  p := p
  wp := wp
  F := F
  T := T
  N := S + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem p 8)
  thr := thr
  C := openCert
  m := o

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {cell : BitVec 64} {σ : RtState} {T : Nat}
  {p wp : BitVec 64} {sc : Scratches} {it : BitVec 64} {tmpl : KeccakState} {pos bits w : Nat}
  {st : MachineState} {d : DataMem}

/-- The runtime's state in each memory that the site leaves before the claims. -/
theorem Pub.rtAt (hM : Pub S (rspOf st.data) p wp T st.data.dmem d) (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) :
    RtAt rt σ d := by
  have h2 := h.hi
  have hfb : frameBytes = 672 := rfl
  refine RtAt.of_same h.rtAt hM.kept hM.same (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
  · rcases DispCall.preW_cases h hq with ⟨a, b⟩ | hP
    · exact (h.off q (.inl (inArea h.lo h2 a (by omega)))).1.1
    · exact h.pool.own q hP
  · rcases DispCall.preW_cases h hq with ⟨a, b⟩ | hP
    · exact (h.off _ (.inl (inArea h.lo h2 a (by omega)))).1.2.1 l hl i hi (BarFix.self _)
    · exact h.pool.got l hl i hi hP

/-- **The job's bytes at the dispatch** (`JobOk`), `m` the sequential view of `drain`'s call. -/
theorem jobOk (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) (hA : StaticsGot) (hB : ¬ ThreadRo it) {m : MachineData}
    (hM : Pub S (rspOf st.data) p wp T st.data.dmem m.dmem) (hrdi : reg m .rdi = p) (hrsp : rspOf m = rspOf st.data - 8#64)
    {slot : BitVec 64 → Prop} (hslot : ∀ q, ¬ slot q) (stk : Nat → BitVec 64) (mem : DataMem) :
    JobOk (dispOf rt S T sc.tbs sc.off (grindJob (frameData (rspOf st.data))) cell σ sc.lines 0 m slot (fun _ ↦ False) (fun _ ↦ False) stk mem)
      (GrindJ (frameEnv (rspOf st.data)) (frameData (rspOf st.data))) (fun _ ↦ GRd (frameEnv (rspOf st.data)) (frameData (rspOf st.data)))
      fun _ ↦ InRange (frameEnv (rspOf st.data)).best 8 := by
  have h1 := h.lo
  have h2 := h.hi
  have hfb : frameBytes = 672 := rfl
  have hds : dispatchStack S = S + drainFrame + 8 := rfl
  have hF8 : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := toNat_subN (x := 8) (by omega)
  have E := entryOk h hA hB
  -- A byte of the job is one of the frame, from offset 28 on, or of `first_nonce`'s tables.
  have area : ∀ q, GrindJ (frameEnv (rspOf st.data)) (frameData (rspOf st.data)) q →
      InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q ∨ InRegions (tableRegions firstNonceTables) q := fun q hq ↦
    (DispCall.jFrame h2 hq).imp_left fun ⟨a, b⟩ ↦ inArea h1 h2 (by omega) b
  have free : ∀ q, GrindJ (frameEnv (rspOf st.data)) (frameData (rspOf st.data)) q →
      ¬ PoolBytes σ T p wp cell sc.tbs st.data.dmem q := fun q hq hb ↦ by
    have hb : ¬ InRegions (sc.regions T ++ tableRegions firstNonceTables) q ∧ ¬ σ.own q ∧
        ¬ InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q :=
      hb.elim (fun hb ↦ h.shared q (.inl hb)) (h.workers q)
    rcases area q hq with ha | ⟨r, hr, ht⟩
    · exact hb.2.2 ha
    · exact hb.1 ⟨r, List.mem_append_right _ hr, ht⟩
  refine ⟨fun q hq ↦ hM.kept q ?_, fun q hq ↦ ?_, fun _ q _ hq ↦ .inl hq.job, fun _ q _ hq ↦ ⟨bestJ hq, ?_⟩⟩
  · rcases DispCall.jFrame h2 hq with ⟨a, b⟩ | ⟨r, hr, ht⟩
    · exact mapped_of h.frameMapped ((inRange_toNat frameBytes rfl h2).mpr ⟨by omega, b⟩)
    · obtain ⟨t, htt, rfl⟩ := List.mem_map.mp hr
      have := (h.inv.2.2.1 t htt).1 _ ht
      rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at this
      rw [this]
      rfl
  · obtain ⟨hbar, hid⟩ := free_byte (job := grindJob (frameData (rspOf st.data))) (S' := S) (c0 := 0) (stk := stk) (mem := mem) (slot := slot)
      (priv := fun _ ↦ False) (stop := fun _ ↦ False) (md := m) h.two E (hM.since h) hrdi (free q hq) (h.off q (area q hq)).1.2.1 id
    refine ⟨fun hs ↦ ?_, hid, hbar, (h.off q (area q hq)).1⟩
    -- `drain`'s stack is below the frame.
    have e : (rspOf m - BitVec.ofNat 64 (S + drainFrame)).toNat = (rspOf st.data).toNat - dispatchStack S := by
      rw [hrsp, toNat_subN (by omega), hF8]
      omega
    have hs := (inRange_toNat (S + drainFrame) e (by omega)).mp hs
    rcases DispCall.jFrame h2 hq with ⟨a, b⟩ | ht
    · omega
    · exact h.tablesOff q (inArea h1 h2 (by omega) (by omega)) ht
  · have hb := frame_in (o := 80) (n := 8) h2 (by decide) (by decide) hq
    have ha : InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q := inArea h1 h2 (by omega) (by omega)
    refine free_write (rt := rt) (S' := S) (σ0 := σ) (σ := σ) (sc := sc) (md := m) (m := st.data) (job := grindJob (frameData (rspOf st.data)))
      (lines := sc.lines) (c0 := 0) (stk := stk) (mem := mem) (priv := fun _ ↦ False) (stop := fun _ ↦ False) (free q (bestJ hq)) (h.off q (.inl ha)).1.2.1
      (fun hv ↦ (h.slotOff q hv).2.2 ha) (fun hr ↦ ?_) (hslot q) fun hro ↦ (h.threadRo q hro).1.2.2 ha
    rw [hrsp] at hr
    have := (inRange_toNat 8 hF8 (by omega)).mp hr
    omega

/-- **`grind`'s window dispatch meets its interface**, the closure and `first_nonce` placed, under the pool's one contract with a claim's
stack of `S` bytes, and given the two facts that `GrindPre` does not state. -/
theorem dispatch_spec {kc kf : Nat} (hp : Placed code k) (hc : Placed FiatShamirProverFiatShamirStateClosure0.code kc)
    (hf : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kf) {off : Nat} (hd : DrainSpecMachine rt S cell off)
    (hS : grindClaimStack ≤ S) (hbud : rt.budget ≤ S) (hA : StaticsGot) (hB : ¬ ThreadRo it) : DispatchSpec k rt S cell it off := by
  intro σ T p wp sc tmpl pos bits w st hoff h
  subst hoff
  set F := rspOf st.data with hF
  set d0 := st.data.dmem with hd0
  have hFt : F.toNat = (rspOf st.data).toNat := rfl
  have PP := h.pool
  have hpool := PP.pool
  have hT := h.two
  have hT1 : 0 < T := by omega
  have h1 : dispatchStack S ≤ F.toNat := h.lo
  have h2 : F.toNat + frameBytes ≤ 2 ^ 64 := h.hi
  have hfb : frameBytes = 672 := rfl
  have hds : dispatchStack S = S + drainFrame + 8 := rfl
  have hdr : drainFrame = 128 := rfl
  have hpb := PoolAt.bytes hpool
  have hpnw : p.toNat + 640 ≤ 2 ^ 64 := hpb.2
  have hpB : poolBytes = 640 := rfl
  have hanw := (PoolAt.array hpool).2
  have E := entryOk h hA hB
  -- The dispatch's area.
  let Ar : BitVec 64 → Prop := fun q ↦ InRange (dispatchArea S F).1 (dispatchArea S F).2 q
  have frT : ∀ o, o < 672 → (F + BitVec.ofNat 64 o).toNat = F.toNat + o := fun o ho ↦ toNat_addN (by omega)
  have frA : ∀ o, o < 672 → Ar (F + BitVec.ofNat 64 o) := fun o ho ↦ by
    have := frT o ho
    exact inArea h1 h2 (by omega) (by omega)
  have pIn : ∀ i, i < 640 → InRange p poolBytes (p + BitVec.ofNat 64 i) := fun i hi ↦ inRange_add (by decide) hi
  have pNotA : ∀ q, InRange p poolBytes q → ¬ Ar q := fun q hq ↦ (reads_off h (.inl (.inl ⟨hT, .inl hq⟩))).1
  -- 1. The lock, to the opening.
  refine Eventually.bind (Lock.lock_spec hp h) fun st0 ⟨hpc0, hl⟩ ↦ ?_
  have hM0 : Pub S F p wp T d0 st0.data.dmem := Pub.of_lock h hl
  -- 2. The sequential view of `drain`'s call.
  let KO := openCtx S F p wp T σ.thr st0.data
  set m := KO.view openFin (Host.addrOf (k + 195)) st0.data with hm
  set M1 := m.dmem with hM1d
  have hvr := Open.viewRegs_get (K := KO) (fin := openFin) st0.data.regs
  have hrspm : rspOf m = F - 8#64 := hvr.2.1
  have hrdi : reg m .rdi = p := hvr.1
  have hret1 : retOf m = Host.addrOf (k + 195) := Open.view_ret
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → openFin.regs.lookup r = some v → reg m r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hr12m : reg m .r12 = p := hmr .r12 (.var 1) (by simp [Open.callee]) open_regs.1
  have hrbpm : reg m .rbp = BitVec.ofNat 64 (2 ^ 63) :=
    ((hmr .rbp (.var 27) (by simp [Open.callee]) open_regs.2.1).trans (Open.v_reg (K := KO) (t := 0) (w := 1#64) (i := 7) (by decide))).trans (hl.rbp.trans h.rbp)
  have hr15m : reg m .r15 = BitVec.ofNat 64 w :=
    ((hmr .r15 (.var 35) (by simp [Open.callee]) open_regs.2.2).trans (Open.v_reg (K := KO) (t := 0) (w := 1#64) (i := 15) (by decide))).trans (hl.r15.trans h.r15)
  have hk1 : Kept st0.data.dmem M1 := fun q hq ↦ Open.view_kept hq
  have hs01 : SameOutside st0.data.dmem M1 fun q ↦ InRange (F - 8#64) 8 q ∨ InRange p 8 q ∨ InRange (p + BitVec.ofNat 64 256) 8 q :=
    fun q hq ↦ Open.viewMem_off fun hs ↦ by
      rcases hs with ⟨o, ho, -⟩ | hs | hs | hs
      · exact absurd ho List.not_mem_nil
      · exact hq (.inr (.inr hs))
      · exact hq (.inr (.inl hs))
      · exact hq (.inl hs)
  have hdfm : m.df = false := by
    rw [hm, Open.view_df]
    exact hl.df
  clear_value m
  have hM1 : Pub S F p wp T d0 M1 := hM0.view h hk1 hs01
  have hL0 := hM0.since h
  have hL := hM1.since h
  -- 3. `drain`'s precondition, and the pool at the dispatch.
  obtain ⟨hDP, hinv1, hrt1, htls1, hoffJ, -⟩ := DispCall.drain_pre h h.ready.1.2.2.1 hT1 hrspm hrdi hdfm hM1.kept hM1.same hM1.data hM1.vt
    hM1.tasks hM1.counter
  have hw0 : ∀ {o n v : Nat}, 560 ≤ o ∧ o + n ≤ poolBytes → WordAt d0 (p + BitVec.ofNat 64 o) n v →
      ∀ {d : DataMem}, Pub S F p wp T d0 d → WordAt d (p + BitVec.ofNat 64 o) n v := fun ho hw d hM ↦
    wordAt_pool hM.pool (by omega) (fun j hj ↦ by unfold PubOff; omega) hw
  obtain ⟨hwp, hwl⟩ := PoolAt.workers hpool
  have hlive : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ ([] : List (BitVec 64 × Nat)) → b ∈ σ.live := fun b hb _ _ ↦ hb
  let K := waitCtx p m
  have hKS : ∀ q, ¬ K.Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := toNat_subN (x := 8) (by omega)
  -- `drain`'s stack is below the frame.
  have hscr : ∀ q, scratchRet m (S + drainFrame) q → F.toNat - dispatchStack S ≤ q.toNat ∧ q.toNat < F.toNat := fun q hq ↦ by
    have e : (rspOf m - BitVec.ofNat 64 (S + drainFrame)).toNat = F.toNat - dispatchStack S := by
      rw [hrspm, toNat_subN (by omega), hF8]
      omega
    have := (inRange_toNat (S + drainFrame + 8) e (by omega)).mp hq
    omega
  have hscrA : ∀ q, scratchRet m (S + drainFrame) q → Ar q := fun q hq ↦ have := hscr q hq; inArea h1 h2 (by omega) (by omega)
  have hSO : SiteOn st.data m (dispatchStack S) S p K.Slot (fun _ ↦ False) :=
    ⟨hrdi, hDP.1, fun q hq ↦ (inRange_toNat (dispatchStack S + 8) (toNat_subN h1) (by omega)).mpr (by have := hscr q hq; omega),
      fun q hq ↦ hq.elim (fun hq ↦ absurd hq (hKS q)) False.elim⟩
  have hthere : PoolThere S T sc.tbs sc.off cell σ sc.lines (grindJob (frameData F)) wp m :=
    poolThere_of_since (sc := sc) hT E hL hSO (fun q hq ↦ ⟨fun hm' ↦ by
        obtain ⟨j, hj, rfl⟩ : ∃ j < 8, q = addrOf grindVtableLabel + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 j :=
          ⟨_, hq, (ProverX64V3Clmul.Runtime.addr_of_sub' _ _).symm⟩
        rw [add_add] at hm'
        exact h.vtPool _ (by unfold vtableCall; omega) hm', fun hl' ↦ h.lateVt q hl' hq⟩)
      hlive (hw0 (by decide) hwp hM1) (hw0 (by decide) hwl hM1) fun q hq ↦ hM1.ro h hq
  -- 4. The site at the opening.
  have hrt0 := hM0.rtAt h
  have hKOk : KO.Ok := Open.ctx_ok_of (K := KO) hrt0 hthere hrdi hrspm rfl rfl PP.workers
    (fun q hq ↦ (h.off q (.inl (hscrA q hq))).1.2.1) h1 (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil)
    fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hentry1 : WordAt M1 (p + BitVec.ofNat 64 poolEntry) 8 0 := by
    show WordAt m.dmem _ 8 0
    rw [hm]
    exact (Open.view_entry hKOk).wordAt (by decide)
  have hTb : 24 * T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hanw; omega
  have hMem : Open.Mem KO st0.data.dmem := Open.mem_of hrt0 (since_facts (sc := sc) hT E hL0 hlive).live rfl hTb
    (hw0 (by decide) hwp hM0) (hw0 (by decide) hwl hM0) (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil) fun q hq ↦ by
      have hq : InRange (F - 8#64 - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q := hq
      rw [← hrspm] at hq
      have := hscr q hq
      exact hM0.kept q (mapped_of h.stack.2.2 ((inRange_toNat (dispatchStack S + 8) (toNat_subN h1) (by omega)).mpr (by omega)))
  have hgen : Open.Bytes st0.data.dmem p 8 KO.g0 := by
    have hw : WordAt st0.data.dmem p 8 (wordOf st0.data.dmem p 8) := ⟨fun i hi ↦ hM0.kept _ (hpb.1 i (by omega)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt .r12 [] openCert) st0.data :=
    Open.sat_open (K := KO) (pR := .r12) (ps := []) hMem hl.rsp hl.r12 rfl hgen (fun _ ho ↦ absurd ho List.not_mem_nil)
      (fun _ ho ↦ absurd ho List.not_mem_nil) hl.df
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  let JO : MachineState → Prop := fun st' ↦ ∃ r, Open.Pos (KO.seen openFin (Host.addrOf (k + 195)) st0.data) openFin code k openHead 60 r st'
  have hopen : QuietOpen Host.exe rt S T wp σ K.Slot (fun _ ↦ False) st0 m JO
      (Open.bound (KO.seen openFin (Host.addrOf (k + 195)) st0.data) openFin code k openHead 60) := by
    rw [hm]
    refine Open.quietOpen_view (K := KO) hfrag hKOk open_check open_fixed hpc0 hSat rfl rfl (by omega) PP.align
      (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil) (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil⟩) ?_
    obtain ⟨v, hv, hw⟩ := PP.closed
    exact ⟨v, hv, wordAt_pool hl.poolKeep (by decide) (fun j hj ↦ by unfold Lock.LockOff poolEntry; omega) hw⟩
  have hKok : K.Ok := ⟨hr12m, show Reg64.r12 ≠ .rsp from nofun, by
    show p.toNat + (poolExited + 8) ≤ 2 ^ 64
    unfold poolExited
    omega,
    fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil⟩
  -- 5. The dispatch, to the end of the wait.
  have hDA : DispatchAt rt S T sc.tbs sc.off (grindJob (frameData F)) cell σ sc.lines wp st0 m K.Slot (fun _ ↦ False)
      (Host.addrOf (k + 213)) JO (Quiet.Inv K (k + 195) waitTable) (fun _ ↦ False) := {
    pre := hDP
    cellEq := h.ready.1.2.2.2.2.1
    rtAt := hrt1
    tls := htls1
    cells := h.ready.2.1
    loc := fun q hq ↦ hoffJ q (.inr hq)
    there := hthere
    room := ⟨Nat.zero_le _, by
      show 512 + max T (512 / 4) < 2 ^ 64
      omega⟩
    entry0 := by rw [hrdi]; exact hentry1
    exited0 := by rw [hrdi]; exact hM1.exited
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hrdi]
      refine grind_quiet hp ?_ hKok hrbpm hret1
      rw [hm]
      exact Open.saved_of (K := KO.seen openFin (Host.addrOf (k + 195)) st0.data)
        (by rw [show reg (KO.view openFin (Host.addrOf (k + 195)) st0.data) .rdi = p from hvr.1]; exact PP.align) hvr.1 hvr.2.1
    stops := ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩
    slots := fun _ _ q hq ↦ hq.elim (fun h ↦ (hKS q h).elim) False.elim
    pool := fun _ _ ↦ barFix_of_since (sc := sc) hT E hL hSO }
  -- `best` is as at the dispatch.
  have hbest1 : WordAt M1 (frameEnv F).best 8 usizeMax := h.best.of_agree fun i hi ↦ by
    rw [show (F + 80#64 : BitVec 64) = F + BitVec.ofNat 64 80 from rfl, add_add]
    have hT' := frT (80 + i) (by omega)
    refine hM1.same _ fun hw ↦ (DispCall.preW_cases h hw).elim (fun ⟨_, b⟩ ↦ by omega) (h.off _ (.inl (frA (80 + i) (by omega)))).2.1
  refine Eventually.bind (grind_dispatch hc hf hd hS hDA hinv1 hbest1 (DispCall.best_align h)
    fun stk mem ↦ jobOk h hA hB hM1 hrdi hrspm hKS stk mem) fun st3 ⟨hpc3, hI3, ⟨j, hwait⟩, ⟨σ', lines', hend⟩, hwoken⟩ ↦ ?_
  obtain ⟨hrsp3, hr12_3, hr15_3, hrbp3, hdf3⟩ := grind_out hp hI3 hpc3
  -- 6. What the wait's end leaves of memory.
  set M2 := st3.data.dmem with hM2d
  obtain ⟨hrt2, htls2, hln, hlv2, hown, hnew, hthr⟩ := hend.step
  have hk12 : KeptOff (RtMem σ T sc.lines M1) M1 M2 := hend.saved.2
  obtain ⟨cs, hti, hso⟩ := hend.run
  replace hso : SameOutside (runClaims (grindEff (windowPred tmpl pos bits w) (frameEnv F).best) cs M1) M2 _ := hso
  have frM : ∀ o, o < 672 → (d0.get? (F + BitVec.ofNat 64 o)).isSome := fun o ho ↦ h.frameMapped o ho
  have hrc := word_runClaims (windowPred tmpl pos bits w) (frameEnv F).best cs M1 fun i hi ↦ by
    rw [show (frameEnv F).best = F + BitVec.ofNat 64 80 from rfl, add_add]
    exact hM1.kept _ (frM _ (by omega))
  have none1 : ∀ q, (M1.get? q).isNone → (d0.get? q).isNone := fun q hn ↦ by
    rw [← Option.not_isSome] at hn ⊢
    simp only [Bool.not_eq_true', Bool.eq_false_iff] at hn ⊢
    exact fun h' ↦ hn (hM1.kept q h')
  have rtMem0 : ∀ q, RtMem σ T sc.lines M1 q → RtMem σ T sc.lines d0 q := fun q hr ↦ hr.imp_right (Or.imp_left (none1 q))
  have nRt : ∀ q, ¬ σ.own q → (d0.get? q).isSome → (∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) →
      ¬ RtMem σ T sc.lines d0 q := fun q a b c hr ↦ hr.elim a fun hr ↦ hr.elim (fun hn ↦ by
        rw [← Option.not_isSome, b] at hn; cases hn) fun ⟨i, hi, hl'⟩ ↦ c i hi hl'
  have counts : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q → InRange p poolBytes q := fun q hq ↦ by
    rw [hrdi] at hq
    exact hq.elim (fun hq ↦ BarFix.sub hq (by decide) (by decide)) counts_pool
  -- A byte that `drain`, the claims and the pool's threads leave alone.
  have keepD : ∀ q, ¬ (F.toNat - dispatchStack S ≤ q.toNat ∧ q.toNat < F.toNat) →
      ¬ (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q) → ¬ LateFree σ wp T sc.tbs q →
      ¬ RtMem σ T sc.lines d0 q → M2.get? q = (runClaims (grindEff (windowPred tmpl pos bits w) (frameEnv F).best) cs M1).get? q :=
    fun q a b c e ↦ hso q fun hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact a (hscr q (BarFix.toRet hq))
      · exact b hq
      · exact c hq
      · exact e (rtMem0 q hq.1)
  have keep12 : ∀ q, ¬ (F.toNat - dispatchStack S ≤ q.toNat ∧ q.toNat < F.toNat) →
      ¬ (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q) → ¬ LateFree σ wp T sc.tbs q →
      ¬ RtMem σ T sc.lines d0 q → ¬ InRange (frameEnv F).best 8 q → M2.get? q = M1.get? q :=
    fun q a b c e f ↦ (keepD q a b c e).trans (hrc.2.1 q f)
  have bB : ∀ q, InRange (frameEnv F).best 8 q → F.toNat + 80 ≤ q.toNat ∧ q.toNat < F.toNat + 88 :=
    fun q hq ↦ frame_in (o := 80) (n := 8) h2 (by decide) (by decide) hq
  have aB : ∀ q, InRange (frameEnv F).best 8 q → Ar q := fun q hq ↦ have := bB q hq; inArea h1 h2 (by omega) (by omega)
  have loA : ∀ q, F.toNat - dispatchStack S ≤ q.toNat ∧ q.toNat < F.toNat → Ar q := fun q hq ↦ inArea h1 h2 hq.1 (by omega)
  -- What `DispatchPre` says of a frame byte.
  have frO : ∀ o, o < 672 → ¬ RtMem σ T sc.lines d0 (F + BitVec.ofNat 64 o) ∧ ¬ PoolMem p wp T d0 (F + BitVec.ofNat 64 o) := fun o ho ↦ by
    obtain ⟨⟨a, -, b⟩, c, -⟩ := h.off _ (.inl (frA o ho))
    exact ⟨nRt _ a (frM o ho) fun i hi hl' ↦ b i hi (.inr hl'), c⟩
  -- A frame byte but `best`'s is as in the view, from offset 24 on as at the dispatch.
  have frKeep : ∀ o, o < 672 → (o < 80 ∨ 88 ≤ o) → M2.get? (F + BitVec.ofNat 64 o) = M1.get? (F + BitVec.ofNat 64 o) := fun o ho hob ↦ by
    have hT' := frT o ho
    exact keep12 _ (by omega) (fun hq ↦ pNotA _ (counts _ hq) (frA o ho)) (fun hq ↦ (late_off h hq).1 (frA o ho)) (frO o ho).1
      fun hq ↦ by have := bB _ hq; omega
  -- A byte that the dispatch reads is off all this.
  have rdO : ∀ q, DispatchReads p wp T cell d0 q ∨ InRange it 1 q → (d0.get? q).isSome → ¬ Ar q ∧ ¬ RtMem σ T sc.lines d0 q := fun q hq hq' ↦
    have ho := reads_off h hq
    ⟨ho.1, nRt q ho.2.1 hq' ho.2.2⟩
  -- The `Pool`'s words from offset 392 on are as in the view.
  have poolKeep : ∀ i < poolBytes, 392 ≤ i → M2.get? (p + BitVec.ofNat 64 i) = M1.get? (p + BitVec.ofNat 64 i) := fun i hi h392 ↦ by
    have hin := pIn i hi
    obtain ⟨a, b⟩ := rdO _ (.inl (.inl ⟨hT, .inl hin⟩)) (hpb.1 i hi)
    have e := toNat_addN (a := p) (x := i) (by omega)
    refine keep12 _ (fun hq ↦ a (loA _ hq)) (fun hq ↦ ?_) (fun hq ↦ (late_off h hq).2.1 hin) b fun hq ↦ a (aB _ hq)
    rw [hrdi] at hq
    have key : ∀ o, o + 8 ≤ 392 → ¬ InRange (p + BitVec.ofNat 64 o) 8 (p + BitVec.ofNat 64 i) := fun o ho hq ↦ by
      have := (inRange_toNat 8 (toNat_addN (a := p) (x := o) (by omega)) (by omega)).mp hq
      omega
    exact hq.elim (key 128 (by decide)) fun hq ↦ hq.elim (key 256 (by decide)) (key 384 (by decide))
  have pw12 : ∀ {o n v : Nat}, 392 ≤ o ∧ o + n ≤ poolBytes → WordAt M1 (p + BitVec.ofNat 64 o) n v → WordAt M2 (p + BitVec.ofNat 64 o) n v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [add_add]
      exact poolKeep _ (by omega) (by omega)
  -- The statics and `WORKER_ID` are as at the dispatch.
  have statM : ∀ q, Statics q ∨ InRange cell 8 q → (d0.get? q).isSome := fun q hq ↦ by
    rcases hq with (hq | hq | hq) | hq
    · exact mapped_of (TopologyAt.mapped h.ready.1.1) hq
    · exact mapped_of (PoolAt.staticMapped hpool) hq
    · exact mapped_of (PoolAt.noPanic hpool).1 hq
    · exact mapped_of h.ready.1.2.2.1.1 hq
  have statR : ∀ q, Statics q ∨ InRange cell 8 q → DispatchReads p wp T cell d0 q := fun q hq ↦ by
    rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inr (.inr (.inr (.inl hq)))
  have statP : ∀ q, Statics q ∨ InRange cell 8 q → ¬ PoolMem p wp T d0 q := fun q hq hm' ↦ by
    rcases hq with hq | hq
    · exact PP.not_statics hm' hq
    · refine PP.cellApart (q - cell).toNat hq ?_
      rwa [ProverX64V3Clmul.Runtime.addr_of_sub']
  have far1 : ∀ q, ¬ Ar q → ¬ PoolMem p wp T d0 q → M1.get? q = d0.get? q := fun q a b ↦ hM1.same q fun hw ↦
    (DispCall.preW_cases h hw).elim (fun ⟨c, e⟩ ↦ a (inArea h1 h2 c (by omega))) b
  have far2 : ∀ q, ¬ Ar q → ¬ PoolMem p wp T d0 q → ¬ LateFree σ wp T sc.tbs q → ¬ RtMem σ T sc.lines d0 q → M2.get? q = d0.get? q :=
    fun q a b c e ↦ (keep12 q (fun hq ↦ a (loA q hq)) (fun hq ↦ b ⟨hT, .inl (counts q hq)⟩) c e fun hq ↦ a (aB q hq)).trans (far1 q a b)
  have stat2 : ∀ q, Statics q ∨ InRange cell 8 q → M2.get? q = d0.get? q := fun q hq ↦
    have hr := rdO q (.inl (statR q hq)) (statM q hq)
    far2 q hr.1 (statP q hq) (fun hl' ↦ have ho := late_off h hl'; hq.elim ho.2.2.1 ho.2.2.2.1) hr.2
  have gpcS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦ .inr (.inr (inRange_add (by decide) hi))
  have hJ1 : JoinAt p M1 := JoinAt.of_lock hpool hM1.kept hM1.pool (fun i hi ↦
      far1 _ (rdO _ (.inl (statR _ (.inl (gpcS i hi)))) (statM _ (.inl (gpcS i hi)))).1 (statP _ (.inl (gpcS i hi)))) h.panicNw hentry1 hM1.exited hM1.lock
  have hkF : ∀ q, ¬ RtMem σ T sc.lines d0 q → (d0.get? q).isSome → (M2.get? q).isSome := fun q hr hq ↦
    hk12 q (fun h' ↦ hr (rtMem0 q h')) (hM1.kept q hq)
  have hheld : Join.Held p M2 := {
    lock := pw12 (by decide) hJ1.lock
    panicFutex := pw12 (by decide) hJ1.panicFutex
    panicPoison := pw12 (by decide) hJ1.panicPoison
    payload := pw12 (by decide) hJ1.payload
    mapped := fun i hi ↦ hkF _ (rdO _ (.inl (.inl ⟨hT, .inl (pIn i hi)⟩)) (hpb.1 i hi)).2 (hpb.1 i hi)
    nw := hpb.2
    noPanic := (PoolAt.noPanic hpool).of_agree fun i hi ↦ stat2 _ (.inl (gpcS i hi))
    panicNw := h.panicNw }
  -- 7. The release.
  have hla : WordAt M2 (F + 16#64) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat := hM1.lockAddr.of_agree fun i hi ↦ by
    rw [show (F + 16#64 : BitVec 64) = F + BitVec.ofNat 64 16 from rfl, add_add]
    exact frKeep _ (by omega) (by omega)
  have hit : WordAt M2 (F + 56#64) 8 it.toNat := h.itSlot.of_agree fun i hi ↦ by
    rw [show (F + 56#64 : BitVec 64) = F + BitVec.ofNat 64 56 from rfl, add_add, frKeep _ (by omega) (by omega)]
    have hT' := frT (56 + i) (by omega)
    exact hM1.same _ fun hw ↦ (DispCall.preW_cases h hw).elim (fun ⟨_, b⟩ ↦ by omega) (frO (56 + i) (by omega)).2
  have inF : ∀ q, InRange F 672 q → Ar q := fun q hq ↦ by
    have := (inRange_toNat 672 rfl h2).mp hq
    exact inArea h1 h2 (by omega) (by omega)
  have hPap : Apart F 672 p poolBytes := apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ pNotA _ (pIn i hi) (inF _ hin)
  have hGap : Apart F 672 (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
    (rdO _ (.inl (statR _ (.inl (gpcS i hi)))) (statM _ (.inl (gpcS i hi)))).1 (inF _ hin)
  have hPG : Apart p poolBytes (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
    PP.not_statics ⟨hT, .inl hin⟩ (gpcS i hi)
  refine Eventually.mono (Join.release_spec hp hheld hla hit (fun o ho ↦ hkF _ (frO o ho).1 (frM o ho)) h.frameNw hPap hGap hPG hpc3
    (hrsp3.trans (by rw [hrspm, BitVec.sub_add_cancel])) (hr12_3.trans hr12m)) fun st5 ⟨hpc5, hrsp5, hr14_5, hr15_5, hrbp5, hdf5, hk25, hs25,
      hj5, hl5, hpl5, hpay5⟩ ↦ .inl ?_
  set M5 := st5.data.dmem with hM5d
  have far5 : ∀ q, ¬ Ar q → ¬ PoolMem p wp T d0 q → ¬ LateFree σ wp T sc.tbs q → ¬ RtMem σ T sc.lines d0 q → M5.get? q = d0.get? q :=
    fun q a b c e ↦ (hs25 q fun hq ↦ b ⟨hT, .inl hq⟩).trans (far2 q a b c e)
  have stat5 : ∀ q, Statics q ∨ InRange cell 8 q → M5.get? q = d0.get? q := fun q hq ↦
    (hs25 q fun hp' ↦ statP q hq ⟨hT, .inl hp'⟩).trans (stat2 q hq)
  have hkoff : KeptOff (RtMem σ T sc.lines d0) d0 M5 := fun q hr hq ↦ hk25 q (hkF q hr hq)
  -- The workers' array: workers may have started.
  have hanp : ∀ q, InRange wp (workerBytes * T) q → ¬ InRange p poolBytes q := fun q hq ↦ not_inRange_of_apart PP.workers hpb.2 hanw hq
  have hentry0 : ∀ q, InRange wp workerBytes q → M5.get? q = d0.get? q := fun q hq ↦ by
    have ha : InRange wp (workerBytes * T) q := by
      have := Nat.mul_le_mul_left workerBytes hT
      unfold InRange workerBytes at hq ⊢
      unfold workerBytes at this
      omega
    obtain ⟨a, b⟩ := rdO q (.inl (.inl ⟨hT, .inr (.inl ha)⟩)) (mapped_of (PoolAt.array hpool).1 ha)
    refine (hs25 q (hanp q ha)).trans ((keep12 q (fun hq ↦ a (loA q hq)) (fun hq ↦ hanp q ha (counts q hq)) ?_ b fun hq ↦ a (aB q hq)).trans (hM1.arr q ha))
    rintro (hl' | ⟨i, h0, hi, hl'⟩)
    · exact (h.ready.2.2.1 hT q hl').2.1 ha
    · have h1' := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at hq hl'
      unfold workerBytes at h1'
      bv_omega
  have hwkn : Woken T wp σ.thr d0 M5 := ((Woken.of_kept hM1.arr).trans hwoken).trans (Woken.of_kept fun q hq ↦ hs25 q (hanp q hq))
  have p5 : ∀ {o n v : Nat}, 560 ≤ o ∧ o + n ≤ poolBytes → WordAt d0 (p + BitVec.ofNat 64 o) n v → WordAt M5 (p + BitVec.ofNat 64 o) n v :=
    fun ho hw ↦ (pw12 (by omega) (hw0 ho hw hM1)).of_agree fun i hi ↦ by
      rw [add_add]
      exact hj5 _ (by omega) (by unfold Join.FreeOff; omega)
  have hwp5 := p5 (by decide) hwp
  have own0 : ∀ q, σ'.own q → RtMem σ T sc.lines d0 q := fun q hq ↦ rtMem0 q (hown q hq)
  have hL5 : CallSince T p wp [] σ sc.lines d0 σ' lines' M5 := ⟨fun q hn hq ↦ hkoff q (fun h' ↦ hn (.inl h')) hq, fun q hq ↦ .inl (own0 q hq),
    fun i hi q hq ↦ .inl (rtMem0 q (hln i hi q hq)), hthr, hwp5.2.trans hwp.2.symm, fun i hi ho ↦ hwkn.started hentry0 hi ho⟩
  -- The runtime's state after the release, and the pool ready again.
  have hpown : ∀ q, InRange p poolBytes q → ¬ σ'.own q := fun q hq ho ↦
    (rdO q (.inl (.inl ⟨hT, .inl hq⟩)) (mapped_of hpb.1 hq)).2 (own0 q ho)
  have hrt5 : RtAt rt σ' M5 := RtAt.of_same hrt2 hk25 hs25 hpown fun l hl' i hi hq ↦ PP.got l hl' i hi ⟨hT, .inl hq⟩
  have htls5 : TlsScratch σ' T sc.tbs sc.off lines' M5 := fun i hi ↦ ⟨(htls2 i hi).1.of_sameOutside hk25 hs25 fun j hj _ hp' ↦
      cell_notPool h hi (inRange_add (by decide) hj) hp', (htls2 i hi).2.1, (htls2 i hi).2.2.1, (htls2 i hi).2.2.2.1, (htls2 i hi).2.2.2.2.1,
    fun q hq ↦ ((htls2 i hi).2.2.2.2.2.1 q hq).imp_left (hk25 q), (htls2 i hi).2.2.2.2.2.2⟩
  have pj : ∀ {o n v : Nat}, o + n ≤ poolBytes ∧ (o + n ≤ 536 ∨ 540 ≤ o ∧ o + n ≤ 544 ∨ 548 ≤ o ∧ o + n ≤ 552) → WordAt M2 (p + BitVec.ofNat 64 o) n v →
      WordAt M5 (p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_add]
    exact hj5 _ (by omega) (by unfold Join.FreeOff; omega)
  have z5 : ∀ {o : Nat}, WordAt M5 (p + BitVec.ofNat 64 o) 4 0 → WordAt M5 (p + BitVec.ofNat 64 (o + 4)) 1 0 → WordAt M5 (p + BitVec.ofNat 64 o) 5 0 :=
    fun a b ↦ ProverX64V3Clmul.Runtime.WordAt.zero_append a (by rw [add_add]; exact b)
  have hidle : PoolIdle p wp T M5 := by
    have hwe := hwait.1
    rw [hrdi] at hwe
    exact ⟨z5 hl5 (pj (by decide) (pw12 (by decide) hJ1.poison)), z5 hpl5 (pj (by decide) hheld.panicPoison), hpay5,
      ⟨_, Nat.le_add_right _ _, pj (by decide) hwe⟩, hwp5, p5 (by decide) hwl⟩
  have hready := poolReady_of_since (sc := sc) E (fun _ ↦ hL5) hthr (fun b hb hne _ ↦ hlv2 b hb hne) htls5 (fun _ ↦ hidle) fun q hq _ ↦
    stat5 q (by
      rcases hq with hq | hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inl (.inr (.inl hq))
      · exact .inr hq
      · exact .inl (.inr (.inr hq)))
  have blk : ∀ q, (∃ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) → InRegions (sc.blocks T) q := fun q ⟨i, hi, hq⟩ ↦
    ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hq⟩
  refine ⟨hpc5, hrsp5, hr15_5.trans (hr15_3.trans hr15m), hr14_5, hrbp5.trans hrbp3, hdf5.trans hdf3, ?_, ⟨cs, cs, hti, .refl _, ?_⟩,
    ⟨σ', lines', hrt5, fun b hb hnb _ ↦ hlv2 b hb fun i hi he ↦ hnb (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩), hready,
      fun q hq ↦ poolMem_thr hT hL5 hq, fun i hi q hq ↦ .inl (rtMem0 q (hln i hi q hq)), fun b hb hnb q hq ↦ .inl (rtMem0 q (hnew b hb hnb q hq)),
      fun q hq ↦ (own0 q hq).imp_right (Or.imp_right fun hl' ↦ by rw [List.nil_append]; exact blk q hl'), hthr⟩, hkoff, fun q hq ↦ ?_,
    fun j hj ↦ stat5 _ (.inr (inRange_add (by decide) hj))⟩
  · -- `IN_TASK`.
    refine h.inTask.of_agree fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    have hr := rdO _ (.inr (inRange_add (a := it) (n := 1) (by decide) hi)) (h.inTask.1 0 (by decide))
    rw [BitVec.add_zero] at hr ⊢
    exact far5 it hr.1 PP.itApart (fun hl' ↦ (late_off h hl').2.2.2.2.1 rfl) hr.2
  · -- `best`.
    have hw := hrc.1
    rw [hbest1.2] at hw
    refine hw.of_agree fun i hi ↦ ?_
    rw [show (frameEnv F).best = F + BitVec.ofNat 64 80 from rfl, add_add]
    have hT' := frT (80 + i) (by omega)
    have ha := frA (80 + i) (by omega)
    rw [hs25 _ (pNotA _ · ha)]
    exact keepD _ (by omega) (fun hc' ↦ pNotA _ (counts _ hc') ha) (fun hl' ↦ (late_off h hl').1 ha) (frO _ (by omega)).1
  · -- Memory changed only where code that dispatches may write and in the frame's slots.
    simp only [DispatchMem, dispatchFrameW, not_or] at hq
    obtain ⟨⟨a, b, c, ⟨e, f⟩, g⟩, g12, gb⟩ := hq
    have hLo : ¬ (F.toNat - dispatchStack S ≤ q.toNat ∧ q.toNat < F.toNat) := fun h' ↦
      a ((inRange_toNat (dispatchStack S) (toNat_subN h1) (by omega)).mpr (by omega))
    have hnR : ¬ RtMem σ T sc.lines d0 q := fun hr ↦ hr.elim b fun hr ↦ hr.elim c fun ⟨i, hi, hl'⟩ ↦ g (.inl ⟨i, hi, .inr hl'⟩)
    rw [hs25 q fun hp' ↦ e ⟨hT, .inl hp'⟩, keep12 q hLo (fun hc' ↦ e ⟨hT, .inl (counts q hc')⟩)
      (fun hl' ↦ (late_off h hl').2.2.2.2.2.elim e f) hnR gb]
    exact hM1.same q fun hw ↦ hw.elim g12 fun hw ↦ hw.elim e fun hw ↦ hLo (by
      have := (wakeSt_iff (by omega)).mp hw
      omega)

end

#guard_axioms dispatch_spec

end ProverAsm.Transcript.X64Tier.Grind
