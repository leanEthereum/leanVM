module

public import ProverAsm.Transcript.X64Tier.Grind.DispatchCall
public import ProverAsm.Transcript.X64Tier.Grind.DispatchLock
public import ProverAsm.Transcript.X64Tier.Grind.DispatchOpen
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.PoolCarry

/-!
# `grind`'s window dispatch: what the pool's one contract asks of the site's memory (x86-64)

`entryOk`: the state at the dispatch (`DispatchPre`) as the entry of a function that dispatches on the stack of `dispatchStack S`
bytes below the frame (`EntryOk`). Two of its facts are not in `DispatchPre`, because `GrindPre` does not give them; they are hypotheses:
`StaticsGot`, and that `IN_TASK` is none of the words that only the threads' code reads.

`Pub` is what the dispatch keeps of memory from the lock to `drain`'s call: at the opening (`Pub.of_lock`) and in the sequential view
of the call (`Pub.view`).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverX64V3Clmul.Runtime (inRange_add PoolAt.bytes PoolAt.array PubOff not_inRange_of_apart Statics)
open ProverAsm.Transcript.X64Tier.Grind.DispCall (toNat_addN toNat_subN inRange_toNat frame_in inArea wakeSt_iff PreW)
open ProverX64V3Clmul.Runtime.WakeLoop (wakeSt)

@[expose] public section

/-- **The statics that a dispatch uses are off the runtime's GOT slots**: `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT` and the statics that a
worker's start writes. A fact of the linked program (each GOT slot is an object of its own); `GrindPre` does not state it. -/
def StaticsGot [Kraken.Labels] : Prop :=
  ∀ q, Statics q ∨ (∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q) → GotApart q 1

/-- **What the dispatch keeps of memory** `d`, from `d0` at the dispatch to `drain`'s call: changed only where the lock and the window
write (`PreW`); the `Pool` at the publication's offsets only, the workers' array not at all; the job's words, the counter and `exited`
`0`, the dispatch lock taken, its address in the guard. -/
structure Pub [Kraken.Labels] (S : Nat) (F p wp : BitVec 64) (T : Nat) (d0 d : DataMem) : Prop where
  kept : Kept d0 d
  same : SameOutside d0 d (PreW S F p wp T d0)
  pool : ∀ i < poolBytes, ¬ PubOff i → d.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i)
  arr : ∀ q, InRange wp (workerBytes * T) q → d.get? q = d0.get? q
  data : WordAt d (p + BitVec.ofNat 64 poolJob) 8 (frameData F).toNat
  vt : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf grindVtableLabel).toNat
  tasks : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 512
  counter : WordAt d (p + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt d (p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  lockAddr : WordAt d (F + 16#64) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {cell : BitVec 64} {σ : RtState} {T : Nat}
  {p wp : BitVec 64} {sc : Scratches} {it : BitVec 64} {tmpl : KeccakState} {pos bits w : Nat}
  {st : MachineState} {d : DataMem}

omit [Host] in
theorem mapped_of {d : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped d a n) {q : BitVec 64}
    (hq : InRange a n q) : (d.get? q).isSome := by
  have := hm _ hq
  rwa [ProverX64V3Clmul.Runtime.addr_of_sub'] at this

omit [Host] in
theorem add_add (a : BitVec 64) (o i : Nat) : a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The bytes the dispatch reads are off the dispatch's area**, none of the scratches' lines and
not the runtime's. -/
theorem reads_off (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) {q : BitVec 64}
    (hq : DispatchReads p wp T cell st.data.dmem q ∨ InRange it 1 q) :
    ¬ InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q ∧ ¬ σ.own q ∧
      ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := by
  obtain ⟨hr, ho, ha⟩ := h.shared q hq
  exact ⟨ha, ho, fun i hi hl ↦ hr ⟨lineBlock (sc.lines i), List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩), hl⟩⟩

/-- No byte of a scratch's cell is the `Pool`'s. -/
theorem cell_notPool (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) {i : Nat} (hi : i < T)
    {q : BitVec 64} (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) :
    ¬ InRange p poolBytes q := fun hp ↦
  (h.shared q (.inl (.inl ⟨h.two, .inl hp⟩))).1 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩), hq⟩

/-- **What the pool's threads may write at a late start or while they wait** is off the dispatch's area, the `Pool`, the statics,
`WORKER_ID` and `IN_TASK`, and is the pool's memory or `LateMem`. -/
theorem late_off (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) {q : BitVec 64} (hq : LateFree σ wp T sc.tbs q) :
    ¬ InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q ∧ ¬ InRange p poolBytes q ∧ ¬ Statics q ∧
      ¬ InRange cell 8 q ∧ q ≠ it ∧ (PoolMem p wp T st.data.dmem q ∨ 2 ≤ T ∧ LateMem σ T sc.tbs q) := by
  have PP := h.pool
  rcases hq with hq | ⟨i, -, hi, hq⟩
  · obtain ⟨h1, -, h2, h3⟩ := h.ready.2.2.1 h.two q hq
    have hw : WorkerMem σ wp T sc.tbs st.data.dmem q := by
      rcases hq with hq | ⟨i, -, hi, hq⟩
      · exact .inr ⟨h.two, hq⟩
      · exact .inl ⟨i, hi, .inr hq⟩
    refine ⟨(h.workers q hw).2.2, h1, fun hs ↦ ?_, fun hc ↦ h2 (.inr (.inr hc)), fun he ↦ ?_, .inr ⟨h.two, hq⟩⟩
    · rcases hs with hs | hs | hs
      · exact h2 (.inl hs)
      · exact h2 (.inr (.inl hs))
      · exact h3 hs
    · rw [he, h.itEq] at hq
      exact (h.ready.2.2.2 h.two).1 hq
  · have ha : InRange wp (workerBytes * T) q := by
      have hnw := (PoolAt.array PP.pool).2
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hnw
      unfold InRange workerBytes at hq ⊢
      unfold workerBytes at h1
      bv_omega
    have hm : PoolMem p wp T st.data.dmem q := ⟨h.two, .inr (.inl ha)⟩
    refine ⟨(reads_off h (.inl (.inl hm))).1, fun hp ↦ not_inRange_of_apart PP.workers (PoolAt.bytes PP.pool).2 (PoolAt.array PP.pool).2 ha hp,
      PP.not_statics hm, fun hc ↦ ?_, fun he ↦ PP.itApart (he ▸ hm), .inl hm⟩
    have := PP.cellApart (q - cell).toNat hc
    rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at this
    exact this hm

/-- The stack of the dispatch as a call's: the bytes below the frame and the frame's first word are in the dispatch's area. -/
theorem ret_area (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) {q : BitVec 64}
    (hq : scratchRet st.data (dispatchStack S) q) :
    InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q := by
  have h1 := h.lo
  have h2 := h.hi
  have hfb : frameBytes = 672 := rfl
  have hq := (inRange_toNat (dispatchStack S + 8) (toNat_subN h1) (by omega)).mp hq
  exact inArea h1 h2 hq.1 (by omega)

/-- **The dispatch as a function that dispatches**: its entry's facts, given the two that `GrindPre` does not state. -/
theorem entryOk (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) (hA : StaticsGot) (hB : ¬ ThreadRo it) :
    EntryOk rt (dispatchStack S) σ T p wp cell sc [] (addrOf grindVtableLabel) st.data := by
  have PP := h.pool
  obtain ⟨hinv, hla, hgs⟩ := h.rtAt
  have hcg := h.ready.2.1
  have hT : 0 < T := Nat.lt_of_lt_of_le (by decide) h.two
  have hcell : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := h.ready.1.2.2.2.2.1
  have hlv : PoolLive σ p wp T st.data.dmem := h.ready.1.2.2.2.2.2.2.1 h.two
  have offA := fun {q : BitVec 64} (hq : scratchRet st.data (dispatchStack S) q) ↦ h.off q (.inl (ret_area h hq))
  have nil : ∀ {q : BitVec 64}, ¬ InRegions (sc.regions T ++ tableRegions firstNonceTables) q → ¬ InRegions (sc.regions T ++ []) q :=
    fun hn ⟨r, hr, hq⟩ ↦ hn ⟨r, List.mem_append_left _ (by simpa using hr), hq⟩
  -- No byte of a live block is in a GOT slot.
  have live : ∀ {b : BitVec 64 × Nat} {q : BitVec 64}, b ∈ σ.live → InRange b.1 b.2 q → GotApart q 1 := fun hb hq l hl i hi hin ↦
    hgs.2.1 _ hb l hl i hi (BarFix.one hin ▸ hq)
  have reads : ∀ q, DispatchReads p wp T cell st.data.dmem q → GotApart q 1 := by
    rintro q (hq | hq | hq | hq | hq)
    · exact fun l hl i hi hin ↦ PP.got l hl i hi (BarFix.one hin ▸ hq)
    · exact hA q (.inl (.inl hq))
    · exact hA q (.inl (.inr (.inl hq)))
    · exact (hcg 0 hT).2 q (.inl (hcell ▸ hq))
    · exact hA q (.inl (.inr (.inr hq)))
  have workers : ∀ q, WorkerMem σ wp T sc.tbs st.data.dmem q → GotApart q 1 := by
    rintro q (⟨i, hi, ⟨-, -, ho, hq⟩ | hq⟩ | ⟨-, ⟨i, h0, hi, hq | hq⟩ | hq⟩)
    · exact live (hlv.2.2.1 i hi ho).1 hq
    · exact (hcg i hi).2 q (.inl hq)
    · exact live (hlv.2.2.2 i h0 hi).1 hq
    · exact (hcg i hi).2 q (.inr ⟨h0, hq⟩)
    · exact hA q (.inr hq)
  refine ⟨⟨h.stack, hinv, hla, fun q hq ↦ (offA hq).1.1, hgs, fun l hl i hi hq ↦ (offA hq).1.2.1 l hl i hi (BarFix.self _)⟩, h.ready,
    ⟨fun q hq hs ↦ ?_, h.topoNw, h.poolNw, fun q hq ↦ ?_, fun _ q hq ↦ ?_, h.start hB⟩, fun q ⟨r, hr, hq⟩ hs ↦ ?_,
    fun q ⟨_, hr, _⟩ ↦ (nomatch hr), fun _ q _ ⟨_, hr, _⟩ ↦ (nomatch hr), fun q hq ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := PP.statics q hq
    rcases hs with hs | hs | hs | hs
    · exact h1 (.inl hs)
    · exact h1 (.inr (.inl hs))
    · exact h1 (.inr (.inr hs))
    · exact h2 hs
  · rcases hq with hq | hq
    · obtain ⟨h1, h2, h3⟩ := h.shared q (.inl hq)
      exact ⟨fun hs ↦ h3 (ret_area h hs), h2, reads q hq, nil h1⟩
    · obtain ⟨h1, h2, h3⟩ := h.workers q hq
      exact ⟨fun hs ↦ h3 (ret_area h hs), h2, workers q hq, nil h1⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h.threadRo q hq
    exact ⟨fun hs ↦ h3 (ret_area h hs), h2, h4, h1, fun _ hr ↦ (nomatch hr)⟩
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (offA hs).1.2.2 i hi (.inl hq)
    · exact (offA hs).1.2.2 i hi (.inr hq)
  · obtain ⟨h1, h2, h3⟩ := h.slotOff q hq
    exact ⟨mapped_of h.vt.1.1 hq, h2, fun hs ↦ h3 (ret_area h hs), by rwa [List.append_nil]⟩

/-- A byte that the threads only read is as at the dispatch in each memory that the site leaves. -/
theorem Pub.ro (hM : Pub S (rspOf st.data) p wp T st.data.dmem d) (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st)
    {q : BitVec 64} (hq : ThreadRo q) : d.get? q = st.data.dmem.get? q := by
  have h2 := h.hi
  have hfb : frameBytes = 672 := rfl
  refine hM.same q fun hw ↦ (DispCall.preW_cases h hw).elim (fun ⟨a, b⟩ ↦ ?_) ((h.ready.2.2.2 h.two).2.2 q hq).1
  exact (h.threadRo q hq).1.2.2 (inArea h.lo h2 a (by omega))

/-- **From the dispatch to the published job** nothing was handed out and no worker started. -/
theorem Pub.since (hM : Pub S (rspOf st.data) p wp T st.data.dmem d) (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) :
    CallSince T p wp [] σ sc.lines st.data.dmem σ sc.lines d := by
  refine .write hM.kept (PoolAt.array h.pool.pool).2 fun q hq ↦ hq.elim (fun hq ↦ ?_) (hM.arr q)
  obtain ⟨j, hj, rfl⟩ : ∃ j < 8, q = p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 j :=
    ⟨_, hq, (ProverX64V3Clmul.Runtime.addr_of_sub' _ _).symm⟩
  rw [add_add]
  exact hM.pool _ (by unfold poolWorkers poolBytes; omega) (by unfold PubOff poolWorkers; omega)

/-- **At the opening**, after the lock. -/
theorem Pub.of_lock (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) {m : MachineData}
    (hl : Lock.GLockOut (rspOf st.data) p (reg st.data) st.data.dmem m) : Pub S (rspOf st.data) p wp T st.data.dmem m.dmem := by
  have h1 := h.lo
  have h2 := h.hi
  have hfb : frameBytes = 672 := rfl
  refine ⟨hl.kept, hl.same.mono fun q hq ↦ hq.imp_right fun hq ↦ .inl ⟨h.two, .inl hq⟩, fun i hi hn ↦ hl.poolKeep i hi fun ho ↦ hn ?_,
    fun q hq ↦ hl.same q fun hc ↦ hc.elim (fun h12 ↦ ?_) fun hp ↦ ?_, hl.data, hl.vt, hl.tasks, hl.counter, hl.exited, hl.lock, hl.lockAddr⟩
  · unfold Lock.LockOff at ho
    unfold PubOff
    omega
  · have := frame_in (o := 12) (n := 12) h2 (by decide) (by decide) h12
    exact (reads_off h (.inl (.inl ⟨h.two, .inr (.inl hq)⟩))).1 (inArea h1 h2 (by omega) (by omega))
  · exact not_inRange_of_apart h.pool.workers (PoolAt.bytes h.pool.pool).2 (PoolAt.array h.pool.pool).2 hq hp

/-- **In the sequential view of `drain`'s call**: the window writes the generation and `Pool::entry`, the view the call's return slot. -/
theorem Pub.view (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) {d d' : DataMem}
    (hM : Pub S (rspOf st.data) p wp T st.data.dmem d) (hk : Kept d d')
    (hs : SameOutside d d' fun q ↦ InRange (rspOf st.data - 8#64) 8 q ∨ InRange p 8 q ∨ InRange (p + BitVec.ofNat 64 256) 8 q) :
    Pub S (rspOf st.data) p wp T st.data.dmem d' := by
  have h1 := h.lo
  have h2 := h.hi
  have hfb : frameBytes = 672 := rfl
  have hds : dispatchStack S = S + drainFrame + 8 := rfl
  have hpb := PoolAt.bytes h.pool.pool
  have hpnw : p.toNat + 640 ≤ 2 ^ 64 := hpb.2
  have hF8 : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := toNat_subN (x := 8) (by omega)
  have pT : ∀ i, i < 640 → (p + BitVec.ofNat 64 i).toNat = p.toNat + i := fun i hi ↦ toNat_addN (by omega)
  -- The three words: the return slot is below the frame, the other two are the `Pool`'s.
  have slot : ∀ q, InRange (rspOf st.data - 8#64) 8 q → (rspOf st.data).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf st.data).toNat := fun q hq ↦ by
    have := (inRange_toNat 8 hF8 (by omega)).mp hq
    omega
  have slotA : ∀ q, InRange (rspOf st.data - 8#64) 8 q → InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q :=
    fun q hq ↦ have := slot q hq; inArea h1 h2 (by omega) (by omega)
  have inPool : ∀ q, InRange p 8 q ∨ InRange (p + BitVec.ofNat 64 256) 8 q → InRange p poolBytes q := fun q hq ↦ by
    refine (inRange_toNat poolBytes rfl hpnw).mpr ?_
    have hpB : poolBytes = 640 := rfl
    rcases hq with hq | hq
    · have := (inRange_toNat 8 rfl (by omega)).mp hq
      omega
    · have := (inRange_toNat 8 (pT 256 (by decide)) (by omega)).mp hq
      omega
  have poolA : ∀ q, InRange p poolBytes q → ¬ InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q := fun q hq ↦
    (reads_off h (.inl (.inl ⟨h.two, .inl hq⟩))).1
  have pk : ∀ i < poolBytes, 8 ≤ i → (i < 256 ∨ 264 ≤ i) → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi h8 h256 ↦ hs _ fun hq ↦ by
      have hpB : poolBytes = 640 := rfl
      have hT := pT i (by omega)
      rcases hq with hq | hq | hq
      · exact poolA _ (inRange_add (by decide) hi) (slotA _ hq)
      · have := (inRange_toNat 8 rfl (by omega)).mp hq
        omega
      · have := (inRange_toNat 8 (pT 256 (by decide)) (by omega)).mp hq
        omega
  have pw : ∀ {o n v : Nat}, 8 ≤ o ∧ o + n ≤ poolBytes ∧ (o + n ≤ 256 ∨ 264 ≤ o) → WordAt d (p + BitVec.ofNat 64 o) n v →
      WordAt d' (p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_add]
    exact pk _ (by omega) (by omega) (by omega)
  refine ⟨fun q hq ↦ hk q (hM.kept q hq), fun q hq ↦ (hs q fun hw ↦ hq ?_).trans (hM.same q hq), fun i hi hn ↦ ?_, fun q hq ↦ ?_,
    pw (by decide) hM.data, pw (by decide) hM.vt, pw (by decide) hM.tasks, pw (by decide) hM.counter, pw (by decide) hM.exited,
    pw (by decide) hM.lock, hM.lockAddr.of_agree fun i hi ↦ hs _ fun hw ↦ ?_⟩
  · rcases hw with hw | hw
    · have := slot q hw
      exact .inr (.inr ((wakeSt_iff (by omega)).mpr (by omega)))
    · exact .inr (.inl ⟨h.two, .inl (inPool q hw)⟩)
  · unfold PubOff at hn
    exact (pk i hi (by omega) (by omega)).trans (hM.pool i hi (by unfold PubOff; exact hn))
  · refine (hs q fun hw ↦ ?_).trans (hM.arr q hq)
    rcases hw with hw | hw
    · exact (reads_off h (.inl (.inl ⟨h.two, .inr (.inl hq)⟩))).1 (slotA q hw)
    · exact not_inRange_of_apart h.pool.workers hpb.2 (PoolAt.array h.pool.pool).2 hq (inPool q hw)
  · have hT : (rspOf st.data + 16#64 + BitVec.ofNat 64 i).toNat = (rspOf st.data).toNat + (16 + i) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add]
      exact toNat_addN (by omega)
    rcases hw with hw | hw
    · have := slot _ hw
      omega
    · exact poolA _ (inPool _ hw) (inArea h1 h2 (by omega) (by omega))

end

#guard_axioms entryOk
#guard_axioms Pub.view

end ProverAsm.Transcript.X64Tier.Grind
