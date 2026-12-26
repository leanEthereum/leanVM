module

public import ProverAsm.Runtime.BarFix

/-!
# The pool at a dispatch and after it, from the entry of the call that dispatches

The pool's contract asks that the pool be there (`PoolThere`) in the memory of the view of `drain`'s call. A dispatching function's precondition says so of
the memory of its own entry (`EntryOk`). `poolThere_of_since` takes it from there to the dispatch, by `CallSince` and `SiteOn`, the same inputs as
`barFix_of_since`, and four facts of the way: the live blocks but the scratches' lines and those given back are live (`hlive`), the array's address and length are in the
`Pool`, and the words that a worker's start only reads are as at the entry (`hro`).

After the dispatch the pool is ready for the next one (`poolReady_of_since`). A worker may have started since the entry, so the workers' array need not be as it was: `CallSince`
says what has changed in it. The site shows the words of the `Pool` that it writes itself (`PoolIdle`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Statement.Commit.X64

public section

variable [Kraken.Labels] {rt : Runtime} {S S' T : Nat} {σ0 σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {rs : List (BitVec 64 × Nat)} {m md : MachineData} {job : Job} {lines : Nat → BitVec 64 × Nat} {slot priv : BitVec 64 → Prop} {d : DataMem} {vt : BitVec 64}

/-- What the pool's threads may write is a matter of the threads' places only. -/
theorem lateMem_same (h : SameThreads σ0 σ) {tbs : Nat → BitVec 64} {q : BitVec 64} (hq : LateMem σ T tbs q) : LateMem σ0 T tbs q := by
  unfold LateMem StartMem at *
  rwa [h.2] at hq

omit [Kraken.Labels] in
theorem inRange_ofLt {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

omit [Kraken.Labels] in
/-- **The pool's memory later, in the entry's terms**: a worker that has started since has its parker word in its record. -/
theorem poolMem_thr (hT2 : 2 ≤ T) (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines d) {q : BitVec 64}
    (hq : PoolMem pool wp T d q) : PoolMem pool wp T m.dmem q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (σ0.thr i) threadBytes q := by
  obtain ⟨-, hq | hq | ⟨i, hi, ho, hq⟩⟩ := hq
  · exact .inl ⟨hT2, .inl hq⟩
  · exact .inl ⟨hT2, .inr (.inl hq)⟩
  · have hq : InRange (threadOf d wp i + BitVec.ofNat 64 threadParker) 4 q := hq
    rcases L.started i hi ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hq
      exact .inl ⟨hT2, .inr (.inr ⟨i, hi, h1, hq⟩)⟩
    · rw [h2] at hq
      exact .inr ⟨i, h1, hi, BarFix.sub hq (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^ 32 by decide)⟩

theorem poolMem_since (hT2 : 2 ≤ T) (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines d) {q : BitVec 64}
    (hq : PoolMem pool wp T d q) : PoolMem pool wp T m.dmem q ∨ StartMem σ0 T sc.tbs q :=
  (poolMem_thr hT2 L hq).imp_right fun ⟨i, h0, hi, h⟩ ↦ .inl ⟨i, h0, hi, .inl h⟩

/-- **What the pool's bytes at the entry are later**, in the memory `d` with the runtime at `σ` and the workers' lines `lines`. -/
structure SinceFacts (S : Nat) (σ0 σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (rs : List (BitVec 64 × Nat)) (m : MachineData)
    (lines : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  off : ∀ q, ¬ scratchRet m S q → ¬ σ0.own q → (m.dmem.get? q).isSome → ¬ InRegions (sc.regions T ++ rs) q →
    ¬ σ.own q ∧ (∀ i < T, ¬ InScratch (scratchCell (sc.tbs i) sc.off) (lines i) q) ∧ (d.get? q).isSome
  shared : ∀ q, PoolBytes σ0 T pool wp cell sc.tbs m.dmem q → (m.dmem.get? q).isSome → OffRt σ T sc.tbs sc.off lines q ∧ ¬ scratchRet m S q ∧ (d.get? q).isSome
  id : ∀ w < T, ∀ q, InRange (sc.tbs w + addrOf workerIdDtpoffLabel) 8 q → (m.dmem.get? q).isSome ∧ ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q
  late : ∀ q, LateMem σ0 T sc.tbs q → PoolBytes σ0 T pool wp cell sc.tbs m.dmem q ∧ (m.dmem.get? q).isSome
  poolB : ∀ q, PoolMem pool wp T d q → PoolBytes σ0 T pool wp cell sc.tbs m.dmem q ∧ (m.dmem.get? q).isSome
  ro : ∀ q, ThreadRo q → OffRt σ T sc.tbs sc.off lines q ∧ ¬ scratchRet m S q ∧ (d.get? q).isSome
  live : PoolLive σ pool wp T d
  start : (∀ q, ThreadRo q → d.get? q = m.dmem.get? q) → StartReady σ T sc.tbs d

open BarFix in
theorem since_facts (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs vt m) (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines d)
    (hlive : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ rs → b ∈ σ.live) : SinceFacts S σ0 σ T pool wp cell sc rs m lines d := by
  have hT1 : 0 < T := Nat.lt_of_lt_of_le (by decide) hT2
  obtain ⟨-, hpp, -, htls, -, -, hlv, -, -⟩ := E.ready.1
  obtain ⟨hpl1, hpl2, hpl3, hpl4⟩ := hlv hT2
  have hmap := (hpp hT2).pool.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, hsh, hwi, hsr⟩ := E.shared
  obtain ⟨hsm, hsa, hi1, hi2, hi3, hi4⟩ := hsr hT2
  have hcellR : ∀ w < T, ∀ q, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q → InRegions (sc.regions T ++ rs) q := fun w hw q hq ↦
    ⟨_, List.mem_append_left _ (List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_self⟩), hq⟩
  have hlineR : ∀ w < T, ∀ q, InRange (lineBlock (sc.lines w)).1 (lineBlock (sc.lines w)).2 q → InRegions (sc.regions T ++ rs) q :=
    fun w hw q hq ↦ ⟨_, List.mem_append_left _ (List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_of_mem _ List.mem_cons_self⟩), hq⟩
  -- A byte that was mapped and that the call may not lose.
  have firm : ∀ q, ¬ σ0.own q → (m.dmem.get? q).isSome → ¬ InRegions (sc.regions T ++ rs) q → ¬ Loose σ0 T sc.lines rs m.dmem q := by
    rintro q h2 h3 h4 ((h | h | ⟨w, hw, h⟩) | ⟨r, hr, h⟩)
    · exact h2 h
    · rw [← Option.not_isSome, h3] at h; cases h
    · exact h4 (hlineR w hw q h)
    · exact h4 ⟨r, List.mem_append_right _ hr, h⟩
  have off : ∀ q, ¬ scratchRet m S q → ¬ σ0.own q → (m.dmem.get? q).isSome → ¬ InRegions (sc.regions T ++ rs) q →
      ¬ σ.own q ∧ (∀ i < T, ¬ InScratch (scratchCell (sc.tbs i) sc.off) (lines i) q) ∧ (d.get? q).isSome :=
    fun q _ h2 h3 h4 ↦
      have hl := firm q h2 h3 h4
      ⟨fun h ↦ hl (L.own q h), fun i hi h ↦ h.elim (fun h ↦ h4 (hcellR i hi q h)) fun h ↦ hl (L.lines i hi q h), L.kept q hl h3⟩
  have shared : ∀ q, PoolBytes σ0 T pool wp cell sc.tbs m.dmem q → (m.dmem.get? q).isSome →
      OffRt σ T sc.tbs sc.off lines q ∧ ¬ scratchRet m S q ∧ (d.get? q).isSome := fun q hq hm ↦
    have h := hsh q hq
    have h' := off q h.1 h.2.1 hm h.2.2.2
    ⟨⟨h'.1, h.2.2.1, h'.2.1⟩, h.1, h'.2.2⟩
  have hids : ∀ w < T, ∀ q, InRange (sc.tbs w + addrOf workerIdDtpoffLabel) 8 q → (m.dmem.get? q).isSome ∧ ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q :=
    fun w hw q hq ↦ ⟨((htls w hw).2.2.2.2.2.1 q (.inl hq)).1, (htls w hw).2.2.2.2.2.2 q (.inr (.inl hq))⟩
  have lateBytes : ∀ q, LateMem σ0 T sc.tbs q → PoolBytes σ0 T pool wp cell sc.tbs m.dmem q ∧ (m.dmem.get? q).isSome := by
    rintro q (h | ⟨w, -, hw, h⟩)
    · exact ⟨.inr (.inr ⟨hT2, h⟩), hsm q (.inl h)⟩
    · exact ⟨.inr (.inl ⟨w, hw, .inr h⟩), (hids w hw q h).1⟩
  have poolBytes' : ∀ q, PoolMem pool wp T d q → PoolBytes σ0 T pool wp cell sc.tbs m.dmem q ∧ (m.dmem.get? q).isSome := fun q hq ↦
    (poolMem_since hT2 L hq).elim (fun h ↦ ⟨.inl (.inl h), hmap q h⟩) fun h ↦ lateBytes q (.inl h)
  have roBytes : ∀ q, ThreadRo q → OffRt σ T sc.tbs sc.off lines q ∧ ¬ scratchRet m S q ∧ (d.get? q).isSome := by
    intro q hq
    have hm := hsm q (.inr hq)
    have h := hwi hT2 q hq
    have h' := off q h.1 h.2.1 hm (by
      rintro ⟨r, hr, hin⟩
      rcases List.mem_append.1 hr with hr | hr
      · exact h.2.2.2.1 ⟨r, hr, hin⟩
      · exact E.ro hT2 q hq ⟨r, hr, hin⟩)
    exact ⟨⟨h'.1, h.2.2.1, h'.2.1⟩, h.1, h'.2.2⟩
  -- A block with a byte of the pool's is still live.
  have keepLive : ∀ b ∈ σ0.live, ∀ q, InRange b.1 b.2 q → PoolBytes σ0 T pool wp cell sc.tbs m.dmem q → b ∈ σ.live := fun b hb q hq hp ↦
    hlive b hb (fun i hi he ↦ (hsh q hp).2.2.2 (hlineR i hi q (by rw [← he]; exact hq)))
      fun hr ↦ (hsh q hp).2.2.2 ⟨b, List.mem_append_right _ hr, hq⟩
  have self : ∀ (a : BitVec 64) {n : Nat}, 0 < n → InRange a n a := fun a n hn ↦ by simpa [InRange] using hn
  have hthr : ∀ i, 0 < i → i < T → (σ0.thr i, threadBytes) ∈ σ.live := fun i h0 hi ↦
    keepLive _ (hpl4 i h0 hi).1 (σ0.thr i) (self _ (show 0 < threadBytes by decide)) (.inr (.inr ⟨hT2, .inl ⟨i, h0, hi, .inl (self _ (by decide))⟩⟩))
  refine ⟨off, shared, hids, lateBytes, poolBytes', roBytes, ?_, fun hro ↦ ?_⟩
  · refine ⟨keepLive _ hpl1 pool (self _ (show 0 < poolBytes by decide)) (.inl (.inl ⟨hT2, .inl (self _ (by decide))⟩)),
      keepLive _ hpl2 wp (self _ (Nat.mul_pos (show 0 < workerBytes by decide) hT1)) (.inl (.inl ⟨hT2, .inr (.inl (self _ (Nat.mul_pos (show 0 < workerBytes by decide) hT1)))⟩)), fun i hi ho ↦ ?_, fun i h0 hi ↦ ?_⟩
    · rcases L.started i hi ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2]
        refine ⟨keepLive _ (hpl3 i hi h1).1 (threadOf m.dmem wp i + BitVec.ofNat 64 threadParker) (inRange_ofLt (show threadParker < threadBytes by decide)) (.inl (.inl ⟨hT2, .inr (.inr ⟨i, hi, h1, ?_⟩)⟩)),
          (hpl3 i hi h1).2⟩
        exact self _ (by decide)
      · rw [h2]
        exact ⟨hthr i h1 hi, (hpl4 i h1 hi).2.1⟩
    · rw [L.threads.2]
      refine ⟨hthr i h0 hi, (hpl4 i h0 hi).2.1, fun ho ↦ ?_⟩
      rcases L.started i hi ho with ⟨h1, h2⟩ | ⟨-, h2⟩
      · rw [h2]; exact (hpl4 i h0 hi).2.2 h1
      · exact h2
  · have word : ∀ {a : BitVec 64} {o n v : Nat}, o + 8 ≤ n ∧ n ≤ 2 ^ 32 → (∀ q, InRange a n q → ThreadRo q) →
        WordAt m.dmem (a + BitVec.ofNat 64 o) 8 v → WordAt d (a + BitVec.ofNat 64 o) 8 v := fun ho hr hw ↦
      hw.of_agree fun i hi ↦ hro _ (hr _ (sub (inRange_ofLt hi) ho.1 ho.2))
    refine fun _ ↦ ⟨?_, ?_, ?_⟩
    · rintro q (hq | hq)
      · have h := lateBytes q (lateMem_same L.threads (.inl hq))
        exact (shared q h.1 h.2).2.2
      · exact (roBytes q hq).2.2
    · unfold StartApart StartMem
      rw [L.threads.2]
      exact hsa
    · exact ⟨fun l hl ↦ (hi1 l hl).of_agree fun i hi ↦ hro _ (.inl (.inl ⟨l, hl, inRange_ofLt hi⟩)),
        word (n := 32) (by decide) (fun q hq ↦ .inl (.inr (.inl hq))) hi2, word (n := 40) (by decide) (fun q hq ↦ .inl (.inr (.inr hq))) hi3,
        fun l hl ↦ word (n := 16) (by decide) (fun q hq ↦ .inr ⟨l, hl, hq⟩) (hi4 l hl)⟩

open BarFix in
/-- **The pool is there at a dispatch.** -/
theorem poolThere_of_since (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs job.vtable m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem) (A : SiteOn m md S S' pool slot priv)
    (hvt : ∀ q, InRange (job.vtable + BitVec.ofNat 64 vtableCall) 8 q → ¬ PoolMem pool wp T m.dmem q ∧ ¬ LateMem σ0 T sc.tbs q)
    (hlive : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ rs → b ∈ σ.live)
    (hwp : WordAt md.dmem (pool + BitVec.ofNat 64 poolWorkers) 8 wp.toNat) (hlen : WordAt md.dmem (pool + BitVec.ofNat 64 poolWorkersLen) 8 T)
    (hro : ∀ q, ThreadRo q → md.dmem.get? q = m.dmem.get? q) :
    PoolThere S' T sc.tbs sc.off cell σ lines job wp md := by
  have F := since_facts hT2 E L hlive
  obtain ⟨⟨_, _, ht0, ht8, ht16, -⟩, hpp, hcw, -, hcell, -, hlv, hstat, hnp⟩ := E.ready.1
  have PP := hpp hT2
  have hlo := E.ready.2.2.1
  obtain ⟨-, hmade, hrow⟩ := E.ready.2.2.2 hT2
  have hrdi := A.rdi
  have shared : ∀ q, PoolBytes σ0 T pool wp cell sc.tbs m.dmem q ∧ (m.dmem.get? q).isSome → OffRt σ T sc.tbs sc.off lines q ∧ ¬ scratchRet md (S' + drainFrame) q :=
    fun q h ↦ have h' := F.shared q h.1 h.2; ⟨h'.1, fun hs ↦ h'.2.1 (A.sub q hs)⟩
  refine {
    two := hT2
    align := by rw [hrdi]; exact PP.align
    array := by rw [hrdi]; exact ⟨hwp, hlen⟩
    live := by rw [hrdi]; exact F.live
    start := F.start hro
    made := fun i h0 hi ↦ by rw [L.threads.1]; exact hmade i h0 hi
    ids := fun w hw q hq ↦ ?_
    far := ?_
    apart := ?_
    late := by rw [hrdi]; exact fun _ q hq ↦ hlo hT2 q (lateMem_same L.threads hq)
    ro := ?_
    vtable := fun q hq ↦ ?_ }
  · have hb : PoolBytes σ0 T pool wp cell sc.tbs m.dmem q ∧ (m.dmem.get? q).isSome := ⟨.inr (.inl ⟨w, hw, .inr hq⟩), (F.id w hw q hq).1⟩
    refine ⟨(shared q hb).1, (F.shared q hb.1 hb.2).2.2, (shared q hb).2, fun hc ↦ ?_, fun hc ↦ ?_⟩
    · rw [hrdi] at hc
      exact (F.id w hw q hq).2 _ (hlv hT2).1 (sub hc (show poolCounter + 8 ≤ poolBytes by decide) (show poolBytes ≤ 2 ^ 32 by decide))
    · rcases Nat.eq_zero_or_pos w with rfl | h0
      · exact hcell.symm
      · exact ((hlo hT2 q (.inr ⟨w, h0, hw, hq⟩)).2.2.1 (.inr (.inr hc))).elim
  · rw [hrdi]
    rintro q (hq | hq | hq | hq | hq)
    · exact shared q (F.poolB q hq)
    · refine shared q ?_
      rcases hq with hq | hq | hq
      · refine ⟨.inl (.inr (.inl hq)), ?_⟩
        have h : InRange (addrOf topologyLabel) 8 q ∨ InRange (addrOf topologyLabel + 8#64) 8 q ∨ InRange (addrOf topologyLabel + 16#64) 4 q := by
          unfold InRange topoBytes at *
          bv_omega
        rcases h with h | h | h
        · exact mapped ht0.1 h
        · exact mapped ht8.1 h
        · exact mapped ht16.1 h
      · exact ⟨.inl (.inr (.inr (.inl hq))), mapped hstat hq⟩
      · exact ⟨.inl (.inr (.inr (.inr (.inl hq)))), mapped hcw.1 hq⟩
    · exact shared q ⟨.inl (.inr (.inr (.inr (.inr hq)))), mapped hnp.1 hq⟩
    · exact shared q (F.late q (lateMem_same L.threads hq))
    · exact ⟨(F.ro q hq).1, fun hs ↦ (F.ro q hq).2.1 (A.sub q hs)⟩
  · rw [hrdi]
    intro q hq
    rcases poolMem_since hT2 L hq with h | h
    · exact PP.statics q h
    · exact (hlo hT2 q (.inl h)).2.2
  · rw [hrdi]
    refine fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ (hrow q hq).2 (lateMem_same L.threads h)⟩
    exact (poolMem_since hT2 L h).elim (hrow q hq).1 fun h ↦ (hrow q hq).2 (.inl h)
  · obtain ⟨h1, h2, h3, h4⟩ := E.vt q hq
    obtain ⟨a, b, -⟩ := F.off q h3 h2 h1 h4
    rw [hrdi]
    exact ⟨a, b, fun hs ↦ h3 (A.sub q hs), fun h ↦ (poolMem_since hT2 L h).elim (hvt q hq).1 fun h ↦ (hvt q hq).2 (.inl h),
      fun h ↦ (hvt q hq).2 (lateMem_same L.threads h)⟩

/-- **The `Pool`'s words between two dispatches**: both locks free and not poisoned, no payload, `Pool::entry` closed, the workers' array in its place. -/
structure PoolIdle (p wp : BitVec 64) (T : Nat) (d : DataMem) : Prop where
  lock : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 5 0
  panicLock : WordAt d (p + BitVec.ofNat 64 poolPanicLock) 5 0
  payload : WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0
  closed : ∃ v, entryClosed ≤ v ∧ WordAt d (p + BitVec.ofNat 64 poolEntry) 8 v
  workers : WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  len : WordAt d (p + BitVec.ofNat 64 poolWorkersLen) 8 T

theorem PoolIdle.of_pre {it : BitVec 64} {d : DataMem} (h : PoolPre pool wp T it cell σ d) : PoolIdle pool wp T d :=
  let ⟨_, _, _, _, a, b, c, e, f, _⟩ := h.pool
  ⟨a, b, c, h.closed, e, f⟩

omit [Kraken.Labels] in
theorem PoolIdle.of_agree {d d' : DataMem} (h : PoolIdle pool wp T d) (ha : ∀ i < poolBytes, d'.get? (pool + BitVec.ofNat 64 i) = d.get? (pool + BitVec.ofNat 64 i)) :
    PoolIdle pool wp T d' := by
  have key : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d (pool + BitVec.ofNat 64 o) n v → WordAt d' (pool + BitVec.ofNat 64 o) n v := fun ho hw ↦
    hw.of_agree fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ha _ (by omega)
  obtain ⟨v, hv, hc⟩ := h.closed
  exact ⟨key (by decide) h.lock, key (by decide) h.panicLock, key (by decide) h.payload, ⟨v, hv, key (by decide) hc⟩, key (by decide) h.workers, key (by decide) h.len⟩

open BarFix in
/-- **The pool is ready for the next dispatch.** `hstat`: the statics that a dispatch reads are the entry's. -/
theorem poolReady_of_since (E : EntryOk rt S σ0 T pool wp cell sc rs vt m) (L : 2 ≤ T → CallSince T pool wp rs σ0 sc.lines m.dmem σ lines d)
    (hthr : SameThreads σ0 σ) (hlive : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ rs → b ∈ σ.live) (htls : TlsScratch σ T sc.tbs sc.off lines d)
    (hidle : 2 ≤ T → PoolIdle pool wp T d)
    (hstat : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → (m.dmem.get? q).isSome → d.get? q = m.dmem.get? q) :
    PoolReady σ T pool wp cell { sc with lines := lines } d := by
  obtain ⟨⟨a, b, ht0, ht8, ht16, hT⟩, hpp, hcw, -, hcell, hcnw, -, hst, hnp⟩ := E.ready.1
  have top : ∀ {o n v : Nat}, o + n ≤ topoBytes → WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) n v → WordAt d (addrOf topologyLabel + BitVec.ofNat 64 o) n v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ hstat _ (.inl (sub (n := _) (inRange_ofLt hi) ho (show topoBytes ≤ 2 ^ 32 by decide))) (hw.1 i hi)
  have pst : ∀ {o n v : Nat}, o + n ≤ poolStaticBytes → WordAt m.dmem (addrOf poolLabel + BitVec.ofNat 64 o) n v → WordAt d (addrOf poolLabel + BitVec.ofNat 64 o) n v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ hstat _ (.inr (.inl (sub (n := _) (inRange_ofLt hi) ho (show poolStaticBytes ≤ 2 ^ 32 by decide)))) (hw.1 i hi)
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hcw' : WordAt d cell 8 0 := hcw.of_agree fun i hi ↦ hstat _ (.inr (.inr (.inl (inRange_ofLt hi)))) (hcw.1 i hi)
  have hnp' : NoPanic d := WordAt.of_agree hnp fun i hi ↦ hstat _ (.inr (.inr (.inr (inRange_ofLt hi)))) (hnp.1 i hi)
  refine ⟨⟨⟨a, b, ?_, top (o := 8) (by decide) ht8, top (o := 16) (by decide) ht16, hT⟩, fun hT2 ↦ ?_, hcw', htls, hcell, hcnw,
    fun hT2 ↦ (since_facts hT2 E (L hT2) hlive).live, fun i hi ↦ ?_, hnp'⟩, E.ready.2.1, fun hT2 q hq ↦ E.ready.2.2.1 hT2 q (lateMem_same hthr hq), fun hT2 ↦ ?_⟩
  · have h := top (o := 0) (n := 8) (by decide) (by rw [z]; exact ht0)
    rwa [z] at h
  · have PP := hpp hT2
    have L := L hT2
    have F := since_facts hT2 E L hlive
    have hlo := E.ready.2.2.1 hT2
    obtain ⟨hit, -, -⟩ := E.ready.2.2.2 hT2
    obtain ⟨hp0, hp8, -, hpnw, -, -, -, -, -, -, hanw, -, -⟩ := PP.pool
    have I := hidle hT2
    have old : ∀ q, PoolMem pool wp T d q → OffRt σ T sc.tbs sc.off lines q ∧ (d.get? q).isSome := fun q hq ↦
      have h := F.shared q (F.poolB q hq).1 (F.poolB q hq).2
      ⟨h.1, h.2.2⟩
    refine ⟨PP.align, I.closed, ⟨?_, pst (o := 8) (by decide) hp8, fun i hi ↦ ?_, hpnw, I.lock, I.panicLock, I.payload, I.workers, I.len, fun i hi ↦ ?_, hanw,
      fun q hq ↦ (old q hq).2, hnp'⟩, PP.workers, fun q hq ↦ ?_, fun hq ↦ ?_, fun i hi hq ↦ ?_, fun q hq ↦ (old q hq).1.1, fun l hl i hi hq ↦ ?_, fun i hi ho ↦ ?_⟩
    · have h := pst (o := 0) (n := 8) (by decide) (by rw [z]; exact hp0)
      rwa [z] at h
    · exact (old _ ⟨hT2, .inl (inRange_ofLt hi)⟩).2
    · exact (old _ ⟨hT2, .inr (.inl (inRange_ofLt hi))⟩).2
    · rcases poolMem_since hT2 L hq with h | h
      · exact PP.statics q h
      · exact (hlo q (.inl h)).2.2
    · exact (poolMem_since hT2 L hq).elim PP.itApart fun h ↦ hit (.inl h)
    · exact (poolMem_since hT2 L hq).elim (PP.cellApart i hi) fun h ↦ (hlo _ (.inl h)).2.2.1 (.inr (.inr (inRange_ofLt hi)))
    · exact (old _ hq).1.2.1 l hl i hi (self _)
    · rcases L.started i hi ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e : parkerOf d wp i = parkerOf m.dmem wp i := congrArg (· + BitVec.ofNat 64 threadParker) h2
        rw [e]
        exact PP.parker i hi h1
      · have e : parkerOf d wp i = σ0.thr i + BitVec.ofNat 64 threadParker := congrArg (· + BitVec.ofNat 64 threadParker) h2
        have hb := ((E.ready.1.2.2.2.2.2.2.1 hT2).2.2.2 i h1 hi).1
        have hnw := (E.rt.2.2.1.2.2 _ hb).2.1
        rw [e]
        refine ⟨?_, fun j hj ↦ ?_⟩
        · unfold NoWrap threadBytes at *
          unfold threadParker
          bv_omega
        · have h := hlo (σ0.thr i + BitVec.ofNat 64 threadParker + BitVec.ofNat 64 j) (.inl (.inl ⟨i, h1, hi, .inl
            (sub (inRange_ofLt hj) (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^ 32 by decide))⟩))
          exact ⟨h.1, h.2.1⟩
  · have hq := inRange_ofLt (a := addrOf poolLabel) hi
    rw [hstat _ (.inr (.inl hq)) (hst i hi)]
    exact hst i hi
  · obtain ⟨h1, h2, h3⟩ := E.ready.2.2.2 hT2
    have L := L hT2
    refine ⟨fun h ↦ h1 (lateMem_same hthr h), fun i h0 hi ↦ by rw [hthr.1]; exact h2 i h0 hi, fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ (h3 q hq).2 (lateMem_same hthr h)⟩⟩
    exact (poolMem_since hT2 L h).elim (h3 q hq).1 fun h ↦ (h3 q hq).2 (.inl h)

#guard_axioms poolThere_of_since
#guard_axioms poolReady_of_since

end

end ProverAsm.Runtime
