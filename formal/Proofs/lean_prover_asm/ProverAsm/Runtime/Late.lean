module

public import ProverAsm.Runtime.Placed
public import Bridge.ProverAsm.Statement.Commit.X64

/-! # What the pool's threads do while no claim runs (`Late`)

`Late` holds when nothing happens, and composes. After it the pool is ready for the next dispatch, with a worker that started late among the started ones
(`PoolReady.late`). Nothing here is trusted. -/

namespace ProverAsm.Runtime

open NativeRustcX64 LocalJob

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {T : Nat} {wp : BitVec 64} {tbs : Nat → BitVec 64} {σ σ' σ'' : RtState} {d d' d'' : DataMem}

omit [Kraken.Labels] in
theorem isNone_of {α : Type} {o : Option α} (h : ¬ o.isSome = true) : o.isNone = true := by cases o <;> simp_all

theorem Late.mapped (h : Late rt T wp tbs σ d σ' d') {q : BitVec 64} (hm : (d.get? q).isSome) (ho : ¬ σ.own q) :
    (d'.get? q).isSome := h.kept q ho hm

/-- What the pool's threads do not write is as it was. -/
theorem Late.eq (h : Late rt T wp tbs σ d σ' d') {q : BitVec 64} (hm : (d.get? q).isSome) (ho : ¬ σ.own q)
    (hf : ¬ LateFree σ wp T tbs q) : d'.get? q = d.get? q :=
  h.same q fun h' ↦ h'.elim hf fun h' ↦ h'.elim ho fun h' ↦ not_isSome h' hm

/-- Nothing need happen: a worker that does not start in this dispatch. -/
theorem Late.refl (h : RtAt rt σ d) : Late rt T wp tbs σ d σ d where
  rt := h
  live := rfl
  threads := ⟨rfl, rfl⟩
  own := fun _ h ↦ .inl h
  kept := fun _ _ h ↦ h
  same := fun _ _ ↦ rfl
  hole := fun _ _ h ↦ h
  woken := fun _ _ _ ↦ ⟨fun h ↦ ⟨h, rfl⟩, fun h h' ↦ absurd h' h⟩

/-- Two such changes are one: two late starts, or one that goes on through several dispatches. -/
theorem Late.trans (h : Late rt T wp tbs σ d σ' d') (h' : Late rt T wp tbs σ' d' σ'' d'') : Late rt T wp tbs σ d σ'' d'' := by
  have un : ∀ q, (d'.get? q).isNone → σ.own q ∨ (d.get? q).isNone := fun q hq ↦ by
    by_cases ho : σ.own q
    · exact .inl ho
    · exact .inr (isNone_of fun hm ↦ not_isSome hq (h.mapped hm ho))
  refine ⟨h'.rt, h'.live.trans h.live, ⟨h'.threads.1.trans h.threads.1, h'.threads.2.trans h.threads.2⟩,
    fun q hq ↦ (h'.own q hq).elim (h.own q) (un q), ?_, fun q hq ↦ ?_, fun q hq hn ↦ h'.hole q hq (h.hole q hq hn), fun i h0 hi ↦ ?_⟩
  · exact fun q ho hm ↦ h'.mapped (h.mapped hm ho) fun h1 ↦ (h.own q h1).elim ho fun h2 ↦ not_isSome h2 hm
  · refine (h'.same q ?_).trans (h.same q hq)
    rintro (h1 | h1 | h1)
    · exact hq (.inl ((lateFree_congr h.threads).1 h1))
    · exact hq (.inr (h.own q h1))
    · exact hq (.inr (un q h1))
  · obtain ⟨a1, a2⟩ := h.woken i h0 hi
    obtain ⟨b1, b2⟩ := h'.woken i h0 hi
    refine ⟨fun hw ↦ ⟨(b1 (a1 hw).1).1, (b1 (a1 hw).1).2.trans (a1 hw).2⟩, fun hw hw' ↦ ?_⟩
    by_cases hm : WordAt d' (onceAddr wp i) 4 0
    · exact (b1 hm).2.trans (a2 hw hm)
    · exact (b2 hm hw').trans (congrFun h.threads.2 i)

end

/-- The pool's facts at a dispatch, for the lemmas below. -/
structure LateCtx [Kraken.Labels] (rt : Runtime) (T : Nat) (p wp cell it : BitVec 64) (tbs : Nat → BitVec 64) (σ σ' : RtState) (d d' : DataMem) : Prop where
  hT : 2 ≤ T
  hr : RtAt rt σ d
  P : PoolPre p wp T it cell σ d
  L : PoolLive σ p wp T d
  O : ∀ q, LateMem σ T tbs q → ¬ InRange p poolBytes q ∧ ¬ InRange wp (workerBytes * T) q ∧ ¬ DispatchStatics cell q ∧
    ¬ InRange (addrOf globalPanicCountLabel) 8 q
  off : ∀ q, DispatchReads p wp T cell d q → ¬ σ.own q
  hl : Late rt T wp tbs σ d σ' d'

section
variable [Kraken.Labels] {rt : Runtime} {T : Nat} {p wp cell it : BitVec 64} {tbs : Nat → BitVec 64} {σ σ' : RtState} {d d' : DataMem}

theorem LateCtx.arrIn (C : LateCtx rt T p wp cell it tbs σ σ' d d') {i : Nat} {q : BitVec 64} (hi : i < T)
    (h : InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q) : InRange wp (workerBytes * T) q := by
  have := (C.hr.2.1.2.2 _ C.L.2.1).2.1
  unfold NoWrap workerBytes at this
  unfold InRange workerBytes at *
  bv_omega

theorem LateCtx.apool (C : LateCtx rt T p wp cell it tbs σ σ' d d') {q : BitVec 64} (hq : InRange wp (workerBytes * T) q) :
    ¬ InRange p poolBytes q := by
  have hne : ((wp, workerBytes * T) : BitVec 64 × Nat) ≠ (p, poolBytes) := fun e ↦ by
    have := congrArg Prod.snd e
    simp only [workerBytes, poolBytes] at this
    omega
  exact apart_off (live_apart C.hr.2.1.2.1 _ C.L.2.1 _ C.L.1 hne) (C.hr.2.1.2.2 _ C.L.2.1).2.1 (C.hr.2.1.2.2 _ C.L.1).2.1 hq

/-- What a dispatch reads, but the entries of the array and the records, is as it was. -/
theorem LateCtx.word (C : LateCtx rt T p wp cell it tbs σ σ' d d') {a : BitVec 64} {n v : Nat} (hw : WordAt d a n v)
    (hin : ∀ i < n, DispatchStatics cell (a + BitVec.ofNat 64 i) ∨ InRange (addrOf globalPanicCountLabel) 8 (a + BitVec.ofNat 64 i) ∨
      InRange p poolBytes (a + BitVec.ofNat 64 i)) : WordAt d' a n v := by
  refine wordAt_congr hw fun k hk ↦ ?_
  have hq := hin k hk
  refine C.hl.eq (hw.1 k hk) (C.off _ ?_) ?_
  · rcases hq with (hq | hq | hq) | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inl ⟨C.hT, .inl hq⟩
  · rintro (h' | ⟨i, h0, hi, h'⟩)
    · obtain ⟨o1, -, o3, o4⟩ := C.O _ h'
      exact hq.elim o3 fun hq ↦ hq.elim o4 o1
    · have ha := C.arrIn hi h'
      obtain ⟨s1, s2⟩ := C.P.statics _ ⟨C.hT, .inr (.inl ha)⟩
      exact hq.elim s1 fun hq ↦ hq.elim s2 (C.apool ha)

/-- A worker that has started. -/
theorem LateCtx.st (C : LateCtx rt T p wp cell it tbs σ σ' d d') (i : Nat) (hi : i < T) (hw : WordAt d' (onceAddr wp i) 4 0) :
    (WordAt d (onceAddr wp i) 4 0 ∧ threadOf d' wp i = threadOf d wp i) ∨ (0 < i ∧ threadOf d' wp i = σ.thr i) := by
  obtain ⟨hT, hr, P, L, O, off, hl⟩ := C
  by_cases h0 : 0 < i
  · by_cases hd : WordAt d (onceAddr wp i) 4 0
    · exact .inl ⟨hd, ((hl.woken i h0 hi).1 hd).2⟩
    · exact .inr ⟨h0, (hl.woken i h0 hi).2 hd hw⟩
  · obtain rfl : i = 0 := by omega
    have e : ∀ k < workerBytes, d'.get? (wp + BitVec.ofNat 64 k) = d.get? (wp + BitVec.ofNat 64 k) := fun k hk ↦ by
      have hin : InRange wp (workerBytes * T) (wp + BitVec.ofNat 64 k) := by
        unfold workerBytes at *
        have := (hr.2.1.2.2 _ L.2.1).2.1
        unfold NoWrap at this
        unfold InRange
        bv_omega
      have hp : PoolMem p wp T d (wp + BitVec.ofNat 64 k) := ⟨hT, .inr (.inl hin)⟩
      refine hl.eq ((show ∀ q, PoolMem p wp T d q → (d.get? q).isSome from P.pool.2.2.2.2.2.2.2.2.2.2.2.1) _ hp) (off _ (.inl hp)) ?_
      rintro (h' | ⟨j, h0, hj, h'⟩)
      · exact (O _ h').2.1 hin
      · have := (hr.2.1.2.2 _ L.2.1).2.1
        unfold NoWrap workerBytes at this
        unfold InRange workerBytes at *
        bv_omega
    have e' : ∀ k < 4, d'.get? (onceAddr wp 0 + BitVec.ofNat 64 k) = d.get? (onceAddr wp 0 + BitVec.ofNat 64 k) := fun k hk ↦ by
      have := e (8 + k) (by unfold workerBytes; omega)
      rw [show onceAddr wp 0 + BitVec.ofNat 64 k = wp + BitVec.ofNat 64 (8 + k) by unfold onceAddr workerOnce workerBytes; bv_omega]
      exact this
    refine .inl ⟨wordAt_congr hw fun k hk ↦ (e' k hk).symm, ?_⟩
    unfold threadOf
    refine congrArg _ (wordOf_congr fun j hj ↦ ?_)
    rw [show wp + BitVec.ofNat 64 (workerBytes * 0) + BitVec.ofNat 64 j = wp + BitVec.ofNat 64 j by simp]
    exact e j (by unfold workerBytes; omega)

/-- **The workers' scratches after a late start.** -/
theorem Late.tls {off : Nat} {lines : Nat → BitVec 64 × Nat} (hr : RtAt rt σ d) (h4 : TlsScratch σ T tbs off lines d)
    (cells : ∀ q, LateFree σ wp T tbs q → ∀ i < T, ¬ InRange (scratchCell (tbs i) off) scratchCellBytes q)
    (hl : Late rt T wp tbs σ d σ' d') : TlsScratch σ' T tbs off lines d' := by
  intro w hw
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h4 w hw
  refine ⟨scratchAt_congr k1 (fun q hq ↦ hl.eq (mapped_at k1.2.2.2.2.2.2.2.2.1 hq) (k4 q hq).1 fun h' ↦ cells q h' w hw hq)
    fun i hi ↦ hl.mapped (k1.2.2.2.2.2.2.2.1 i hi) (hr.2.1.1 _ (k2 (by unfold lineBytes at hi; omega)) i hi), fun hp ↦ hl.live ▸ k2 hp, k3,
    fun q hq ↦ ⟨fun ho ↦ ?_, (k4 q hq).2⟩, (congrFun hl.threads.1 w).trans k5,
    fun q hq ↦ ⟨hl.mapped (k6 q hq).1 (k6 q hq).2.1, fun ho ↦ ?_, (k6 q hq).2.2⟩, fun q hq b hb ↦ k7 q hq b (hl.live ▸ hb)⟩
  · exact (hl.own q ho).elim (k4 q hq).1 fun h' ↦ not_isSome h' (mapped_at k1.2.2.2.2.2.2.2.2.1 hq)
  · exact (hl.own q ho).elim (k6 q hq).2.1 fun h' ↦ not_isSome h' (k6 q hq).1

end

open ProverAsm.Statement.Commit.X64 in
/-- **The pool is ready for the next dispatch after a late start**: `off` is `SharedApart`'s clause on what a dispatch reads. -/
theorem PoolReady.late [Kraken.Labels] {rt : Runtime} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {σ σ' : RtState} {d d' : DataMem}
    (hT : 2 ≤ T) (hr : RtAt rt σ d) (h : PoolReady σ T p wp cell sc d) (off : ∀ q, DispatchReads p wp T cell d q → ¬ σ.own q)
    (cells : ∀ q, LateFree σ wp T sc.tbs q → ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q)
    (hl : Late rt T wp sc.tbs σ d σ' d') : PoolReady σ' T p wp cell sc d' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12⟩ := h
  have P := h2 hT
  have L := h7 hT
  have O := h11 hT
  have thr : σ'.thr = σ.thr := hl.threads.2
  have C : LateCtx rt T p wp cell _ sc.tbs σ σ' d d' := ⟨hT, hr, P, L, O, off, hl⟩
  have word : ∀ {a : BitVec 64} {n v : Nat}, WordAt d a n v → (∀ i < n, DispatchStatics cell (a + BitVec.ofNat 64 i) ∨
      InRange (addrOf globalPanicCountLabel) 8 (a + BitVec.ofNat 64 i) ∨ InRange p poolBytes (a + BitVec.ofNat 64 i)) → WordAt d' a n v := C.word
  have inT : ∀ {k n : Nat}, k + n ≤ topoBytes → ∀ i < n, InRange (addrOf topologyLabel) topoBytes (addrOf topologyLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun hk i hi ↦ by unfold InRange; unfold topoBytes at *; bv_omega
  have inPl : ∀ {k n : Nat}, k + n ≤ poolStaticBytes → ∀ i < n, InRange (addrOf poolLabel) poolStaticBytes (addrOf poolLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun hk i hi ↦ by unfold InRange; unfold poolStaticBytes at *; bv_omega
  have inP : ∀ {k n : Nat}, k + n ≤ poolBytes → ∀ i < n, InRange p poolBytes (p + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun hk i hi ↦ by unfold InRange; unfold poolBytes at *; bv_omega
  have st := C.st
  -- Its record is a live block, not the array and not the pool, and it is `σ.thr i` or was there.
  have rcd : ∀ i < T, WordAt d' (onceAddr wp i) 4 0 → (threadOf d' wp i, threadBytes) ∈ σ.live ∧
      (threadOf d' wp i, threadBytes) ≠ (wp, workerBytes * T) := fun i hi hw ↦ by
    rcases st i hi hw with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [s2]; exact L.2.2.1 i hi s1
    · rw [s2]; exact ⟨(L.2.2.2 i s1 hi).1, (L.2.2.2 i s1 hi).2.1⟩
  have inRec : ∀ {i : Nat} {q : BitVec 64}, InRange (threadOf d' wp i + BitVec.ofNat 64 threadParker) 4 q → InRange (threadOf d' wp i) threadBytes q :=
    fun hq ↦ by unfold InRange threadParker threadBytes at *; bv_omega
  -- The pool's memory grows by records only.
  have grow : ∀ q, PoolMem p wp T d' q → PoolMem p wp T d q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q := by
    rintro q ⟨-, hq | hq | ⟨i, hi, hw, hq⟩⟩
    · exact .inl ⟨hT, .inl hq⟩
    · exact .inl ⟨hT, .inr (.inl hq)⟩
    · replace hq : InRange (threadOf d' wp i + BitVec.ofNat 64 threadParker) 4 q := hq
      rcases st i hi hw with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · rw [s2] at hq; exact .inl ⟨hT, .inr (.inr ⟨i, hi, s1, hq⟩)⟩
      · exact .inr ⟨i, s1, hi, s2 ▸ inRec hq⟩
  have late : ∀ {q : BitVec 64}, (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) → LateMem σ T sc.tbs q :=
    fun ⟨i, h0, hi, hq⟩ ↦ .inl (.inl ⟨i, h0, hi, .inl hq⟩)
  have live : ∀ q, PoolMem p wp T d' q → ∃ b ∈ σ.live, InRange b.1 b.2 q := by
    rintro q ⟨-, hq | hq | ⟨i, hi, hw, hq⟩⟩
    · exact ⟨_, L.1, hq⟩
    · exact ⟨_, L.2.1, hq⟩
    · exact ⟨_, (rcd i hi hw).1, inRec hq⟩
  have lmap : ∀ {b : BitVec 64 × Nat} {q : BitVec 64}, b ∈ σ.live → InRange b.1 b.2 q → (d'.get? q).isSome := fun hb hq ↦
    live_mapped hl.rt (hl.live ▸ hb) hq
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := P.pool
  have panic : NoPanic d' := word p13 fun i hi ↦ .inr (.inl (inRange_add0 hi (by decide)))
  refine ⟨⟨?_, fun _ ↦ ⟨P.align, ?_, ⟨?_, ?_, ?_, p4, ?_, ?_, ?_, ?_, ?_, ?_, p11, ?_, panic⟩, P.workers, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, h5, h6,
    fun _ ↦ ⟨hl.live ▸ L.1, hl.live ▸ L.2.1, fun i hi hw ↦ hl.live ▸ rcd i hi hw, fun i h0 hi ↦ ?_⟩, ?_, panic⟩, h10, fun _ q hq ↦ ?_, fun _ ↦ ⟨fun hq ↦ ?_, fun i h0 hi ↦ by rw [congrFun hl.threads.1 i]; exact (h12 hT).2.1 i h0 hi, fun q hr ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩⟩⟩
  · obtain ⟨a, b, t1, t2, t3, t4⟩ := h1
    refine ⟨a, b, word t1 fun i hi ↦ .inl (.inl ?_), word t2 fun i hi ↦ .inl (.inl ?_), word t3 fun i hi ↦ .inl (.inl ?_), t4⟩
    · simpa using inT (k := 0) (n := 8) (by decide) i hi
    · exact inT (k := 8) (by decide) i hi
    · exact inT (k := 16) (by decide) i hi
  · obtain ⟨v, hv, hw⟩ := P.closed
    exact ⟨v, hv, word hw fun i hi ↦ .inr (.inr (inP (by decide) i hi))⟩
  · exact word p1 fun i hi ↦ .inl (.inr (.inl (by simpa using inPl (k := 0) (n := 8) (by decide) i hi)))
  · exact word p2 fun i hi ↦ .inl (.inr (.inl (inPl (k := 8) (by decide) i hi)))
  · exact fun i hi ↦ lmap L.1 (inRange_add0 hi (by unfold poolBytes; omega))
  · exact word p5 fun i hi ↦ .inr (.inr (inP (by decide) i hi))
  · exact word p6 fun i hi ↦ .inr (.inr (inP (by decide) i hi))
  · exact word p7 fun i hi ↦ .inr (.inr (inP (by decide) i hi))
  · exact word p8 fun i hi ↦ .inr (.inr (inP (by decide) i hi))
  · exact word p9 fun i hi ↦ .inr (.inr (inP (by decide) i hi))
  · exact (hl.rt.2.1.2.2 _ (hl.live ▸ L.2.1)).1
  · exact fun q hq ↦ have ⟨_, hb, h'⟩ := live q hq; lmap hb h'
  · exact fun q hq ↦ (grow q hq).elim (P.statics q) fun h' ↦ (O q (late h')).2.2
  · exact fun hq ↦ (grow _ hq).elim P.itApart fun h' ↦ (h12 hT).1 (late h')
  · exact fun i hi hq ↦ (grow _ hq).elim (P.cellApart i hi) fun h' ↦ (O _ (late h')).2.2.1 (.inr (.inr (inRange_add0 hi (by decide))))
  · intro q hq ho
    obtain ⟨b, hb, h'⟩ := live q hq
    have := hl.rt.2.1.1 b (hl.live ▸ hb) (q - b.1).toNat h'
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact this ho
  · intro l hl' i hi hq
    obtain ⟨b, hb, h'⟩ := live _ hq
    exact hl.rt.2.2.2.1 b (hl.live ▸ hb) l hl' i hi h'
  · intro i hi hw
    obtain ⟨r1, r2⟩ := rcd i hi hw
    have nw := (hr.2.1.2.2 _ r1).2.1
    refine ⟨by unfold parkerOf; unfold threadOf at nw; unfold NoWrap threadParker threadBytes at *; bv_omega, fun j hj ↦ ?_⟩
    have hin : InRange (threadOf d' wp i) threadBytes (parkerOf d' wp i + BitVec.ofNat 64 j) := by
      unfold parkerOf threadOf InRange threadParker threadBytes
      bv_omega
    refine ⟨apart_off (live_apart hr.2.1.2.1 _ r1 _ L.1 fun e ↦ ?_) nw (hr.2.1.2.2 _ L.1).2.1 hin,
      apart_off (live_apart hr.2.1.2.1 _ r1 _ L.2.1 r2) nw (hr.2.1.2.2 _ L.2.1).2.1 hin⟩
    simp [threadBytes, poolBytes] at e
  · exact word h3 fun i hi ↦ .inl (.inr (.inr (inRange_add0 hi (by decide))))
  · exact hl.tls hr h4 cells
  · obtain ⟨l1, l2, -⟩ := L.2.2.2 i h0 hi
    refine ⟨by rw [thr, hl.live]; exact l1, by rw [thr]; exact l2, fun hw ↦ ?_⟩
    rw [thr]
    rcases st i hi hw with ⟨s1, s2⟩ | ⟨-, s2⟩
    · exact s2.trans ((L.2.2.2 i h0 hi).2.2 s1)
    · exact s2
  · intro i hi
    refine hl.mapped (h8 i hi) (off _ (.inr (.inr (.inl (inRange_add0 hi (by decide))))))
  · exact O q (by unfold LateMem StartMem at *; rw [thr] at hq; exact hq)
  · exact (h12 hT).1 (by unfold LateMem StartMem at *; rw [thr] at hq; exact hq)
  · exact (grow q hq).elim ((h12 hT).2.2 q hr).1 fun h' ↦ ((h12 hT).2.2 q hr).2 (late h')
  · exact ((h12 hT).2.2 q hr).2 (by unfold LateMem StartMem at *; rw [thr] at hq; exact hq)

end

end ProverAsm.Runtime
