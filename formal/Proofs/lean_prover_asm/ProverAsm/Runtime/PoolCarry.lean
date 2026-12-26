module

public import ProverAsm.Runtime.Late

/-!
# The pool ready again after a change of the runtime and of memory

`PoolReady.carry`: the pool stays ready from the runtime at `σ` in `d` to `σ'` in `d'`, if its fixed bytes (`PoolFixed`)
are as before, its blocks stay live, and the workers' array changed at most as `Woken` says: a worker may have started
meanwhile. It serves a write, a call of the C library and a dispatch alike: what they do to the array is the only
difference, and one that leaves it alone gives `Woken.of_kept`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 LocalJob ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels] {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {σ σ' : RtState} {d d' : DataMem}

/-- **The bytes that a pool ready for a dispatch fixes**, whatever its workers do meanwhile, but the `Pool`'s own: the
statics that a dispatch reads, the panic counter, and with two threads the dispatcher's entry of the workers' array. -/
def PoolFixed (T : Nat) (wp cell q : BitVec 64) : Prop :=
  DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨ 2 ≤ T ∧ InRange wp workerBytes q

omit [Kraken.Labels] in
/-- **The `Pool`'s words between two dispatches**: its locks free, no panic held, its workers' array, no gate open. -/
def PoolWords (p wp : BitVec 64) (T : Nat) (d : DataMem) : Prop :=
  WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 5 0 ∧ WordAt d (p + BitVec.ofNat 64 poolPanicLock) 5 0 ∧
    WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0 ∧ WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat ∧
    WordAt d (p + BitVec.ofNat 64 poolWorkersLen) 8 T ∧
    ∃ v, entryClosed ≤ v ∧ WordAt d (p + BitVec.ofNat 64 poolEntry) 8 v

omit [Kraken.Labels] in
/-- The words of a `Pool` that is kept. -/
theorem PoolWords.keep (h : PoolWords p wp T d) (ha : ∀ q, InRange p poolBytes q → d'.get? q = d.get? q) :
    PoolWords p wp T d' := by
  have w : ∀ {k n v : Nat}, k + n ≤ poolBytes → WordAt d (p + BitVec.ofNat 64 k) n v →
      WordAt d' (p + BitVec.ofNat 64 k) n v := fun hk hw ↦
    wordAt_congr hw fun i hi ↦ ha _ (by unfold InRange; unfold poolBytes at *; bv_omega)
  obtain ⟨h1, h2, h3, h4, h5, v, hv, h6⟩ := h
  exact ⟨w (by decide) h1, w (by decide) h2, w (by decide) h3, w (by decide) h4, w (by decide) h5, v, hv,
    w (by decide) h6⟩

/-- A ready pool's words. -/
theorem PoolPre.words {it : BitVec 64} (h : PoolPre p wp T it cell σ d) : PoolWords p wp T d :=
  ⟨h.pool.2.2.2.2.1, h.pool.2.2.2.2.2.1, h.pool.2.2.2.2.2.2.1, h.pool.2.2.2.2.2.2.2.1, h.pool.2.2.2.2.2.2.2.2.1,
    h.closed⟩

omit [Kraken.Labels] in
/-- An entry of the array lies in it. -/
theorem entry_inRange {i o j : Nat} (hi : i < T) (hj : o + j < workerBytes) :
    InRange wp (workerBytes * T) (wp + BitVec.ofNat 64 (workerBytes * i + o) + BitVec.ofNat 64 j) := by
  have h : workerBytes * (i + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ hi
  unfold workerBytes at *
  unfold InRange
  rw [show wp + BitVec.ofNat 64 (24 * i + o) + BitVec.ofNat 64 j - wp = BitVec.ofNat 64 (24 * i + o + j) by bv_omega,
    BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

omit [Kraken.Labels] in
/-- An array that is kept. -/
theorem Woken.of_kept {thr : Nat → BitVec 64}
    (h : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) : Woken T wp thr d d' := fun i _ hi ↦ by
  have eo : ∀ k < 4, d'.get? (onceAddr wp i + BitVec.ofNat 64 k) = d.get? (onceAddr wp i + BitVec.ofNat 64 k) :=
    fun k hk ↦ h _ (entry_inRange hi (by unfold workerOnce workerBytes; omega))
  have eh : threadOf d' wp i = threadOf d wp i := by
    unfold threadOf
    exact congrArg _ (wordOf_congr fun k hk ↦ h _ (entry_inRange (o := 0) hi (by unfold workerBytes; omega)))
  exact ⟨fun ho ↦ ⟨wordAt_congr ho eo, eh⟩, fun hn ho ↦ absurd (wordAt_congr ho fun k hk ↦ (eo k hk).symm) hn⟩

omit [Kraken.Labels] in
/-- Two changes of the array, one after the other. -/
theorem Woken.trans {thr : Nat → BitVec 64} {d1 : DataMem} (h : Woken T wp thr d d1) (h' : Woken T wp thr d1 d') :
    Woken T wp thr d d' := fun i h0 hi ↦ by
  obtain ⟨a1, a2⟩ := h i h0 hi
  obtain ⟨b1, b2⟩ := h' i h0 hi
  refine ⟨fun hw ↦ ⟨(b1 (a1 hw).1).1, (b1 (a1 hw).1).2.trans (a1 hw).2⟩, fun hw hw' ↦ ?_⟩
  by_cases hm : WordAt d1 (onceAddr wp i) 4 0
  · exact (b1 hm).2.trans (a2 hw hm)
  · exact b2 hm hw'

omit [Kraken.Labels] in
/-- **A worker started now had started before**, with the same handle, or it has its record as handle; the dispatcher's
entry is as before. -/
theorem Woken.started {thr : Nat → BitVec 64} (h : Woken T wp thr d d')
    (h0 : ∀ q, InRange wp workerBytes q → d'.get? q = d.get? q) {i : Nat} (hi : i < T)
    (hw : WordAt d' (onceAddr wp i) 4 0) :
    (WordAt d (onceAddr wp i) 4 0 ∧ threadOf d' wp i = threadOf d wp i) ∨ (0 < i ∧ threadOf d' wp i = thr i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · have e : ∀ k < workerBytes, d'.get? (wp + BitVec.ofNat 64 k) = d.get? (wp + BitVec.ofNat 64 k) := fun k hk ↦
      h0 _ (inRange_add0 hk (by decide))
    refine .inl ⟨wordAt_congr hw fun k hk ↦ ?_, ?_⟩
    · have := e (8 + k) (by unfold workerBytes; omega)
      rw [show onceAddr wp 0 + BitVec.ofNat 64 k = wp + BitVec.ofNat 64 (8 + k) by
        unfold onceAddr workerOnce workerBytes; bv_omega]
      exact this.symm
    · unfold threadOf
      refine congrArg _ (wordOf_congr fun j hj ↦ ?_)
      rw [show wp + BitVec.ofNat 64 (workerBytes * 0) + BitVec.ofNat 64 j = wp + BitVec.ofNat 64 j by simp]
      exact e j (by unfold workerBytes; omega)
  · by_cases hd : WordAt d (onceAddr wp i) 4 0
    · exact .inl ⟨hd, ((h i hp hi).1 hd).2⟩
    · exact .inr ⟨hp, (h i hp hi).2 hd hw⟩

omit [Kraken.Labels] in
/-- **The pool's memory grows by records only**: a byte of it now is one of it before, or of the record of a worker
other than the dispatcher. -/
theorem PoolMem.back {thr : Nat → BitVec 64} (h : 2 ≤ T → Woken T wp thr d d')
    (h0 : 2 ≤ T → ∀ q, InRange wp workerBytes q → d'.get? q = d.get? q) {q : BitVec 64} (hq : PoolMem p wp T d' q) :
    PoolMem p wp T d q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (thr i) threadBytes q := by
  obtain ⟨hT, hq | hq | ⟨i, hi, hw, hq⟩⟩ := hq
  · exact .inl ⟨hT, .inl hq⟩
  · exact .inl ⟨hT, .inr (.inl hq)⟩
  · replace hq : InRange (threadOf d' wp i + BitVec.ofNat 64 threadParker) 4 q := hq
    rcases (h hT).started (h0 hT) hi hw with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [s2] at hq
      exact .inl ⟨hT, .inr (.inr ⟨i, hi, s1, hq⟩)⟩
    · rw [s2] at hq
      exact .inr ⟨i, s1, hi, by unfold InRange threadParker threadBytes at *; bv_omega⟩

/-- **The pool ready again**, from the runtime at `σ` in `d` to `σ'` in `d'`, the scratches holding `lines'` then. -/
theorem PoolReady.carry (h : PoolReady σ T p wp cell sc d) (hthr : SameThreads σ σ') (hla : LiveApart σ' d')
    (hgot : GotSlots σ' d') {lines' : Nat → BitVec 64 × Nat} (hts : TlsScratch σ' T sc.tbs sc.off lines' d')
    (hpl : ∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ PoolMem p wp T d q) → b ∈ σ'.live)
    (hrl : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ σ'.live)
    (hpw : 2 ≤ T → PoolWords p wp T d') (hag : ∀ q, PoolFixed T wp cell q → d'.get? q = d.get? q)
    (hwk : 2 ≤ T → Woken T wp σ.thr d d') :
      PoolReady σ' T p wp cell { sc with lines := lines' } d' := by
  obtain ⟨⟨h1, h2, h3, -, h5, h6, h7, h8, h9⟩, h10, h11, h12⟩ := h
  have word : ∀ {a : BitVec 64} {n v : Nat}, WordAt d a n v → (∀ i < n, PoolFixed T wp cell (a + BitVec.ofNat 64 i)) →
      WordAt d' a n v := fun hw hin ↦ wordAt_congr hw fun k hk ↦ hag _ (hin k hk)
  have inT : ∀ {k n : Nat}, k + n ≤ topoBytes → ∀ i < n,
      InRange (addrOf topologyLabel) topoBytes (addrOf topologyLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun hk i hi ↦ by unfold InRange; unfold topoBytes at *; bv_omega
  have inPl : ∀ {k n : Nat}, k + n ≤ poolStaticBytes → ∀ i < n,
      InRange (addrOf poolLabel) poolStaticBytes (addrOf poolLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun hk i hi ↦ by unfold InRange; unfold poolStaticBytes at *; bv_omega
  have panic : NoPanic d' := word h9 fun i hi ↦ .inr (.inl (inRange_add0 hi (by decide)))
  have lmap : ∀ {b : BitVec 64 × Nat} {q : BitVec 64}, b ∈ σ'.live → InRange b.1 b.2 q → (d'.get? q).isSome :=
    fun hb hq ↦ by
      have := (hla.2.2 _ hb).1 _ hq
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have late : ∀ {q : BitVec 64}, (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) → LateMem σ T sc.tbs q :=
    fun ⟨i, h0, hi, hq⟩ ↦ .inl (.inl ⟨i, h0, hi, .inl hq⟩)
  have arr0 : 2 ≤ T → ∀ q, InRange wp workerBytes q → d'.get? q = d.get? q := fun hT q hq ↦
    hag q (.inr (.inr ⟨hT, hq⟩))
  have grow := fun {q : BitVec 64} (hq : PoolMem p wp T d' q) ↦ PoolMem.back hwk arr0 hq
  have two : 2 ≤ T → PoolPre p wp T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell σ' d' ∧ PoolLive σ' p wp T d' := by
    intro hT
    have P := h2 hT
    have L := h7 hT
    have O := h11 hT
    have st := fun i hi hw ↦ (hwk hT).started (arr0 hT) (i := i) hi hw
    have hw0 : InRange wp (workerBytes * T) wp := by
      unfold InRange workerBytes; rw [BitVec.sub_self]; show 0 < 24 * T; omega
    have Lp := hpl _ L.1 ⟨p, by unfold InRange; rw [BitVec.sub_self]; exact Nat.zero_lt_succ 639,
      hT, .inl (by unfold InRange; rw [BitVec.sub_self]; exact Nat.zero_lt_succ 639)⟩
    have Lw := hpl _ L.2.1 ⟨wp, hw0, hT, .inr (.inl hw0)⟩
    -- A started worker's record is a live block, not the array.
    have rcd : ∀ i < T, WordAt d' (onceAddr wp i) 4 0 → (threadOf d' wp i, threadBytes) ∈ σ'.live ∧
        (threadOf d' wp i, threadBytes) ≠ (wp, workerBytes * T) := fun i hi hw ↦ by
      rcases st i hi hw with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · rw [s2]
        obtain ⟨l1, l2⟩ := L.2.2.1 i hi s1
        refine ⟨hpl _ l1 ⟨threadOf d wp i + BitVec.ofNat 64 threadParker, ?_, hT, .inr (.inr ⟨i, hi, s1, ?_⟩)⟩, l2⟩
        · unfold InRange threadParker threadBytes; bv_omega
        · show InRange (threadOf d wp i + BitVec.ofNat 64 threadParker) 4 _
          unfold InRange; rw [BitVec.sub_self]; decide
      · rw [s2]
        exact ⟨hrl i s1 hi, (L.2.2.2 i s1 hi).2.1⟩
    have inRec : ∀ {i : Nat} {q : BitVec 64}, InRange (threadOf d' wp i + BitVec.ofNat 64 threadParker) 4 q →
        InRange (threadOf d' wp i) threadBytes q :=
      fun hq ↦ by unfold InRange threadParker threadBytes at *; bv_omega
    have live : ∀ q, PoolMem p wp T d' q → ∃ b ∈ σ'.live, InRange b.1 b.2 q := by
      rintro q ⟨-, hq | hq | ⟨i, hi, hw, hq⟩⟩
      · exact ⟨_, Lp, hq⟩
      · exact ⟨_, Lw, hq⟩
      · exact ⟨_, (rcd i hi hw).1, inRec hq⟩
    obtain ⟨p1, p2, -, p4, -, -, -, -, -, -, p11, -, -⟩ := P.pool
    obtain ⟨p5, p6, p7, p8, p9, pc⟩ := hpw hT
    refine ⟨⟨P.align, pc, ⟨?_, ?_, fun i hi ↦ lmap Lp (inRange_add0 hi (show poolBytes ≤ 2 ^ 32 by decide)),
      p4, p5, p6, p7, p8, p9, (hla.2.2 _ Lw).1, p11,
      fun q hq ↦ ?_, panic⟩, P.workers, fun q hq ↦ ?_, fun hq ↦ ?_, fun i hi hq ↦ ?_, fun q hq ho ↦ ?_,
      fun l hl i hi hq ↦ ?_, fun i hi hw ↦ ?_⟩, Lp, Lw, rcd, fun i h0 hi ↦ ?_⟩
    · exact word p1 fun i hi ↦ .inl (.inr (.inl (by simpa using inPl (k := 0) (n := 8) (by decide) i hi)))
    · exact word p2 fun i hi ↦ .inl (.inr (.inl (inPl (k := 8) (by decide) i hi)))
    · obtain ⟨b, hb, h'⟩ := live q hq
      exact lmap hb h'
    · exact (grow hq).elim (P.statics q) fun h' ↦ (O q (late h')).2.2
    · exact (grow hq).elim P.itApart fun h' ↦ (h12 hT).1 (late h')
    · exact (grow hq).elim (P.cellApart i hi) fun h' ↦
        (O _ (late h')).2.2.1 (.inr (.inr (inRange_add0 hi (by decide))))
    · obtain ⟨b, hb, h'⟩ := live q hq
      have := hla.1 b hb (q - b.1).toNat h'
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      exact this ho
    · obtain ⟨b, hb, h'⟩ := live _ hq
      exact hgot.2.1 b hb l hl i hi h'
    · obtain ⟨r1, r2⟩ := rcd i hi hw
      have nw := (hla.2.2 _ r1).2.1
      refine ⟨by unfold parkerOf; unfold threadOf at nw; unfold NoWrap threadParker threadBytes at *; bv_omega,
        fun j hj ↦ ?_⟩
      have hin : InRange (threadOf d' wp i) threadBytes (parkerOf d' wp i + BitVec.ofNat 64 j) := by
        unfold parkerOf threadOf InRange threadParker threadBytes
        bv_omega
      refine ⟨apart_off (live_apart hla.2.1 _ r1 _ Lp fun e ↦ ?_) nw (hla.2.2 _ Lp).2.1 hin,
        apart_off (live_apart hla.2.1 _ r1 _ Lw r2) nw (hla.2.2 _ Lw).2.1 hin⟩
      simp [threadBytes, poolBytes] at e
    · obtain ⟨-, l2, l3⟩ := L.2.2.2 i h0 hi
      rw [hthr.2]
      refine ⟨hrl i h0 hi, l2, fun hw ↦ ?_⟩
      rcases st i hi hw with ⟨s1, s2⟩ | ⟨-, s2⟩
      · exact s2.trans (l3 s1)
      · exact s2
  refine ⟨⟨?_, fun hT ↦ (two hT).1, word h3 fun i hi ↦ .inl (.inr (.inr (inRange_add0 hi (by decide)))), hts, h5, h6,
    fun hT ↦ (two hT).2, fun i hi ↦ ?_, panic⟩, h10, fun hT q hq ↦ h11 hT q ?_, fun hT ↦ ⟨fun hq ↦ (h12 hT).1 ?_,
      fun i h0 hi ↦ by rw [hthr.1]; exact (h12 hT).2.1 i h0 hi,
      fun q hq ↦ ⟨fun hm ↦ (grow hm).elim ((h12 hT).2.2 q hq).1 fun h' ↦ ((h12 hT).2.2 q hq).2 (late h'),
        fun hl ↦ ((h12 hT).2.2 q hq).2 ?_⟩⟩⟩
  · obtain ⟨a, b, t1, t2, t3, t4⟩ := h1
    refine ⟨a, b, word t1 fun i hi ↦ .inl (.inl ?_), word t2 fun i hi ↦ .inl (.inl ?_),
      word t3 fun i hi ↦ .inl (.inl ?_), t4⟩
    · simpa using inT (k := 0) (n := 8) (by decide) i hi
    · exact inT (k := 8) (by decide) i hi
    · exact inT (k := 16) (by decide) i hi
  · rw [hag _ (.inl (.inr (.inl (inRange_add0 hi (by decide)))))]
    exact h8 i hi
  · unfold LateMem StartMem at *
    rwa [hthr.2] at hq
  · unfold LateMem StartMem at *
    rwa [hthr.2] at hq
  · unfold LateMem StartMem at *
    rwa [hthr.2] at hl

end

end ProverAsm.Runtime
