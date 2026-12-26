module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Elf.X64.Sym.Run
public import ProverAsm.Runtime.FirstDispatch
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Runtime.Fragment

/-!
# Calls that dispatch, one after the other

`DispatchRt` (the statement's `Commit/X64`) relates the runtime and the pool before and after one
call that dispatches. Code that dispatches more than once (a window loop: `grind`'s windows,
`commit_keeping`'s two `transform` windows) needs the relation across its calls: `DispatchRt.trans`,
or `DispatchRt.trans_live` when the live blocks are known to stay live.
A call that only reads the pool, keeps its live blocks and gives the runtime no byte (`__tls_get_addr`,
a window scanned on the calling thread) is one with no new lines (`DispatchRt.of_agree`).

The C library may unmap its own pages, the scratches' old lines and the blocks a call freed, so the
lemmas ask only that the other mapped bytes stay mapped (`KeptOff`). With one thread the pool is never
set up: its facts are stated for two threads or more.

The live blocks are nonempty (`RtAt`'s `LiveMapped`): a block of no bytes that was live before the
first call could be the empty new scratch line the first call leaves, which the second call may then
drop.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (inRange_add poolMem_congr TopologyAt.of_agree TopologyAt.mapped once_congr
  threadOf_congr isNone_of_keptOff)

@[expose] public section

theorem not_both_of_apart {a b q : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hqa : InRange a n q) (hqb : InRange b m q) : False := by
  rw [inRange_iff ha] at hqa
  rw [inRange_iff hb] at hqb
  unfold Apart at h
  omega

/-- Two distinct members of a pairwise list are related, for a symmetric relation. -/
theorem pairwise_of_mem {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · exact absurd (ea.trans eb.symm) hne
    · exact ea ▸ h.1 b hb
    · exact eb ▸ hs _ _ (h.1 a ha)
    · exact pairwise_of_mem hs h.2 ha hb hne

/-- Two distinct live blocks share no byte. -/
theorem live_not_both {σ : RtState} {d : DataMem} (hl : LiveApart σ d) {b b' : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') {q : BitVec 64} (hq : InRange b.1 b.2 q)
    (hq' : InRange b'.1 b'.2 q) : False :=
  not_both_of_apart (pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) hl.2.1 hb hb' hne)
    (hl.2.2 b hb).2.1 (hl.2.2 b' hb').2.1 hq hq'

/-- A mapped byte is not unmapped. -/
theorem not_none_of_some {d : DataMem} {p : BitVec 64} (h : (d.get? p).isSome) : ¬ (d.get? p).isNone :=
  fun h' ↦ by
    rw [Option.isNone_iff_eq_none.mp h'] at h
    exact absurd h (by decide)

/-- A thread's record is no scratch line: its 48 bytes are no whole number of lines. -/
theorem threadBlock_ne_line (a : BitVec 64) (line : BitVec 64 × Nat) :
    ((a, threadBytes) : BitVec 64 × Nat) ≠ lineBlock line := fun e ↦ by
  have := congrArg Prod.snd e
  simp only [lineBlock, lineBytes, threadBytes] at this
  omega

section
variable [Kraken.Labels]

/-- **The threads stay ready to start** (`StartReady`) in memory that keeps what a start writes mapped and the read-only
words that a worker's start reads (`ThreadRo`). -/
theorem StartReady.of_agree {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {d d' : DataMem}
    (h : StartReady σ T tbs d) (hk : 2 ≤ T → ∀ q, StartMem σ T tbs q → (d.get? q).isSome → (d'.get? q).isSome)
    (hag : 2 ≤ T → ∀ q, ThreadRo q → d'.get? q = d.get? q) : StartReady σ T tbs d' := fun hT ↦ by
  obtain ⟨hm, ha, h1, h2, h3, h4⟩ := h hT
  -- The word at `o` of a read-only block of `n` bytes.
  have word : ∀ {a : BitVec 64} {o n v : Nat}, o + 8 ≤ n ∧ n ≤ 64 → (∀ q, InRange a n q → ThreadRo q) →
      WordAt d (a + BitVec.ofNat 64 o) 8 v → WordAt d' (a + BitVec.ofNat 64 o) 8 v := fun ho hr hw ↦
    hw.of_agree fun i hi ↦ hag hT _ (hr _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_add (by omega) (by omega)))
  exact ⟨fun q hq ↦ hq.elim (fun h' ↦ hk hT q h' (hm q hq)) fun h' ↦ by rw [hag hT q h']; exact hm q hq, ha,
    fun l hl ↦ (h1 l hl).of_agree fun i hi ↦ hag hT _ (.inl (.inl ⟨l, hl, inRange_add (by decide) hi⟩)),
    word (n := 32) (by decide) (fun q hq ↦ .inl (.inr (.inl hq))) h2,
    word (n := 40) (by decide) (fun q hq ↦ .inl (.inr (.inr hq))) h3,
    fun l hl ↦ word (n := 16) (by decide) (fun q hq ↦ .inr ⟨l, hl, hq⟩) (h4 l hl)⟩

/-- The bytes that a call which dispatches may unmap: those the runtime could change, and the blocks it
freed. -/
abbrev CallRel (σ : RtState) (T : Nat) (sc : Scratches) (f : List (BitVec 64 × Nat)) (d : DataMem)
    (q : BitVec 64) : Prop :=
  RtMem σ T sc.lines d q ∨ InRegions f q

/-- What the runtime could change at the second call is what it could change at the first, or a
block the first freed. -/
theorem rtMem_trans {rt : Runtime} {σ σ1 : RtState} {p wp cell : BitVec 64} {T : Nat}
    {sc : Scratches} {f1 : List (BitVec 64 × Nat)} {lines1 : Nat → BitVec 64 × Nat}
    {m m1 : MachineData} (h1 : DispatchRt rt σ σ1 p wp cell T sc f1 lines1 m m1)
    (hk : KeptOff (CallRel σ T sc f1 m.dmem) m.dmem m1.dmem) {q : BitVec 64} (h : RtMem σ1 T lines1 m1.dmem q) :
    RtMem σ T sc.lines m.dmem q ∨ InRegions f1 q := by
  rcases h with h | h | ⟨i, hi, h⟩
  · rcases h1.2.2.2.2.2.2.1 q h with h | h | ⟨r, hr, h⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · rcases List.mem_append.mp hr with hr | hr
      · exact .inr ⟨r, hr, h⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        exact .inl (.inr (.inr ⟨j, List.mem_range.mp hj, h⟩))
  · exact (isNone_of_keptOff hk h).elim id fun h ↦ .inl (.inr (.inl h))
  · exact h1.2.2.2.2.1 i hi q h

/-- **Two calls that dispatch are one**, given that every live block before the first that is no old
scratch line and that neither call freed is live after the second (`trans` derives it). -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.trans_live {rt : Runtime}
    {σ σ1 σ2 : RtState} {p wp cell : BitVec 64} {T : Nat} {sc : Scratches}
    {f1 f2 : List (BitVec 64 × Nat)} {lines1 lines2 : Nat → BitVec 64 × Nat}
    {m m1 m2 : MachineData} (h1 : DispatchRt rt σ σ1 p wp cell T sc f1 lines1 m m1)
    (h2 : DispatchRt rt σ1 σ2 p wp cell T { sc with lines := lines1 } f2 lines2 m1 m2)
    (hk : KeptOff (CallRel σ T sc f1 m.dmem) m.dmem m1.dmem)
    (hlive : ∀ b ∈ σ.live, b ∉ sc.blocks T → b ∉ f1 ++ f2 → b ∈ σ2.live) :
    DispatchRt rt σ σ2 p wp cell T sc (f1 ++ f2) lines2 m m2 := by
  have h1c := h1
  obtain ⟨-, -, -, hpm1, hl1, hn1, ho1, ht1⟩ := h1c
  obtain ⟨hrt2, -, hready2, hpm2, hl2, hn2, ho2, ht2⟩ := h2
  -- The second call's `RtMem` and freed blocks, at the first's.
  have back : ∀ q, RtMem σ1 T lines1 m1.dmem q ∨ InRegions f2 q →
      RtMem σ T sc.lines m.dmem q ∨ InRegions (f1 ++ f2) q := fun q h ↦ by
    rcases h with h | ⟨r, hr, h⟩
    · rcases rtMem_trans h1 hk h with h | ⟨r, hr, h⟩
      · exact .inl h
      · exact .inr ⟨r, List.mem_append_left _ hr, h⟩
    · exact .inr ⟨r, List.mem_append_right _ hr, h⟩
  refine ⟨hrt2, hlive, hready2, fun q hq ↦ (hpm2 q hq).elim (hpm1 q) fun ⟨i, h0, hi, h⟩ ↦
      .inr ⟨i, h0, hi, by rwa [ht1.2] at h⟩,
    fun i hi q hq ↦ back q (hl2 i hi q hq), fun b hb hnb q hq ↦ ?_, fun q hq ↦ ?_,
    ht2.1.trans ht1.1, ht2.2.trans ht1.2⟩
  · -- A block live after both calls and not before: from what the runtime could change.
    by_cases hb1 : b ∈ σ1.live
    · rcases hn1 b hb1 hnb q hq with h | ⟨r, hr, h⟩
      · exact .inl h
      · exact .inr ⟨r, List.mem_append_left _ hr, h⟩
    · exact back q (hn2 b hb hb1 q hq)
  · -- What the runtime owns after both calls.
    rcases ho2 q hq with h | h | ⟨r, hr, h⟩
    · rcases ho1 q h with h | h | ⟨r, hr, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · rcases List.mem_append.mp hr with hr | hr
        · exact .inr (.inr ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), h⟩)
        · exact .inr (.inr ⟨r, List.mem_append_right _ hr, h⟩)
    · rcases isNone_of_keptOff hk h with ((h | h | ⟨j, hj, h⟩) | ⟨r, hr, h⟩) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), h⟩)
      · exact .inr (.inr ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), h⟩)
      · exact .inr (.inl h)
    · have hr' : r ∈ f2 ∨ ∃ i < T, r = lineBlock (lines1 i) := by
        rcases List.mem_append.mp hr with hr | hr
        · exact .inl hr
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
          exact .inr ⟨i, List.mem_range.mp hi, rfl⟩
      rcases hr' with hr | ⟨i, hi, rfl⟩
      · exact .inr (.inr ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), h⟩)
      · rcases hl1 i hi q h with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨_, List.mem_append_right _
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), h⟩)
        · exact .inr (.inr ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), h⟩)


/-- **Two calls that dispatch are one**: from `σ` (with the scratches' lines `sc.lines`) through
`σ1` (`lines1`) to `σ2` (`lines2`), the blocks either call freed freed, given the first call keeps
the mapped memory but what it may unmap (`CallRel`), the runtime and the pool at `σ` in `m`, and the
blocks the first frees live. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.trans {rt : Runtime}
    {σ σ1 σ2 : RtState} {p wp cell : BitVec 64} {T : Nat} {sc : Scratches}
    {f1 f2 : List (BitVec 64 × Nat)} {lines1 lines2 : Nat → BitVec 64 × Nat}
    {m m1 m2 : MachineData} (h1 : DispatchRt rt σ σ1 p wp cell T sc f1 lines1 m m1)
    (h2 : DispatchRt rt σ1 σ2 p wp cell T { sc with lines := lines1 } f2 lines2 m1 m2)
    (hk : KeptOff (CallRel σ T sc f1 m.dmem) m.dmem m1.dmem) (hrt : RtAt rt σ m.dmem)
    (hready : PoolReady σ T p wp cell sc m.dmem) (hf1 : ∀ b ∈ f1, b ∈ σ.live) :
    DispatchRt rt σ σ2 p wp cell T sc (f1 ++ f2) lines2 m m2 := by
  refine h1.trans_live h2 hk fun b hb hns hnf ↦ ?_
  -- A live block that no call freed stays live: it is no new line of the first call.
  obtain ⟨-, hlive1, -, -, hl1, -⟩ := h1
  obtain ⟨-, hlive2, -⟩ := h2
  have hla := hrt.2.1
  have htls := hready.1.2.2.2.1
  have hp : 0 < b.2 := (hla.2.2 b hb).2.2.2.2.1
  have hnf1 : b ∉ f1 := fun h ↦ hnf (List.mem_append_left _ h)
  have hb1 := hlive1 b hb hns hnf1
  have hnf2 : b ∉ f2 := fun h ↦ hnf (List.mem_append_right _ h)
  refine hlive2 b hb1 (fun hl ↦ ?_) hnf2
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  have hi' := List.mem_range.mp hi
  have hq : InRange (lineBlock (lines1 i)).1 (lineBlock (lines1 i)).2 (lineBlock (lines1 i)).1 := by
    unfold InRange
    rw [BitVec.sub_self]
    exact hp
  have hmap := (hla.2.2 _ hb).1 0 hp
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hmap
  rcases hl1 i hi' _ hq with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, h⟩
  · have := hla.1 _ hb 0 hp
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · have hjpos : 0 < (sc.lines j).2 := by
      have : 0 < (lineBlock (sc.lines j)).2 := by
        unfold InRange at h
        omega
      unfold lineBlock lineBytes at this
      omega
    have hjl := ((htls j hj).2.1 hjpos)
    exact live_not_both hla hb hjl (fun e ↦ hns (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, e.symm⟩))
      hq h
  · exact live_not_both hla hb (hf1 r hr) (fun e ↦ hnf1 (e ▸ hr)) hq h

omit [Kraken.Labels] in
/-- `q` is `a` plus its offset from `a`. -/
theorem eq_add_off {a q : BitVec 64} : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- **The pool between two dispatches survives** a change of memory that keeps the mapped bytes of
the pool's memory, the 12 bytes of `POOL` that `PoolAt` reads (its word and its `Once` state, not the
padding) and `GLOBAL_PANIC_COUNT`. -/
theorem PoolAt.of_agree {p wp : BitVec 64} {T : Nat} {d d' : DataMem} (hT : 2 ≤ T) (h : PoolAt p wp T d)
    (hag : ∀ q, PoolMem p wp T d q ∨ InRange (addrOf poolLabel) 12 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → (d.get? q).isSome → d'.get? q = d.get? q) :
    PoolAt p wp T d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun q hq ↦ by
    have hm := h10 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl ⟨hT, .inr (.inl hq)⟩) hm
  have hpm : ∀ q, PoolMem p wp T d' q ↔ PoolMem p wp T d q := poolMem_congr harr
  have hP : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d (p + BitVec.ofNat 64 o) n v →
      WordAt d' (p + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun i hi ↦ by
    have hm := hw.1 i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hm ⊢
    exact hag _ (.inl ⟨hT, .inl (inRange_add (by unfold poolBytes at *; omega) (by omega))⟩) hm
  have hS : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, InRange (addrOf poolLabel) 12 (a + BitVec.ofNat 64 i) ∨
      InRange (addrOf globalPanicCountLabel) 8 (a + BitVec.ofNat 64 i)) → WordAt d a n v →
      WordAt d' a n v := fun ha hw ↦ hw.of_agree fun i hi ↦ hag _ (.inr (ha i hi)) (hw.1 i hi)
  refine ⟨hS (fun i hi ↦ .inl (inRange_add (by decide) (by omega))) h1,
    hS (fun i hi ↦ .inl (by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      exact inRange_add (by decide) (by omega))) h2,
    fun i hi ↦ by rw [hag _ (.inl ⟨hT, .inl (inRange_add (by decide) hi)⟩) (h3 i hi)]; exact h3 i hi, h4,
    hP (by decide) h5, hP (by decide) h6, hP (by decide) h7, hP (by decide) h8, hP (by decide) h9,
    fun i hi ↦ by
      rw [harr _ (by
        unfold InRange
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold NoWrap at h11; omega)]
        exact hi)]
      exact h10 i hi,
    h11, fun q hq ↦ by
      rw [hag q (.inl ((hpm q).mp hq)) (h12 q ((hpm q).mp hq))]; exact h12 q ((hpm q).mp hq),
    hS (fun i hi ↦ .inr (inRange_add (by decide) hi)) h13⟩

/-- A byte a dispatch reads (`DispatchReads`) is one the pool reads (`PoolReads`). -/
theorem PoolReads.of_dispatchReads {p wp : BitVec 64} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64}
    {off : Nat} {d : DataMem} {q : BitVec 64} (h : DispatchReads p wp T cell d q) : PoolReads p wp T cell tbs off d q :=
  .inl h

/-- `TranscriptTier`'s `GLOBAL_PANIC_COUNT` is the pool's (`globalPanicCountLabel`). -/
theorem panicCountAddr_eq : ProverAsm.Statement.TranscriptTier.panicCountAddr = addrOf globalPanicCountLabel :=
  rfl

/-- **A byte a dispatch reads is `GLOBAL_PANIC_COUNT`'s or a shared one** (`DispatchShared`, which takes the
statics' padding too). The converse fails on the padding, `TOPOLOGY + 20` to `+ 23` and `POOL + 12` to `+ 15`. -/
theorem DispatchReads.panic_or_shared {p wp : BitVec 64} {T : Nat} {cell : BitVec 64} {d : DataMem}
    {q : BitVec 64} (h : DispatchReads p wp T cell d q) :
    InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q ∨ DispatchShared p wp T cell d q := by
  rcases h with h | h | h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (by unfold InRange topoBytes at *; omega)))
  · exact .inr (.inr (.inr (.inl (by unfold InRange poolStaticBytes at *; omega))))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inl h

/-- A byte the pool reads (`PoolReads`) is one a dispatch reads (`DispatchReads`) or a byte of a `SCRATCH` cell. -/
theorem PoolReads.cases {p wp : BitVec 64} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
    {d : DataMem} {q : BitVec 64} (h : PoolReads p wp T cell tbs off d q) :
    DispatchReads p wp T cell d q ∨ ∃ i < T, InRange (scratchCell (tbs i) off) scratchCellBytes q :=
  h

/-- The bytes the pool reads in memory that agrees on the workers' array are those it reads before. -/
theorem PoolReads.congr {p wp : BitVec 64} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
    {d d' : DataMem} (h : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) {q : BitVec 64}
    (hq : PoolReads p wp T cell tbs off d' q) : PoolReads p wp T cell tbs off d q :=
  hq.imp_left (Or.imp_left (poolMem_congr h q).mp)

/-- **The bytes the pool reads are data memory** where it is ready for a dispatch. -/
theorem PoolReady.reads_mapped {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {d : DataMem}
    (h : PoolReady σ T p wp cell sc d) {q : BitVec 64} (hq : PoolReads p wp T cell sc.tbs sc.off d q) :
    (d.get? q).isSome := by
  obtain ⟨htopo, hpool, hw0, htls, -, -, -, hpm, hnp⟩ := h.1
  have hm : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n → InRange a n q → (d.get? q).isSome := fun hm hin => by
    have := hm _ hin
    rwa [eq_add_off] at this
  rcases hq with (h | h | h | h | h) | ⟨i, hi, h⟩
  · exact (hpool h.1).pool.2.2.2.2.2.2.2.2.2.2.2.1 q h
  · exact hm (TopologyAt.mapped htopo) h
  · exact hm hpm h
  · exact hm hw0.1 h
  · exact hm hnp.1 h
  · exact hm (htls i hi).1.2.2.2.2.2.2.2.2.1 h

omit [Kraken.Labels] in
/-- A block of a byte or more holds its first byte. -/
theorem inRange_self {a : BitVec 64} {n : Nat} (h : 0 < n) : InRange a n a := by
  unfold InRange
  rw [BitVec.sub_self]
  exact h

omit [Kraken.Labels] in
/-- A started worker's parker word is in its thread's block. -/
theorem inRange_parker {d : DataMem} {wp : BitVec 64} {i : Nat} {q : BitVec 64}
    (h : InRange (parkerOf d wp i) 4 q) : InRange (threadOf d wp i) threadBytes q := by
  have e : q - threadOf d wp i = q - parkerOf d wp i + BitVec.ofNat 64 threadParker := by
    unfold parkerOf threadOf
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  unfold InRange at h ⊢
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold threadParker threadBytes
  omega

omit [Kraken.Labels] in
/-- A block of the pool in `σ` and `d`: it holds a byte of the pool's memory, or it is the record of one of the
pool's threads (`RtState.thr`), started or not. -/
def PoolBlock (σ : RtState) (p wp : BitVec 64) (T : Nat) (d : DataMem) (b : BitVec 64 × Nat) : Prop :=
  (∃ q, InRange b.1 b.2 q ∧ PoolMem p wp T d q) ∨ ∃ i, 0 < i ∧ i < T ∧ b = (σ.thr i, threadBytes)

omit [Kraken.Labels] in
/-- **The pool's blocks stay live** in memory that agrees on the workers' array, for a runtime with the same
threads that keeps every live block of the pool (`PoolBlock`), with two threads or more. -/
theorem PoolLive.of_agree {σ σ' : RtState} {p wp : BitVec 64} {T : Nat} {d d' : DataMem}
    (h : PoolLive σ p wp T d) (hT : 2 ≤ T) (hthr : SameThreads σ σ')
    (harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q)
    (hlive : ∀ b ∈ σ.live, PoolBlock σ p wp T d b → b ∈ σ'.live) :
    PoolLive σ' p wp T d' := by
  obtain ⟨hp, hw, ht, hr⟩ := h
  have hwpos : 0 < workerBytes * T := Nat.mul_pos (by decide) (by omega)
  refine ⟨hlive _ hp (.inl ⟨p, inRange_self (show 0 < poolBytes by decide), hT, .inl (inRange_self (by decide))⟩),
    hlive _ hw (.inl ⟨wp, inRange_self hwpos, hT, .inr (.inl (inRange_self hwpos))⟩), fun i hi ho ↦ ?_,
    fun i h0 hi ↦ ?_⟩
  · have ho' := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
    rw [threadOf_congr hi harr]
    obtain ⟨hb, hne⟩ := ht i hi ho'
    exact ⟨hlive _ hb (.inl ⟨parkerOf d wp i, inRange_parker (inRange_self (by decide)), hT,
      .inr (.inr ⟨i, hi, ho', inRange_self (by decide)⟩)⟩), hne⟩
  · obtain ⟨hb, hne, he⟩ := hr i h0 hi
    rw [hthr.2, threadOf_congr hi harr]
    exact ⟨hlive _ hb (.inr ⟨i, h0, hi, rfl⟩), hne,
      fun ho ↦ he (once_congr hi (fun q hq ↦ (harr q hq).symm) ho)⟩

/-- **The pool's layout apart** in memory `d`: the `Pool` apart from the workers' array, and each started worker's
parker word neither a `Pool` byte nor the array's. -/
def PoolSep (p wp : BitVec 64) (T : Nat) (d : DataMem) : Prop :=
  Apart p poolBytes wp (workerBytes * T) ∧
    ∀ i < T, WordAt d (onceAddr wp i) 4 0 → ∀ q, InRange (parkerOf d wp i) 4 q →
      ¬ InRange p poolBytes q ∧ ¬ InRange wp (workerBytes * T) q

/-- **The pool's layout is apart where the pool is ready**, with two threads or more: the `Pool`, the workers'
array and each started worker's thread block are distinct live blocks (`PoolLive`), so they share no byte
(`LiveDisjoint`), and a parker word is in its thread's block. -/
theorem poolSep_of_ready {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {d : DataMem}
    (hT : 2 ≤ T) (hla : LiveApart σ d) (h : PoolReady σ T p wp cell sc d) : PoolSep p wp T d := by
  obtain ⟨hp, hw, ht, -⟩ := h.1.2.2.2.2.2.2.1 hT
  have hpw : ((p, poolBytes) : BitVec 64 × Nat) ≠ (wp, workerBytes * T) := fun e ↦ by
    have := (congrArg Prod.snd e : poolBytes = workerBytes * T)
    unfold poolBytes workerBytes at this
    omega
  refine ⟨pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) hla.2.1 hp hw hpw,
    fun i hi ho q hq ↦ ?_⟩
  obtain ⟨hb, hbw⟩ := ht i hi ho
  have hbp : ((threadOf d wp i, threadBytes) : BitVec 64 × Nat) ≠ (p, poolBytes) := fun e ↦
    absurd (congrArg Prod.snd e : threadBytes = poolBytes) (show threadBytes ≠ poolBytes by decide)
  have hqt := inRange_parker hq
  exact ⟨fun hqp ↦ live_not_both hla hb hp hbp hqt hqp, fun hqw ↦ live_not_both hla hb hw hbw hqt hqw⟩

omit [Kraken.Labels] in
/-- **A live block none of the pool's** (`PoolLive`'s: the `Pool`, the workers' array, a started worker's thread
block) holds no byte of the pool's memory: live blocks are apart (`LiveApart`), and a started worker's parker word
is in its thread's block. -/
theorem poolMem_apart_of_live {σ : RtState} {p wp : BitVec 64} {T : Nat} {d : DataMem} (hla : LiveApart σ d)
    (hL : PoolLive σ p wp T d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hp : b ≠ (p, poolBytes))
    (hw : b ≠ (wp, workerBytes * T))
    (ht : ∀ i < T, WordAt d (onceAddr wp i) 4 0 → b ≠ (threadOf d wp i, threadBytes))
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ PoolMem p wp T d q := by
  obtain ⟨hpl, hwl, htl, -⟩ := hL
  rintro ⟨-, h | h | ⟨i, hi, ho, h⟩⟩
  · exact live_not_both hla hb hpl hp hq h
  · exact live_not_both hla hb hwl hw hq h
  · exact live_not_both hla hb (htl i hi ho).1 (ht i hi ho) hq (inRange_parker h)

/-- The bytes of the workers' thread-local storage that `TlsScratch` speaks of: worker `i`'s `SCRATCH` cell and
its thread's words. -/
def TlsByte (sc : Scratches) (i : Nat) (q : BitVec 64) : Prop :=
  InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨ ThreadWord sc.tbs i q

/-- **The pool ready for a dispatch survives** a change of memory that keeps the mapped bytes it reads
(`PoolReads`), and the threads' words mapped, to a runtime with the same threads whose live blocks are mapped and
that keeps the scratches' lines live, and the pool's live blocks (`PoolBlock`), owns no byte of the pool's memory or of
the workers' thread-local storage (`TlsByte`) it did not own or that was unmapped, and has no new block on the
latter. -/
theorem PoolReadyCore.of_agree_lines {σ σ' : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches}
    {d d' : DataMem} (h : PoolReadyCore σ T p wp cell sc d) (hthr : SameThreads σ σ')
    (hla' : LiveApart σ' d') (hk : ∀ i < T, ∀ q, ThreadWord sc.tbs i q → (d'.get? q).isSome)
    (hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off d q → (d.get? q).isSome → d'.get? q = d.get? q)
    (hlines : ∀ i < T, 0 < (sc.lines i).2 → lineBlock (sc.lines i) ∈ σ.live → lineBlock (sc.lines i) ∈ σ'.live)
    (hpool : ∀ b ∈ σ.live, PoolBlock σ p wp T d b → b ∈ σ'.live)
    (hown : ∀ q, (PoolMem p wp T d q ∨ ∃ i < T, TlsByte sc i q) → σ'.own q → σ.own q ∨ (d.get? q).isNone)
    (hnew : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRange b.1 b.2 q) :
    PoolReadyCore σ' T p wp cell sc d' := by
  obtain ⟨htopo, hpp, hw0, htls, hcell, hcnw, hpl, hpm, hnp⟩ := h
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun hT q hq ↦ by
    have hm := (hpp hT).pool.2.2.2.2.2.2.2.2.2.1 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)) hm
  have hpown : ∀ q, PoolMem p wp T d q → ¬ σ'.own q := fun q hq ho ↦ by
    rcases hown q (.inl hq) ho with h | h
    · exact (hpp hq.1).own q hq h
    · exact not_none_of_some ((hpp hq.1).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq) h
  refine ⟨TopologyAt.of_agree htopo fun i hi ↦
      hag _ (.inl (.inr (.inl (inRange_add (by decide) hi)))) (TopologyAt.mapped htopo i hi),
    fun hT ↦ PoolPre.of_pool (hpp hT) (PoolAt.of_agree hT (hpp hT).pool fun q hq ↦ hag q (by
      rcases hq with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr (.inr h)))))) (harr hT) hpown
      ((hpp hT).closed.imp fun _ hv ↦ ⟨hv.1, hv.2.of_agree fun i hi ↦ hag _ (.inl (.inl ⟨hT, .inl (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_add (by decide) (by unfold poolEntry poolBytes; omega))⟩)) (hv.2.1 i hi)⟩),
    hw0.of_agree fun i hi ↦ hag _ (.inl (.inr (.inr (.inr (.inl (inRange_add (by decide) hi)))))) (hw0.1 i hi),
    fun i hi ↦ ?_, hcell, hcnw, fun hT ↦ (hpl hT).of_agree hT hthr (harr hT) hpool,
    fun i hi ↦ by rw [hag _ (.inl (.inr (.inr (.inl (inRange_add (by decide) hi))))) (hpm i hi)]; exact hpm i hi,
    hnp.of_agree fun i hi ↦ hag _ (.inl (.inr (.inr (.inr (.inr (inRange_add (by decide) hi)))))) (hnp.1 i hi)⟩
  obtain ⟨hs, hl, hdj, hno, htb, hw, hlv⟩ := htls i hi
  have hcm : ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → (d.get? q).isSome := fun q hq ↦ by
    have := hs.2.2.2.2.2.2.2.2.1 _ hq
    rwa [eq_add_off] at this
  -- The cell's bytes agree, and the lines stay mapped.
  have hs' : ScratchAt d' (scratchCell (sc.tbs i) sc.off) (sc.lines i) := by
    have ha : ∀ k n, k + n ≤ scratchCellBytes → ∀ j < n,
        d'.get? (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 k + BitVec.ofNat 64 j) =
          d.get? (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := fun k n hkn j hj ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hin : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes
          (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 (k + j)) := inRange_add (by decide) (by omega)
      exact hag _ (.inr ⟨i, hi, hin⟩) (hcm _ hin)
    have ha0 : ∀ j < scratchCellBytes, d'.get? (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 j) =
        d.get? (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 j) := fun j hj ↦
      hag _ (.inr ⟨i, hi, inRange_add (by decide) hj⟩) (hcm _ (inRange_add (by decide) hj))
    obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, ⟨s, h32, hs32⟩, hal, hnw, -, hcmap, hcnw'⟩ := hs
    refine ⟨h0.of_agree fun j hj ↦ ha0 j (by unfold scratchCellBytes; omega),
      h8.of_agree (ha 8 8 (by decide)), h16.of_agree (ha 16 8 (by decide)),
      ⟨len, h24.of_agree (ha 24 8 (by decide)), hlen⟩, ⟨s, h32.of_agree (ha 32 1 (by decide)), hs32⟩, hal, hnw,
      fun j hj ↦ ?_, fun j hj ↦ by rw [ha0 j hj]; exact hcmap j hj, hcnw'⟩
    have hpos : 0 < (sc.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.mul_zero] at hj
      exact Nat.not_lt_zero _ hj
    exact (hla'.2.2 _ (hlines i hi hpos (hl hpos))).1 j hj
  refine ⟨hs', fun hpos ↦ hlines i hi hpos (hl hpos), hdj, fun q hq ↦ ⟨fun ho ↦ ?_, (hno q hq).2⟩,
    by rw [hthr.1]; exact htb, fun q hq ↦ ⟨hk i hi q hq, fun ho ↦ ?_, (hw q hq).2.2⟩,
    fun q hq b hb hin ↦ ?_⟩
  · rcases hown q (.inr ⟨i, hi, .inl hq⟩) ho with h | h
    · exact (hno q hq).1 h
    · exact not_none_of_some (hcm q hq) h
  · rcases hown q (.inr ⟨i, hi, .inr hq⟩) ho with h | h
    · exact (hw q hq).2.1 h
    · exact not_none_of_some (hw q hq).1 h
  · rcases hnew b hb with hb | hb
    · exact hlv q hq b hb hin
    · exact hb i hi q hq hin

/-- A byte of a worker's thread-local storage is mapped and none of the runtime's. -/
theorem PoolReadyCore.tlsByte {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {d : DataMem}
    (h : PoolReadyCore σ T p wp cell sc d) {i : Nat} (hi : i < T) {q : BitVec 64} (hq : TlsByte sc i q) :
    (d.get? q).isSome ∧ ¬ σ.own q := by
  rcases hq with hq | hq
  · refine ⟨?_, ((h.2.2.2.1 i hi).2.2.2.1 q hq).1⟩
    have := (h.2.2.2.1 i hi).1.2.2.2.2.2.2.2.2.1 _ hq
    rwa [eq_add_off] at this
  · obtain ⟨hm, ho, -⟩ := (h.2.2.2.1 i hi).2.2.2.2.2.1 q hq
    exact ⟨hm, ho⟩

theorem PoolReady.tlsByte {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {d : DataMem}
    (h : PoolReady σ T p wp cell sc d) {i : Nat} (hi : i < T) {q : BitVec 64} (hq : TlsByte sc i q) :
    (d.get? q).isSome ∧ ¬ σ.own q := PoolReadyCore.tlsByte h.1 hi hq

/-- What the pool's threads may write at any time depends on the threads only. -/
theorem lateMem_threads {σ σ' : RtState} (h : SameThreads σ σ') {T : Nat} {tbs : Nat → BitVec 64} {q : BitVec 64}
    (hq : LateMem σ' T tbs q) : LateMem σ T tbs q := by
  unfold LateMem StartMem at *
  rwa [h.2] at hq

/-- `PoolReadyCore.of_agree_lines` for `PoolReady`: the cells and the threads are the same, so they stay apart from the GOT slots, and what the
threads may write from what a dispatch reads. -/
theorem PoolReady.of_agree_lines {σ σ' : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches}
    {d d' : DataMem} (h : PoolReady σ T p wp cell sc d) (hthr : SameThreads σ σ')
    (hla' : LiveApart σ' d') (hk : ∀ i < T, ∀ q, ThreadWord sc.tbs i q → (d'.get? q).isSome)
    (hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off d q → (d.get? q).isSome → d'.get? q = d.get? q)
    (hlines : ∀ i < T, 0 < (sc.lines i).2 → lineBlock (sc.lines i) ∈ σ.live → lineBlock (sc.lines i) ∈ σ'.live)
    (hpool : ∀ b ∈ σ.live, PoolBlock σ p wp T d b → b ∈ σ'.live)
    (hown : ∀ q, (PoolMem p wp T d q ∨ ∃ i < T, TlsByte sc i q) → σ'.own q → σ.own q ∨ (d.get? q).isNone)
    (hnew : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRange b.1 b.2 q) :
    PoolReady σ' T p wp cell sc d' :=
  ⟨PoolReadyCore.of_agree_lines h.1 hthr hla' hk hag hlines hpool hown hnew, h.2.1, fun hT q hq ↦ h.2.2.1 hT q (lateMem_threads hthr hq),
    fun hT ↦ ⟨fun hq ↦ (h.2.2.2 hT).1 (lateMem_threads hthr hq), fun i h0 hi ↦ by rw [hthr.1]; exact (h.2.2.2 hT).2.1 i h0 hi,
      fun q hr ↦ ((h.2.2.2 hT).2.2 q hr).imp
        (fun hn hq ↦ hn ((poolMem_congr (fun a ha ↦ hag a (.inl (.inl ⟨hT, .inr (.inl ha)⟩)) (by
          have hm := (h.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.1 _ ha
          rwa [eq_add_off] at hm)) q).mp hq))
        fun hn hq ↦ hn (lateMem_threads hthr hq)⟩⟩

/-- **The pool ready for a dispatch survives** a change of memory that keeps the mapped bytes it reads
(`PoolReads`), and the mapped memory but the runtime's own, to a runtime with the same threads and live blocks
that owns only what it owned or was unmapped. -/
theorem PoolReady.of_agree {σ σ' : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches}
    {d d' : DataMem} (h : PoolReady σ T p wp cell sc d) (hthr : SameThreads σ σ') (hla' : LiveApart σ' d')
    (hk : KeptOff σ.own d d')
    (hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off d q → (d.get? q).isSome → d'.get? q = d.get? q)
    (hlive : ∀ b ∈ σ.live, b ∈ σ'.live) (hlive' : ∀ b ∈ σ'.live, b ∈ σ.live)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone) :
    PoolReady σ' T p wp cell sc d' :=
  PoolReady.of_agree_lines h hthr hla' (fun i hi q hq ↦ by
      obtain ⟨hm, ho, -⟩ := (h.1.2.2.2.1 i hi).2.2.2.2.2.1 q hq
      exact hk q ho hm) hag (fun _ _ _ hb ↦ hlive _ hb)
    (fun b hb _ ↦ hlive b hb) (fun q _ ho ↦ hown q ho) fun b hb ↦ .inl (hlive' b hb)

/-- `of_rtPost_lines` for a call that may unmap blocks it is given (`RtPostRel`), all of them freed. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.of_rtPostRel_lines {rt : Runtime} {S : Nat}
    {σ σ' : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {freed : List (BitVec 64 × Nat)}
    {G Gr : BitVec 64 → Prop} {m m' : MachineData} (hpost : RtPostRel rt S σ σ' G Gr m m')
    (hGr : ∀ q, Gr q → InRegions freed q)
    (h : PoolReady σ T p wp cell sc m.dmem)
    (hrd : ∀ q, PoolReads p wp T cell sc.tbs sc.off m.dmem q → (m.dmem.get? q).isSome →
      ¬ (σ.own q ∨ scratch m S q ∨ G q))
    (hcell : ∀ q, (PoolMem p wp T m.dmem q ∨ ∃ i < T, TlsByte sc i q) → ¬ InRegions freed q)
    (hrec : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∉ freed)
    (hlive : ∀ b ∈ σ.live, b ∉ sc.blocks T → b ∉ freed → b ∈ σ'.live)
    (hlines : ∀ i < T, 0 < (sc.lines i).2 → lineBlock (sc.lines i) ∈ σ.live → lineBlock (sc.lines i) ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q) :
    DispatchRt rt σ σ' p wp cell T sc freed sc.lines m m' := by
  obtain ⟨hsaved, hinv, hla, hso, -, hgot, hthr⟩ := hpost
  have hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off m.dmem q → (m.dmem.get? q).isSome →
      m'.dmem.get? q = m.dmem.get? q := fun q hq hm ↦ hso q fun hw ↦ by
    rcases hw with hw | hw | hw | hw
    · exact hrd q hq hm (.inl hw)
    · exact hrd q hq hm (.inr (.inl hw))
    · exact hrd q hq hm (.inr (.inr hw))
    · rw [Option.isNone_iff_eq_none] at hw
      rw [hw] at hm
      exact absurd hm (by decide)
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → m'.dmem.get? q = m.dmem.get? q := fun hT q hq ↦ by
    have hm := (h.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.1 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)) hm
  -- A live block holding a byte of the pool's memory is no freed block (`hcell`); if it is a scratch line, that
  -- line has a byte, so it stays live (`hlines`). A thread's record is no line and not freed (`hrec`).
  have hpool : ∀ b ∈ σ.live, PoolBlock σ p wp T m.dmem b → b ∈ σ'.live :=
    fun b hb hpb ↦ by
      rcases hpb with ⟨q, hqb, hqp⟩ | ⟨i, h0, hi, rfl⟩
      swap
      · refine hlive _ hb (fun hs ↦ ?_) (hrec i h0 hi)
        obtain ⟨j, -, he⟩ := List.mem_map.mp hs
        exact threadBlock_ne_line _ _ he.symm
      by_cases hs : b ∈ sc.blocks T
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
        have hpos : 0 < (lineBlock (sc.lines i)).2 := by
          unfold InRange at hqb
          omega
        unfold lineBlock lineBytes at hpos
        exact hlines i (List.mem_range.mp hi) (by omega) hb
      · exact hlive b hb hs fun hf ↦ hcell q (.inl hqp) ⟨b, hf, hqb⟩
  refine ⟨⟨hinv, hla, hgot⟩, hlive,
    PoolReady.of_agree_lines h hthr hla (fun i hi q hq ↦ ?_) hag hlines hpool
      (fun q hq ho ↦ (hown q ho).elim .inl fun h ↦ h.elim .inr fun hf ↦ absurd hf (hcell q hq))
      fun b hb ↦ ?_,
    fun q hq ↦ .inl ((poolMem_congr (harr hq.1) q).mp hq),
    fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hnb q hq ↦ ?_, fun q hq ↦ ?_, hthr⟩
  · obtain ⟨hm, ho, -⟩ := (h.1.2.2.2.1 i hi).2.2.2.2.2.1 q hq
    exact hsaved.2 q (fun h' ↦ h'.elim ho fun hr ↦ hcell q (.inr ⟨i, hi, .inr hq⟩) (hGr q hr)) hm
  · by_cases hb0 : b ∈ σ.live
    · exact .inl hb0
    refine .inr fun i hi q hq hin ↦ ?_
    have hmo := PoolReady.tlsByte h hi hq
    rcases hnew b hb hb0 q hin with h' | h' | h'
    · exact hmo.2 h'
    · exact not_none_of_some hmo.1 h'
    · exact hcell q (.inr ⟨i, hi, hq⟩) h'
  · rcases hnew b hb hnb q hq with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
  · rcases hown q hq with h | h | ⟨r, hr, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨r, List.mem_append_left _ hr, h⟩)

/-- **A call into the runtime is a call that dispatches with no new lines**, the scratches' lines apart: as
`of_rtPost`, but the live blocks it must keep are those that are no scratch line, and the lines with a byte stay
live. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.of_rtPost_lines {rt : Runtime} {S : Nat}
    {σ σ' : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {freed : List (BitVec 64 × Nat)}
    {G : BitVec 64 → Prop} {m m' : MachineData} (hpost : RtPost rt S σ σ' G m m')
    (h : PoolReady σ T p wp cell sc m.dmem)
    (hrd : ∀ q, PoolReads p wp T cell sc.tbs sc.off m.dmem q → (m.dmem.get? q).isSome →
      ¬ (σ.own q ∨ scratch m S q ∨ G q))
    (hcell : ∀ q, (PoolMem p wp T m.dmem q ∨ ∃ i < T, TlsByte sc i q) → ¬ InRegions freed q)
    (hrec : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∉ freed)
    (hlive : ∀ b ∈ σ.live, b ∉ sc.blocks T → b ∉ freed → b ∈ σ'.live)
    (hlines : ∀ i < T, 0 < (sc.lines i).2 → lineBlock (sc.lines i) ∈ σ.live → lineBlock (sc.lines i) ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q) :
    DispatchRt rt σ σ' p wp cell T sc freed sc.lines m m' :=
  DispatchRt.of_rtPostRel_lines hpost (fun _ h ↦ h.elim) h hrd hcell hrec hlive hlines hnew hown

/-- **A call into the runtime is a call that dispatches with no new lines** (`sample_vec`, `do_reserve_and_handle`
between two dispatches): its `RtPost` with a gift `G`, whose
writes (the runtime's memory, its stack and `G`) miss the mapped bytes the pool reads (`PoolReads`); it keeps every
live block but the blocks `freed`, which are no scratch line and no thread's record and hold no byte of the pool's
memory or of the workers' thread-local storage; its new blocks and what the runtime owns after it are what the
runtime owned, what was unmapped, or the blocks `freed`. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.of_rtPost {rt : Runtime} {S : Nat} {σ σ' : RtState}
    {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {freed : List (BitVec 64 × Nat)}
    {G : BitVec 64 → Prop} {m m' : MachineData} (hpost : RtPost rt S σ σ' G m m')
    (h : PoolReady σ T p wp cell sc m.dmem)
    (hrd : ∀ q, PoolReads p wp T cell sc.tbs sc.off m.dmem q → (m.dmem.get? q).isSome →
      ¬ (σ.own q ∨ scratch m S q ∨ G q))
    (hsc : ∀ b ∈ freed, b ∉ sc.blocks T)
    (hcell : ∀ q, (PoolMem p wp T m.dmem q ∨ ∃ i < T, TlsByte sc i q) → ¬ InRegions freed q)
    (hrec : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∉ freed)
    (hlive : ∀ b ∈ σ.live, b ∉ freed → b ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q) :
    DispatchRt rt σ σ' p wp cell T sc freed sc.lines m m' :=
  DispatchRt.of_rtPost_lines hpost h hrd hcell hrec (fun b hb _ hnf ↦ hlive b hb hnf)
    (fun i hi _ hb ↦ hlive _ hb fun hf ↦ hsc _ hf (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)) hnew hown

/-- `of_rtPost` for a call that may unmap blocks it is given (`RtPostRel`), all of them freed. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.of_rtPostRel {rt : Runtime} {S : Nat} {σ σ' : RtState}
    {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {freed : List (BitVec 64 × Nat)}
    {G Gr : BitVec 64 → Prop} {m m' : MachineData} (hpost : RtPostRel rt S σ σ' G Gr m m')
    (hGr : ∀ q, Gr q → InRegions freed q)
    (h : PoolReady σ T p wp cell sc m.dmem)
    (hrd : ∀ q, PoolReads p wp T cell sc.tbs sc.off m.dmem q → (m.dmem.get? q).isSome →
      ¬ (σ.own q ∨ scratch m S q ∨ G q))
    (hsc : ∀ b ∈ freed, b ∉ sc.blocks T)
    (hcell : ∀ q, (PoolMem p wp T m.dmem q ∨ ∃ i < T, TlsByte sc i q) → ¬ InRegions freed q)
    (hrec : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∉ freed)
    (hlive : ∀ b ∈ σ.live, b ∉ freed → b ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q) :
    DispatchRt rt σ σ' p wp cell T sc freed sc.lines m m' :=
  DispatchRt.of_rtPostRel_lines hpost hGr h hrd hcell hrec (fun b hb _ hnf ↦ hlive b hb hnf)
    (fun i hi _ hb ↦ hlive _ hb fun hf ↦ hsc _ hf (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)) hnew hown

/-- **A call that only reads the pool is a call that dispatches with no new lines**: the runtime at
`σ'` in the new memory, the mapped bytes `PoolReady` reads (`PoolReads`) kept, the mapped memory but
the runtime's kept, the threads and the live blocks the same, and the runtime owning only what it owned or was unmapped. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.of_agree {rt : Runtime} {σ σ' : RtState}
    {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {m m' : MachineData}
    (hrt' : RtAt rt σ' m'.dmem) (h : PoolReady σ T p wp cell sc m.dmem) (hthr : SameThreads σ σ')
    (hk : KeptOff σ.own m.dmem m'.dmem)
    (hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off m.dmem q → (m.dmem.get? q).isSome →
      m'.dmem.get? q = m.dmem.get? q)
    (hlive : σ'.live = σ.live) (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) :
    DispatchRt rt σ σ' p wp cell T sc [] sc.lines m m' := by
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → m'.dmem.get? q = m.dmem.get? q := fun hT q hq ↦ by
    have hm := (h.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.1 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)) hm
  refine ⟨hrt', fun b hb _ _ ↦ hlive ▸ hb,
    PoolReady.of_agree h hthr hrt'.2.1 hk hag (fun b hb ↦ hlive ▸ hb) (fun b hb ↦ hlive ▸ hb) hown,
    fun q hq ↦ .inl ((poolMem_congr (harr hq.1) q).mp hq),
    fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hnb ↦ absurd (hlive ▸ hb) hnb,
    fun q hq ↦ ?_, hthr⟩
  rcases hown q hq with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-- **Writes after a call that dispatches** that keep the mapped memory and miss the runtime's
memory, its GOT slots and the bytes `PoolReady` reads (`PoolReads`) leave the call's `DispatchRt`. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.keep {rt : Runtime} {σ σ' : RtState}
    {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {f : List (BitVec 64 × Nat)}
    {lines' : Nat → BitVec 64 × Nat} {m m1 m2 : MachineData}
    (h : DispatchRt rt σ σ' p wp cell T sc f lines' m m1) (hk : Kept m1.dmem m2.dmem)
    {W : BitVec 64 → Prop} (hw : SameOutside m1.dmem m2.dmem W)
    (hW : ∀ q, W q → ¬ σ'.own q ∧ ¬ PoolReads p wp T cell sc.tbs sc.off m1.dmem q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    DispatchRt rt σ σ' p wp cell T sc f lines' m m2 := by
  obtain ⟨hrt, hlive, hready, hpm, hl, hn, ho, hthr⟩ := h
  have hrt2 := ProverX64V3Clmul.Runtime.RtAt.of_same hrt hk hw (fun q h ↦ (hW q h).1) hgot
  have hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off m1.dmem q →
      (m1.dmem.get? q).isSome → m2.dmem.get? q = m1.dmem.get? q :=
    fun q hq _ ↦ hw q fun h ↦ (hW q h).2 hq
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → m2.dmem.get? q = m1.dmem.get? q := fun hT q hq ↦ by
    have hm := (hready.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.1 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)) hm
  exact ⟨hrt2, hlive,
    PoolReady.of_agree hready ⟨rfl, rfl⟩ hrt2.2.1 (Kept.off hk) hag (fun _ hb ↦ hb) (fun _ hb ↦ hb)
      (fun _ hq ↦ .inl hq),
    fun q hq ↦ hpm q ((poolMem_congr (harr hq.1) q).mp hq), hl, hn, ho, hthr⟩

/-! ## The frame off the live blocks -/

omit [Kraken.Labels] in
/-- **A frame stays off the live blocks** when every block live at `σ'` and not at `σ` has a byte, does not wrap,
and holds only bytes of `R`, of which the frame holds none. -/
theorem _root_.ProverAsm.Runtime.StackOffLive.of_new {σ σ' : RtState} {a : BitVec 64} {n : Nat}
    {R : BitVec 64 → Prop} (h : StackOffLive σ a n) (hn : 0 < n) (hnw : NoWrap a n)
    (hR : ∀ i < n, ¬ R (a + BitVec.ofNat 64 i))
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ i < b.2, R (b.1 + BitVec.ofNat 64 i)) :
    StackOffLive σ' a n := fun b hb => by
  by_cases hold : b ∈ σ.live
  · exact h b hold
  obtain ⟨hpos, hbn, hbR⟩ := hnew b hb hold
  unfold NoWrap at hnw hbn
  unfold Apart
  by_contra hc
  rcases Nat.le_total a.toNat b.1.toNat with hab | hab
  · have e : a + BitVec.ofNat 64 (b.1.toNat - a.toNat) = b.1 :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    have h0 := hbR 0 hpos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← e] at h0
    exact hR _ (by omega) h0
  · have e : b.1 + BitVec.ofNat 64 (a.toNat - b.1.toNat) = a :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    have h0 := hbR _ (show a.toNat - b.1.toNat < b.2 by omega)
    rw [e] at h0
    exact hR 0 (by omega) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0)

/-- **A frame stays off the live blocks across code that dispatches**: the blocks it hands out are of the memory
the runtime could change or of the blocks `freed` (`DispatchRt`), of which the frame holds no byte, and have a
byte (`RtAt`'s `LiveMapped`). -/
theorem _root_.ProverAsm.Runtime.StackOffLive.of_dispatchRt {rt : Runtime} {σ σ' : RtState}
    {p wp cell : BitVec 64} {T : Nat} {sc : Scratches} {freed : List (BitVec 64 × Nat)}
    {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} {a : BitVec 64} {n : Nat}
    (h : StackOffLive σ a n) (hD : DispatchRt rt σ σ' p wp cell T sc freed lines' m m') (hn : 0 < n)
    (hnw : NoWrap a n)
    (hfr : ∀ i < n, ¬ RtMem σ T sc.lines m.dmem (a + BitVec.ofNat 64 i) ∧
      ¬ InRegions freed (a + BitVec.ofNat 64 i)) : StackOffLive σ' a n :=
  h.of_new (R := fun q => RtMem σ T sc.lines m.dmem q ∨ InRegions freed q) hn hnw
    (fun i hi hq => hq.elim (hfr i hi).1 (hfr i hi).2) fun b hb hnb =>
    ⟨(hD.1.2.1.2.2 b hb).2.2.2.2.1, (hD.1.2.1.2.2 b hb).2.1, fun i hi => hD.2.2.2.2.2.1 b hb hnb _
      (inRange_add (by have := (hD.1.2.1.2.2 b hb).2.2.2; omega) hi)⟩

/-- **The enclosing frame stays off the live blocks across code that dispatches** from the fragment's start, the
blocks `freed` apart from the frame. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.stackOffLive_dispatch {rt : Runtime}
    {σ σ' : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {S size : Nat}
    {rs freed ix : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hF : FragmentFrame σ pool wp cell T sc S size rs m ix) (hstk : StackOk m S) (hS : 8 ≤ S)
    (hD : DispatchRt rt σ σ' pool wp cell T sc freed lines' m m')
    (hfreed : ∀ q, Fragment.InFrag m size q → ¬ InRegions freed q) :
    StackOffLive σ' (Fragment.fragBase m) (size + 8) :=
  hF.stackOffLive.of_dispatchRt hD (Nat.succ_pos _) hF.noWrap (fun i hi => by
    have hq : Fragment.InFrag m size (Fragment.fragBase m + BitVec.ofNat 64 i) := by
      unfold Fragment.InFrag InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
    refine ⟨fun hr => ?_, hfreed _ hq⟩
    rcases hr with ho | hu | ⟨j, hj, hl⟩
    · exact (hF.byte hq).1 ho
    · have := hF.isSome hstk hS hq
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · exact (hF.byte hq).2 ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩)

/-- **The workers' scratches stay off a callee's stack across code that dispatches** from the fragment's start
(`InlineDispatchPre`'s clause, by byte), the callee entered at the frame's base with `Sr + 8 ≤ S` bytes: a cell is
the start's, off the start's stack (`FragmentFrame`); a byte of a line after the dispatches was the runtime's
memory at the start (`DispatchRt`, no block freed): the runtime's, unmapped, or a byte of a start's line, while
the callee's stack was data memory, none of the runtime's (`RtPre`) and none of the start's lines. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.scratch_callee_dispatch {rt : Runtime}
    {σ σ' : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {S Sr size : Nat}
    {rs ix : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {m d : MachineData}
    (hF : FragmentFrame σ pool wp cell T sc S size rs m ix) (hRt : RtPre rt S σ m) (hSr : Sr + 8 ≤ S)
    (hd : rspOf d = Fragment.fragBase m) (hD : DispatchRt rt σ σ' pool wp cell T sc [] lines' m d) :
    ∀ p, InRegions ({ sc with lines := lines' }.regions T) p → ¬ scratchRet d Sr p := by
  rintro p ⟨r, hr, hin⟩ hs
  have hs0 := Fragment.callee_scratchRet hRt.1 hSr hd hs
  obtain ⟨i, hi, hq⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hF.stackScratch hs0 ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_self⟩, hin⟩
  rw [List.mem_singleton.mp hq] at hin
  rcases hD.2.2.2.2.1 i (List.mem_range.mp hi) p hin with hm | ⟨r', hf, -⟩
  swap
  · exact absurd hf List.not_mem_nil
  rcases hm with ho | hu | ⟨j, hj, hl⟩
  · exact hRt.2.2.2.1 p hs0 ho
  · have hm := hRt.1.2.2 _ hs0
    rw [eq_add_off, Option.isNone_iff_eq_none.mp hu] at hm
    cases hm
  · exact hF.stackScratch hs0 ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩

/-- **A callee's stack stays off the live blocks across code that dispatches** from the fragment's start, the
callee entered at the frame's base with `Sr + 8 ≤ S` bytes: inside the start's stack, which is off the start's
live blocks, and a block the dispatches hand out is of the runtime's memory at the start (`DispatchRt`, no block
freed), while the start's stack was data memory, none of the runtime's (`RtPre`) and none of the start's lines
(`FragmentFrame`). -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.stackOffLive_callee {rt : Runtime}
    {σ σ' : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {S Sr size : Nat}
    {rs ix : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {m d : MachineData}
    (hF : FragmentFrame σ pool wp cell T sc S size rs m ix) (hRt : RtPre rt S σ m)
    (hs : StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8)) (hSr : Sr + 8 ≤ S)
    (hd : rspOf d = Fragment.fragBase m) (hD : DispatchRt rt σ σ' pool wp cell T sc [] lines' m d) :
    StackOffLive σ' (rspOf d - BitVec.ofNat 64 Sr) (Sr + 8) := by
  have hstk := hRt.1
  have hS0 := hstk.1
  have h8 := hstk.2.1
  have hsub := Fragment.sub_toNat hS0
  have hb := Fragment.fragBase_toNat (m := m) (by omega)
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  have hs' := hs.of_dispatchRt hD (Nat.succ_pos _) (by unfold NoWrap; rw [hsub]; omega) fun i hi => by
    have hq : scratchRet m S (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
    refine ⟨fun hr => ?_, fun ⟨r, hr, _⟩ => absurd hr List.not_mem_nil⟩
    rcases hr with ho | hu | ⟨j, hj, hl⟩
    · exact hRt.2.2.2.1 _ hq ho
    · have hm := hstk.2.2 i hi
      rw [Option.isNone_iff_eq_none.mp hu] at hm
      cases hm
    · exact hF.stackScratch hq ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩
  intro b hb'
  have := hs' b hb'
  unfold Apart at this ⊢
  rw [hsub']
  rw [hsub] at this
  omega

/-- **More blocks the call may free**: `DispatchRt` with `freed` holds with any list holding `freed`'s blocks. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.freed_mono {rt : Runtime} {σ σ' : RtState}
    {p wp cell : BitVec 64} {T : Nat} {sc : Scratches} {freed freed' : List (BitVec 64 × Nat)}
    {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : DispatchRt rt σ σ' p wp cell T sc freed lines' m m') (hf : ∀ b ∈ freed, b ∈ freed') :
    DispatchRt rt σ σ' p wp cell T sc freed' lines' m m' := by
  obtain ⟨hrt, hlive, hready, hpm, hl, hn, ho, hthr⟩ := h
  have hR : ∀ q, InRegions freed q → InRegions freed' q := fun q ⟨r, hr, hq⟩ => ⟨r, hf r hr, hq⟩
  refine ⟨hrt, fun b hb hs hnf => hlive b hb hs fun h => hnf (hf b h), hready, hpm,
    fun i hi q hq => (hl i hi q hq).imp_right (hR q), fun b hb hnb q hq => (hn b hb hnb q hq).imp_right (hR q),
    fun q hq => (ho q hq).imp_right (Or.imp_right fun ⟨r, hr, hin⟩ => ⟨r, ?_, hin⟩), hthr⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (hf r hr)
  · exact List.mem_append_right _ hr

/-- **A call that swaps live blocks is a call that dispatches** that frees the blocks `old` and keeps
the scratches' lines: the runtime at `σ'` in the new memory, the mapped bytes `PoolReady` reads kept,
the mapped memory but the runtime's and `old` kept, the threads the same, the live blocks `old` swapped
for `new` (`LiveSwap`), `new`'s bytes not live before from the runtime's memory, unmapped memory or `old`,
the runtime owning only what it owned, was unmapped or `old`, and no live scratch line, no byte of the
workers' thread-local storage and no thread's record in `old` (a grown `Vec`'s `do_reserve_and_handle`). -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.of_swap {rt : Runtime} {σ σ' : RtState}
    {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {m m' : MachineData}
    {old new : List (BitVec 64 × Nat)}
    (hrt' : RtAt rt σ' m'.dmem) (h : PoolReady σ T p wp cell sc m.dmem) (hthr : SameThreads σ σ')
    (hk : KeptOff (fun q ↦ σ.own q ∨ InRegions old q) m.dmem m'.dmem)
    (hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off m.dmem q → (m.dmem.get? q).isSome →
      m'.dmem.get? q = m.dmem.get? q)
    (hswap : ProverAsm.Statement.TranscriptTier.LiveSwap σ σ' old new)
    (hnew : ∀ b ∈ new, b ∉ σ.live → ∀ q, InRange b.1 b.2 q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions old q)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions old q)
    (hlines : ∀ i < T, 0 < (sc.lines i).2 → lineBlock (sc.lines i) ∉ old)
    (hcells : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions old q)
    (hpool : ∀ q, PoolMem p wp T m.dmem q → ¬ InRegions old q)
    (hrec : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∉ old) :
    DispatchRt rt σ σ' p wp cell T sc old sc.lines m m' := by
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → m'.dmem.get? q = m.dmem.get? q := fun hT q hq ↦ by
    have hm := (h.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.1 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)) hm
  refine ⟨hrt', fun b hb _ hbo ↦ (hswap b).mpr (.inl ⟨hb, hbo⟩),
    PoolReady.of_agree_lines h hthr hrt'.2.1 (fun i hi q hq ↦ ?_) hag
      (fun i hi hpos hb ↦ (hswap _).mpr (.inl ⟨hb, hlines i hi hpos⟩))
      (fun b hb hpb ↦ (hswap b).mpr (.inl ⟨hb, fun hbo ↦ ?_⟩))
      (fun q hq ho ↦ ?_) (fun b hb ↦ ?_),
    fun q hq ↦ .inl ((poolMem_congr (harr hq.1) q).mp hq),
    fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hnb q hq ↦ ?_, fun q hq ↦ ?_, hthr⟩
  · have hmo := PoolReady.tlsByte h hi (.inr hq)
    exact hk q (fun h' ↦ h'.elim hmo.2 (hcells i hi q (.inr hq))) hmo.1
  · rcases hpb with ⟨q, hqb, hqp⟩ | ⟨i, h0, hi, rfl⟩
    · exact hpool q hqp ⟨b, hbo, hqb⟩
    · exact hrec i h0 hi hbo
  · rcases hown q ho with h | h | h
    · exact .inl h
    · exact .inr h
    · rcases hq with hq | ⟨i, hi, hq⟩
      · exact absurd h (hpool q hq)
      · exact absurd h (hcells i hi q hq)
  · by_cases hb0 : b ∈ σ.live
    · exact .inl hb0
    refine .inr fun i hi q hq hin ↦ ?_
    have hmo := PoolReady.tlsByte h hi hq
    have hbn := ((hswap b).mp hb).resolve_left fun h' ↦ hb0 h'.1
    rcases hnew b hbn hb0 q hin with h' | h' | h'
    · exact hmo.2 h'
    · exact not_none_of_some hmo.1 h'
    · exact hcells i hi q hq h'
  · rcases (hswap b).mp hb with ⟨hb', -⟩ | hbn
    · exact absurd hb' hnb
    rcases hnew b hbn hnb q hq with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
  · rcases hown q hq with h | h | ⟨r, hr, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨r, List.mem_append_left _ hr, h⟩)

/-- **`InlineDispatchPre` of fewer vtables**: a call that publishes jobs of some of the caller's vtables `vts'`
(`replicate`'s of `transform`'s) has the caller's `InlineDispatchPre` for them. -/
theorem _root_.ProverAsm.Statement.Commit.X64.InlineDispatchPre.mono_vtables {S : Nat} {σ : RtState} {T : Nat}
    {pool wp : BitVec 64} {sc : Scratches} {vts vts' : List (Label × Label)} {m : MachineData} (hv : vts' ⊆ vts)
    (h : InlineDispatchPre S σ T pool wp sc vts m) : InlineDispatchPre S σ T pool wp sc vts' m := by
  obtain ⟨hro, hrest⟩ := h
  refine ⟨fun r hr => hro r ?_, hrest⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨w, hv hw, rfl⟩, rfl⟩)
  · exact List.mem_append_right _ hr

end

end

end ProverAsm.Runtime
