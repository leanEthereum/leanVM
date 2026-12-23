module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Elf.X64.Sym.Run
public import ProverAsm.Runtime.FirstDispatch
public import ProverX64V3Clmul.Runtime.Publish

/-!
# Calls that dispatch, one after the other

`DispatchRt` (the statement's `Commit/X64`) relates the runtime and the pool before and after one
call that dispatches. Code that dispatches more than once (a window loop: `grind`'s windows,
`commit_keeping`'s two `transform` windows) needs the relation across its calls: `DispatchRt.trans`.
A call that only reads the pool, keeps its live blocks and gives the runtime no byte (`__tls_get_addr`,
a window scanned on the calling thread) is one with no new lines (`DispatchRt.of_agree`).

The live blocks must be nonempty (`LivePos`): a block of no bytes that was live before the first call
could be the empty new scratch line the first call leaves, which the second call may then drop.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (inRange_add poolMem_congr TopologyAt.of_agree TopologyAt.mapped)

@[expose] public section

/-- **Every live heap block has a byte.** `RtPre` will give it once `LiveMapped` states `0 < b.2`
(the allocators' preconditions then ask for a positive size). -/
def LivePos (σ : RtState) : Prop := ∀ b ∈ σ.live, 0 < b.2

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

/-- A byte unmapped after a call that keeps the mapped memory was unmapped before it. -/
theorem none_of_kept' {d d' : DataMem} (hk : Kept d d') {p : BitVec 64} (h : (d'.get? p).isNone) :
    (d.get? p).isNone := by
  cases hd : d.get? p with
  | none => rfl
  | some v =>
    have := hk p (by rw [hd]; rfl)
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this
    exact absurd this (by decide)

section
variable [Kraken.Labels]

/-- What the runtime could change at the second call is what it could change at the first, or a
block the first freed. -/
theorem rtMem_trans {rt : Runtime} {σ σ1 : RtState} {p wp cell dtpoff : BitVec 64} {T : Nat}
    {sc : Scratches} {f1 : List (BitVec 64 × Nat)} {lines1 : Nat → BitVec 64 × Nat}
    {m m1 : MachineData} (h1 : DispatchRt rt σ σ1 p wp cell dtpoff T sc f1 lines1 m m1)
    (hk : Kept m.dmem m1.dmem) {q : BitVec 64} (h : RtMem σ1 T lines1 m1.dmem q) :
    RtMem σ T sc.lines m.dmem q ∨ InRegions f1 q := by
  rcases h with h | h | ⟨i, hi, h⟩
  · rcases h1.2.2.2.2.2.2 q h with h | h | ⟨r, hr, h⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · rcases List.mem_append.mp hr with hr | hr
      · exact .inr ⟨r, hr, h⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        exact .inl (.inr (.inr ⟨j, List.mem_range.mp hj, h⟩))
  · exact .inl (.inr (.inl (none_of_kept' hk h)))
  · exact h1.2.2.2.2.1 i hi q h

/-- **Two calls that dispatch are one**: from `σ` (with the scratches' lines `sc.lines`) through
`σ1` (`lines1`) to `σ2` (`lines2`), the blocks either call freed freed, given the first call keeps
the mapped memory, the runtime and the pool at `σ` in `m`, the blocks the first frees live, and each
block live throughout but not freed by the second call nonempty or kept live by it (`LivePos`, or a
second call that keeps every block it does not free, as `DispatchRt.of_swap`'s). -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.trans {rt : Runtime}
    {σ σ1 σ2 : RtState} {p wp cell dtpoff : BitVec 64} {T : Nat} {sc : Scratches}
    {f1 f2 : List (BitVec 64 × Nat)} {lines1 lines2 : Nat → BitVec 64 × Nat}
    {m m1 m2 : MachineData} (h1 : DispatchRt rt σ σ1 p wp cell dtpoff T sc f1 lines1 m m1)
    (h2 : DispatchRt rt σ1 σ2 p wp cell dtpoff T { sc with lines := lines1 } f2 lines2 m1 m2)
    (hk : Kept m.dmem m1.dmem) (hrt : RtAt rt σ m.dmem)
    (hready : PoolReady σ T p wp cell dtpoff sc m.dmem) (hf1 : ∀ b ∈ f1, b ∈ σ.live)
    (hpos : ∀ b ∈ σ.live, b ∈ σ1.live → b ∉ f2 → 0 < b.2 ∨ b ∈ σ2.live) :
    DispatchRt rt σ σ2 p wp cell dtpoff T sc (f1 ++ f2) lines2 m m2 := by
  have h1c := h1
  obtain ⟨-, hlive1, -, hpm1, hl1, hn1, ho1⟩ := h1c
  obtain ⟨hrt2, hlive2, hready2, hpm2, hl2, hn2, ho2⟩ := h2
  have hla := hrt.2.1
  have htls := hready.2.2.2
  -- The second call's `RtMem` and freed blocks, at the first's.
  have back : ∀ q, RtMem σ1 T lines1 m1.dmem q ∨ InRegions f2 q →
      RtMem σ T sc.lines m.dmem q ∨ InRegions (f1 ++ f2) q := fun q h ↦ by
    rcases h with h | ⟨r, hr, h⟩
    · rcases rtMem_trans h1 hk h with h | ⟨r, hr, h⟩
      · exact .inl h
      · exact .inr ⟨r, List.mem_append_left _ hr, h⟩
    · exact .inr ⟨r, List.mem_append_right _ hr, h⟩
  refine ⟨hrt2, fun b hb hns hnf ↦ ?_, hready2, fun q hq ↦ hpm1 q (hpm2 q hq),
    fun i hi q hq ↦ back q (hl2 i hi q hq), fun b hb hnb q hq ↦ ?_, fun q hq ↦ ?_⟩
  · -- A live block that no call freed stays live: it is no new line of the first call.
    have hnf1 : b ∉ f1 := fun h ↦ hnf (List.mem_append_left _ h)
    have hb1 := hlive1 b hb hns hnf1
    have hnf2 : b ∉ f2 := fun h ↦ hnf (List.mem_append_right _ h)
    rcases hpos b hb hb1 hnf2 with hp | h2
    swap
    · exact h2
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
    · exact .inr (.inl (none_of_kept' hk h))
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

/-- **More blocks freed**: a call that may hand back `f` may hand back any `f'` containing it. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.mono {rt : Runtime} {σ σ' : RtState}
    {p wp cell dtpoff : BitVec 64} {T : Nat} {sc : Scratches} {f f' : List (BitVec 64 × Nat)}
    {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : DispatchRt rt σ σ' p wp cell dtpoff T sc f lines' m m') (hf : ∀ b ∈ f, b ∈ f')
    (hlive : ∀ b ∈ σ.live, b ∉ sc.blocks T → b ∉ f' → b ∈ σ'.live) :
    DispatchRt rt σ σ' p wp cell dtpoff T sc f' lines' m m' := by
  obtain ⟨hrt, -, hready, hpm, hl, hn, ho⟩ := h
  have hr : ∀ {q}, InRegions f q → InRegions f' q := fun ⟨r, hr, h⟩ ↦ ⟨r, hf r hr, h⟩
  refine ⟨hrt, hlive, hready, hpm, fun i hi q hq ↦ (hl i hi q hq).imp_right hr,
    fun b hb hnb q hq ↦ (hn b hb hnb q hq).imp_right hr, fun q hq ↦ ?_⟩
  rcases ho q hq with h | h | ⟨r, hr', h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases List.mem_append.mp hr' with hr' | hr'
    · exact .inr (.inr ⟨r, List.mem_append_left _ (hf r hr'), h⟩)
    · exact .inr (.inr ⟨r, List.mem_append_right _ hr', h⟩)

omit [Kraken.Labels] in
/-- `q` is `a` plus its offset from `a`. -/
theorem eq_add_off {a q : BitVec 64} : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- **The pool between two dispatches survives** a change of memory that keeps the mapped bytes of
the pool's memory, the 12 bytes of `POOL` that `PoolAt` reads (its word and its `Once` state, not the
padding) and `GLOBAL_PANIC_COUNT`. -/
theorem PoolAt.of_agree {p wp : BitVec 64} {T : Nat} {d d' : DataMem} (h : PoolAt p wp T d)
    (hag : ∀ q, PoolMem p wp T d q ∨ InRange (addrOf poolLabel) 12 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → (d.get? q).isSome → d'.get? q = d.get? q) :
    PoolAt p wp T d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun q hq ↦ by
    have hm := h10 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl (.inr (.inl hq))) hm
  have hpm : ∀ q, PoolMem p wp T d' q ↔ PoolMem p wp T d q := poolMem_congr harr
  have hP : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d (p + BitVec.ofNat 64 o) n v →
      WordAt d' (p + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun i hi ↦ by
    have hm := hw.1 i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hm ⊢
    exact hag _ (.inl (.inl (inRange_add (by unfold poolBytes at *; omega) (by omega)))) hm
  have hS : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, InRange (addrOf poolLabel) 12 (a + BitVec.ofNat 64 i) ∨
      InRange (addrOf globalPanicCountLabel) 8 (a + BitVec.ofNat 64 i)) → WordAt d a n v →
      WordAt d' a n v := fun ha hw ↦ hw.of_agree fun i hi ↦ hag _ (.inr (ha i hi)) (hw.1 i hi)
  refine ⟨hS (fun i hi ↦ .inl (inRange_add (by decide) (by omega))) h1,
    hS (fun i hi ↦ .inl (by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      exact inRange_add (by decide) (by omega))) h2,
    fun i hi ↦ by rw [hag _ (.inl (.inl (inRange_add (by decide) hi))) (h3 i hi)]; exact h3 i hi, h4,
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

/-- **The pool ready for a dispatch survives** a change of memory that keeps the mapped bytes it reads
(`PoolReads`), and the mapped memory, to a runtime that keeps the scratches' live lines live and owns
of their cells and of the pool's memory only what it owned or was unmapped. -/
theorem PoolReady.of_agree {σ σ' : RtState} {T : Nat} {p wp cell dtpoff : BitVec 64} {sc : Scratches}
    {d d' : DataMem} (h : PoolReady σ T p wp cell dtpoff sc d) (hk : Kept d d')
    (hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off d q → (d.get? q).isSome → d'.get? q = d.get? q)
    (hlive : ∀ i < T, 0 < (sc.lines i).2 → lineBlock (sc.lines i) ∈ σ.live →
      lineBlock (sc.lines i) ∈ σ'.live)
    (hown : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → σ'.own q →
      σ.own q ∨ (d.get? q).isNone)
    (hpo : ∀ q, PoolMem p wp T d q → σ'.own q → σ.own q ∨ (d.get? q).isNone) :
    PoolReady σ' T p wp cell dtpoff sc d' := by
  obtain ⟨htopo, hpp, ⟨w0, hw0⟩, htls⟩ := h
  have hso : SameOutside d d' (fun q ↦ d'.get? q ≠ d.get? q) := fun q hq ↦ by
    by_contra h
    exact hq h
  have harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun q hq ↦ by
    have hm := hpp.pool.2.2.2.2.2.2.2.2.2.1 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl (.inl (.inr (.inl hq)))) hm
  have hpown : ∀ q, PoolMem p wp T d q → ¬ σ'.own q := fun q hq ho ↦ by
    rcases hpo q hq ho with h | h
    · exact hpp.own q hq h
    · have := hpp.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
  refine ⟨TopologyAt.of_agree htopo fun i hi ↦
      hag _ (.inl (.inr (.inl (inRange_add (by decide) hi)))) (TopologyAt.mapped htopo i hi),
    PoolPre.of_pool hpp (PoolAt.of_agree hpp.pool fun q hq ↦ hag q (by
      rcases hq with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr (.inr h)))))) harr hpown,
    ⟨w0, hw0.of_agree fun i hi ↦ hag _ (.inl (.inr (.inr (.inr (.inl (inRange_add (by decide) hi))))))
      (hw0.1 i hi)⟩,
    fun i hi ↦ ?_⟩
  obtain ⟨hs, hl, hdj, hno⟩ := htls i hi
  refine ⟨hs.of_sameOutside hk hso fun j hj hm e ↦ e (hag _ (.inr ⟨i, hi,
      inRange_add (by decide) hj⟩) hm), fun hpos ↦ hlive i hi hpos (hl hpos), hdj, fun q hq ho ↦ ?_⟩
  rcases hown i hi q hq ho with h | h
  · exact hno q hq h
  · have := hs.2.2.2.2.2.2.2.2 _ hq
    rw [eq_add_off] at this
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this
    exact absurd this (by decide)

/-- **A call that only reads the pool is a call that dispatches with no new lines**: the runtime at
`σ'` in the new memory, the mapped bytes `PoolReady` reads (`PoolReads`) kept, the mapped memory
kept, the live blocks the same, and the runtime owning only what it owned or was unmapped. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.of_agree {rt : Runtime} {σ σ' : RtState}
    {T : Nat} {p wp cell dtpoff : BitVec 64} {sc : Scratches} {m m' : MachineData}
    (hrt' : RtAt rt σ' m'.dmem) (h : PoolReady σ T p wp cell dtpoff sc m.dmem) (hk : Kept m.dmem m'.dmem)
    (hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off m.dmem q → (m.dmem.get? q).isSome → m'.dmem.get? q = m.dmem.get? q)
    (hlive : σ'.live = σ.live) (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) :
    DispatchRt rt σ σ' p wp cell dtpoff T sc [] sc.lines m m' := by
  have harr : ∀ q, InRange wp (workerBytes * T) q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
    have hm := h.2.1.pool.2.2.2.2.2.2.2.2.2.1 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl (.inl (.inr (.inl hq)))) hm
  refine ⟨hrt', fun b hb _ _ ↦ hlive ▸ hb,
    PoolReady.of_agree h hk hag (fun _ _ _ hb ↦ hlive ▸ hb) (fun _ _ q _ hq ↦ hown q hq)
      (fun q _ hq ↦ hown q hq),
    fun q hq ↦ (poolMem_congr harr q).mp hq,
    fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hnb ↦ absurd (hlive ▸ hb) hnb,
    fun q hq ↦ ?_⟩
  rcases hown q hq with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-- **Writes after a call that dispatches** that keep the mapped memory and miss the runtime's
memory, its GOT slots and the bytes `PoolReady` reads (`PoolReads`) leave the call's `DispatchRt`. -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.keep {rt : Runtime} {σ σ' : RtState}
    {T : Nat} {p wp cell dtpoff : BitVec 64} {sc : Scratches} {f : List (BitVec 64 × Nat)}
    {lines' : Nat → BitVec 64 × Nat} {m m1 m2 : MachineData}
    (h : DispatchRt rt σ σ' p wp cell dtpoff T sc f lines' m m1) (hk : Kept m1.dmem m2.dmem)
    {W : BitVec 64 → Prop} (hw : SameOutside m1.dmem m2.dmem W)
    (hW : ∀ q, W q → ¬ σ'.own q ∧ ¬ PoolReads p wp T cell sc.tbs sc.off m1.dmem q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    DispatchRt rt σ σ' p wp cell dtpoff T sc f lines' m m2 := by
  obtain ⟨hrt, hlive, hready, hpm, hl, hn, ho⟩ := h
  have hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off m1.dmem q →
      (m1.dmem.get? q).isSome → m2.dmem.get? q = m1.dmem.get? q :=
    fun q hq _ ↦ hw q fun h ↦ (hW q h).2 hq
  have harr : ∀ q, InRange wp (workerBytes * T) q → m2.dmem.get? q = m1.dmem.get? q := fun q hq ↦ by
    have hm := hready.2.1.pool.2.2.2.2.2.2.2.2.2.1 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl (.inl (.inr (.inl hq)))) hm
  exact ⟨ProverX64V3Clmul.Runtime.RtAt.of_same hrt hk hw (fun q h ↦ (hW q h).1) hgot, hlive,
    PoolReady.of_agree hready hk hag (fun _ _ _ hb ↦ hb) (fun _ _ _ _ hq ↦ .inl hq) (fun _ _ hq ↦ .inl hq),
    fun q hq ↦ hpm q ((poolMem_congr harr q).mp hq), hl, hn, ho⟩

/-- **A call that swaps live blocks is a call that dispatches** that frees the blocks `old` and keeps
the scratches' lines: the runtime at `σ'` in the new memory, the mapped bytes `PoolReady` reads kept,
the mapped memory kept, the live blocks `old` swapped for `new` (`LiveSwap`), `new`'s bytes not live
before from the runtime's memory, unmapped memory or `old`, the runtime owning only what it owned,
was unmapped or `old`, and no live scratch line and no scratch cell in `old` (a grown `Vec`'s
`do_reserve_and_handle`). -/
theorem _root_.ProverAsm.Statement.Commit.X64.DispatchRt.of_swap {rt : Runtime} {σ σ' : RtState}
    {T : Nat} {p wp cell dtpoff : BitVec 64} {sc : Scratches} {m m' : MachineData}
    {old new : List (BitVec 64 × Nat)}
    (hrt' : RtAt rt σ' m'.dmem) (h : PoolReady σ T p wp cell dtpoff sc m.dmem) (hk : Kept m.dmem m'.dmem)
    (hag : ∀ q, PoolReads p wp T cell sc.tbs sc.off m.dmem q → (m.dmem.get? q).isSome →
      m'.dmem.get? q = m.dmem.get? q)
    (hswap : ProverAsm.Statement.TranscriptTier.LiveSwap σ σ' old new)
    (hnew : ∀ b ∈ new, b ∉ σ.live → ∀ q, InRange b.1 b.2 q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions old q)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions old q)
    (hlines : ∀ i < T, 0 < (sc.lines i).2 → lineBlock (sc.lines i) ∉ old)
    (hcells : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
      ¬ InRegions old q)
    (hpool : ∀ q, PoolMem p wp T m.dmem q → ¬ InRegions old q) :
    DispatchRt rt σ σ' p wp cell dtpoff T sc old sc.lines m m' := by
  have harr : ∀ q, InRange wp (workerBytes * T) q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
    have hm := h.2.1.pool.2.2.2.2.2.2.2.2.2.1 _ hq
    rw [eq_add_off] at hm
    exact hag q (.inl (.inl (.inr (.inl hq)))) hm
  refine ⟨hrt', fun b hb _ hbo ↦ (hswap b).mpr (.inl ⟨hb, hbo⟩),
    PoolReady.of_agree h hk hag (fun i hi hpos hb ↦ (hswap _).mpr (.inl ⟨hb, hlines i hi hpos⟩))
      (fun i hi q hq ho ↦ ?_) (fun q hq ho ↦ (hown q ho).imp_right fun h ↦ h.resolve_right (hpool q hq)),
    fun q hq ↦ (poolMem_congr harr q).mp hq,
    fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hnb q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hown q ho with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h (hcells i hi q hq)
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

end

end

end ProverAsm.Runtime
