module

public import ProverAsm.Contract.Commit.TransformJobs
public import ProverX64V3Clmul.Runtime.Common

/-!
# `hand_over`'s closure: the sink's calls of a claim, in a row

A claim of `hand_over`'s job calls the sink once a block. Between the calls the closure writes only
its own stack; each call leaves memory as its effect up to the sink's `Same`, but for its frame
(`RtFrame` of the sink's stack and of the runtime's memory). `Acc` is what the claim keeps from call
to call, `G` the bytes the calls so far left unstated: the memory `m` is the calls' effects `E` but
for `G` (`SinkRel`); `G` lies in the claim's frame (`RtFrame` of the claim, from `σ0` at its start to
the runtime's state `σ` now) and is apart from the sink's bytes and its heap's blocks; the runtime
went from `σ0` to `σ` as a claim may take it, and the hole is as it was at the claim's start
(`hole`: the closure writes only its stack, data memory, and each call leaves the hole alone).

- `acc_start`: the claim's start; `acc_stack`: the closure's own writes, on its stack; `acc_call`: one
  more call of the sink, from the facts of its return (`SinkPost`);
- `safe_call`: a byte that is not the sink's, the runtime's or its heap's at the claim's start, nor
  on the sink's stack, is kept by a call (`Safe`).

`SinkPost` holds the facts of the sink's return the calls use (each new live block was the runtime's
or unmapped memory, is in the job's heap, and the heap's blocks are its old ones or new), and `SinkSpecR`
the call's writes (only the sink's bytes, the heap's blocks before and after it and its frame):
`SinkSpecR` is `SinkSpec` with them in this form, and `sinkSpecR_of_sinkSpec` gives it from `SinkSpec`.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

/-- **The facts of the sink's return** from the runtime at `σ` and the call's memory `m` to `σ'` and
`m'`: the runtime holds, keeps every live block and owns only what it owned or was unmapped; the
job's heap's blocks are live (`SinkSpec`'s); each new live block was the runtime's or unmapped memory
(`RtStep`'s last clause) and is in the job's heap, and the heap's blocks are its old ones or new. -/
structure SinkPost [Kraken.Labels] (rt : Runtime) (H : DataMem → List (BitVec 64 × Nat))
    (σ σ' : RtState) (m m' : DataMem) : Prop where
  rtAt : RtAt rt σ' m'
  keeps : KeepsLive σ σ'
  own : ∀ p, σ'.own p → σ.own p ∨ (m.get? p).isNone
  heapLive : ∀ b ∈ H m', b ∈ σ'.live
  newMem : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → σ.own p ∨ (m.get? p).isNone
  newHeap : ∀ b ∈ σ'.live, b ∉ σ.live → b ∈ H m'
  heapOld : ∀ b ∈ H m', b ∈ H m ∨ b ∉ σ.live

/-- **`SinkSpec` with the facts of the sink's return** `SinkPost` (each new live block the runtime's
or unmapped memory and in the heap, the heap's blocks old or new) and its writes (memory changed only
on the sink's bytes, the heap's blocks before and after it and its frame) and the hole left alone
(`HoleKept`) besides its own. -/
def SinkSpecR [Host] (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ σ k first xs, SpecOrStop sink.entry
    (fun m ↦ RtPre rt S σ m ∧ reg m .rdi = sink.data ∧ (reg m .rsi).toNat = first ∧
      (reg m .rcx).toNat = xs.length ∧ KsAt m.dmem (reg m .rdx) xs ∧ j.Inv m.dmem ∧ j.Pre first xs m.dmem ∧
      ¬ j.Done m.dmem first ∧ j.Fits k first xs.length m.dmem ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ p, J p → ¬ σ.own p ∧ GotApart p 1) ∧
      (∀ b ∈ H m.dmem, b ∈ σ.live) ∧
      OffStack m S (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (off (reg m .rdx) i)) ∧
      GotApart (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ J (off (reg m .rdx) i)) ∧
      ∀ p, RtMem σ 0 noLines m.dmem p → j.Fresh p)
    (fun m m' ↦ (∃ σ', SinkRel j (RtFrame S σ σ' 0 noLines noLines m) m'.dmem (j.eff first xs m.dmem) ∧
        SinkPost rt H σ σ' m.dmem m'.dmem ∧
        SameOutside m.dmem m'.dmem (fun p ↦ J p ∨ HeapAt H m.dmem p ∨ HeapAt H m'.dmem p ∨
          RtFrame S σ σ' 0 noLines noLines m p)) ∧ Saved m m' ∧ m'.df = false ∧ HoleKept m m')

/-- `SinkSpec` states `SinkPost`'s facts: each new live block's bytes are `RtMem` with no scratch lines,
the runtime's or unmapped memory. -/
theorem sinkSpecR_of_sinkSpec [Host] {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} (h : SinkSpec rt S sink j J H) :
    SinkSpecR rt S sink j J H := fun σ k first xs m hm ↦
  (h σ k first xs m hm).mono fun _ h' ↦ h'.imp_left fun ⟨hpc, hrsp, ⟨σ', hrel, hrt, hkeep, hlive, hown, hnew,
      hold, hnh, hfr⟩, hsv, hdf, hh⟩ ↦
    ⟨hpc, hrsp, ⟨σ', hrel, ⟨hrt, hkeep, hown, hlive, fun b hb hn p hp ↦ (hnew b hb hn p hp).elim .inl
      fun h ↦ h.elim .inr fun ⟨_, hi, _⟩ ↦ absurd hi (Nat.not_lt_zero _), hnh, hold⟩, hfr⟩, hsv, hdf, hh⟩

/-- **What a claim keeps from call to call**, the runtime from `σ0` at its start `m0` (`S` bytes of
stack, the workers' scratches holding `lines`), now at `σ` with memory `m`, the calls' effects `E`,
the bytes `G` unstated. -/
structure Acc [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (lines : Nat → BitVec 64 × Nat) (m0 : MachineData) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (G : BitVec 64 → Prop) (σ : RtState) (m E : DataMem) :
    Prop where
  rel : SinkRel j G m E
  sub : ∀ p, G p → RtFrame S σ0 σ T lines lines m0 p
  offJ : ∀ p, G p → ¬ J p
  offH : ∀ p, G p → ∀ b ∈ H m, ¬ InRange b.1 b.2 p
  kept : Kept m0.dmem m
  rtAt : RtAt rt σ m
  keeps : KeepsLive σ0 σ
  own : ∀ p, σ.own p → σ0.own p ∨ (m0.dmem.get? p).isNone
  newMem : ∀ b ∈ σ.live, b ∉ σ0.live → ∀ p, InRange b.1 b.2 p → σ0.own p ∨ (m0.dmem.get? p).isNone
  heapLive : ∀ b ∈ H m, b ∈ σ.live
  heapOld : ∀ b ∈ H m, b ∈ H m0.dmem ∨ b ∉ σ0.live
  /-- The hole kept since the claim's start (`HoleKept`). -/
  hole : ∀ p, InHole p → (m0.dmem.get? p).isNone → (m.get? p).isNone

/-- A byte the claim may keep across the sink's calls: not the sink's, not the runtime's, data memory
at the claim's start, in none of the heap's blocks then. -/
def Safe (σ0 : RtState) (m0 : MachineData) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (p : BitVec 64) : Prop :=
  ¬ J p ∧ ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ∀ b ∈ H m0.dmem, ¬ InRange b.1 b.2 p

theorem some_none {o : Option UInt8} (h1 : o.isSome = true) (h2 : o.isNone = true) : False := by
  cases o <;> simp at h1 h2

theorem inRange_one {p q : BitVec 64} : InRange p 1 q ↔ q = p := by
  unfold InRange
  constructor
  · intro h
    have : q - p = 0#64 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    rw [← BitVec.sub_add_cancel q p, this, BitVec.zero_add]
  · rintro rfl
    simp

/-- No GOT slot's byte is a byte apart from them. -/
theorem GotApart.ne [Kraken.Labels] {p : BitVec 64} (h : GotApart p 1) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ p :=
  fun l hl i hi he ↦ h l hl i hi (inRange_one.mpr he)

/-- **The runtime's state after writes** that keep mapped memory mapped, to bytes neither the
runtime's nor of its GOT slots. -/
theorem RtAt.frame [Kraken.Labels] {rt : Runtime} {σ : RtState} {m m' : DataMem} {W : BitVec 64 → Prop}
    (h : RtAt rt σ m) (hk : Kept m m') (hs : SameOutside m m' W) (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ p, W p → GotApart p 1) : RtAt rt σ m' :=
  ⟨rt.inv_frame σ m m' h.1 fun p hp ↦ hs p fun hw ↦ hown p hw hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept h.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside h.2.2 hs fun l hl i hi hw ↦
      GotApart.ne (hgot _ hw) l hl i hi rfl⟩

theorem inRange_base {b : BitVec 64} {n : Nat} {p : BitVec 64} (h : InRange b n p) :
    b + BitVec.ofNat 64 (p - b).toNat = p ∧ (p - b).toNat < n :=
  ⟨by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel], h⟩

/-- A byte of a live block is neither the runtime's nor unmapped. -/
theorem live_not_rtMem [Kraken.Labels] {rt : Runtime} {σ : RtState} {d : DataMem} (h : RtAt rt σ d)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬ σ.own p ∧ (d.get? p).isSome := by
  obtain ⟨-, ⟨hown, -, hmap⟩, -⟩ := h
  obtain ⟨e, hi⟩ := inRange_base hp
  exact ⟨e ▸ hown b hb _ hi, e ▸ (hmap b hb).1 _ hi⟩

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)}

/-- **The claim's start**: nothing unstated, the effects the memory itself. -/
theorem acc_start (hrefl : ∀ d, j.Same d d) (hrt : RtAt rt σ0 m0.dmem)
    (hheap : ∀ b ∈ H m0.dmem, b ∈ σ0.live) :
    Acc rt S σ0 T lines m0 j J H (fun _ ↦ False) σ0 m0.dmem m0.dmem where
  rel := ⟨m0.dmem, hrefl _, fun _ _ ↦ rfl⟩
  sub _ h := h.elim
  offJ _ h := h.elim
  offH _ h := h.elim
  kept _ h := h
  rtAt := hrt
  keeps _ h := h
  own _ h := .inl h
  newMem _ hb hn := absurd hb hn
  heapLive := hheap
  heapOld _ h := .inl h
  hole _ _ h := h

/-- A new block's bytes are none of `Safe`'s. -/
theorem Acc.not_safe_new {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt S σ0 T lines m0 j J H G σ m E) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hn : b ∉ σ0.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) (hs : Safe σ0 m0 J H p) : False := by
  rcases h.newMem b hb hn p hp with h1 | h1
  · exact hs.2.1 h1
  · exact some_none hs.2.2.1 h1

/-- `Safe`'s bytes are not the runtime's now. -/
theorem Acc.safe_not_own {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt S σ0 T lines m0 j J H G σ m E) {p : BitVec 64} (hs : Safe σ0 m0 J H p) : ¬ σ.own p :=
  fun ho ↦ by
    rcases h.own p ho with h1 | h1
    · exact hs.2.1 h1
    · exact some_none hs.2.2.1 h1

/-- A heap block's bytes are none of `Safe`'s. -/
theorem Acc.safe_not_heap {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt S σ0 T lines m0 j J H G σ m E) {p : BitVec 64} (hs : Safe σ0 m0 J H p) :
    ∀ b ∈ H m, ¬ InRange b.1 b.2 p := fun b hb hp ↦ by
  rcases h.heapOld b hb with h0 | h0
  · exact hs.2.2.2 b h0 hp
  · exact h.not_safe_new (h.heapLive b hb) h0 hp hs

/-- **The closure's own writes**: a change of the claim's stack alone keeps `Acc`, the stack now
unstated, when the heap reads only the sink's bytes and its blocks. -/
theorem acc_stack {G : BitVec 64 → Prop} {σ : RtState} {m m' E : DataMem}
    (h : Acc rt S σ0 T lines m0 j J H G σ m E) (hHR : HeapReads J H)
    (hss : ∀ p, scratch m0 S p → Safe σ0 m0 J H p) (hsg : ∀ p, scratch m0 S p → GotApart p 1)
    (hs : SameOutside m m' (scratch m0 S))
    (hk : Kept m m') :
    Acc rt S σ0 T lines m0 j J H (fun p ↦ G p ∨ scratch m0 S p) σ m' E ∧ H m' = H m := by
  have hsH : ∀ b ∈ H m, ∀ p, InRange b.1 b.2 p → ¬ scratch m0 S p :=
    fun b hb p hin hsc ↦ h.safe_not_heap (hss p hsc) b hb hin
  have hH : H m' = H m := (hHR m m' fun p hp ↦ (hs p fun hsc ↦ hp.elim ((hss p hsc).1)
    fun ⟨b, hb, hin⟩ ↦ hsH b hb p hin hsc).symm).symm
  obtain ⟨d, hd, ho⟩ := h.rel
  refine ⟨⟨⟨d, hd, fun p hp ↦ ?_⟩, fun p hp ↦ hp.elim (h.sub p) .inl,
    fun p hp ↦ hp.elim (h.offJ p) fun hsc ↦ (hss p hsc).1, fun p hp b hb ↦ ?_,
    fun p hp ↦ hk p (h.kept p hp),
    RtAt.frame h.rtAt hk hs (fun p hsc ↦ h.safe_not_own (hss p hsc)) hsg,
    h.keeps, h.own, h.newMem, by rw [hH]; exact h.heapLive, by rw [hH]; exact h.heapOld,
    fun p hp h0 ↦ ?_⟩, hH⟩
  · rw [hs p fun hsc ↦ hp (.inr hsc), ho p fun hg ↦ hp (.inl hg)]
  · rw [hH] at hb
    exact hp.elim (h.offH p · b hb) fun hsc hin ↦ hsH b hb p hin hsc
  · -- the stack is data memory at the start (`Safe`), so the closure's writes miss the hole
    rw [hs p fun hsc ↦ some_none (hss p hsc).2.2.1 h0]
    exact h.hole p hp h0

omit [Kraken.Labels] in
theorem isNone_of_kept {d d' : DataMem} (hk : Kept d d') {p : BitVec 64} (h : (d'.get? p).isNone) :
    (d.get? p).isNone := by
  cases hd : d.get? p with
  | none => rfl
  | some v =>
    have := hk p (by rw [hd]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **What the runtime could hand out along the claim it could hand out at its start**: the runtime
owns only what it owned or was unmapped then, and the claim keeps mapped memory mapped. -/
theorem Acc.rtMem_back {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt S σ0 T lines m0 j J H G σ m E) {p : BitVec 64} (hp : RtMem σ 0 noLines m p) :
    RtMem σ0 T lines m0.dmem p := by
  rcases hp with ho | hu | ⟨_, hi, _⟩
  · exact (h.own p ho).elim .inl fun h ↦ .inr (.inl h)
  · exact .inr (.inl (isNone_of_kept h.kept hu))
  · exact absurd hi (Nat.not_lt_zero _)

/-- The sink's bytes are neither the runtime's nor unmapped along the claim. -/
theorem Acc.j_ok {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt S σ0 T lines m0 j J H G σ m E) (hJ : ∀ p, J p → ¬ σ0.own p ∧ (m0.dmem.get? p).isSome)
    {p : BitVec 64} (hp : J p) : ¬ σ.own p ∧ (m.get? p).isSome := by
  refine ⟨fun ho ↦ ?_, h.kept p (hJ p hp).2⟩
  rcases h.own p ho with h1 | h1
  · exact (hJ p hp).1 h1
  · exact some_none (hJ p hp).2 h1

/-- **A call of the sink** keeps `Acc`: the bytes unstated are the old ones outside the heap blocks
the call allocated, and the call's frame. -/
theorem acc_call {Out : BitVec 64 → Prop} (hseq : SinkSeq j J H Out) {G : BitVec 64 → Prop}
    {σ σ' : RtState} {mc : MachineData} {m' E : DataMem} {Ss f : Nat} {xs : List K}
    (h : Acc rt S σ0 T lines m0 j J H G σ mc.dmem E) (hp : SinkPost rt H σ σ' mc.dmem m')
    (hpre : j.Pre f xs mc.dmem)
    (hrel : SinkRel j (RtFrame Ss σ σ' 0 noLines noLines mc) m' (j.eff f xs mc.dmem))
    (hk : Kept mc.dmem m') (hstk : ∀ p, scratch mc Ss p → scratch m0 S p ∧ Safe σ0 m0 J H p)
    (hJ : ∀ p, J p → ¬ σ0.own p ∧ (m0.dmem.get? p).isSome)
    (hh : ∀ p, InHole p → (mc.dmem.get? p).isNone → (m'.get? p).isNone) :
    Acc rt S σ0 T lines m0 j J H
      (fun p ↦ (G p ∧ ¬ NewHeap H mc.dmem m' p) ∨ RtFrame Ss σ σ' 0 noLines noLines mc p) σ' m'
      (j.eff f xs E) := by
  have hrm : ∀ p, RtMem σ 0 noLines mc.dmem p → σ0.own p ∨ (m0.dmem.get? p).isNone := by
    rintro p (h1 | h1 | ⟨i, hi, -⟩)
    · exact h.own p h1
    · exact .inr (isNone_of_kept h.kept h1)
    · exact absurd hi (Nat.not_lt_zero _)
  have hlive : ∀ p, RtMem σ 0 noLines mc.dmem p → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p := by
    rintro p (h1 | h1 | ⟨i, hi, -⟩) b hb hin
    · exact (live_not_rtMem h.rtAt hb hin).1 h1
    · exact some_none (live_not_rtMem h.rtAt hb hin).2 h1
    · exact absurd hi (Nat.not_lt_zero _)
  have hnl : ∀ p, ¬ NewLive σ σ' 0 noLines noLines p → ∀ b ∈ σ'.live, b ∉ σ.live →
      ¬ InRange b.1 b.2 p := fun p hn b hb hbn hin ↦
    hn ⟨b, hb, .inl hbn, fun i hi ↦ absurd hi (Nat.not_lt_zero _), hin⟩
  have hFJ : ∀ p, RtFrame Ss σ σ' 0 noLines noLines mc p → ¬ J p := by
    rintro p (hsc | ⟨h1, -⟩) hj
    · exact (hstk p hsc).2.1 hj
    · rcases h1 with h1 | h1 | ⟨i, hi, -⟩
      · exact (h.j_ok hJ hj).1 h1
      · exact some_none (h.j_ok hJ hj).2 h1
      · exact absurd hi (Nat.not_lt_zero _)
  have hFH : ∀ p, RtFrame Ss σ σ' 0 noLines noLines mc p → ∀ b ∈ H m', ¬ InRange b.1 b.2 p := by
    rintro p (hsc | ⟨h1, h2⟩) b hb hin
    · have hs := (hstk p hsc).2
      rcases hp.heapOld b hb with hbm | hbs
      · exact h.safe_not_heap hs b hbm hin
      · rcases hp.newMem b (hp.heapLive b hb) hbs p hin with h3 | h3
        · exact h.safe_not_own hs h3
        · exact some_none (h.kept p hs.2.2.1) h3
    · by_cases hbs : b ∈ σ.live
      · exact hlive p h1 b hbs hin
      · exact hnl p h2 b (hp.heapLive b hb) hbs hin
  refine ⟨hseq.step G _ f xs mc.dmem E m' hpre (fun p hg ↦ ⟨h.offJ p hg, fun ⟨b, hb, hin⟩ ↦ h.offH p hg b hb hin⟩)
    (fun p hf ↦ ⟨hFJ p hf, fun ⟨b, hb, hin⟩ ↦ hFH p hf b hb hin⟩) h.rel hrel,
    ?_, ?_, ?_, fun p hp0 ↦ hk p (h.kept p hp0), hp.rtAt, fun b hb ↦ hp.keeps b (h.keeps b hb), ?_, ?_,
    hp.heapLive, ?_, fun p hp0 h0 ↦ hh p hp0 (h.hole p hp0 h0)⟩
  · -- sub
    rintro p (⟨hg, hnh⟩ | hsc | ⟨h1, h2⟩)
    · rcases h.sub p hg with hsc | ⟨hr, hn⟩
      · exact .inl hsc
      · refine .inr ⟨hr, fun ⟨b, hb, hb0, hbl, hin⟩ ↦ ?_⟩
        by_cases hbs : b ∈ σ.live
        · exact hn ⟨b, hbs, hb0, hbl, hin⟩
        · exact hnh ⟨b, hp.newHeap b hb hbs, fun hbm ↦ hbs (h.heapLive b hbm), hin⟩
    · exact .inl (hstk p hsc).1
    · refine .inr ⟨?_, fun ⟨b, hb, hb0, hbl, hin⟩ ↦ ?_⟩
      · rcases hrm p h1 with h3 | h3
        · exact .inl h3
        · exact .inr (.inl h3)
      · by_cases hbs : b ∈ σ.live
        · exact hlive p h1 b hbs hin
        · exact hnl p h2 b hb hbs hin
  · -- offJ
    rintro p (⟨hg, -⟩ | hf)
    · exact h.offJ p hg
    · exact hFJ p hf
  · -- offH
    rintro p (⟨hg, hnh⟩ | hf) b hb hin
    · by_cases hbm : b ∈ H mc.dmem
      · exact h.offH p hg b hbm hin
      · exact hnh ⟨b, hb, hbm, hin⟩
    · exact hFH p hf b hb hin
  · -- own
    intro p ho
    rcases hp.own p ho with h1 | h1
    · exact h.own p h1
    · exact .inr (isNone_of_kept h.kept h1)
  · -- newMem
    intro b hb hb0 p hin
    by_cases hbs : b ∈ σ.live
    · exact h.newMem b hbs hb0 p hin
    · rcases hp.newMem b hb hbs p hin with h1 | h1
      · exact h.own p h1
      · exact .inr (isNone_of_kept h.kept h1)
  · -- heapOld
    intro b hb
    rcases hp.heapOld b hb with hbm | hbs
    · exact h.heapOld b hbm
    · exact .inr fun hb0 ↦ hbs (h.keeps b hb0)

/-- **A `Safe` byte off the sink's stack is kept by its call**, which writes only the sink's bytes, the
heap's blocks and its frame. -/
theorem safe_call {G : BitVec 64 → Prop} {σ σ' : RtState} {mc : MachineData} {m' E : DataMem} {Ss : Nat}
    (h : Acc rt S σ0 T lines m0 j J H G σ mc.dmem E) (hp : SinkPost rt H σ σ' mc.dmem m')
    (hfr : SameOutside mc.dmem m' fun p ↦ J p ∨ HeapAt H mc.dmem p ∨ HeapAt H m' p ∨
      RtFrame Ss σ σ' 0 noLines noLines mc p)
    {p : BitVec 64} (hs : Safe σ0 m0 J H p) (hns : ¬ scratch mc Ss p) : m'.get? p = mc.dmem.get? p := by
  refine hfr p fun hw ↦ ?_
  rcases hw with hj | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩ | hf
  · exact hs.1 hj
  · exact h.safe_not_heap hs b hb hin
  · rcases hp.heapOld b hb with hbm | hbs
    · exact h.safe_not_heap hs b hbm hin
    · rcases hp.newMem b (hp.heapLive b hb) hbs p hin with h3 | h3
      · exact h.safe_not_own hs h3
      · exact some_none (h.kept p hs.2.2.1) h3
  · rcases hf with hsc | ⟨h1 | h1 | ⟨i, hi, -⟩, -⟩
    · exact hns hsc
    · exact h.safe_not_own hs h1
    · exact some_none (h.kept p hs.2.2.1) h1
    · exact absurd hi (Nat.not_lt_zero _)

end

end

end ProverX64V3Clmul.Ntt.HandOver
