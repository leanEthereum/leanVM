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
went from `σ0` to `σ` as a claim may take it.

- `acc_start`: the claim's start; `acc_stack`: the closure's own writes, on its stack; `acc_call`: one
  more call of the sink, from the facts of its return (`SinkPost`); `acc_rt`: a call into the runtime
  that regrows a worker's scratch lines (the workers' lines `lines` at the claim's start, `lines'` now);
- `Acc.tls_rest`: the workers' threads at the claim's end, for `TlsScratch`;
- `safe_call`: a byte that is not the sink's, the runtime's or its heap's at the claim's start, nor
  on the sink's stack, is kept by a call (`Safe`).

`SinkPost` holds the facts of the sink's return the calls use (each new live block was the runtime's
or unmapped memory, is in the job's heap, the heap's blocks are its old ones or new, none dropped, and the threads are
the same), and `SinkSpecR`
the call's writes (only the sink's bytes, the heap's blocks before and after it and its frame):
`SinkSpecR` is `SinkSpec` with them in this form, and `sinkSpecR_of_sinkSpec` gives it from `SinkSpec`.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

/-- The runtime's state at a runtime call's return. -/
theorem rtPost_rtAt [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {m m' : MachineData} (h : RtPost rt S σ σ' G m m') : RtAt rt σ' m'.dmem :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩

/-- A runtime call keeps the threads. -/
theorem rtPost_threads [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {m m' : MachineData} (h : RtPost rt S σ σ' G m m') : SameThreads σ σ' :=
  h.2.2.2.2.2.2

/-- **The facts of the sink's return** from the runtime at `σ` and the call's memory `m` to `σ'` and
`m'`: the runtime holds, keeps every live block and owns only what it owned or was unmapped; the
job's heap's blocks are live (`SinkSpec`'s); each new live block was the runtime's or unmapped memory
(`RtStep`'s clause) and is in the job's heap, and the heap's blocks are its old ones or new; the threads are the
same. -/
structure SinkPost [Kraken.Labels] (rt : Runtime) (H : DataMem → List (BitVec 64 × Nat))
    (σ σ' : RtState) (m m' : DataMem) : Prop where
  rtAt : RtAt rt σ' m'
  keeps : KeepsLive σ σ'
  own : ∀ p, σ'.own p → σ.own p ∨ (m.get? p).isNone
  heapLive : ∀ b ∈ H m', b ∈ σ'.live
  newMem : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → σ.own p ∨ (m.get? p).isNone
  newHeap : ∀ b ∈ σ'.live, b ∉ σ.live → b ∈ H m'
  heapOld : ∀ b ∈ H m', b ∈ H m ∨ b ∉ σ.live
  heapMono : ∀ b ∈ H m, b ∈ H m'
  threads : SameThreads σ σ'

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
      RowsOffHeap H m xs ∧ (∀ p, RtMem σ 0 noLines m.dmem p → j.Fresh p) ∧ HeapOffStack S H m)
    (fun m m' ↦ (∃ σ', SinkRel j (RtFrame S σ σ' 0 noLines noLines m) m'.dmem (j.eff first xs m.dmem) ∧
        SinkPost rt H σ σ' m.dmem m'.dmem ∧
        SameOutside m.dmem m'.dmem (fun p ↦ J p ∨ HeapAt H m.dmem p ∨ HeapAt H m'.dmem p ∨
          RtFrame S σ σ' 0 noLines noLines m p)) ∧
      SavedOff (RtMem σ 0 noLines m.dmem) m m' ∧ m'.df = false ∧ HoleKept m m')

/-- `SinkSpec` states `SinkPost`'s facts: each new live block's bytes are `RtMem` with no scratch lines,
the runtime's or unmapped memory. -/
theorem sinkSpecR_of_sinkSpec [Host] {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} (h : SinkSpec rt S sink j J H) :
    SinkSpecR rt S sink j J H := fun σ k first xs m hm ↦
  (h σ k first xs m hm).mono fun _ h' ↦ h'.imp_left fun ⟨hpc, hrsp, ⟨σ', hrel, hrt, hkeep, hlive, hown, hnew,
      hold, hmono, hnh, hfr, hth⟩, hsv, hdf, hh⟩ ↦
    ⟨hpc, hrsp, ⟨σ', hrel, ⟨hrt, hkeep, hown, hlive, fun b hb hn p hp ↦ (hnew b hb hn p hp).elim .inl
      fun h ↦ h.elim .inr fun ⟨_, hi, _⟩ ↦ absurd hi (Nat.not_lt_zero _), hnh,
      fun b hb ↦ (hold b hb).imp_right fun h ↦ h.resolve_right fun ⟨_, hi, _⟩ ↦ absurd hi (Nat.not_lt_zero _),
      hmono, hth⟩, hfr⟩, hsv, hdf, hh⟩

/-- **What a claim keeps from call to call**, the runtime from `σ0` at its start `m0` (`Stk` the
bytes of its stack it and the sink may write, the workers' scratches holding `lines` then and `lines'`
now), now at `σ` with memory `m`, the calls' effects `E`, the bytes `G` unstated: `Stk`'s, or memory
the runtime could change at the start (`RtMem`) outside the blocks handed out since and still live
(`NewLive`, the lines `lines'` now among them). The runtime went from `σ0` to `σ` as `RtStep` has it:
every live block but the old lines kept, the lines now live, owned and new memory the runtime's,
unmapped or an old line at the start; the heap's blocks the start's, new, or an old line the claim
freed (and the sink's allocator handed out again); each block new since the start in the heap or a line
now, and the start's heap kept (`LiveInHeap` at the claim's return); no byte of the hole unmapped at the
start mapped (`HoleKept` at the claim's return); the threads the start's. -/
structure Acc [Kraken.Labels] (rt : Runtime) (Stk : BitVec 64 → Prop) (σ0 : RtState) (T : Nat)
    (lines lines' : Nat → BitVec 64 × Nat) (m0 : MachineData) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (G : BitVec 64 → Prop) (σ : RtState) (m E : DataMem) :
    Prop where
  rel : SinkRel j G m E
  sub : ∀ p, G p → Stk p ∨ (RtMem σ0 T lines m0.dmem p ∧ ¬ NewLive σ0 σ T lines lines' p)
  offJ : ∀ p, G p → ¬ J p
  offH : ∀ p, G p → ∀ b ∈ H m, ¬ InRange b.1 b.2 p
  kept : KeptOff (RtMem σ0 T lines m0.dmem) m0.dmem m
  rtAt : RtAt rt σ m
  keeps : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (lines i)) → b ∈ σ.live
  linesLive : ∀ i < T, 0 < (lines' i).2 → lineBlock (lines' i) ∈ σ.live
  linesNew : ∀ i < T, lineBlock (lines' i) ∈ σ0.live → lineBlock (lines' i) = lineBlock (lines i)
  own : ∀ p, σ.own p → RtMem σ0 T lines m0.dmem p
  newMem : ∀ b ∈ σ.live, b ∉ σ0.live → ∀ p, InRange b.1 b.2 p → RtMem σ0 T lines m0.dmem p
  heapLive : ∀ b ∈ H m, b ∈ σ.live
  heapOld : ∀ b ∈ H m, b ∈ H m0.dmem ∨ b ∉ σ0.live ∨
    ∃ i < T, b = lineBlock (lines i) ∧ ∀ k < T, b ≠ lineBlock (lines' k)
  pos0 : ∀ b ∈ σ0.live, 0 < b.2
  newInH : ∀ b ∈ σ.live, b ∉ σ0.live → b ∈ H m ∨ ∃ i < T, b = lineBlock (lines' i)
  heapMono : ∀ b ∈ H m0.dmem, b ∈ H m
  hole : ∀ p, InHole p → (m0.dmem.get? p).isNone → (m.get? p).isNone
  threads : SameThreads σ0 σ

/-- A byte the claim may keep across the sink's calls: not the sink's, not the runtime's, data memory
at the claim's start, in none of the heap's blocks and none of the workers' lines (`lines`) then. -/
def Safe (σ0 : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (m0 : MachineData) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (p : BitVec 64) : Prop :=
  ¬ J p ∧ ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ (∀ b ∈ H m0.dmem, ¬ InRange b.1 b.2 p) ∧
    ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p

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
variable [Kraken.Labels] {rt : Runtime} {Stk : BitVec 64 → Prop} {σ0 : RtState} {T : Nat}
  {lines lines' : Nat → BitVec 64 × Nat} {m0 : MachineData} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)}

/-- **The claim's start**: nothing unstated, the effects the memory itself. -/
theorem acc_start (hrefl : ∀ d, j.Same d d) (hrt : RtAt rt σ0 m0.dmem)
    (hheap : ∀ b ∈ H m0.dmem, b ∈ σ0.live) (hlines : ∀ i < T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ0.live) :
    Acc rt Stk σ0 T lines lines m0 j J H (fun _ ↦ False) σ0 m0.dmem m0.dmem where
  rel := ⟨m0.dmem, hrefl _, fun _ _ ↦ rfl⟩
  sub _ h := h.elim
  offJ _ h := h.elim
  offH _ h := h.elim
  kept _ _ h := h
  rtAt := hrt
  keeps _ h _ := h
  linesLive := hlines
  linesNew _ _ _ := rfl
  own _ h := .inl h
  newMem _ hb hn := absurd hb hn
  heapLive := hheap
  heapOld _ h := .inl h
  pos0 b hb := (hrt.2.1.2.2 b hb).2.2.2.2.1
  newInH _ hb hn := absurd hb hn
  heapMono _ h := h
  hole _ _ h := h
  threads := ⟨rfl, rfl⟩

omit [Kraken.Labels] in
/-- `RtMem` at the start is none of `Safe`'s. -/
theorem Safe.not_rtMem {p : BitVec 64} (hs : Safe σ0 T lines m0 J H p) : ¬ RtMem σ0 T lines m0.dmem p := by
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact hs.2.1 h1
  · exact some_none hs.2.2.1 h1
  · exact hs.2.2.2.2 i hi h1

/-- A new block's bytes are none of `Safe`'s. -/
theorem Acc.not_safe_new {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ m E) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hn : b ∉ σ0.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) (hs : Safe σ0 T lines m0 J H p) : False :=
  hs.not_rtMem (h.newMem b hb hn p hp)

/-- `Safe`'s bytes are not the runtime's now. -/
theorem Acc.safe_not_own {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ m E) {p : BitVec 64} (hs : Safe σ0 T lines m0 J H p) :
    ¬ σ.own p :=
  fun ho ↦ hs.not_rtMem (h.own p ho)

/-- A heap block's bytes are none of `Safe`'s. -/
theorem Acc.safe_not_heap {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ m E) {p : BitVec 64} (hs : Safe σ0 T lines m0 J H p) :
    ∀ b ∈ H m, ¬ InRange b.1 b.2 p := fun b hb hp ↦ by
  rcases h.heapOld b hb with h0 | h0 | ⟨i, hi, rfl, -⟩
  · exact hs.2.2.2.1 b h0 hp
  · exact h.not_safe_new (h.heapLive b hb) h0 hp hs
  · exact hs.2.2.2.2 i hi hp

/-- **The closure's own writes**: a change of the claim's stack alone keeps `Acc`, the stack now
unstated, when the heap reads only the sink's bytes and its blocks. -/
theorem acc_stack {G : BitVec 64 → Prop} {σ : RtState} {m m' E : DataMem}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ m E) (hHR : HeapReads J H)
    (hss : ∀ p, Stk p → Safe σ0 T lines m0 J H p) (hsg : ∀ p, Stk p → GotApart p 1)
    (hs : SameOutside m m' Stk)
    (hk : Kept m m') :
    Acc rt Stk σ0 T lines lines' m0 j J H (fun p ↦ G p ∨ Stk p) σ m' E ∧ H m' = H m := by
  have hsH : ∀ b ∈ H m, ∀ p, InRange b.1 b.2 p → ¬ Stk p :=
    fun b hb p hin hsc ↦ h.safe_not_heap (hss p hsc) b hb hin
  have hH : H m' = H m := (hHR m m' fun p hp ↦ (hs p fun hsc ↦ hp.elim ((hss p hsc).1)
    fun ⟨b, hb, hin⟩ ↦ hsH b hb p hin hsc).symm).symm
  obtain ⟨d, hd, ho⟩ := h.rel
  refine ⟨⟨⟨d, hd, fun p hp ↦ ?_⟩, fun p hp ↦ hp.elim (h.sub p) .inl,
    fun p hp ↦ hp.elim (h.offJ p) fun hsc ↦ (hss p hsc).1, fun p hp b hb ↦ ?_,
    fun p hn hp ↦ hk p (h.kept p hn hp),
    RtAt.frame h.rtAt hk hs (fun p hsc ↦ h.safe_not_own (hss p hsc)) hsg,
    h.keeps, h.linesLive, h.linesNew, h.own, h.newMem, by rw [hH]; exact h.heapLive,
    by rw [hH]; exact h.heapOld, h.pos0, fun b hb hn ↦ by rw [hH]; exact h.newInH b hb hn,
    fun b hb ↦ by rw [hH]; exact h.heapMono b hb, fun p hh hn ↦ ?_, h.threads⟩, hH⟩
  · rw [hs p fun hsc ↦ hp (.inr hsc), ho p fun hg ↦ hp (.inl hg)]
  · rw [hH] at hb
    exact hp.elim (h.offH p · b hb) fun hsc hin ↦ hsH b hb p hin hsc
  · by_cases hsc : Stk p
    · exact (some_none (hss p hsc).2.2.1 hn).elim
    · rw [hs p hsc]
      exact h.hole p hh hn

omit [Kraken.Labels] in
/-- What is unmapped along the claim is memory the runtime could change at its start. -/
theorem rtMem_of_none {d d' : DataMem} (hk : KeptOff (RtMem σ0 T lines d) d d') {p : BitVec 64}
    (h : (d'.get? p).isNone) : RtMem σ0 T lines d p := by
  by_contra hn
  refine some_none (hk p hn ?_) h
  cases hd : d.get? p with
  | none => exact absurd (.inr (.inl (by rw [hd]; rfl))) hn
  | some _ => rfl

/-- **What the runtime could hand out along the claim it could hand out at its start**: the runtime
owns only what it owned, what was unmapped or an old line then, and the claim keeps all other
mapped memory mapped. -/
theorem Acc.rtMem_back {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ m E) {p : BitVec 64} (hp : RtMem σ 0 noLines m p) :
    RtMem σ0 T lines m0.dmem p := by
  rcases hp with ho | hu | ⟨_, hi, _⟩
  · exact h.own p ho
  · exact rtMem_of_none h.kept hu
  · exact absurd hi (Nat.not_lt_zero _)

/-- The sink's bytes are neither the runtime's nor unmapped along the claim. -/
theorem Acc.j_ok {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ m E)
    (hJ : ∀ p, J p → ¬ RtMem σ0 T lines m0.dmem p)
    {p : BitVec 64} (hp : J p) : ¬ σ.own p ∧ (m.get? p).isSome := by
  refine ⟨fun ho ↦ hJ p hp (h.own p ho), h.kept p (hJ p hp) ?_⟩
  cases hg : m0.dmem.get? p with
  | none => exact absurd (.inr (.inl (by rw [hg]; rfl))) (hJ p hp)
  | some _ => rfl

/-- **The workers' threads at the claim's end** (`TlsScratch`'s last three clauses): worker `i`'s block is the one it had
at the start, its thread's words are data memory, none of the runtime's and in no `SCRATCH` cell, and no live block holds
a byte of its cell or of its words. -/
theorem Acc.tls_rest {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ m E) {tbs : Nat → BitVec 64} {off : Nat}
    (ht : TlsScratch σ0 T tbs off lines m0.dmem) {i : Nat} (hi : i < T) :
    σ.tls i = tbs i ∧
      (∀ p, ThreadWord tbs i p → (m.get? p).isSome ∧ ¬ σ.own p ∧
        ∀ j < T, ¬ InRange (scratchCell (tbs j) off) scratchCellBytes p) ∧
      ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p ∨ ThreadWord tbs i p →
        ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p := by
  obtain ⟨hat, -, -, hc, htb, hw, hv⟩ := ht i hi
  have hnr : ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p ∨ ThreadWord tbs i p →
      ¬ RtMem σ0 T lines m0.dmem p := by
    rintro p hp (h1 | h1 | ⟨k, hk, h1⟩)
    · exact hp.elim (fun hp ↦ (hc p hp).1 h1) fun hp ↦ (hw p hp).2.1 h1
    · refine some_none (hp.elim (fun hp ↦ ?_) fun hp ↦ (hw p hp).1) h1
      obtain ⟨e, hi'⟩ := inRange_base hp
      rw [← e]
      exact hat.2.2.2.2.2.2.2.2.1 _ hi'
    · have hpos : 0 < (lines k).2 := by
        rcases Nat.eq_zero_or_pos (lines k).2 with h0 | h0
        · exfalso; unfold InRange lineBlock at h1; simp [h0] at h1
        · exact h0
      exact hv p hp _ ((ht k hk).2.1 hpos) h1
  refine ⟨by rw [h.threads.1]; exact htb, fun p hp ↦ ⟨h.kept p (hnr p (.inr hp)) (hw p hp).1, fun ho ↦ hnr p (.inr hp) (h.own p ho),
    (hw p hp).2.2⟩, fun p hp b hb hin ↦ ?_⟩
  by_cases hb0 : b ∈ σ0.live
  · exact hv p hp b hb0 hin
  · exact hnr p hp (h.newMem b hb hb0 p hin)

/-- **A call of the sink** keeps `Acc`: the bytes unstated are the old ones outside the heap blocks
the call allocated, and the call's frame. -/
theorem acc_call {Out : BitVec 64 → Prop} (hseq : SinkSeq j J H Out) {G : BitVec 64 → Prop}
    {σ σ' : RtState} {mc : MachineData} {m' E : DataMem} {Ss f : Nat} {xs : List K}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ mc.dmem E) (hp : SinkPost rt H σ σ' mc.dmem m')
    (hpre : j.Pre f xs mc.dmem)
    (hrel : SinkRel j (RtFrame Ss σ σ' 0 noLines noLines mc) m' (j.eff f xs mc.dmem))
    (hk : KeptOff (RtMem σ 0 noLines mc.dmem) mc.dmem m') (hstk : ∀ p, scratch mc Ss p → Stk p ∧ Safe σ0 T lines m0 J H p)
    (hJ : ∀ p, J p → ¬ RtMem σ0 T lines m0.dmem p)
    (hhole : ∀ p, InHole p → (mc.dmem.get? p).isNone → (m'.get? p).isNone) :
    Acc rt Stk σ0 T lines lines' m0 j J H
      (fun p ↦ (G p ∧ ¬ NewHeap H mc.dmem m' p) ∨ RtFrame Ss σ σ' 0 noLines noLines mc p) σ' m'
      (j.eff f xs E) := by
  have hrm : ∀ p, RtMem σ 0 noLines mc.dmem p → RtMem σ0 T lines m0.dmem p := fun p hp' ↦ h.rtMem_back hp'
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
        · exact some_none (h.kept p hs.not_rtMem hs.2.2.1) h3
    · by_cases hbs : b ∈ σ.live
      · exact hlive p h1 b hbs hin
      · exact hnl p h2 b (hp.heapLive b hb) hbs hin
  refine ⟨hseq.step G _ f xs mc.dmem E m' hpre (fun p hg ↦ ⟨h.offJ p hg, fun ⟨b, hb, hin⟩ ↦ h.offH p hg b hb hin⟩)
    (fun p hf ↦ ⟨hFJ p hf, fun ⟨b, hb, hin⟩ ↦ hFH p hf b hb hin⟩) h.rel hrel,
    ?_, ?_, ?_, fun p hn hp0 ↦ hk p (fun hr ↦ hn (hrm p hr)) (h.kept p hn hp0), hp.rtAt, fun b hb hne ↦ hp.keeps b (h.keeps b hb hne),
    fun i hi hpos ↦ hp.keeps _ (h.linesLive i hi hpos), h.linesNew, ?_, ?_, hp.heapLive, ?_, h.pos0, ?_,
    fun b hb ↦ hp.heapMono b (h.heapMono b hb), fun p hh hn ↦ hhole p hh (h.hole p hh hn),
    ⟨hp.threads.1.trans h.threads.1, hp.threads.2.trans h.threads.2⟩⟩
  · -- sub
    rintro p (⟨hg, hnh⟩ | hsc | ⟨h1, h2⟩)
    · rcases h.sub p hg with hsc | ⟨hr, hn⟩
      · exact .inl hsc
      · refine .inr ⟨hr, fun ⟨b, hb, hb0, hbl, hin⟩ ↦ ?_⟩
        by_cases hbs : b ∈ σ.live
        · exact hn ⟨b, hbs, hb0, hbl, hin⟩
        · exact hnh ⟨b, hp.newHeap b hb hbs, fun hbm ↦ hbs (h.heapLive b hbm), hin⟩
    · exact .inl (hstk p hsc).1
    · refine .inr ⟨hrm p h1, fun ⟨b, hb, hb0, hbl, hin⟩ ↦ ?_⟩
      by_cases hbs : b ∈ σ.live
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
    · exact rtMem_of_none h.kept h1
  · -- newMem
    intro b hb hb0 p hin
    by_cases hbs : b ∈ σ.live
    · exact h.newMem b hbs hb0 p hin
    · rcases hp.newMem b hb hbs p hin with h1 | h1
      · exact h.own p h1
      · exact rtMem_of_none h.kept h1
  · -- heapOld
    intro b hb
    rcases hp.heapOld b hb with hbm | hbs
    · exact h.heapOld b hbm
    · by_cases hb0 : b ∈ σ0.live
      · by_cases hl : ∀ i < T, b ≠ lineBlock (lines i)
        · exact absurd (h.keeps b hb0 hl) hbs
        · obtain ⟨i, hi, he⟩ : ∃ i < T, b = lineBlock (lines i) :=
            Classical.byContradiction fun hn ↦ hl fun i hi he ↦ hn ⟨i, hi, he⟩
          refine .inr (.inr ⟨i, hi, he, fun k hk hk' ↦ hbs ?_⟩)
          have hpos : 0 < (lines' k).2 := by
            have := h.pos0 b hb0
            rw [hk'] at this
            unfold lineBlock lineBytes at this
            exact Nat.pos_of_mul_pos_left this
          rw [hk']
          exact h.linesLive k hk hpos
      · exact .inr (.inl hb0)
  · -- newInH: a block new since the claim's start was new at the call, kept in the heap, or the call's
    intro b hb hb0
    by_cases hbs : b ∈ σ.live
    · exact (h.newInH b hbs hb0).imp_left (hp.heapMono b)
    · exact .inl (hp.newHeap b hb hbs)

/-- **A call into the runtime that regrows worker `w`'s scratch lines** (`do_reserve_and_handle` on the
cell's `RawVecInner`), from `σ` and memory `m` to `σ'` and `m'`, the lines `lines'` now `lines''` (worker
`w`'s a new block, every other worker's as it was), keeps `Acc`, the call's writes `W` now unstated: every
block live after it the new line or one live before it but the old line, every one live before it but
the old line still live, the lines live, the new line fresh and none of the heap's blocks (nor is the old
one), its bytes and what the runtime owns after it the runtime's, unmapped or old lines at the claim's
start, `W` on `Stk` or the memory the runtime could change then outside the blocks handed out since. -/
theorem acc_rt {G W : BitVec 64 → Prop} {σ σ' : RtState} {m m' E : DataMem} {lines'' : Nat → BitVec 64 × Nat}
    {w : Nat} (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ m E) (hwT : w < T)
    (hrt : RtAt rt σ' m') (hk : KeptOff (RtMem σ0 T lines m0.dmem) m m') (hs : SameOutside m m' W) (hH : H m' = H m)
    (hW : ∀ p, W p → Stk p ∨ (RtMem σ0 T lines m0.dmem p ∧ ¬ NewLive σ0 σ' T lines lines'' p))
    (hWJ : ∀ p, W p → ¬ J p) (hWH : ∀ p, W p → ∀ b ∈ H m, ¬ InRange b.1 b.2 p)
    (hlines : ∀ k, k ≠ w → lines'' k = lines' k)
    (hlive : ∀ b ∈ σ'.live, b = lineBlock (lines'' w) ∨ (b ∈ σ.live ∧ b ≠ lineBlock (lines' w)))
    (hkeep : ∀ b ∈ σ.live, b ≠ lineBlock (lines' w) → b ∈ σ'.live)
    (hll : ∀ k < T, 0 < (lines'' k).2 → lineBlock (lines'' k) ∈ σ'.live)
    (hfresh : lineBlock (lines'' w) ∉ σ.live)
    (hnew0 : lineBlock (lines'' w) ∈ σ0.live → lineBlock (lines'' w) = lineBlock (lines w))
    (hnewl : ∀ p, InRange (lineBlock (lines'' w)).1 (lineBlock (lines'' w)).2 p → RtMem σ0 T lines m0.dmem p)
    (hown : ∀ p, σ'.own p → σ.own p ∨ (m.get? p).isNone ∨
      InRange (lineBlock (lines' w)).1 (lineBlock (lines' w)).2 p)
    (hHl : ∀ b ∈ H m, b ≠ lineBlock (lines' w))
    (hhole : ∀ p, InHole p → (m.get? p).isNone → (m'.get? p).isNone) (hth : SameThreads σ σ') :
    Acc rt Stk σ0 T lines lines'' m0 j J H (fun p ↦ G p ∨ W p) σ' m' E := by
  obtain ⟨d, hd, ho⟩ := h.rel
  -- The old line's bytes, and its block's, were the runtime's memory at the claim's start.
  have hold : ∀ p, InRange (lineBlock (lines' w)).1 (lineBlock (lines' w)).2 p → RtMem σ0 T lines m0.dmem p := by
    intro p hp
    have hpos : 0 < (lines' w).2 := by
      rcases Nat.eq_zero_or_pos (lines' w).2 with h0 | h0
      · exfalso; unfold InRange lineBlock at hp; simp [h0] at hp
      · exact h0
    by_cases h0 : lineBlock (lines' w) ∈ σ0.live
    · rw [h.linesNew w hwT h0] at hp
      exact .inr (.inr ⟨w, hwT, hp⟩)
    · exact h.newMem _ (h.linesLive w hwT hpos) h0 p hp
  refine ⟨⟨d, hd, fun p hp ↦ ?_⟩, ?_, ?_, ?_, fun p hn hp ↦ hk p hn (h.kept p hn hp), hrt, ?_, hll, ?_, ?_, ?_, ?_, ?_,
    h.pos0, ?_, fun b hb ↦ by rw [hH]; exact h.heapMono b hb, fun p hh hn ↦ hhole p hh (h.hole p hh hn),
    ⟨hth.1.trans h.threads.1, hth.2.trans h.threads.2⟩⟩
  · rw [hs p fun hw ↦ hp (.inr hw), ho p fun hg ↦ hp (.inl hg)]
  · -- sub
    rintro p (hg | hw)
    · rcases h.sub p hg with hst | ⟨hr, hn⟩
      · exact .inl hst
      · refine .inr ⟨hr, fun ⟨b, hb', hb0, hbl, hin⟩ ↦ ?_⟩
        rcases hlive b hb' with he | ⟨hbσ, hne⟩
        · exact hbl w hwT he
        · refine hn ⟨b, hbσ, hb0, fun k hk he ↦ ?_, hin⟩
          by_cases hkw : k = w
          · subst hkw; exact hne he
          · exact hbl k hk (by rw [hlines k hkw]; exact he)
    · exact hW p hw
  · rintro p (hg | hw)
    · exact h.offJ p hg
    · exact hWJ p hw
  · rintro p (hg | hw) b hb
    · rw [hH] at hb; exact h.offH p hg b hb
    · rw [hH] at hb; exact hWH p hw b hb
  · -- keeps
    intro b hb hne
    refine hkeep b (h.keeps b hb hne) fun he ↦ ?_
    have := h.linesNew w hwT (he ▸ hb)
    exact hne w hwT (he.trans this)
  · -- linesNew
    intro k hk h0
    by_cases hkw : k = w
    · subst hkw; exact hnew0 h0
    · rw [hlines k hkw] at h0 ⊢; exact h.linesNew k hk h0
  · -- own
    intro p ho'
    rcases hown p ho' with h1 | h1 | h1
    · exact h.own p h1
    · exact rtMem_of_none h.kept h1
    · exact hold p h1
  · -- newMem
    intro b hb hb0 p hin
    rcases hlive b hb with he | ⟨hbσ, -⟩
    · subst he; exact hnewl p hin
    · exact h.newMem b hbσ hb0 p hin
  · -- heapLive
    intro b hb
    rw [hH] at hb
    exact hkeep b (h.heapLive b hb) (hHl b hb)
  · -- heapOld
    intro b hb
    rw [hH] at hb
    rcases h.heapOld b hb with h1 | h1 | ⟨i, hi, he, hne⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · refine .inr (.inr ⟨i, hi, he, fun k hk he' ↦ ?_⟩)
      by_cases hkw : k = w
      · subst hkw; exact hfresh (he' ▸ h.heapLive b hb)
      · exact hne k hk (by rw [← hlines k hkw]; exact he')
  · -- newInH: the new line, or a block of `σ` other than the old line
    intro b hb hb0
    rcases hlive b hb with he | ⟨hbσ, hne⟩
    · exact .inr ⟨w, hwT, he⟩
    · rw [hH]
      refine (h.newInH b hbσ hb0).imp_right fun ⟨i, hi, he⟩ ↦ ⟨i, hi, ?_⟩
      have hiw : i ≠ w := fun hiw ↦ hne (hiw ▸ he)
      rw [hlines i hiw]
      exact he

/-- **A `Safe` byte off the sink's stack is kept by its call**, which writes only the sink's bytes, the
heap's blocks and its frame. -/
theorem safe_call {G : BitVec 64 → Prop} {σ σ' : RtState} {mc : MachineData} {m' E : DataMem} {Ss : Nat}
    (h : Acc rt Stk σ0 T lines lines' m0 j J H G σ mc.dmem E) (hp : SinkPost rt H σ σ' mc.dmem m')
    (hfr : SameOutside mc.dmem m' fun p ↦ J p ∨ HeapAt H mc.dmem p ∨ HeapAt H m' p ∨
      RtFrame Ss σ σ' 0 noLines noLines mc p)
    {p : BitVec 64} (hs : Safe σ0 T lines m0 J H p) (hns : ¬ scratch mc Ss p) : m'.get? p = mc.dmem.get? p := by
  refine hfr p fun hw ↦ ?_
  rcases hw with hj | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩ | hf
  · exact hs.1 hj
  · exact h.safe_not_heap hs b hb hin
  · rcases hp.heapOld b hb with hbm | hbs
    · exact h.safe_not_heap hs b hbm hin
    · rcases hp.newMem b (hp.heapLive b hb) hbs p hin with h3 | h3
      · exact h.safe_not_own hs h3
      · exact some_none (h.kept p hs.not_rtMem hs.2.2.1) h3
  · rcases hf with hsc | ⟨h1 | h1 | ⟨i, hi, -⟩, -⟩
    · exact hns hsc
    · exact h.safe_not_own hs h1
    · exact some_none (h.kept p hs.not_rtMem hs.2.2.1) h1
    · exact absurd hi (Nat.not_lt_zero _)

end

end

end ProverX64V3Clmul.Ntt.HandOver
