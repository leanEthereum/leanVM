module

public import ProverX64V3Clmul.Trace.Append.Tasks
public import ProverX64V3Clmul.Trace.Append.Leaves
public meta import ProverX64V3Clmul.Trace.Append.Leaves
public meta import ProverX64V3Clmul.Trace.Append.Tasks

/-!
# `Rows::append`'s chunks, in `RowSet::append` (x86-64)

After the tasks (`Tasks.lean`), a table's dispatch resizes the table's chunks to `end.div_ceil(2^14)`
(`chunksOf`), each new chunk `Vec::with_capacity(CHUNK)`: `malloc(cb)`, `cb` the chunk's bytes
(`2^14` rows), its `Vec` `{2^14, ptr, 0}` written in the chunks' buffer. The `MUL`, `SET`, `DEREF`
and `JUMP` tables' dispatches run the same code (`Tab`, `Seg.lean`); in the `SET` table's labels,
from `.LBB507_222` (the segment `Tab.seg`): `end`'s chunk count, then

- more chunks than the table has (`.LBB507_224`, directive 17): `do_reserve_and_handle` if the buffer
  is short (`.LBB507_299`, the segment `Tab.rsv`, its contract `ReserveSpecFor`), then the
  allocation loop (`.LBB507_225`, 26: a call of `malloc` through R14, the chunk's `Vec` written, the
  length stored after the last), to the copy of the chunk pointers (`.LBB507_230`, 55);
- as many (`.LBB507_228`): the length stored again, to 55, or with no chunk to the job
  (`.LBB507_254`, 203);
- fewer (`.LBB507_235`, 79, dropping chunks): ruled out, the table's chunks being `start`'s
  (`chunks ≤ chunksOf end`).

A failed allocation reaches `raw_vec::handle_error` (`.LBB507_691`, the segment `Tab.fail`), a stop.

A step's walk is the `SET` table's, its leaves (`sym_leaves`) adapted to the table `T` (`rszL T`,
...): the header's place `Tab.H` in the aliases and in RDI, a chunk's bytes `Tab.cb`, the labels out
of the segment. `Tab.RszOk T` claims the walks; each table's walk module proves it.

What the phase keeps (`RsRt`): the runtime's state; the frame and the stack below it (`low`), the
chunks' `Vec`'s header in the `RowSet` (`hdr`) and the bytes `K` (as at the dispatch's entry) data
memory that the runtime does not own and that no live block holds. Every live block of the start
`σ0` but the chunks' buffer stays live with its bytes (`AState.fixed`).

**`resize_spec`**: from `.LBB507_222` (`RStart`), under `MallocSpec` and `do_reserve_and_handle`'s
contract (`ReserveSpecFor coreReserveSym 24 8 true`), the machine reaches the copy of the chunks'
pointers with `end`'s chunks allocated (`ADone`), the job with none (`RZero`), or a stop. Its
hypotheses are about the start (`RCtx`): the places (`RHyp`), the frame's words and the table
(`RFacts`) and the table's chunks in memory (`RInit`); the caller derives them from the tasks' loop
(`TEnd`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
variable {T : Tab}

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The walks -/

/-- The cuts: after the reserve, the allocation loop, the copy, the drop (ruled out), the job. -/
def cutsR : List Nat := [17, 26, 55, 79, 203]

/-- The resize's entry: region 0 the frame, region 1 the chunks' `Vec`'s header (capacity, pointer,
length; the `RowSet` at the frame's word at 80, `- H`), region 2 `malloc`'s GOT slot. -/
def rszS (H : Nat) : SState := initRo [2] [176, 24, 8] [(.rsp, .ptr 0 8)] [(gotLabel "malloc", 2)] []
  [(.load 0 88 8, 1, -(H : Int))]

/-- `.LBB507_224`: as `rszS`, RBX the `RowSet`. -/
def rsz72S (H : Nat) : SState := initRo [2] [176, 24, 8] [(.rsp, .ptr 0 8)] [(gotLabel "malloc", 2)] []
  [(.reg .rbx, 1, -(H : Int))]

/-- The allocation loop's head: the frame, R14 `malloc`. -/
def malS : SState := init [176] [(.rsp, .ptr 0 8), (.r14, .label "malloc")]

/-- After `malloc`: region 1 the chunk's `Vec` (RBX `+ 16`), region 2 the chunks' length. -/
def malPostS (H : Nat) : SState := init [176, 24, 8] [(.rsp, .ptr 0 8), (.r14, .label "malloc")] [] []
  [(.reg .rbx, 1, 16), (.load 0 88 8, 2, -((H + 16 : Nat) : Int))]

/-- The frame alone. -/
def frS : SState := init [176] [(.rsp, .ptr 0 8)]

/-- After `do_reserve_and_handle`: region 1 the chunks' `Vec`'s header (RBX the `RowSet`). -/
def rsvPostS (H : Nat) : SState := init [176, 24] [(.rsp, .ptr 0 8)] [] [] [(.reg .rbx, 1, -(H : Int))]

set_option Elab.async false

sym_leaves rszB := run setRsz (jumpTable setRsz) cutsR 0 (rszS setTab.H)
sym_leaves r72B := run setRsz (jumpTable setRsz) cutsR 17 (rsz72S setTab.H)
sym_leaves malB := run setRsz (jumpTable setRsz) cutsR 26 malS
sym_leaves malPostB := run setRsz (jumpTable setRsz) cutsR 30 (malPostS setTab.H)
sym_leaves rsvB := run setRsv (jumpTable setRsv) [] 0 frS
sym_leaves rsvPostB := run setRsv (jumpTable setRsv) [] 7 (rsvPostS setTab.H)
sym_leaves failB := run b850 (jumpTable b850) [] 0 frS

/-- The `RowSet`'s chunks' `Vec`, the reserve's first argument: the frame's word at 80, `+ H`. -/
def hbSym (H : Nat) : Sym := .bin .add .W64 (.load 0 88 8) (.lit H)

/-- The entry's leaves for `T`: the drop, the job, the copy, the reserve, the allocation's setup. -/
noncomputable def rszL (T : Tab) : List Leaf :=
  let al := (rszS T.H).aliases
  [rszB.L0.withAl al, rszB.L1.withAl al, rszB.L2.withAl al,
    ((rszB.L3.withAl al).withReg .rdi (hbSym T.H)).withStop (.out T.lRsv),
    (rszB.L4.withAl al).withReg .rdi (hbSym T.H)]

/-- The allocation's setup's leaf for `T`. -/
noncomputable def r72L (T : Tab) : List Leaf := [r72B.L0.withAl (rsz72S T.H).aliases]

/-- The allocation's call for `T`: `malloc(cb)`. -/
noncomputable def malL (T : Tab) : List Leaf := [malB.L0.withReg .rdi (.lit T.cb)]

/-- After `malloc` for `T`: its failure, the next chunk, the copy, the job. -/
noncomputable def malPostL (T : Tab) : List Leaf :=
  let al := (malPostS T.H).aliases
  [(malPostB.L0.withAl al).withStop (.out T.lFail), malPostB.L1.withAl al, malPostB.L2.withAl al,
    malPostB.L3.withAl al]

/-- After the reserve for `T`: back to the allocation's setup. -/
noncomputable def rsvPostL (T : Tab) : List Leaf :=
  [(rsvPostB.L0.withAl (rsvPostS T.H).aliases).withStop (.out T.lAlloc)]

/-- A chunk's allocation failing, for `T`: `handle_error(4, cb)`. -/
noncomputable def failL (T : Tab) : List Leaf := [failB.L0.withReg .rsi (.lit T.cb)]

/-- **`T`'s walks of the resize**, the leaves the `SET` table's adapted to `T`; the labels out of
the segment where they are; a chunk's bytes a word. -/
structure Tab.RszOk (T : Tab) : Prop where
  rsz : run T.seg (jumpTable T.seg) cutsR 0 (rszS T.H) = some (rszL T)
  r72 : run T.seg (jumpTable T.seg) cutsR 17 (rsz72S T.H) = some (r72L T)
  mal : run T.seg (jumpTable T.seg) cutsR 26 malS = some (malL T)
  malPost : run T.seg (jumpTable T.seg) cutsR 30 (malPostS T.H) = some (malPostL T)
  rsv : run T.rsv (jumpTable T.rsv) [] 0 frS = some rsvB
  rsvPost : run T.rsv (jumpTable T.rsv) [] 7 (rsvPostS T.H) = some (rsvPostL T)
  fail : run T.fail (jumpTable T.fail) [] 0 frS = some (failL T)
  lRsv : T.rsv[0]? = some (.label T.lRsv)
  lAlloc : T.seg[17]? = some (.label T.lAlloc)
  lFail : T.fail[0]? = some (.label T.lFail)
  cb64 : T.cb < 2 ^ 64
  H64 : T.H + 24 < 2 ^ 64

public section

/-! ## What the phase keeps -/

/-- `q` is in a live heap block. -/
def InLive (σ : RtState) (q : BitVec 64) : Prop := ∃ b ∈ σ.live, InRange b.1 b.2 q

/-- The table's chunks' `Vec`'s header at `hb` (in the `RowSet`, at the table's `Tab.H`): capacity,
pointer, length. -/
def hdr (hb : BitVec 64) : BitVec 64 → Prop := InRange hb 24

/-- Chunk `c`'s `Vec` in the chunks' buffer at `p`. -/
def centry (p : BitVec 64) (c : Nat) : BitVec 64 := p + BitVec.ofNat 64 (24 * c)

/-- The chunks `end` rows fill: `end.div_ceil(2^14)`. -/
def chunksOf (E : Nat) : Nat := (E + 16383) / 16384

/-- A live block's bytes are not the runtime's. -/
theorem InLive.not_own {σ : RtState} {d : DataMem} (hl : LiveApart σ d) {q : BitVec 64}
    (h : InLive σ q) : ¬ σ.own q := by
  obtain ⟨b, hb, hin⟩ := h
  exact not_own_of_live hl hb hin

/-- A live block's bytes are data memory. -/
theorem InLive.mapped {σ : RtState} {d : DataMem} (hl : LiveApart σ d) {q : BitVec 64}
    (h : InLive σ q) : (d.get? q).isSome := by
  obtain ⟨b, hb, hin⟩ := h
  rw [addr_of_sub b.1 q]
  exact (hl.2.2 b hb).1 _ hin

variable [Kraken.Labels]

/-- **What the resize keeps**, the runtime at `σ`: the runtime's state; the frame and the stack
below it (`low`) and the chunks' header data memory that the runtime does not own and no live block
holds; the bytes `K` as at the dispatch's entry `m0`, data memory, not the runtime's and in no live
block; `m0`'s data memory kept. -/
structure RsRt (rt : Runtime) (S : Nat) (m0 : MachineData) (F : BitVec 64) (K : BitVec 64 → Prop)
    (hb : BitVec 64) (σ : RtState) (d : DataMem) : Prop where
  rt : RtAt rt σ d
  lowOk : ∀ q, low F S q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  hdrOk : ∀ q, hdr hb q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  keep : ∀ q, K q → d.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  kept : Kept m0.dmem d

/-- The resize's facts about its places, none of them memory: the frame's place, the runtime's GOT
slots apart from the frame, the stack and the header, the header apart from the frame, the bytes
`K` apart from both. -/
structure RHyp (S : Nat) (F : BitVec 64) (K : BitVec 64 → Prop) (hb : BitVec 64) : Prop where
  frame : FrameFit S F
  got : GotApart (F - BitVec.ofNat 64 (S + 8)) (S + 184)
  gotHdr : GotApart hb 24
  hdrNw : NoWrap hb 24
  hdrLow : ∀ q, hdr hb q → ¬ low F S q
  keepLow : ∀ q, K q → ¬ low F S q
  keepHdr : ∀ q, K q → ¬ hdr hb q

/-- **What the resize keeps survives** a change of memory outside the frame and the stack, the
header and the live blocks that keeps data memory mapped. -/
theorem RsRt.of_agree {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ : RtState} {d d' : DataMem}
    (hr : RsRt rt S m0 F K hb σ d) (hy : RHyp S F K hb) (hk : Kept d d')
    (hag : ∀ q, ¬ low F S q → ¬ hdr hb q → ¬ InLive σ q → d'.get? q = d.get? q) :
    RsRt rt S m0 F K hb σ d' := by
  obtain ⟨⟨hinv, hla, hgs⟩, hlow, hhdr, hkeep, hkept⟩ := hr
  have hown : ∀ q, σ.own q → d'.get? q = d.get? q := fun q hq ↦
    hag q (fun h ↦ (hlow q h).2.1 hq) (fun h ↦ (hhdr q h).2.1 hq) fun h ↦ h.not_own hla hq
  refine ⟨⟨rt.inv_frame σ d d' hinv hown, ⟨hla.1, hla.2.1, fun b hb ↦ ?_⟩, ⟨fun l hl ↦ ?_, hgs.2⟩⟩,
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ hk q (hkept q hq)⟩
  · obtain ⟨h1, h2, h3⟩ := hla.2.2 b hb
    exact ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3⟩
  · obtain ⟨hw, hnw, hno⟩ := hgs.1 l hl
    refine ⟨hw.of_agree fun i hi ↦ hag _ (hy.got l hl i hi) (hy.gotHdr l hl i hi) ?_, hnw, hno⟩
    rintro ⟨b, hb, hin⟩
    exact hgs.2.1 b hb l hl i hi hin
  · obtain ⟨h1, h2, h3⟩ := hlow q hq
    exact ⟨hk q h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hhdr q hq
    exact ⟨hk q h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hkeep q hq
    exact ⟨(hag q (hy.keepLow q hq) (hy.keepHdr q hq) h4).trans h1, h2, h3, h4⟩

/-- **A call's runtime precondition**, RSP at the return slot `F - 8`. -/
theorem RsRt.rtPre {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ : RtState} {m : MachineData}
    (hr : RsRt rt S m0 F K hb σ m.dmem) (hy : RHyp S F K hb) (hrsp : rspOf m = F - 8#64) :
    RtPre rt S σ m := by
  have hF := hy.frame
  have hfb := hF.fb
  have hlo := hF.lo
  have hsl : ∀ q, scratchRet m S q → low F S q := fun q hq ↦ by
    unfold scratchRet at hq
    rw [hrsp] at hq
    exact hF.stack_low hq
  refine ⟨⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; have := hF.hi; omega, fun i hi ↦ ?_⟩,
    hr.rt.1, hr.rt.2.1, fun q hq ↦ (hr.lowOk q (hsl q hq)).2.1, hr.rt.2.2,
    fun l hl i hi hin ↦ hy.got l hl i hi (hsl _ hin)⟩
  rw [hrsp]
  exact (hr.lowOk _ (hF.stack_low (inRange_off0 hi (by have := F.isLt; omega)))).1

/-- What an allocation hands out: bytes that were the runtime's or unmapped, so none of them the
frame's, the header's, `K`'s or a live block's. -/
theorem RsRt.not_handed {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ : RtState} {d : DataMem}
    (hr : RsRt rt S m0 F K hb σ d) {q : BitVec 64}
    (h : σ.own q ∨ (d.get? q).isNone) :
    ¬ low F S q ∧ ¬ hdr hb q ∧ ¬ K q ∧ ¬ InLive σ q := by
  have hn : ∀ {q : BitVec 64}, (d.get? q).isSome → ¬ σ.own q → ¬ (σ.own q ∨ (d.get? q).isNone) :=
    fun hs ho h ↦ h.elim ho (isSome_not_isNone hs)
  refine ⟨fun hl ↦ hn (hr.lowOk q hl).1 (hr.lowOk q hl).2.1 h,
    fun hh ↦ hn (hr.hdrOk q hh).1 (hr.hdrOk q hh).2.1 h, fun hk ↦ ?_, fun hl ↦ ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hr.keep q hk
    exact hn (by rw [h1]; exact h2) h3 h
  · exact hn (hl.mapped hr.rt.2.1) (hl.not_own hr.rt.2.1) h

/-- **After `malloc`** of `n` bytes at the return slot `F - 8`, which returned `p`: what the resize
keeps, at the runtime's new state; the live blocks' bytes, the frame's and the header's as they were;
the live blocks still live; a block handed out live, and none of the frame's, header's, `K`'s or
an old live block's bytes. -/
theorem RsRt.malloc {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ σ' : RtState} {m m' : MachineData} {p : BitVec 64}
    {n : Nat} {al : BitVec 64 → Prop} (hr : RsRt rt S m0 F K hb σ m.dmem) (hy : RHyp S F K hb)
    (hrsp : rspOf m = F - 8#64) (ha : Allocated rt S σ σ' m m' p n al) :
    RsRt rt S m0 F K hb σ' m'.dmem ∧
      (∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ low F S q → m'.dmem.get? q = m.dmem.get? q) ∧
      (∀ q, InRange (F - 8#64) 176 q → m'.dmem.get? q = m.dmem.get? q) ∧
      (∀ q, hdr hb q → m'.dmem.get? q = m.dmem.get? q) ∧
      (∀ b ∈ σ.live, b ∈ σ'.live) ∧
      (p ≠ 0 → (p, n) ∈ σ'.live ∧ ∀ i < n, ¬ low F S (p + BitVec.ofNat 64 i) ∧
        ¬ hdr hb (p + BitVec.ofNat 64 i) ∧ ¬ K (p + BitVec.ofNat 64 i) ∧
        ¬ InLive σ (p + BitVec.ofNat 64 i)) := by
  obtain ⟨⟨hsv, hinv', hla', hso, hown', hgs'⟩, hcase⟩ := ha
  have hF := hy.frame
  have hscr : ∀ q, scratch m S q → low F S q := fun q hq ↦
    hF.stack_low (by unfold scratch at hq; rw [hrsp] at hq; unfold InRange at hq ⊢; omega)
  -- A byte of data memory that is neither the runtime's nor on the stack is kept.
  have hkeep : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ low F S q →
      m'.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 ↦
    hso q fun h ↦ by
      rcases h with h | h | h | h
      · exact h1 h
      · exact h3 (hscr q h)
      · exact h
      · exact isSome_not_isNone h2 h
  have hown : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ σ'.own q := fun q h1 h2 h ↦ by
    rcases hown' q h with h | h | h
    · exact h2 h
    · exact isSome_not_isNone h1 h
    · exact h
  -- The live blocks of `σ'`: `σ`'s, and a block handed out.
  have hlive : ∀ q, InLive σ' q → InLive σ q ∨ σ.own q ∨ (m.dmem.get? q).isNone := by
    rintro q ⟨b, hb, hin⟩
    rcases hcase with ⟨-, e⟩ | ⟨-, ⟨-, -, hh⟩, -, e⟩
    · rw [e] at hb
      exact .inl ⟨b, hb, hin⟩
    · rw [e] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [addr_of_sub p q]
        rcases (hh _ hin).1 with h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact h.elim
      · exact .inl ⟨b, hb, hin⟩
  have hnl : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ InLive σ q → ¬ InLive σ' q :=
    fun q h1 h2 h3 h ↦ by
      rcases hlive q h with h | h | h
      · exact h3 h
      · exact h2 h
      · exact isSome_not_isNone h1 h
  have hsub : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ by
    rcases hcase with ⟨-, e⟩ | ⟨-, -, -, e⟩ <;> rw [e]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  refine ⟨⟨⟨hinv', hla', hgs'⟩, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ hsv.2 q (hr.kept q hq)⟩, hkeep, fun q hq ↦ ?_, fun q hq ↦ ?_, hsub, fun hp ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hr.lowOk q hq
    exact ⟨hsv.2 q h1, hown q h1 h2, hnl q h1 h2 h3⟩
  · obtain ⟨h1, h2, h3⟩ := hr.hdrOk q hq
    exact ⟨hsv.2 q h1, hown q h1 h2, hnl q h1 h2 h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hr.keep q hq
    have hm : (m.dmem.get? q).isSome := by rw [h1]; exact h2
    exact ⟨(hkeep q h3 hm (hy.keepLow q hq)).trans h1, h2, hown q hm h3, hnl q hm h3 h4⟩
  · have hl := hF.low_of_frame hq
    obtain ⟨h1, h2, -⟩ := hr.lowOk q hl
    refine hso q fun h ↦ ?_
    rcases h with h | h | h | h
    · exact h2 h
    · unfold scratch at h
      rw [hrsp] at h
      have := hF.stack_toNat
      have := hF.fb
      have := hF.hi
      have := hF.lo
      rw [inRange_iff (by omega)] at hq
      rw [inRange_iff (by omega)] at h
      omega
    · exact h
    · exact isSome_not_isNone h1 h
  · obtain ⟨h1, h2, -⟩ := hr.hdrOk q hq
    exact hkeep q h2 h1 (hy.hdrLow q hq)
  · rcases hcase with ⟨e, -⟩ | ⟨-, ⟨-, -, hh⟩, -, e⟩
    · exact absurd e hp
    · refine ⟨by rw [e]; exact List.mem_cons_self, fun i hi ↦ ?_⟩
      rcases (hh i hi).1 with h | h | h
      · exact hr.not_handed (.inl h)
      · exact hr.not_handed (.inr h)
      · exact h.elim

end

/-! ## A failed allocation -/

public section
variable [Host]

/-- `raw_vec::handle_error`'s block (`.LBB507_691`) reaches the stop, RSP the frame's. -/
theorem fail_stop {T : Tab} (hT : T.RszOk) {k : Nat} (hp : Placed T.fail k) {F : BitVec 64}
    {st : MachineState} (hpc : st.pc = Kraken.label! T.lFail) (hrsp : reg st.data .rsp = F)
    (hmap : Mapped st.data.dmem (F - 8#64) 176) (hnw : NoWrap (F - 8#64) 176) :
    Eventually (step1 Host.exe) AtStop st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + 4)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k + 0) := hpc.trans (hp.label hT.lFail)
  refine walk_then hp hT.fail hwf.toWFRo ⟨rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro st' ⟨-, -, hpc', -⟩
  exact .done _ ⟨_, by simp [stopEntries], hpc'⟩

end

/-! ## The allocation loop -/

/-- What the resize is about: the frame `F`, the `RowSet` `sf`, the table's chunks' `Vec`'s header
`hb` in it, a chunk's bytes `cb`, the word at `F + 8` (`IN_TASK`'s TLS address, which the loop keeps
in R12), `end` `E`, the table's `c0` chunks at `cp0`, and the start: the runtime at `σ0`, memory
`d0`, the chunks' `Vec` `hc0`. -/
structure RCtx where
  F : BitVec 64
  sf : BitVec 64
  hb : BitVec 64
  cb : Nat
  tls : BitVec 64
  E : Nat
  c0 : Nat
  cp0 : Nat → BitVec 64
  σ0 : RtState
  d0 : DataMem
  hc0 : VecHdr

/-- The start's words: `end`, the `RowSet` and the TLS word in the frame; the table's chunks no
more than `end`'s; the header and a chunk's bytes the table `T`'s. -/
structure RFacts (T : Tab) (X : RCtx) : Prop where
  wend : WordAt X.d0 (slot X.F 16) 8 X.E
  wsf : WordAt X.d0 (slot X.F 80) 8 X.sf.toNat
  wtls : WordAt X.d0 (slot X.F 8) 8 X.tls.toNat
  c0le : X.c0 ≤ chunksOf X.E
  hbT : X.hb = X.sf + BitVec.ofNat 64 T.H
  cbT : X.cb = T.cb

/-- The `RowSet` from the header's word at `o`, as a walk's alias gives it. -/
theorem sf_of_hb {sf hb : BitVec 64} {H : Nat} (h : hb = sf + BitVec.ofNat 64 H) (o : Nat) :
    hb + BitVec.ofNat 64 o + BitVec.ofInt 64 (-((H + o : Nat) : Int)) = sf := by
  subst h
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.ofNat_add, BitVec.add_assoc sf,
    ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

/-- The `RowSet` from the header, as a walk's alias gives it. -/
theorem sf_of_hb0 {sf hb : BitVec 64} {H : Nat} (h : hb = sf + BitVec.ofNat 64 H) :
    hb + BitVec.ofInt 64 (-(H : Int)) = sf := by
  subst h
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

section
variable [Kraken.Labels]

/-- **The resize's state**, the runtime at `σ`, the chunks' `Vec` `hc`, `j` chunks of pointers `cp`,
the header's length `len`, in memory `d`: what the resize keeps; the frame from `F` as at the start; the
header; room for `end`'s chunks; the buffer live; the chunks below `j`, the new ones (from `c0`)
`{2^14, cp c, 0}`, each a live block of `cb` bytes; every block live at the start but the
buffer still live, apart from the buffer, with its bytes. -/
structure AState (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (j len : Nat) (d : DataMem) : Prop where
  rs : RsRt rt S m0 X.F K X.hb σ d
  frame : ∀ q, InRange X.F 168 q → d.get? q = X.d0.get? q
  vec : RawVecAt d (X.hb) hc
  len : WordAt d (X.hb + 16#64) 8 len
  capC : chunksOf X.E ≤ hc.cap.toNat
  jle : j ≤ chunksOf X.E
  cap63 : 24 * hc.cap.toNat < 2 ^ 63
  live : BlocksLive σ d (hc.block 24)
  old : ∀ c < X.c0, cp c = X.cp0 c
  ptrs : ∀ c < j, WordAt d (centry hc.ptr c + 8#64) 8 (cp c).toNat
  fresh : ∀ c, X.c0 ≤ c → c < j →
    WordAt d (centry hc.ptr c) 8 16384 ∧ WordAt d (centry hc.ptr c + 16#64) 8 0
  chunks : ∀ c < j, (cp c, X.cb) ∈ σ.live
  fixed : ∀ q, InLive X.σ0 q → ¬ InRegions (X.hc0.block 24) q →
    InLive σ q ∧ ¬ InRegions (hc.block 24) q ∧ d.get? q = X.d0.get? q

end

section
variable [Host]

/-- The allocation loop's head (`.LBB507_225`), `j` chunks: RBX past chunk `j`'s capacity, R13 `j`,
R15 the chunks to go, R14 `malloc`, RBP the buffer, R12 the TLS word. -/
def MLoop (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 26) ∧ X.c0 ≤ j ∧ j < chunksOf X.E ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp j X.c0 st.data.dmem ∧ reg st.data .rsp = X.F ∧ st.data.df = false ∧
    reg st.data .rbx = centry hc.ptr j + 16#64 ∧
    reg st.data .r13 = BitVec.ofNat 64 j ∧ reg st.data .r15 = BitVec.ofNat 64 (chunksOf X.E - j) ∧
    reg st.data .r14 = (Kraken.label! "malloc").toBitVec ∧ reg st.data .rbp = hc.ptr ∧
    reg st.data .r12 = X.tls

/-- The chunks allocated, at the copy of their pointers (`.LBB507_230`): `end`'s chunks, the
header's length theirs; RBP the buffer, R13 the chunks, R12 the TLS word. -/
def ADone (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 55) ∧ 0 < chunksOf X.E ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧ reg st.data .rbp = hc.ptr ∧
    reg st.data .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg st.data .r12 = X.tls

end

/-! ### The state's lemmas -/

theorem centry_toNat {p : BitVec 64} {c N : Nat} (hc : c < N) (hw : NoWrap p (24 * N)) :
    (centry p c).toNat = p.toNat + 24 * c := by
  unfold NoWrap at hw
  unfold centry
  rw [toNat_add_ofNat _ _ (by omega)]

/-- A byte of chunk `c`'s `Vec`, below the capacity, is in the buffer. -/
theorem centry_inBlock {h : VecHdr} {c o : Nat} (hc : c < h.cap.toNat) (ho : o < 24)
    (hcap : 24 * h.cap.toNat < 2 ^ 63) :
    InRegions (h.block 24) (centry h.ptr c + BitVec.ofNat 64 o) := by
  have h0 : h.cap ≠ 0 := fun e ↦ by rw [e] at hc; simp at hc
  refine ⟨(h.ptr, 24 * h.cap.toNat), by simp only [VecHdr.block, h0, ↓reduceIte, List.mem_singleton], ?_⟩
  unfold centry InRange
  rw [add_ofNat_add_ofNat, toNat_add_ofNat_sub _ (by omega)]
  omega

/-- Two chunks' `Vec`s share no byte. -/
theorem centry_apart {p : BitVec 64} {c j N o : Nat} (hcj : c ≠ j) (hc : c < N) (hj : j < N)
    (ho : o < 24) (hw : NoWrap p (24 * N)) :
    ¬ InRange (centry p j) 24 (centry p c + BitVec.ofNat 64 o) := by
  unfold NoWrap at hw
  have e1 := centry_toNat hj hw
  have e2 : (centry p c + BitVec.ofNat 64 o).toNat = p.toNat + 24 * c + o := by
    unfold centry
    rw [add_ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega), Nat.add_assoc]
  rw [inRange_iff (by omega), e1, e2]
  omega

/-- The buffer's region, of a live `Vec`. -/
theorem buf_live {σ : RtState} {d : DataMem} {h : VecHdr} (hb : BlocksLive σ d (h.block 24))
    (h0 : h.cap ≠ 0) :
    (h.ptr, 24 * h.cap.toNat) ∈ σ.live ∧ Mapped d h.ptr (24 * h.cap.toNat) ∧
      NoWrap h.ptr (24 * h.cap.toNat) :=
  hb _ (by simp only [VecHdr.block, h0, ↓reduceIte, List.mem_singleton])

theorem cap_ne {h : VecHdr} {c : Nat} (hc : c < h.cap.toNat) : h.cap ≠ 0 := fun e ↦ by
  rw [e] at hc; simp at hc

/-- A buffer's byte is a live block's. -/
theorem inLive_of_block {σ : RtState} {d : DataMem} {h : VecHdr} {n : Nat}
    (hb : BlocksLive σ d (h.block n)) {q : BitVec 64} (hq : InRegions (h.block n) q) : InLive σ q := by
  obtain ⟨b, hb', hin⟩ := hq
  exact ⟨b, (hb b hb').1, hin⟩

theorem slot_inRange {F : BitVec 64} {o i : Nat} (h : o + i < 168) (hF : F.toNat + 176 ≤ 2 ^ 64) :
    InRange F 168 (slot F o + BitVec.ofNat 64 i) := by
  unfold slot
  rw [add_ofNat_add_ofNat]
  exact inRange_off0 h (by have := hF; omega)

theorem frame_of_inRange {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : InRange F 168 q) :
    InRange (F - 8#64) 176 q := by
  have := hF.fb
  have := hF.hi
  have := hF.lo
  rw [inRange_iff (by omega)] at h ⊢
  omega

section
variable [Kraken.Labels]

/-- A frame word of the start, in the state. -/
theorem AState.word {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {d : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len d) (hF : FrameFit S X.F) {o v : Nat} (ho : o + 8 ≤ 168)
    (hw : WordAt X.d0 (slot X.F o) 8 v) : WordAt d (slot X.F o) 8 v :=
  hw.of_agree fun i hi ↦ hs.frame _ (slot_inRange (by omega) hF.hi)

/-- **The state survives** a change of memory below the frame (the return slot, the stack) that
keeps data memory mapped. -/
theorem AState.of_low {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {m m' : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len m) (hy : RHyp S X.F K X.hb) (hk : Kept m m')
    (hag : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → m'.get? q = m.get? q) :
    AState rt S m0 K X σ hc cp j len m' := by
  have hnl : ∀ q, InLive σ q → m'.get? q = m.get? q := fun q h ↦
    hag q (.inl fun hl ↦ (hs.rs.lowOk q hl).2.2 h)
  have hh : ∀ q, hdr X.hb q → m'.get? q = m.get? q := fun q h ↦ hag q (.inl (hy.hdrLow q h))
  have hhw : ∀ {a v}, (∀ i < 8, hdr X.hb (a + BitVec.ofNat 64 i)) → WordAt m a 8 v →
      WordAt m' a 8 v := fun ha hw ↦ hw.of_agree fun i hi ↦ hh _ (ha i hi)
  have hbw : ∀ {a v}, (∀ i < 8, InRegions (hc.block 24) (a + BitVec.ofNat 64 i)) →
      WordAt m a 8 v → WordAt m' a 8 v := fun ha hw ↦
    hw.of_agree fun i hi ↦ hnl _ (inLive_of_block hs.live (ha i hi))
  have hcap := hs.cap63
  have hcC := hs.capC
  have hjl := hs.jle
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have e72 : X.hb + 8#64 = X.hb + BitVec.ofNat 64 8 := rfl
  refine ⟨hs.rs.of_agree hy hk fun q h1 _ _ ↦ hag q (.inl h1),
    fun q hq ↦ (hag q (.inr hq)).trans (hs.frame q hq),
    ⟨hhw (fun i hi ↦ by simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)) hs.vec.1,
      hhw (fun i hi ↦ by rw [e72]; exact hHd (by omega)) hs.vec.2⟩,
    hhw (fun i hi ↦ by rw [e80]; exact hHd (by omega)) hs.len, hs.capC, hs.jle, hs.cap63,
    fun b hb ↦ ⟨(hs.live b hb).1, fun i hi ↦ hk _ ((hs.live b hb).2.1 i hi), (hs.live b hb).2.2⟩,
    hs.old, fun c hcj ↦ hbw (fun i hi ↦ ?_) (hs.ptrs c hcj),
    fun c h0 hcj ↦ ⟨hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).1, hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).2⟩,
    hs.chunks, fun q h1 h2 ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [← add_ofNat_zero (centry hc.ptr c), add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · obtain ⟨h3, h4, h5⟩ := hs.fixed q h1 h2
    exact ⟨h3, h4, (hnl q h3).trans h5⟩

omit [Kraken.Labels] in
theorem InLive.mono {σ σ' : RtState} (h : ∀ b ∈ σ.live, b ∈ σ'.live) {q : BitVec 64}
    (hq : InLive σ q) : InLive σ' q := by
  obtain ⟨b, hb, hin⟩ := hq
  exact ⟨b, h b hb, hin⟩

/-- **The state after `malloc`** at the return slot `F - 8` (or any call allocating as `malloc`):
the same at the runtime's new state, and a block handed out live and apart from what the state
holds. -/
theorem AState.malloc {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ σ' : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat}
    {m m' : MachineData} {p : BitVec 64} {n : Nat} {al : BitVec 64 → Prop}
    (hs : AState rt S m0 K X σ hc cp j len m.dmem) (hy : RHyp S X.F K X.hb)
    (hrsp : rspOf m = X.F - 8#64) (ha : Allocated rt S σ σ' m m' p n al) :
    AState rt S m0 K X σ' hc cp j len m'.dmem ∧
      (p ≠ 0 → (p, n) ∈ σ'.live ∧ ∀ i < n, ¬ low X.F S (p + BitVec.ofNat 64 i) ∧
        ¬ hdr X.hb (p + BitVec.ofNat 64 i) ∧ ¬ K (p + BitVec.ofNat 64 i) ∧
        ¬ InLive σ (p + BitVec.ofNat 64 i)) := by
  have hsv : Saved m m' := ha.1.1
  obtain ⟨hrs', hkeep, hfr, hhd, hsub, hnew⟩ := hs.rs.malloc hy hrsp ha
  have hF := hy.frame
  have hla := hs.rs.rt.2.1
  have hnl : ∀ q, InLive σ q → m'.dmem.get? q = m.dmem.get? q := fun q h ↦
    hkeep q (h.not_own hla) (h.mapped hla) fun hl ↦ (hs.rs.lowOk q hl).2.2 h
  have hbw : ∀ {a v}, (∀ i < 8, InRegions (hc.block 24) (a + BitVec.ofNat 64 i)) →
      WordAt m.dmem a 8 v → WordAt m'.dmem a 8 v := fun ha hw ↦
    hw.of_agree fun i hi ↦ hnl _ (inLive_of_block hs.live (ha i hi))
  have hhw : ∀ {a v}, (∀ i < 8, hdr X.hb (a + BitVec.ofNat 64 i)) → WordAt m.dmem a 8 v →
      WordAt m'.dmem a 8 v := fun ha hw ↦ hw.of_agree fun i hi ↦ hhd _ (ha i hi)
  have hcap := hs.cap63
  have hcC := hs.capC
  have hjl := hs.jle
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have e72 : X.hb + 8#64 = X.hb + BitVec.ofNat 64 8 := rfl
  refine ⟨⟨hrs', fun q hq ↦ (hfr q (frame_of_inRange hF hq)).trans (hs.frame q hq),
    ⟨hhw (fun i hi ↦ by simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)) hs.vec.1,
      hhw (fun i hi ↦ by rw [e72]; exact hHd (by omega)) hs.vec.2⟩,
    hhw (fun i hi ↦ by rw [e80]; exact hHd (by omega)) hs.len, hs.capC, hs.jle, hs.cap63,
    fun b hb ↦ ⟨hsub b (hs.live b hb).1, fun i hi ↦ hsv.2 _ ((hs.live b hb).2.1 i hi),
      (hs.live b hb).2.2⟩,
    hs.old, fun c hcj ↦ hbw (fun i hi ↦ ?_) (hs.ptrs c hcj),
    fun c h0 hcj ↦ ⟨hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).1, hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).2⟩,
    fun c hcj ↦ hsub _ (hs.chunks c hcj), fun q h1 h2 ↦ ?_⟩, hnew⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [← add_ofNat_zero (centry hc.ptr c), add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · obtain ⟨h3, h4, h5⟩ := hs.fixed q h1 h2
    exact ⟨h3.mono hsub, h4, (hnl q h3).trans h5⟩

end

theorem sub_ofNat_apply {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

theorem and_self_apply (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem eq_zero_apply (a : BitVec 64) : CmpOp.apply .eq .W64 a (BitVec.ofNat 64 0) = decide (a = 0) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact Iff.rfl

theorem centry_succ (p : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 24) (centry p j + 16#64) = centry p (j + 1) + 16#64 := by
  rw [add_apply, BitVec.add_comm]
  unfold centry
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
    add_ofNat_add_ofNat]
  congr 2

section
variable [Host]

/-- A walk from the frame (region 0 at `F - 8`) that only pushed a return address keeps memory
but the return slot. -/
theorem push_only {S : Nat} {F : BitVec 64} (hF : FrameFit S F) {env : Env} {S' : SState} {d : MachineData}
    (hm : Match env S' d) (hwf : env.WF) (hr : env.regions = [(F - 8#64, 176)]) {v : Sym}
    (hmem : S'.mem = [⟨0, 0, 8, v⟩]) (hwi : writesIn [0] S' = true) :
    ∀ q, ¬ low F S q ∨ InRange F 168 q → d.dmem.get? q = env.mem0.get? q := by
  intro q hq
  by_cases hin : InRange (F - 8#64) 176 q
  · rcases hq with hq | hq
    · exact absurd (hF.low_of_frame hin) hq
    · have hfb := hF.fb
      have hhi := hF.hi
      have hlo := hF.lo
      have hi8 : 8 ≤ (q - (F - 8#64)).toNat ∧ (q - (F - 8#64)).toNat < 176 := by
        rw [inRange_iff (by omega)] at hq
        have h2 := hin
        rw [inRange_iff (by omega)] at h2
        unfold InRange at hin
        rw [BitVec.toNat_sub] at hin ⊢
        omega
      have := hm.mem 0 _ 176 (by rw [hr]; rfl) _ hi8.2
      unfold memByte at this
      rw [show findWrite 0 (q - (F - 8#64)).toNat S'.mem = none by
        rw [hmem]
        simp only [findWrite]
        split
        · omega
        · rfl, ← addr_of_sub] at this
      exact this
  · refine get?_of_unwritten hm hwf.toWFRo (rs := [0]) hwi
      fun r hr' b sz hb hin' ↦ ?_
    rw [List.mem_singleton] at hr'
    subst hr'
    rw [hr] at hb
    cases hb
    exact hin hin'

/-- **A step of the allocation loop**: `malloc(cb)`, chunk `j`'s `Vec` written, to the next chunk
or, after the last, the length stored and on to the copy; or, the allocation failing, a stop. -/
theorem mal_step {k k1 : Nat} (hT : T.RszOk) (hp : Placed T.seg k) (hp1 : Placed T.fail k1) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts T X) {j : Nat} {st : MachineState}
    (h : MLoop k rt S m0 K X j st) :
    Eventually (step1 Host.exe) (fun st' ↦ (if j + 1 = chunksOf X.E then ADone k rt S m0 K X st'
      else MLoop k rt S m0 K X (j + 1) st') ∨ AtStop st') st := by
  obtain ⟨hpc, hj0, hjC, σ, hc, cp, hs, hrsp, hdf, hrbx, hr13, hr15, hr14, hrbp, hr12⟩ := h
  have hF := hy.frame
  set C := chunksOf X.E with hC
  have hcC := hs.capC
  have hcap := hs.cap63
  have hcne : hc.cap ≠ 0 := cap_ne (show j < hc.cap.toNat by omega)
  have hC64 : C < 2 ^ 64 := by have := hc.cap.isLt; omega
  -- The call of `malloc` through R14.
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + 30)).toBitVec
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs.rs.lowOk _ (hF.frame_low hi)).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env malS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, hr14, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  refine walk_then hp hT.mal hwf.toWFRo ⟨rfl, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1, hret1⟩
  have hpc1' : pc1 = Kraken.label! "malloc" := hpc1
  subst hpc1'
  have hrsp1 : rspOf d1 = X.F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
  have hdf1 : d1.df = false := hm1.df.trans hdf
  -- The push wrote the return slot only.
  have hd1 : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → d1.dmem.get? q = st.data.dmem.get? q :=
    push_only hF hm1 hwf rfl rfl rfl
  have hs1 := hs.of_low hy (hm1.kept hwf) hd1
  have hk1 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg d1 r = reg st.data r := fun r hr ↦
    hm1.regs r (.reg r) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine Eventually.bind (hmal σ d1 ⟨hs1.rs.rtPre hy hrsp1, hdf1⟩) fun st2 ⟨hpc2, hrsp2, ⟨σ', ha⟩, hdf2⟩ ↦ ?_
  have hsv : Saved d1 st2.data := ha.1.1
  obtain ⟨hs2, hnew⟩ := hs1.malloc hy hrsp1 ha
  have hrdi : (reg d1 .rdi).toNat = X.cb := by
    have e : reg d1 .rdi = BitVec.ofNat 64 T.cb := hm1.regs .rdi (.lit T.cb) rfl
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT.cb64, hx.cbT]
  rw [hrdi] at hnew
  have hrsp2' : reg st2.data .rsp = X.F := by
    show rspOf st2.data = X.F
    rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  have hk2 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg st2.data r = reg st.data r :=
    fun r hr ↦ (hsv.1 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hk1 r hr)
  have hr14' : reg st2.data .r14 = (Kraken.label! "malloc").toBitVec :=
    (hsv.1 .r14 rfl).trans (hm1.regs .r14 (.label "malloc") rfl)
  have hpc2' : st2.pc = Host.addrOf (k + 30) := hpc2.trans hret1
  set p := reg st2.data .rax with hpdef
  -- After `malloc`: chunk `j`'s `Vec` and the chunks' length.
  obtain ⟨hbl, hbm, hbnw⟩ := buf_live hs2.live hcne
  have hEin : ∀ i < 24, InRegions (hc.block 24) (centry hc.ptr j + BitVec.ofNat 64 i) := fun i hi ↦
    centry_inBlock (by omega) hi hcap
  have hEl : ∀ i < 24, InLive σ' (centry hc.ptr j + BitVec.ofNat 64 i) := fun i hi ↦
    inLive_of_block hs2.live (hEin i hi)
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have hLh : ∀ i < 8, hdr X.hb (X.hb + 16#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [e80]; exact hHd (by omega)
  have hEnw : NoWrap (centry hc.ptr j) 24 := by
    have := centry_toNat (show j < hc.cap.toNat by omega) hbnw
    unfold NoWrap at hbnw ⊢
    omega
  have hLnw : NoWrap (X.hb + 16#64) 8 := by
    have h := hy.hdrNw
    unfold NoWrap at h ⊢
    rw [e80, toNat_add_ofNat _ _ (by omega)]
    omega
  let env2 : Env := Env.ofMachine st2.data
    [(X.F - 8#64, 176), (centry hc.ptr j, 24), (X.hb + 16#64, 8)]
  have hfm2 : Mapped st2.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs2.rs.lowOk _ (hF.frame_low hi)).1
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨hfm2, hF.noWrap⟩,
      ⟨fun i hi ↦ (hEl i hi).mapped hs2.rs.rt.2.1, hEnw⟩,
      ⟨fun i hi ↦ (hs2.rs.hdrOk _ (hLh i hi)).1, hLnw⟩, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hF.apart (by simp) fun i hi hl ↦ (hs2.rs.lowOk _ hl).2.2 (hEl i hi)
      · exact hF.apart (by simp) fun i hi hl ↦ hy.hdrLow _ (hLh i hi) hl
    · intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      refine apart_of_not_inRange (by simp) (by simp) fun i hi hin ↦ ?_
      refine (hs2.rs.hdrOk _ (hLh i hi)).2.2 ?_
      rw [addr_of_sub (centry hc.ptr j) (X.hb + 16#64 + BitVec.ofNat 64 i)]
      exact hEl _ hin
  have hb1 : env2.regions[1]? = some (centry hc.ptr j, 24) := rfl
  have hb2 : env2.regions[2]? = some (X.hb + 16#64, 8) := rfl
  have hm2 : Match env2 (malPostS T.H) st2.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st2.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp2', fb_add8]
    · exact hr14'
    · show reg st2.data .rbx = centry hc.ptr j + BitVec.ofInt 64 16
      rw [hk2 .rbx (by simp), hrbx]
      rfl
    · show env2.load 0 88 8 = X.hb + 16#64 + BitVec.ofInt 64 (-((T.H + 16 : Nat) : Int))
      rw [frame_load (o := 80) rfl rfl (hs2.word hF (by omega) hx.wsf), ofNat_toNat']
      exact (sf_of_hb hx.hbT 16).symm
  have hr13' : reg st2.data .r13 = BitVec.ofNat 64 j := (hk2 .r13 (by simp)).trans hr13
  have hr15' : reg st2.data .r15 = BitVec.ofNat 64 (C - j) := (hk2 .r15 (by simp)).trans hr15
  have hA : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env2 =
      decide (p = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 p p) (BitVec.ofNat 64 0) = _
    rw [and_self_apply, eq_zero_apply]
  have hB : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)).eval env2 =
      decide (j + 1 = C) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st2.data .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [hr15', sub_ofNat_apply (by omega) (by omega), eq_apply (by omega) (by decide)]
    simp only [decide_eq_decide]
    omega
  have hD : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.reg .r13) (.lit 1))
      (.bin .add .W64 (.reg .r13) (.lit 1))) (.lit 0)).eval env2 = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .add .W64 (reg st2.data .r13) (BitVec.ofNat 64 1))
      (BinOp.apply .add .W64 (reg st2.data .r13) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = _
    rw [hr13', add_ofNat_apply, and_self_apply, eq_apply (by omega) (by decide)]
    simp
  -- The state after the walk: chunk `j` written, the length `len'`.
  let cp' : Nat → BitVec 64 := fun c ↦ if c = j then p else cp c
  have post : ∀ {S' : SState} {d : MachineData} {len' : Nat}, Match env2 S' d →
      writesIn [1, 2] S' = true → (p ≠ 0) →
      (∀ i < 8, findWrite 1 (0 + i) S'.mem = some (.lit 16384, i)) →
      (∀ i < 8, findWrite 1 (8 + i) S'.mem = some (.reg .rax, i)) →
      (∀ i < 8, findWrite 1 (16 + i) S'.mem = some (.lit 0, i)) →
      WordAt d.dmem (X.hb + 16#64) 8 len' →
      AState rt S m0 K X σ' hc cp' (j + 1) len' d.dmem := by
    intro S' d len' hm hwi hp0 hw0 hw8 hw16 hlen
    obtain ⟨hpl, hpn⟩ := hnew hp0
    have hag : ∀ q, ¬ InRange (centry hc.ptr j) 24 q → ¬ InRange (X.hb + 16#64) 8 q →
        d.dmem.get? q = st2.data.dmem.get? q := fun q h1 h2 ↦
      get?_of_unwritten hm hwf2.toWFRo hwi fun r hr b sz hb hin ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · cases hb; exact h1 hin
        · cases hb; exact h2 hin
    have hnE : ∀ q, ¬ InLive σ' q → ¬ InRange (centry hc.ptr j) 24 q := fun q hq hin ↦ by
      rw [addr_of_sub (centry hc.ptr j) q] at hq
      exact hq (hEl _ hin)
    have hnL : ∀ q, ¬ hdr X.hb q → ¬ InRange (X.hb + 16#64) 8 q := fun q hq hin ↦ by
      rw [addr_of_sub (X.hb + 16#64) q] at hq
      exact hq (hLh _ hin)
    have hagL : ∀ q, InLive σ' q → ¬ InRange (centry hc.ptr j) 24 q →
        d.dmem.get? q = st2.data.dmem.get? q := fun q h1 h2 ↦
      hag q h2 (hnL q fun hh ↦ (hs2.rs.hdrOk q hh).2.2 h1)
    have hwE : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 24 → (∀ i < 8, findWrite 1 (o + i) S'.mem = some (v, i)) →
        WordAt d.dmem (centry hc.ptr j + BitVec.ofNat 64 o) 8 (v.eval env2).toNat := fun ho hw ↦
      wordAt_of_bytesAt (hm.bytesAt_write hb1 ho hw)
    -- Another chunk's word, kept.
    have hcw : ∀ {c o v : Nat}, c < j → o + 8 ≤ 24 →
        WordAt st2.data.dmem (centry hc.ptr c + BitVec.ofNat 64 o) 8 v →
        WordAt d.dmem (centry hc.ptr c + BitVec.ofNat 64 o) 8 v := fun hcj ho hw ↦
      hw.of_agree fun i hi ↦ by
        rw [add_ofNat_add_ofNat]
        exact hagL _ (inLive_of_block hs2.live (centry_inBlock (by omega) (by omega) hcap))
          (centry_apart (N := hc.cap.toNat) (by omega) (by omega) (by omega) (by omega) hbnw)
    have hkept : Kept st2.data.dmem d.dmem := hm.kept hwf2
    have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
    have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
    refine ⟨hs2.rs.of_agree hy hkept fun q _ hh hl ↦ hag q (hnE q hl) (hnL q hh),
      fun q hq ↦ ?_, ⟨?_, ?_⟩, hlen, hs2.capC, by omega, hs2.cap63,
      fun b hb ↦ ⟨(hs2.live b hb).1, fun i hi ↦ hkept _ ((hs2.live b hb).2.1 i hi), (hs2.live b hb).2.2⟩,
      fun c hc0 ↦ ?_, fun c hcj ↦ ?_, fun c h0 hcj ↦ ?_, fun c hcj ↦ ?_, fun q h1 h2 ↦ ?_⟩
    · have hl := hF.low_of_frame (frame_of_inRange hF hq)
      have h3 := (hs2.rs.lowOk q hl).2.2
      rw [hag q (hnE q h3) (hnL q fun hh ↦ hy.hdrLow q hh hl)]
      exact hs2.frame q hq
    · refine hs2.vec.1.of_agree fun i hi ↦ ?_
      have hh : hdr X.hb (X.hb + BitVec.ofNat 64 i) := by
        simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)
      refine hag _ (hnE _ (hs2.rs.hdrOk _ hh).2.2) fun hin ↦ ?_
      have h := hy.hdrNw
      unfold NoWrap at h
      rw [inRange_iff hLnw, e80, toNat_add_ofNat (X.hb) 16 (by omega),
        toNat_add_ofNat (X.hb) i (by omega)] at hin
      omega
    · refine hs2.vec.2.of_agree fun i hi ↦ ?_
      have hh : hdr X.hb (X.hb + 8#64 + BitVec.ofNat 64 i) := by rw [e8]; exact hHd (by omega)
      refine hag _ (hnE _ (hs2.rs.hdrOk _ hh).2.2) fun hin ↦ ?_
      have h := hy.hdrNw
      unfold NoWrap at h
      rw [inRange_iff hLnw, e80, toNat_add_ofNat (X.hb) 16 (by omega), e8,
        add_ofNat_add_ofNat, toNat_add_ofNat (X.hb) (8 + i) (by omega)] at hin
      omega
    · have hne : c ≠ j := by omega
      simp only [cp', hne, ↓reduceIte]
      exact hs2.old c hc0
    · by_cases hcj' : c = j
      · subst hcj'
        simp only [cp', ↓reduceIte]
        have := hwE (o := 8) (by omega) hw8
        rwa [← e8] at this
      · have hne : c ≠ j := hcj'
        simp only [cp', hne, ↓reduceIte]
        rw [e8]
        exact hcw (by omega) (by omega) (by rw [← e8]; exact hs2.ptrs c (by omega))
    · by_cases hcj' : c = j
      · subst hcj'
        refine ⟨?_, ?_⟩
        · have := hwE (o := 0) (by omega) hw0
          rwa [add_ofNat_zero] at this
        · have := hwE (o := 16) (by omega) hw16
          rwa [← e16] at this
      · obtain ⟨h1, h2⟩ := hs2.fresh c h0 (by omega)
        refine ⟨?_, ?_⟩
        · rw [← add_ofNat_zero (centry hc.ptr c)]
          exact hcw (by omega) (by omega) (by rw [add_ofNat_zero]; exact h1)
        · rw [e16]
          exact hcw (by omega) (by omega) (by rw [← e16]; exact h2)
    · by_cases hcj' : c = j
      · subst hcj'
        simp only [cp', ↓reduceIte]
        exact hpl
      · have hne : c ≠ j := hcj'
        simp only [cp', hne, ↓reduceIte]
        exact hs2.chunks c (by omega)
    · obtain ⟨h3, h4, h5⟩ := hs2.fixed q h1 h2
      refine ⟨h3, h4, ?_⟩
      rw [← h5]
      refine hag q (fun hin ↦ h4 ?_) (hnL q fun hh ↦ (hs2.rs.hdrOk q hh).2.2 h3)
      rw [addr_of_sub (centry hc.ptr j) q]
      exact hEin _ hin
  have hregs : ∀ {S' : SState} {d : MachineData}, Match env2 S' d → S'.reg .rsp = some (.ptr 0 8) →
      S'.reg .r14 = some (.label "malloc") → S'.reg .rbp = some (.reg .rbp) →
      S'.reg .r12 = some (.reg .r12) →
      reg d .rsp = X.F ∧ reg d .r14 = (Kraken.label! "malloc").toBitVec ∧ reg d .rbp = hc.ptr ∧
        reg d .r12 = X.tls := fun hm h1 h2 h3 h4 ↦
    ⟨(hm.regs .rsp _ h1).trans (fb_add8 X.F), (hm.regs .r14 _ h2),
      (hm.regs .rbp _ h3).trans ((hk2 .rbp (by simp)).trans hrbp),
      (hm.regs .r12 _ h4).trans ((hk2 .r12 (by simp)).trans hr12)⟩
  refine walk_then hp hT.malPost hwf2.toWFRo ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc2' hm2
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- `malloc` failed.
    rintro st3 ⟨hm3, ⟨hc1, -⟩, hpc3⟩
    refine Eventually.mono (fail_stop hT hp1 hpc3 ((hm3.regs .rsp _ rfl).trans (fb_add8 X.F))
      (fun i hi ↦ hm3.kept hwf2 _ (hfm2 i hi)) hF.noWrap) fun _ h ↦ .inr h
  · -- The next chunk.
    rintro ⟨d3, pc3⟩ ⟨hm3, ⟨hc1, hc2, -⟩, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    rw [show (SBool.not _).eval env2 = !(SBool.eval env2 _) from rfl, hB] at hc1
    rw [hA] at hc2
    have hne : ¬ j + 1 = C := by simpa using hc1
    have hp0 : p ≠ 0 := by simpa using hc2
    have hn : ∀ i < 8, findWrite 2 i malPostB.S1.mem = none := by decide
    have hlen : WordAt d3.dmem (X.hb + 16#64) 8 X.c0 :=
      hs2.len.of_agree fun i hi ↦ by
        have := hm3.mem 2 _ 8 hb2 i hi
        unfold memByte at this
        rw [Leaf.withAl_mem, hn i hi] at this
        exact this
    obtain ⟨g1, g2, g3, g4⟩ := hregs hm3 rfl rfl rfl rfl
    refine .done _ (.inl ?_)
    simp only [hne, ↓reduceIte]
    refine ⟨rfl, by omega, by omega, σ', hc, cp', post hm3 (by leaf_decide) hp0 (by leaf_decide) (by leaf_decide)
      (by leaf_decide) hlen, g1, hm3.df.trans hdf2, ?_, ?_, ?_, g2, g3, g4⟩
    · refine (hm3.regs .rbx _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st2.data .rbx) = _
      rw [hk2 .rbx (by simp), hrbx, centry_succ]
    · refine (hm3.regs .r13 _ rfl).trans ?_
      show BinOp.apply .add .W64 (reg st2.data .r13) (BitVec.ofNat 64 1) = _
      rw [hr13', add_ofNat_apply]
    · refine (hm3.regs .r15 _ rfl).trans ?_
      show BinOp.apply .sub .W64 (reg st2.data .r15) (BitVec.ofNat 64 1) = _
      rw [hr15', sub_ofNat_apply (by omega) (by omega), Nat.sub_sub]
  · -- The last chunk: the length stored.
    rintro ⟨d3, pc3⟩ ⟨hm3, ⟨-, hc2, hc3, -⟩, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    rw [show (SBool.not _).eval env2 = !(SBool.eval env2 _) from rfl, hB] at hc2
    rw [hA] at hc3
    have hlast : j + 1 = C := by simpa using hc2
    have hp0 : p ≠ 0 := by simpa using hc3
    have hlen : WordAt d3.dmem (X.hb + 16#64) 8 C := by
      have := wordAt_of_bytesAt (hm3.bytesAt_write hb2 (o := 0)
        (v := .bin .add .W64 (.reg .r13) (.lit 1)) (by omega) (by leaf_decide))
      rw [add_ofNat_zero] at this
      convert this using 1
      show C = (BinOp.apply .add .W64 (reg st2.data .r13) (BitVec.ofNat 64 1)).toNat
      rw [hr13', add_ofNat_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨g1, g2, g3, g4⟩ := hregs hm3 rfl rfl rfl rfl
    refine .done _ (.inl ?_)
    simp only [hlast, ↓reduceIte]
    have hst := post hm3 (by leaf_decide) hp0 (by leaf_decide) (by leaf_decide) (by leaf_decide) hlen
    rw [hlast] at hst
    refine ⟨rfl, by omega, σ', hc, cp', hst, g1, hm3.df.trans hdf2, g3, ?_, g4⟩
    refine (hm3.regs .r13 _ rfl).trans ?_
    show BinOp.apply .add .W64 (reg st2.data .r13) (BitVec.ofNat 64 1) = _
    rw [hr13', add_ofNat_apply, hlast]
  · -- R13 wrapping to `0`: ruled out.
    rintro st3 ⟨-, ⟨hc1, -⟩, -⟩
    rw [show (SBool.not _).eval env2 = !(SBool.eval env2 _) from rfl, hD] at hc1
    exact absurd hc1 (by decide)

/-- **The allocation loop**, from chunk `j`: the chunks allocated, or a stop. -/
theorem mal_loop {k k1 : Nat} (hT : T.RszOk) (hp : Placed T.seg k) (hp1 : Placed T.fail k1) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts T X) :
    ∀ n j, chunksOf X.E - j = n → ∀ st, MLoop k rt S m0 K X j st →
      Eventually (step1 Host.exe) (fun st' ↦ ADone k rt S m0 K X st' ∨ AtStop st') st := by
  intro n
  induction n with
  | zero => intro j hj st h; exact absurd h.2.2.1 (by omega)
  | succ n ih =>
    intro j hj st h
    refine Eventually.bind (mal_step hT hp hp1 hmal hy hx h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · by_cases hl : j + 1 = chunksOf X.E
      · simp only [hl, ↓reduceIte] at h1
        exact .done _ (.inl h1)
      · simp only [hl, ↓reduceIte] at h1
        exact ih (j + 1) (by omega) st1 h1
    · exact .done _ (.inr h1)

/-- After the reserve or with room (`.LBB507_224`): the chunks' `Vec` `hc` with room for `end`'s
chunks, RBX the `RowSet`, R12 the table's chunks, R15 the chunks to add. -/
def R72 (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 17) ∧ X.c0 < chunksOf X.E ∧ ∃ σ hc,
    AState rt S m0 K X σ hc X.cp0 X.c0 X.c0 st.data.dmem ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧ reg st.data .rbx = X.sf ∧ reg st.data .r12 = BitVec.ofNat 64 X.c0 ∧
    reg st.data .r15 = BitVec.ofNat 64 (chunksOf X.E - X.c0)

omit [Host] in
theorem centry_eval (p : BitVec 64) (c : Nat) :
    p + BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 c)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 16) = centry p c + 16#64 := by
  rw [mul_apply, add_ofNat_apply, mul_apply, add_ofNat_apply]
  unfold centry
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
  congr 2
  omega

/-- **To the allocation loop** (`.LBB507_224`): the buffer, past the table's chunks, `malloc` from
its GOT slot, the TLS word. -/
theorem r72_spec {k : Nat} (hT : T.RszOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X) {st : MachineState}
    (h : R72 k rt S m0 K X st) :
    Eventually (step1 Host.exe) (MLoop k rt S m0 K X X.c0) st := by
  obtain ⟨hpc, hlt, σ, hc, hs, hrsp, hdf, hrbx, hr12, hr15⟩ := h
  have hF := hy.frame
  have hgm := hs.rs.rt.2.2.1 "malloc" (by simp [runtimeSyms])
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (X.hb, 24), (gotAddr "malloc", 8)]
    with roRegions := [2] }
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs.rs.lowOk _ (hF.frame_low hi)).1
  have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi ↦ inRange_off0 hi (by decide)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, ⟨fun i hi ↦ (hs.rs.hdrOk _ (hHd i hi)).1, hy.hdrNw⟩,
      ⟨hgm.1.1, hgm.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hgl : ∀ i < 8, ¬ low X.F S (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi ↦
      hy.got _ (by simp [runtimeSyms]) i hi
    have hgh : ∀ i < 8, ¬ hdr X.hb (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi ↦
      hy.gotHdr _ (by simp [runtimeSyms]) i hi
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hF.apart (by decide) fun i hi hl ↦ hy.hdrLow _ (hHd i hi) hl
      · exact hF.apart (by decide) hgl
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (hF.apart (by decide) fun i hi hl ↦ hy.hdrLow _ (hHd i hi) hl)
      · exact apart_of_not_inRange (by decide) (by decide) hgh
  have hm0 : Match env (rsz72S T.H) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg st.data .rbx = X.hb + BitVec.ofInt 64 (-(T.H : Int))
      rw [hrbx]
      exact (sf_of_hb0 hx.hbT).symm
  have hptr : env.load 1 8 8 = hc.ptr := by
    rw [eval_load (by rw [show env.base 1 = X.hb from rfl]; exact hs.vec.2), ofNat_toNat']
  refine walk_then hp hT.r72 hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  simp only [Stop.Ok] at hpc'
  subst hpc'
  have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
  refine .done _ ⟨rfl, Nat.le_refl _, hlt, σ, hc, X.cp0, hdm ▸ hs, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
    hm'.df.trans hdf, ?_, ?_, hr15 ▸ hm'.regs .r15 _ rfl, ?_, ?_, ?_⟩
  · refine (hm'.regs .rbx _ rfl).trans ?_
    show BinOp.apply .add .W64 (env.load 1 8 8) _ = _
    rw [hptr, add_apply]
    show hc.ptr + BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .r12)
      (BinOp.apply .mul .W64 (reg st.data .r12) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 16) = _
    rw [hr12, centry_eval]
  · refine (hm'.regs .r13 _ rfl).trans hr12
  · refine (hm'.regs .r14 _ rfl).trans ?_
    show env.load 2 0 8 = _
    rw [eval_load (by rw [show env.base 2 = gotAddr "malloc" from rfl, add_ofNat_zero]; exact hgm.1),
      ofNat_toNat']
  · exact (hm'.regs .rbp _ rfl).trans hptr
  · refine (hm'.regs .r12 _ rfl).trans ?_
    show env.load 0 16 8 = X.tls
    rw [frame_load (o := 8) rfl rfl (hs.word hF (by omega) hx.wtls), ofNat_toNat']

end

/-! ## The chunk count and the entry -/

/-- `end`'s chunk count as the code computes it: `(end >> 14) + 1 - (end & 16383 < 1)`. -/
abbrev symC : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.load 0 24 8) (.lit 14)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .and .W32 (.load 0 24 8) (.lit 16383)) (.lit 1)) (.lit 1) (.lit 0))

theorem and16383_apply {E : Nat} (hE : E < 2 ^ 64) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 E) (BitVec.ofNat 64 16383) = BitVec.ofNat 64 (E % 16384) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt hE, show 16383 % 2 ^ 64 % 2 ^ 32 = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem symC_eval [Kraken.Labels] {env : Env} {E : Nat} (hE : E < 2 ^ 64)
    (h : env.load 0 24 8 = BitVec.ofNat 64 E) : symC.eval env = BitVec.ofNat 64 (chunksOf E) := by
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (env.load 0 24 8)
    (BitVec.ofNat 64 14)) (BitVec.ofNat 64 18446744073709551615))
    (if CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (env.load 0 24 8) (BitVec.ofNat 64 16383))
      (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [h, shr_apply hE 14 (by omega), and16383_apply hE, ult_apply (by omega) (by omega)]
  apply BitVec.eq_of_toNat_eq
  by_cases hm : E % 16384 < 1
  · simp only [hm, decide_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub,
      BitVec.toNat_ofNat, chunksOf]
    omega
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64,
      BitVec.toNat_sub, BitVec.toNat_ofNat, chunksOf]
    omega

theorem chunksOf_lt {E : Nat} (hE : E < 2 ^ 64) : chunksOf E < 2 ^ 64 := by
  unfold chunksOf; omega

section
variable [Kraken.Labels]

/-- The resize's start in memory `d`, at `σ0` and `hc0`: what the resize keeps; the chunks' `Vec`'s
header, the table's `c0` chunks within the capacity, its buffer live, the chunks' pointers `cp0`,
each a live block of `2^14` rows other than the buffer. -/
structure RInit (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (d : DataMem) : Prop where
  rs : RsRt rt S m0 X.F K X.hb X.σ0 d
  vec : RawVecAt d (X.hb) X.hc0
  len : WordAt d (X.hb + 16#64) 8 X.c0
  c0cap : X.c0 ≤ X.hc0.cap.toNat
  cap63 : 24 * X.hc0.cap.toNat < 2 ^ 63
  live : BlocksLive X.σ0 d (X.hc0.block 24)
  ptrs : ∀ c < X.c0, WordAt d (centry X.hc0.ptr c + 8#64) 8 (X.cp0 c).toNat
  chunks : ∀ c < X.c0, (X.cp0 c, X.cb) ∈ X.σ0.live
  chunkNe : ∀ c < X.c0, (X.cp0 c, X.cb) ≠ (X.hc0.ptr, 24 * X.hc0.cap.toNat)

/-- The start's state, with room for `end`'s chunks. -/
theorem RInit.astate {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (h : RInit rt S m0 K X X.d0) (hx : RFacts T X) (hC : chunksOf X.E ≤ X.hc0.cap.toNat) :
    AState rt S m0 K X X.σ0 X.hc0 X.cp0 X.c0 X.c0 X.d0 :=
  ⟨h.rs, fun _ _ ↦ rfl, h.vec, h.len, hC, hx.c0le, h.cap63, h.live, fun _ _ ↦ rfl, h.ptrs,
    fun _ h1 h2 ↦ absurd h2 (by omega), h.chunks, fun _ h1 h2 ↦ ⟨h1, h2, rfl⟩⟩

/-- **The state with the header's length changed**, its word now `len'`. -/
theorem AState.setLen {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len len' : Nat} {m m' : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len m) (hy : RHyp S X.F K X.hb) (hk : Kept m m')
    (hag : ∀ q, ¬ InRange (X.hb + 16#64) 8 q → m'.get? q = m.get? q)
    (hlen : WordAt m' (X.hb + 16#64) 8 len') : AState rt S m0 K X σ hc cp j len' m' := by
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have hnw := hy.hdrNw
  unfold NoWrap at hnw
  have hLnw : NoWrap (X.hb + 16#64) 8 := by
    unfold NoWrap
    rw [e80, toNat_add_ofNat _ _ (by omega)]
    omega
  have hnL : ∀ q, ¬ hdr X.hb q → ¬ InRange (X.hb + 16#64) 8 q := fun q hq hin ↦ by
    refine hq ?_
    unfold hdr
    rw [inRange_iff hLnw, e80, toNat_add_ofNat (X.hb) 16 (by omega)] at hin
    rw [inRange_iff (by omega)]
    omega
  have hcap := hs.cap63
  have hcC := hs.capC
  have hjl := hs.jle
  have hbw : ∀ {a v}, (∀ i < 8, InRegions (hc.block 24) (a + BitVec.ofNat 64 i)) →
      WordAt m a 8 v → WordAt m' a 8 v := fun ha hw ↦
    hw.of_agree fun i hi ↦ hag _ (hnL _ fun hh ↦
      (hs.rs.hdrOk _ hh).2.2 (inLive_of_block hs.live (ha i hi)))
  have hvw : ∀ {o v}, o + 8 ≤ 16 → WordAt m (X.hb + BitVec.ofNat 64 o) 8 v →
      WordAt m' (X.hb + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦
    hw.of_agree fun i hi ↦ hag _ fun hin ↦ by
      rw [inRange_iff hLnw, e80, toNat_add_ofNat (X.hb) 16 (by omega), add_ofNat_add_ofNat,
        toNat_add_ofNat (X.hb) (o + i) (by omega)] at hin
      omega
  refine ⟨hs.rs.of_agree hy hk fun q _ hh _ ↦ hag q (hnL q hh),
    fun q hq ↦ (hag q (hnL q fun hh ↦ hy.hdrLow q hh (hy.frame.low_of_frame (frame_of_inRange hy.frame hq)))).trans
      (hs.frame q hq),
    ⟨by have := hvw (o := 0) (by omega) (by rw [add_ofNat_zero]; exact hs.vec.1); rwa [add_ofNat_zero] at this,
      hvw (o := 8) (by omega) hs.vec.2⟩, hlen, hs.capC, hs.jle, hs.cap63,
    fun b hb ↦ ⟨(hs.live b hb).1, fun i hi ↦ hk _ ((hs.live b hb).2.1 i hi), (hs.live b hb).2.2⟩,
    hs.old, fun c hcj ↦ hbw (fun i hi ↦ ?_) (hs.ptrs c hcj),
    fun c h0 hcj ↦ ⟨hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).1, hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).2⟩,
    hs.chunks, fun q h1 h2 ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [← add_ofNat_zero (centry hc.ptr c), add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · obtain ⟨h3, h4, h5⟩ := hs.fixed q h1 h2
    exact ⟨h3, h4, (hag q (hnL q fun hh ↦ (hs.rs.hdrOk q hh).2.2 h3)).trans h5⟩

end


section
variable [Host]

/-- The resize's entry (`.LBB507_222`, directive 55): RSP the frame, the start's memory. -/
def RStart (k : Nat) (X : RCtx) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 0) ∧ reg st.data .rsp = X.F ∧ st.data.df = false ∧ st.data.dmem = X.d0

/-- At the reserve's call (`.LBB507_299`): RDI the chunks' `Vec`, RBX the `RowSet`, R12 the table's
chunks, R15 the chunks to add; the start's memory. -/
def RRsv (T : Tab) (X : RCtx) (st : MachineState) : Prop :=
  st.pc = Kraken.label! T.lRsv ∧ X.c0 < chunksOf X.E ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧ st.data.dmem = X.d0 ∧ reg st.data .rbx = X.sf ∧
    reg st.data .r12 = BitVec.ofNat 64 X.c0 ∧ reg st.data .r15 = BitVec.ofNat 64 (chunksOf X.E - X.c0) ∧
    reg st.data .rdi = X.hb

/-- No chunk (`end` is `0`), at the job (`.LBB507_254`): RAX a dangling pointer `8`, R13 `0`. -/
def RZero (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 203) ∧ chunksOf X.E = 0 ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp 0 0 st.data.dmem ∧ reg st.data .rsp = X.F ∧ st.data.df = false ∧
    reg st.data .rax = BitVec.ofNat 64 8 ∧ reg st.data .r13 = BitVec.ofNat 64 0 ∧ reg st.data .r12 = X.tls

/-- **The resize's entry**: `end`'s chunk count against the table's; more and room, to the
allocation loop's setup; more and no room, to the reserve; as many, the length stored again, to the
copy or, with none, to the job. Fewer is ruled out (`RFacts.c0le`). -/
theorem rsz_head {k : Nat} (hT : T.RszOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X)
    (hi : RInit rt S m0 K X X.d0) {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ R72 k rt S m0 K X st' ∨ RRsv T X st' ∨
      ADone k rt S m0 K X st' ∨ RZero k rt S m0 K X st') st := by
  obtain ⟨hpc, hrsp, hdf, hd0⟩ := h
  have hF := hy.frame
  have hgm := hi.rs.rt.2.2.1 "malloc" (by simp [runtimeSyms])
  set C := chunksOf X.E with hC
  have hE64 : X.E < 2 ^ 64 := lt_of_wordAt hx.wend
  have hC64 : C < 2 ^ 64 := chunksOf_lt hE64
  have hc064 : X.c0 < 2 ^ 64 := lt_of_wordAt hi.len
  have hcap64 := X.hc0.cap.isLt
  have hc0C := hx.c0le
  have hc0cap := hi.c0cap
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (X.hb, 24), (gotAddr "malloc", 8)]
    with roRegions := [2] }
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi' ↦ by
    rw [hd0]; exact (hi.rs.lowOk _ (hF.frame_low hi')).1
  have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi' ↦
    inRange_off0 hi' (by decide)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩,
      ⟨fun i hi' ↦ by
        show (st.data.dmem.get? _).isSome = true; rw [hd0]; exact (hi.rs.hdrOk _ (hHd i hi')).1, hy.hdrNw⟩,
      ⟨by show Mapped st.data.dmem _ 8; rw [hd0]; exact hgm.1.1, hgm.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hgl : ∀ i < 8, ¬ low X.F S (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi' ↦
      hy.got _ (by simp [runtimeSyms]) i hi'
    have hgh : ∀ i < 8, ¬ hdr X.hb (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi' ↦
      hy.gotHdr _ (by simp [runtimeSyms]) i hi'
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hF.apart (by decide) fun i hi' hl ↦ hy.hdrLow _ (hHd i hi') hl
      · exact hF.apart (by decide) hgl
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (hF.apart (by decide) fun i hi' hl ↦ hy.hdrLow _ (hHd i hi') hl)
      · exact apart_of_not_inRange (by decide) (by decide) hgh
  have hw : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt X.d0 (slot X.F o) 8 v → env.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
    fun _ hw' ↦ frame_load rfl rfl (by rw [show env.mem0 = X.d0 from hd0]; exact hw')
  have hEv : env.load 0 24 8 = BitVec.ofNat 64 X.E := hw (o := 16) (by omega) hx.wend
  have hsfv : env.load 0 88 8 = X.sf := by rw [hw (o := 80) (by omega) hx.wsf, ofNat_toNat']
  have htls : env.load 0 16 8 = X.tls := by rw [hw (o := 8) (by omega) hx.wtls, ofNat_toNat']
  have hb1 : env.base 1 = X.hb := rfl
  have e80 : X.hb + BitVec.ofNat 64 16 = X.hb + 16#64 := rfl
  have hc0v : env.load 1 16 8 = BitVec.ofNat 64 X.c0 :=
    eval_load (by rw [hb1, e80, show env.mem0 = X.d0 from hd0]; exact hi.len)
  have hcapv : env.load 1 0 8 = BitVec.ofNat 64 X.hc0.cap.toNat :=
    eval_load (by rw [hb1, add_ofNat_zero, show env.mem0 = X.d0 from hd0]; exact hi.vec.1)
  have hptrv : env.load 1 8 8 = X.hc0.ptr := by
    rw [eval_load (by rw [hb1, show env.mem0 = X.d0 from hd0]; exact hi.vec.2), ofNat_toNat']
  have hCs : symC.eval env = BitVec.ofNat 64 C := symC_eval hE64 hEv
  have hR15 : (Sym.bin .sub .W64 symC (.load 1 16 8)).eval env = BitVec.ofNat 64 (C - X.c0) := by
    show BinOp.apply .sub .W64 (symC.eval env) (env.load 1 16 8) = _
    rw [hCs, hc0v, sub_ofNat_apply hc0C hC64]
  have c_eq : (SBool.cmp .eq .W64 (.load 1 16 8) symC).eval env = decide (X.c0 = C) := by
    show CmpOp.apply .eq .W64 (env.load 1 16 8) (symC.eval env) = _
    rw [hCs, hc0v, eq_apply hc064 hC64]
  have c_or : ((SBool.cmp .ult .W64 symC (.load 1 16 8)).or (SBool.cmp .eq .W64 symC (.load 1 16 8))).eval env =
      decide (C ≤ X.c0) := by
    show (CmpOp.apply .ult .W64 (symC.eval env) (env.load 1 16 8) ||
      CmpOp.apply .eq .W64 (symC.eval env) (env.load 1 16 8)) = _
    rw [hCs, hc0v, ult_apply hC64 hc064, eq_apply hC64 hc064]
    by_cases h1 : C < X.c0 <;> by_cases h2 : C = X.c0 <;> simp [h1, h2] <;> omega
  have c_zero : (SBool.cmp .eq .W64 (.bin .and .W64 symC symC) (.lit 0)).eval env = decide (C = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (symC.eval env) (symC.eval env)) (BitVec.ofNat 64 0) = _
    rw [hCs, and_self_apply, eq_apply hC64 (by decide)]
  have c_ja : ((SBool.cmp .ult .W64 (.bin .sub .W64 symC (.load 1 16 8))
      (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8))).not.and
      (SBool.cmp .eq .W64 (.bin .sub .W64 symC (.load 1 16 8))
        (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8))).not).eval env =
      decide (X.hc0.cap.toNat - X.c0 < C - X.c0) := by
    show (!CmpOp.apply .ult .W64 ((Sym.bin .sub .W64 symC (.load 1 16 8)).eval env)
      (BinOp.apply .sub .W64 (env.load 1 0 8) (env.load 1 16 8)) &&
      !CmpOp.apply .eq .W64 ((Sym.bin .sub .W64 symC (.load 1 16 8)).eval env)
      (BinOp.apply .sub .W64 (env.load 1 0 8) (env.load 1 16 8))) = _
    rw [hR15, hcapv, hc0v, sub_ofNat_apply hc0cap hcap64, ult_apply (by omega) (by omega),
      eq_apply (by omega) (by omega)]
    by_cases h1 : C - X.c0 < X.hc0.cap.toNat - X.c0 <;> by_cases h2 : C - X.c0 = X.hc0.cap.toNat - X.c0 <;>
      simp [h1, h2] <;> omega
  have hm0 : Match env (rszS T.H) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show env.load 0 88 8 = X.hb + BitVec.ofInt 64 (-(T.H : Int))
      rw [hsfv]
      exact (sf_of_hb0 hx.hbT).symm
  -- The equal case: the length stored again.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [1] S' = true →
      (∀ i < 16, findWrite 1 i S'.mem = none) → (∀ i < 8, findWrite 1 (16 + i) S'.mem = some (symC, i)) →
      C ≤ X.hc0.cap.toNat → AState rt S m0 K X X.σ0 X.hc0 X.cp0 X.c0 C d.dmem := by
    intro S' d hm hwi hn hw16 hCcap
    have hs := hi.astate hx hCcap
    have hnw := hy.hdrNw
    unfold NoWrap at hnw
    refine hs.setLen hy (hd0 ▸ hm.kept_ro hwf) (fun q hq ↦ ?_) ?_
    · by_cases hin : InRange (X.hb) 24 q
      · have hi16 : (q - (X.hb)).toNat < 16 := by
          have h1 := hin
          rw [inRange_iff (by omega)] at h1
          unfold InRange at hin
          refine Classical.byContradiction fun hc ↦ hq ?_
          rw [inRange_iff (by rw [← e80, toNat_add_ofNat (X.hb) 16 (by omega)]; omega), ← e80,
            toNat_add_ofNat (X.hb) 16 (by omega)]
          rw [BitVec.toNat_sub] at hc hin
          omega
        have := hm.mem 1 _ 24 rfl _ (show (q - (X.hb)).toNat < 24 by omega)
        unfold memByte at this
        rw [hn _ hi16, ← addr_of_sub] at this
        rw [this]
        exact congrArg (fun d ↦ Std.ExtHashMap.get? d q) hd0
      · rw [get?_of_unwritten hm hwf (rs := [1]) hwi fun r hr b sz hb hin' ↦ by
          rw [List.mem_singleton] at hr; subst hr; cases hb; exact hin hin']
        exact congrArg (fun d ↦ Std.ExtHashMap.get? d q) hd0
    · have := wordAt_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 16) (by omega) hw16)
      rwa [e80, hCs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC64] at this
  refine walk_then hp hT.rsz hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- Fewer chunks: ruled out.
    rintro st' ⟨-, ⟨hc1, hc2, -⟩, -⟩
    rw [show (SBool.not _).eval env = !(SBool.eval env _) from rfl, c_eq] at hc1
    rw [c_or] at hc2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hc1 hc2
    omega
  · -- No chunk.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -, hc3, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [c_zero] at hc1
    rw [c_or] at hc3
    simp only [decide_eq_true_eq] at hc1 hc3
    have hs := post hm' (by leaf_decide) (by leaf_decide) (by leaf_decide) (by omega)
    have e0 : X.c0 = 0 := by omega
    refine .done _ (.inr (.inr (.inr ⟨rfl, hc1, X.σ0, X.hc0, X.cp0, ?_,
      (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, hm'.regs .rax _ rfl, ?_,
      (hm'.regs .r12 _ rfl).trans htls⟩)))
    · rw [hc1, e0] at hs; exact hs
    · exact (hm'.regs .r13 _ rfl).trans (hCs.trans (by rw [hc1]))
  · -- As many chunks: to the copy.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -, hc3, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [c_zero] at hc1
    rw [c_or] at hc3
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hc1 hc3
    have hs := post hm' (by leaf_decide) (by leaf_decide) (by leaf_decide) (by omega)
    have e0 : X.c0 = C := by omega
    refine .done _ (.inr (.inr (.inl ⟨rfl, by omega, X.σ0, X.hc0, X.cp0, ?_,
      (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, (hm'.regs .rbp _ rfl).trans hptrv,
      (hm'.regs .r13 _ rfl).trans hCs, (hm'.regs .r12 _ rfl).trans htls⟩)))
    rw [e0] at hs; exact hs
  · -- More chunks, no room: the reserve.
    rintro ⟨d, pc⟩ ⟨hm', ⟨-, hc2, -⟩, hpc'⟩
    rw [c_or] at hc2
    simp only [decide_eq_false_iff_not] at hc2
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ (.inr (.inl ⟨hpc', by omega, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm'.df.trans hdf, hdm.trans hd0, (hm'.regs .rbx _ rfl).trans hsfv, (hm'.regs .r12 _ rfl).trans hc0v,
      (hm'.regs .r15 _ rfl).trans hR15, (hm'.regs .rdi _ rfl).trans ?_⟩))
    show BinOp.apply .add .W64 (env.load 0 88 8) (BitVec.ofNat 64 T.H) = _
    rw [hsfv, add_apply, hx.hbT]
  · -- More chunks, room.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [c_ja] at hc1
    rw [c_or] at hc2
    simp only [decide_eq_false_iff_not] at hc1 hc2
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ (.inl ⟨rfl, by omega, X.σ0, X.hc0, ?_, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm'.df.trans hdf, (hm'.regs .rbx _ rfl).trans hsfv, (hm'.regs .r12 _ rfl).trans hc0v,
      (hm'.regs .r15 _ rfl).trans hR15⟩)
    rw [hdm, hd0]
    exact hi.astate hx (by omega)

end

/-! ## The reserve -/

/-- The bytes a growth kept, at the new block. -/
theorem get?_moved {d d' : DataMem} {p p' : BitVec 64} {n j : Nat} (hb : BytesAt d' p' (bytesOf d p n))
    (hj : j < n) (hm : (d.get? (p + BitVec.ofNat 64 j)).isSome) :
    d'.get? (p' + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j) := by
  have := hb j (by simp [NativeRustcX64.bytesOf]; omega)
  rw [this]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  cases e : d.get? (p + BitVec.ofNat 64 j) with
  | none => rw [e] at hm; cases hm
  | some x => rfl

theorem mem_of_foldl_erase {α : Type} [BEq α] [LawfulBEq α] {b : α} :
    ∀ {bs l : List α}, b ∈ bs.foldl List.erase l → b ∈ l
  | [], _, h => h
  | _ :: _, _, h => List.mem_of_mem_erase (mem_of_foldl_erase h)

theorem mem_foldl_erase {α : Type} [BEq α] [LawfulBEq α] {b : α} :
    ∀ {bs l : List α}, b ∈ l → b ∉ bs → b ∈ bs.foldl List.erase l
  | [], _, h, _ => h
  | b' :: bs, l, h, hn => mem_foldl_erase (bs := bs) (l := l.erase b')
      ((List.mem_erase_of_ne fun e ↦ hn (by rw [e]; exact List.mem_cons_self)).mpr h)
      fun h' ↦ hn (List.mem_cons_of_mem _ h')

theorem mem_block24 {h : VecHdr} {b : BitVec 64 × Nat} (hb : b ∈ h.block 24) :
    b = (h.ptr, 24 * h.cap.toNat) := by
  unfold VecHdr.block at hb
  split at hb
  · cases hb
  · exact List.mem_singleton.mp hb

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- The 16 bytes of the chunks' `RawVecInner` are the header's. -/
theorem hdr_of_vec {hb q : BitVec 64} (hq : InRange hb 16 q) : hdr hb q := by
  unfold hdr InRange at *
  omega

/-- **The state after the reserve** (`do_reserve_and_handle` on the chunks' `Vec` at the return slot
`F - 8`, from the start in memory `d`, the frame from `F` as at the start): room for `end`'s chunks,
the table's chunks moved with the buffer. -/
theorem AState.of_reserve {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {m m' : MachineData} (hi : RInit rt S m0 K X m.dmem) (hy : RHyp S X.F K X.hb)
    (hfr : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → m.dmem.get? q = X.d0.get? q)
    (hrsp : rspOf m = X.F - 8#64)
    (hrdi : reg m .rdi = X.hb) (hrsi : (reg m .rsi).toNat = X.c0)
    (hrdx : (reg m .rdx).toNat = chunksOf X.E - X.c0) (hx : RFacts T X)
    (hpost : ReservePostFor 24 8 rt S X.σ0 X.hc0 m m') :
    ∃ σ' hc', AState rt S m0 K X σ' hc' X.cp0 X.c0 X.c0 m'.dmem ∧ m'.df = false ∧ Saved m m' := by
  obtain ⟨σ', h', ⟨hsv, hinv, hla, hso, hown, hgs⟩, hraw, hP, hc63, -, hbl, hbytes, hlive, hmv, hno, -,
    hdf⟩ := hpost
  rw [hrdi] at hraw hso hown hno
  have hF := hy.frame
  have hc0 := hx.c0le
  rw [hrsi, hrdx] at hP
  rw [hrsi] at hbytes
  have hcap := hi.cap63
  have hscr : ∀ q, scratch m S q → low X.F S q := fun q hq ↦
    hF.stack_low (by unfold scratch at hq; rw [hrsp] at hq; unfold InRange at hq ⊢; omega)
  have hG : ∀ q, (InRange (X.hb) 16 q ∨ InRegions (X.hc0.block 24) q) → hdr X.hb q ∨ InLive X.σ0 q :=
    fun q h ↦ h.elim (fun h ↦ .inl (hdr_of_vec h)) fun h ↦ .inr (inLive_of_block hi.live h)
  -- Memory the runtime does not own, mapped, below no write of the call, is kept.
  have hkeep : ∀ q, ¬ X.σ0.own q → (m.dmem.get? q).isSome → ¬ low X.F S q → ¬ hdr X.hb q →
      ¬ InLive X.σ0 q → m'.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 h4 h5 ↦
    hso q fun h ↦ by
      rcases h with h | h | h | h
      · exact h1 h
      · exact h3 (hscr q h)
      · exact (hG q h).elim h4 h5
      · exact isSome_not_isNone h2 h
  have hown' : ∀ q, (m.dmem.get? q).isSome → ¬ X.σ0.own q → ¬ hdr X.hb q → ¬ InLive X.σ0 q →
      ¬ σ'.own q := fun q h1 h2 h3 h4 h ↦ by
    rcases hown q h with h | h | h
    · exact h2 h
    · exact isSome_not_isNone h1 h
    · exact (hG q h).elim h3 h4
  -- The live blocks of `σ'`: the new buffer and `σ0`'s but the old buffer.
  have hlv : ∀ q, InLive σ' q → InLive X.σ0 q ∨ X.σ0.own q ∨ (m.dmem.get? q).isNone := by
    rintro q ⟨b, hb, hin⟩
    rw [hlive, List.mem_append] at hb
    rcases hb with hb | hb
    · rcases hmv with e | hh
      · rw [e] at hb; exact .inl (inLive_of_block hi.live ⟨b, hb, hin⟩)
      · obtain ⟨-, -, hby⟩ := hh b hb
        rw [addr_of_sub b.1 q]
        rcases (hby _ hin).1 with h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact .inl (inLive_of_block hi.live h)
    · exact .inl ⟨b, mem_of_foldl_erase hb, hin⟩
  have hnl : ∀ q, (m.dmem.get? q).isSome → ¬ X.σ0.own q → ¬ InLive X.σ0 q → ¬ InLive σ' q :=
    fun q h1 h2 h3 h ↦ by
      rcases hlv q h with h | h | h
      · exact h3 h
      · exact h2 h
      · exact isSome_not_isNone h1 h
  have hstay : ∀ b ∈ X.σ0.live, b ∉ X.hc0.block 24 → b ∈ σ'.live := fun b hb hn ↦ by
    rw [hlive]
    exact List.mem_append_right _ (mem_foldl_erase hb hn)
  have hnb : ∀ q, ¬ X.σ0.own q → (m.dmem.get? q).isSome → ¬ InRegions (X.hc0.block 24) q →
      ¬ InRegions (h'.block 24) q := fun q h1 h2 h3 ↦ by
    rcases hmv with e | hh
    · rw [e]; exact h3
    · rintro ⟨b, hb, hin⟩
      obtain ⟨-, -, hby⟩ := hh b hb
      rw [addr_of_sub b.1 q] at h1 h2 h3
      rcases (hby _ hin).1 with h | h | h
      · exact h1 h
      · exact isSome_not_isNone h2 h
      · exact h3 h
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  refine ⟨σ', h', ⟨⟨⟨hinv, hla, hgs⟩, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ hsv.2 q (hi.rs.kept q hq)⟩, fun q hq ↦ ?_, hraw, ?_, by omega, by omega, hc63, hbl,
    fun _ _ ↦ rfl, fun c hc ↦ ?_, fun _ h1 h2 ↦ absurd h2 (by omega), fun c hc ↦ ?_, fun q h1 h2 ↦ ?_⟩,
    hdf, hsv⟩
  · obtain ⟨h1, h2, h3⟩ := hi.rs.lowOk q hq
    exact ⟨hsv.2 q h1, hown' q h1 h2 (fun hh ↦ hy.hdrLow q hh hq) h3, hnl q h1 h2 h3⟩
  · obtain ⟨h1, h2, h3⟩ := hi.rs.hdrOk q hq
    refine ⟨hsv.2 q h1, fun ho ↦ ?_, hnl q h1 h2 h3⟩
    by_cases hv : InRange (X.hb) 16 q
    · exact hno q ⟨_, List.mem_singleton_self _, hv⟩ ho
    rcases hown q ho with h | h | h
    · exact h2 h
    · exact isSome_not_isNone h1 h
    · exact h.elim hv fun h ↦ h3 (inLive_of_block hi.live h)
  · obtain ⟨h1, h2, h3, h4⟩ := hi.rs.keep q hq
    have hm : (m.dmem.get? q).isSome := by rw [h1]; exact h2
    exact ⟨(hkeep q h3 hm (hy.keepLow q hq) (hy.keepHdr q hq) h4).trans h1, h2,
      hown' q hm h3 (hy.keepHdr q hq) h4, hnl q hm h3 h4⟩
  · have hl := hF.low_of_frame (frame_of_inRange hF hq)
    obtain ⟨h1, h2, h3⟩ := hi.rs.lowOk q hl
    refine (hso q fun h ↦ ?_).trans (hfr q (.inr hq))
    rcases h with h | h | h | h
    · exact h2 h
    · unfold scratch at h
      rw [hrsp] at h
      have := hF.stack_toNat
      have := hF.fb
      have := hF.hi
      have := hF.lo
      rw [inRange_iff (by omega)] at hq
      rw [inRange_iff (by omega)] at h
      omega
    · exact (hG q h).elim (fun hh ↦ hy.hdrLow q hh hl) h3
    · exact isSome_not_isNone h1 h
  · refine hi.len.of_agree fun i hi' ↦ ?_
    have hh : hdr X.hb (X.hb + 16#64 + BitVec.ofNat 64 i) := by rw [e80]; exact hHd (by omega)
    obtain ⟨h1, h2, h3⟩ := hi.rs.hdrOk _ hh
    refine hso _ fun h ↦ ?_
    rcases h with h | h | h | h
    · exact h2 h
    · exact hy.hdrLow _ hh (hscr _ h)
    · rcases h with h | h
      · have hnw := hy.hdrNw
        unfold NoWrap at hnw
        rw [inRange_iff (by omega), e80, add_ofNat_add_ofNat,
          toNat_add_ofNat (X.hb) (16 + i) (by omega)] at h
        omega
      · exact h3 (inLive_of_block hi.live h)
    · exact isSome_not_isNone h1 h
  · -- The table's chunks' pointers, moved with the buffer.
    have hb0 := hi.vec
    have hcne : X.hc0.cap ≠ 0 := cap_ne (show c < X.hc0.cap.toNat by have := hi.c0cap; omega)
    refine WordAt.moved (hi.ptrs c hc) fun i hi' ↦ ?_
    have hj : 24 * c + (8 + i) < 24 * X.c0 := by omega
    unfold centry
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
      add_ofNat_add_ofNat, add_ofNat_add_ofNat]
    have hin : InRegions (X.hc0.block 24) (X.hc0.ptr + BitVec.ofNat 64 (24 * c + (8 + i))) := by
      have := centry_inBlock (h := X.hc0) (c := c) (o := 8 + i) (by have := hi.c0cap; omega) (by omega) hcap
      unfold centry at this
      rwa [add_ofNat_add_ofNat] at this
    exact get?_moved hbytes hj ((inLive_of_block hi.live hin).mapped hi.rs.rt.2.1)
  · exact hstay _ (hi.chunks c hc) fun hb ↦ hi.chunkNe c hc (by
      have := mem_block24 hb
      exact this)
  · obtain ⟨hl1, hl2⟩ := (⟨h1, h2⟩ : InLive X.σ0 q ∧ ¬ InRegions (X.hc0.block 24) q)
    have hmq := hl1.mapped hi.rs.rt.2.1
    have hno := hl1.not_own hi.rs.rt.2.1
    obtain ⟨b, hb, hin⟩ := hl1
    have hil : InLive X.σ0 q := ⟨b, hb, hin⟩
    have hnlow : ¬ low X.F S q := fun hl ↦ (hi.rs.lowOk q hl).2.2 hil
    refine ⟨⟨b, hstay b hb fun hb' ↦ hl2 ⟨b, hb', hin⟩, hin⟩, hnb q hno hmq hl2, ?_⟩
    refine (hso q fun h ↦ ?_).trans (hfr q (.inl hnlow))
    rcases h with h | h | h | h
    · exact hno h
    · exact hnlow (hscr q h)
    · rcases h with h | h
      · exact (hi.rs.hdrOk q (hdr_of_vec h)).2.2 hil
      · exact hl2 h
    · exact isSome_not_isNone hmq h

end

section
variable [Kraken.Labels]

/-- **The start survives** a change of memory in the frame and the stack (`low`) that keeps data
memory mapped. -/
theorem RInit.of_low {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {d d' : DataMem} (hi : RInit rt S m0 K X d) (hy : RHyp S X.F K X.hb) (hk : Kept d d')
    (hag : ∀ q, ¬ low X.F S q → d'.get? q = d.get? q) : RInit rt S m0 K X d' := by
  have hnl : ∀ q, InLive X.σ0 q → d'.get? q = d.get? q := fun q h ↦
    hag q fun hl ↦ (hi.rs.lowOk q hl).2.2 h
  have hh : ∀ q, hdr X.hb q → d'.get? q = d.get? q := fun q h ↦ hag q (hy.hdrLow q h)
  have hcap := hi.cap63
  have hc0 := hi.c0cap
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have e72 : X.hb + 8#64 = X.hb + BitVec.ofNat 64 8 := rfl
  refine ⟨hi.rs.of_agree hy hk fun q h1 _ _ ↦ hag q h1,
    ⟨hi.vec.1.of_agree fun i hi' ↦ hh _ (by simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)),
      hi.vec.2.of_agree fun i hi' ↦ hh _ (by rw [e72]; exact hHd (by omega))⟩,
    hi.len.of_agree fun i hi' ↦ hh _ (by rw [e80]; exact hHd (by omega)), hi.c0cap, hi.cap63,
    fun b hb ↦ ⟨(hi.live b hb).1, fun i hi' ↦ hk _ ((hi.live b hb).2.1 i hi'), (hi.live b hb).2.2⟩,
    fun c hc ↦ (hi.ptrs c hc).of_agree fun i hi' ↦ hnl _ (inLive_of_block hi.live ?_), hi.chunks,
    hi.chunkNe⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
  exact centry_inBlock (by omega) (by omega) hcap

end

section
variable [Host]

/-- **The reserve** (`.LBB507_299`): `do_reserve_and_handle` on the chunks' `Vec` for `end`'s chunks,
then back to `.LBB507_224` with room, or a stop. -/
theorem rsv_spec {k k2 : Nat} (hT : T.RszOk) (hp : Placed T.seg k) (hp2 : Placed T.rsv k2) {rt : Runtime} {S : Nat}
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RRsv T X st) :
    Eventually (step1 Host.exe) (fun st' ↦ R72 k rt S m0 K X st' ∨ AtStop st') st := by
  obtain ⟨hpc, hlt, hrsp, hdf, hd0, hrbx, hr12, hr15, hrdi⟩ := h
  have hF := hy.frame
  set C := chunksOf X.E with hC
  have hE64 : X.E < 2 ^ 64 := lt_of_wordAt hx.wend
  have hC64 : C < 2 ^ 64 := chunksOf_lt hE64
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k2 + 7)).toBitVec
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi' ↦ by
    rw [hd0]; exact (hi.rs.lowOk _ (hF.frame_low hi')).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k2 + 0) := hpc.trans (hp2.label hT.lRsv)
  refine walk_then hp2 hT.rsv hwf.toWFRo ⟨rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1, hret1⟩
  have hpc1' : pc1 = Kraken.label! coreReserveSym := hpc1
  subst hpc1'
  have hrsp1 : rspOf d1 = X.F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
  have hdf1 : d1.df = false := hm1.df.trans hdf
  have hfr1 : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → d1.dmem.get? q = X.d0.get? q := fun q hq ↦
    (push_only hF hm1 hwf rfl rfl (by decide) q hq).trans (congrArg (fun d ↦ Std.ExtHashMap.get? d q) hd0)
  have hi1 : RInit rt S m0 K X d1.dmem :=
    hi.of_low hy (hd0 ▸ hm1.kept hwf) fun q hq ↦ hfr1 q (.inl hq)
  have hrdi1 : reg d1 .rdi = X.hb := (hm1.regs .rdi _ rfl).trans hrdi
  have hrsi1 : (reg d1 .rsi).toNat = X.c0 := by
    rw [show reg d1 .rsi = reg st.data .r12 from hm1.regs .rsi _ rfl, hr12, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_wordAt hi.len)]
  have hrdx1 : (reg d1 .rdx).toNat = C - X.c0 := by
    rw [show reg d1 .rdx = reg st.data .r15 from hm1.regs .rdx _ rfl, hr15, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  -- The reserve's precondition.
  have hcap := hi1.cap63
  have hnw := hy.hdrNw
  unfold NoWrap at hnw
  have hs := hF.stack_toNat
  have hfb := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  have hblk : ∀ b ∈ X.hc0.block 24, ∀ i < b.2, InLive X.σ0 (b.1 + BitVec.ofNat 64 i) := fun b hb i hi' ↦
    inLive_of_block hi1.live ⟨b, hb, inRange_off0 hi' (by rw [mem_block24 hb]; dsimp only; omega)⟩
  have hbpos : ∀ b ∈ X.hc0.block 24, 0 < b.2 := fun b hb ↦ by
    have e := mem_block24 hb
    unfold VecHdr.block at hb
    split at hb
    · cases hb
    · rw [e]; have := cap_pos ‹_›; show 0 < 24 * X.hc0.cap.toNat; omega
  have hsr : stackRegion d1 S = (X.F - 8#64 - BitVec.ofNat 64 S, S + 8) := by
    unfold stackRegion; rw [hrsp1]
  have hpre : ReservePreFor 24 8 true rt S X.σ0 X.hc0 d1 := by
    refine ⟨hdf1, hi1.rs.rtPre hy hrsp1, by rw [hrdi1]; exact hi1.vec, by rw [hrsi1]; exact hi1.c0cap,
      hi1.live, fun _ ↦ ⟨by
        have e : reg d1 .rcx = BitVec.ofNat 64 8 := hm1.regs .rcx (.lit 8) rfl
        rw [e]; rfl, by
        have e : reg d1 .r8 = BitVec.ofNat 64 24 := hm1.regs .r8 (.lit 24) rfl
        rw [e]; rfl⟩,
      ?_, fun q hq ↦ ?_, fun l hl i hi' hin ↦ ?_⟩
    · rw [hsr, hrdi1]
      refine ⟨fun r hr ↦ ?_, ?_⟩
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · unfold NoWrap; dsimp only; omega
        · unfold NoWrap; dsimp only; rw [hs]; omega
        · exact (hi1.live r hr).2.2
      · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ ?_)
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact apart_of_not_inRange (by omega) (by omega) fun i hi' hin ↦
              hy.hdrLow _ (hdr_of_vec hin) (hF.stack_low (inRange_off0 hi' (by omega)))
          · exact apart_of_not_inRange (by omega) (hbpos b hb) fun i hi' hin ↦
              (hi1.rs.hdrOk _ (hdr_of_vec hin)).2.2 (hblk b hb i hi')
        · intro b hb
          exact apart_of_not_inRange (show 0 < S + 8 by omega) (hbpos b hb) fun i hi' hin ↦
            (hi1.rs.lowOk _ (hF.stack_low hin)).2.2 (hblk b hb i hi')
        · unfold VecHdr.block
          split
          · exact List.Pairwise.nil
          · exact List.pairwise_singleton _ _
    · obtain ⟨r, hr, hin⟩ := hq
      rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi1] at hin
      exact (hi1.rs.hdrOk q (hdr_of_vec hin)).2.1
    · rw [hrdi1] at hin
      exact hy.gotHdr l hl i hi' (by unfold InRange at *; omega)
  refine Eventually.bind (hres X.σ0 X.hc0 d1 hpre) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
  · obtain ⟨σ', hc', hs2, hdf2, hsv⟩ :=
      AState.of_reserve hi1 hy hfr1 hrsp1 hrdi1 hrsi1 hrdx1 hx hpost
    have hrsp2' : reg st2.data .rsp = X.F := by
      show rspOf st2.data = X.F
      rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
    have hk : ∀ r ∈ [Reg64.rbx, .r15], reg st2.data r = reg st.data r := fun r hr ↦
      (hsv.1 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl)).trans (hm1.regs r (.reg r) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> rfl))
    have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi' ↦
      inRange_off0 hi' (by decide)
    let env2 : Env := Env.ofMachine st2.data [(X.F - 8#64, 176), (X.hb, 24)]
    have hwf2 : env2.WF := by
      refine Env.wf_of ⟨⟨fun i hi' ↦ (hs2.rs.lowOk _ (hF.frame_low hi')).1, hF.noWrap⟩,
        ⟨fun i hi' ↦ (hs2.rs.hdrOk _ (hHd i hi')).1, hy.hdrNw⟩, trivial⟩ ?_
      refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
      intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact hF.apart (by simp) fun i hi' hl ↦ hy.hdrLow _ (hHd i hi') hl
    have hm2 : Match env2 (rsvPostS T.H) st2.data := by
      refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
      · show reg st2.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
        rw [hrsp2', fb_add8]
      · show reg st2.data .rbx = X.hb + BitVec.ofInt 64 (-(T.H : Int))
        rw [hk .rbx (by simp), hrbx]
        exact (sf_of_hb0 hx.hbT).symm
    have e80 : X.hb + BitVec.ofNat 64 16 = X.hb + 16#64 := rfl
    refine walk_then hp2 hT.rsvPost hwf2.toWFRo ⟨trivial, trivial⟩ (hpc2.trans hret1) hm2 ⟨?_, trivial⟩
    rintro ⟨d3, pc3⟩ ⟨hm3, -, hpc3⟩
    have hpc3' : pc3 = Host.addrOf (k + 17) := hpc3.trans (hp.label hT.lAlloc)
    subst hpc3'
    have hdm : d3.dmem = st2.data.dmem := hm3.dmem_eq hwf2 rfl
    refine .done _ (.inl ⟨rfl, hlt, σ', hc', hdm ▸ hs2, (hm3.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm3.df.trans hdf2, (hm3.regs .rbx _ rfl).trans ((hk .rbx (by simp)).trans hrbx), ?_,
      (hm3.regs .r15 _ rfl).trans ((hk .r15 (by simp)).trans hr15)⟩)
    refine (hm3.regs .r12 _ rfl).trans ?_
    exact eval_load (by rw [show env2.base 1 = X.hb from rfl, e80]; exact hs2.len)
  · exact .done _ (.inr hstop)

end

section
variable [Host]

/-- From `.LBB507_224`: the allocation loop to the copy, or a stop. -/
theorem r72_done {k k1 : Nat} (hT : T.RszOk) (hp : Placed T.seg k) (hp1 : Placed T.fail k1) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts T X) {st : MachineState} (h : R72 k rt S m0 K X st) :
    Eventually (step1 Host.exe) (fun st' ↦ ADone k rt S m0 K X st' ∨ AtStop st') st :=
  Eventually.bind (r72_spec hT hp hy hx h) fun st1 h1 ↦ mal_loop hT hp hp1 hmal hy hx _ X.c0 rfl st1 h1

/-- **The table's chunks resized** (the `SET` dispatch's, from `.LBB507_222`): `end`'s chunks, the
new ones `Vec::with_capacity(2^14)` in live blocks, at the copy of their pointers (`ADone`), or none
at the job (`RZero`); or a stop (an allocation failing). -/
theorem resize_spec {k k1 k2 : Nat} (hT : T.RszOk) (hp : Placed T.seg k) (hp1 : Placed T.fail k1)
    (hp2 : Placed T.rsv k2) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ ADone k rt S m0 K X st' ∨ RZero k rt S m0 K X st' ∨
      AtStop st') st := by
  have lift : ∀ st', (ADone k rt S m0 K X st' ∨ AtStop st') → Eventually (step1 Host.exe)
      (fun st' ↦ ADone k rt S m0 K X st' ∨ RZero k rt S m0 K X st' ∨ AtStop st') st' :=
    fun st' h' ↦ .done _ (h'.elim .inl fun h ↦ .inr (.inr h))
  refine Eventually.bind (rsz_head hT hp hy hx hi h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1 | h1
  · exact Eventually.bind (r72_done hT hp hp1 hmal hy hx h1) lift
  · refine Eventually.bind (rsv_spec hT hp hp2 hres hy hx hi h1) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact Eventually.bind (r72_done hT hp hp1 hmal hy hx h2) lift
    · exact .done _ (.inr (.inr h2))
  · exact .done _ (.inl h1)
  · exact .done _ (.inr (.inl h1))

end

end

end ProverX64V3Clmul.Trace.Append
