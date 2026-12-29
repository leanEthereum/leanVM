module

public import ProverAsm.Runtime.X64.Fmt.View

/-!
# The `String` that `format!`'s functions write

Every function between `format_inner` and `String`'s `write_str` appends bytes to one `String`, through its header's
address `a`. They share one contract: from `WPre`, the header at `a` holding the buffer `b`, the function returns with
`WPost … bs`: the header holds a buffer whose text is `b`'s followed by `bs`, and memory changed only in the header, in
`b`'s buffer, in the runtime's memory, on the stack below RSP, and where there was no data memory.

- `StrAt`: the header, the text, the buffer the head of the live blocks, `L` the others.
- `Run`: the runtime and the `String` along a function entered at `m0` with the buffer `b0`. `Run.leaf`: a walk's
  writes on the frame keep it; `Run.pre`: a callee's precondition; `Run.trans`: across a call.
- `Rd`: a byte that a call reads and no function writes; `Run.rd`: it is one for a callee; `rd_same`: it is as it was;
  `rd_frame`: so is a byte of the caller's frame.
- `wcall`: a call at a walk's leaf; `wret`, `wtail`: the function's end, by `ret` or by a tail call.
-/

namespace ProverAsm.Runtime.X64.Fmt

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub rtPre_stack_ok rtPre_callee_stack rtPre_callee_scratch)

set_option Elab.async false

@[expose] public section

/-- A `String`'s buffer: its capacity, its pointer, the text. -/
structure SBuf where
  cap : Nat
  ptr : BitVec 64
  text : List UInt8

/-- The block it owns, none for capacity `0`. -/
def SBuf.blk (b : SBuf) : List (BitVec 64 × Nat) := if b.cap = 0 then [] else [(b.ptr, b.cap)]

/-- A byte of the buffer. -/
def SBuf.In (b : SBuf) (p : BitVec 64) : Prop := InRange b.ptr b.cap p

/-- **The `String` at `a` in `d`**, the runtime at `σ`: its header, its text, its buffer the first of the live
blocks, `L` the others; the header not the runtime's, off its GOT slots and off the buffer. -/
structure StrAt [Kraken.Labels] (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64) (b : SBuf) (d : DataMem) :
    Prop where
  capW : WordAt d a 8 b.cap
  ptrW : WordAt d (a + 8#64) 8 b.ptr.toNat
  lenW : WordAt d (a + 16#64) 8 b.text.length
  le : b.text.length ≤ b.cap
  lt : b.cap < 2 ^ 63
  ne : b.ptr ≠ 0
  bytes : BytesAt d b.ptr b.text
  live : σ.live = b.blk ++ L
  own : ∀ p, InRange a 24 p → ¬σ.own p
  nw : NoWrap a 24
  got : GotApart a 24
  sep : ∀ p, InRange a 24 p → ¬b.In p

/-- The bytes a writer's callees write for it: the header and the buffer. -/
def GX (a : BitVec 64) (b : SBuf) (p : BitVec 64) : Prop := InRange a 24 p ∨ b.In p

/-- **Along a function** entered at `m0`, the runtime at `σ0`, the `String` `b0`: now the runtime is at `σ` and the
`String` is `b`. The runtime owns, and the buffer lies in, what the runtime owned at the entry, what was not data
memory then, and `b0`'s buffer. -/
structure Run [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64) (b0 : SBuf)
    (m0 : MachineData) (σ : RtState) (b : SBuf) (m : MachineData) : Prop where
  df : m.df = false
  rt : RtIn rt σ0 m0 b0.In σ m.dmem
  str : StrAt σ L a b m.dmem
  buf : ∀ p, b.In p → σ0.own p ∨ Unm m0 p ∨ b0.In p
  kept : KeptRel (rtRel (Rl σ0 b0.In)) m0.dmem m.dmem
  hole : HoleKept m0 m

/-- **A writer's precondition**: the runtime at `σ` with `S` bytes of stack, the `String` `b` at `a` off that stack
and the return address; the stack, the header, and what the runtime owns or takes with the buffer, in the view. -/
structure WPre [Kraken.Labels] [View] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64)
    (b : SBuf) (m : MachineData) : Prop where
  df : m.df = false
  rt : RtPre rt S σ m
  str : StrAt σ L a b m.dmem
  off : ∀ p, GX a b p → ¬scratchRet m S p
  stk : ∀ p, scratchRet m S p → View.stk p
  hdr : ∀ p, InRange a 24 p → View.wr p
  fr : ∀ p, σ.own p ∨ Unm m p ∨ b.In p → View.fr p

/-- The capacity along a function that started with the buffer `b0` and appends up to `n` bytes in all: `b0`'s, or at
most twice the bytes and `8`. -/
abbrev CapLe (b0 b : SBuf) (n : Nat) : Prop := b.cap ≤ max b0.cap (2 * n + 8)

/-- **A writer's postcondition**: `bs` appended. -/
structure WPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64)
    (b : SBuf) (bs : List UInt8) (m m' : MachineData) : Prop where
  saved : SavedOff (Rl σ b.In) m m'
  same : SameOutside m.dmem m'.dmem fun p ↦ σ.own p ∨ scratch m S p ∨ GX a b p ∨ (m.dmem.get? p).isNone
  run : ∃ σ' b', b'.text = b.text ++ bs ∧ CapLe b b' (b.text.length + bs.length) ∧ Run rt σ L a b m σ' b' m'

/-- **A writer's stop**, for the buffer `b` and a text of `n` bytes at the return: an allocation failure's entry; with a
capacity below `2 ^ 62` and `n` at most `2 ^ 60`, a failed allocation and not a capacity overflow. -/
def WStop [Kraken.Labels] (b : SBuf) (n : Nat) (st : MachineState) : Prop :=
  AtAllocFailure st ∧ (b.cap < 2 ^ 62 ∧ n ≤ 2 ^ 60 → AllocStop st)

/-- `fmt::Result` is `Ok`: AL is `0`. -/
def OkRet (m : MachineData) : Prop := (reg m .rax).setWidth 8 = 0#8

/-- A byte that a writer reads: data memory, none of the runtime's, off the stack and the return address, none of
the header's or the buffer's, and in the view. -/
def Rd [Kraken.Labels] [View] (S : Nat) (σ : RtState) (a : BitVec 64) (b : SBuf) (m : MachineData) (p : BitVec 64) : Prop :=
  (m.dmem.get? p).isSome ∧ ¬σ.own p ∧ ¬scratchRet m S p ∧ ¬GX a b p ∧ View.rd p

/-- `n` bytes that a writer reads. -/
def RdN [Kraken.Labels] [View] (S : Nat) (σ : RtState) (a : BitVec 64) (b : SBuf) (m : MachineData) (q : BitVec 64) (n : Nat) : Prop :=
  NoWrap q n ∧ ∀ i < n, Rd S σ a b m (q + BitVec.ofNat 64 i)

end

public section

/-! ## The buffer -/

section
variable [Kraken.Labels] [View] {rt : Runtime} {S Sf F : Nat} {σ0 σ σ1 σ2 : RtState} {L : List (BitVec 64 × Nat)}
  {a : BitVec 64} {b0 b b1 b2 : SBuf} {m0 m m1 m2 d1 : MachineData}

omit [Kraken.Labels] in
/-- The capacity's bound along two parts of a function. -/
theorem CapLe.trans {n n' : Nat} (h : CapLe b0 b n) (h' : CapLe b b1 n') (hn : n' ≤ n) : CapLe b0 b1 n := by
  have h1 : b.cap ≤ max b0.cap (2 * n + 8) := h
  have h2 : b1.cap ≤ max b.cap (2 * n' + 8) := h'
  show b1.cap ≤ max b0.cap (2 * n + 8)
  omega

omit [View] in
/-- A callee's stop is the function's. -/
theorem WStop.up {n n' : Nat} {st : MachineState} (h : WStop b n' st) (hn : n' ≤ n) (hc : CapLe b0 b n) :
    WStop b0 n st := by
  refine ⟨h.1, fun ⟨h1, h2⟩ ↦ h.2 ⟨?_, by omega⟩⟩
  have h3 : b.cap ≤ max b0.cap (2 * n + 8) := hc
  omega

omit [View] in
/-- A byte of the buffer is a byte of the live block. -/
theorem StrAt.in_live {d : DataMem} (h : StrAt σ L a b d) {p : BitVec 64} (hp : b.In p) :
    (b.ptr, b.cap) ∈ σ.live ∧ ∃ i < b.cap, b.ptr + BitVec.ofNat 64 i = p := by
  obtain ⟨i, hi, he⟩ := InRange.offset hp
  refine ⟨?_, i, hi, he⟩
  rw [h.live, SBuf.blk, ite_eq_right (by omega)]
  exact List.mem_cons_self

omit [View] in
/-- The buffer is data memory, not the runtime's and off its GOT slots. -/
theorem StrAt.buf_ok {d : DataMem} (h : StrAt σ L a b d) (hrt : RtAt rt σ d) {p : BitVec 64} (hp : b.In p) :
    (d.get? p).isSome ∧ ¬σ.own p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨hl, i, hi, rfl⟩ := h.in_live hp
  exact ⟨(hrt.2.1.2.2 _ hl).1 i hi, hrt.2.1.1 _ hl i hi,
    fun l hl' t ht he ↦ hrt.2.2.2.1 _ hl l hl' t ht (he ▸ hp)⟩

omit [View] in
/-- The header is data memory. -/
theorem StrAt.hdr_mapped {d : DataMem} (h : StrAt σ L a b d) : Mapped d a 24 := by
  have e : ∀ (n i : Nat), a + BitVec.ofNat 64 n + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (n + i) := fun n i ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  intro i hi
  rcases (show i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i by omega) with h1 | h1 | h1
  · exact h.capW.1 i h1
  · have := h.ptrW.1 (i - 8) (by omega)
    rwa [show a + 8#64 = a + BitVec.ofNat 64 8 from rfl, e, show 8 + (i - 8) = i by omega] at this
  · have := h.lenW.1 (i - 16) (by omega)
    rwa [show a + 16#64 = a + BitVec.ofNat 64 16 from rfl, e, show 16 + (i - 16) = i by omega] at this

omit [View] in
/-- **The `String` where its header and text are as they were.** -/
theorem StrAt.of_same {d d' : DataMem} (h : StrAt σ L a b d)
    (hh : ∀ p, InRange a 24 p → d'.get? p = d.get? p) (hb : ∀ p, b.In p → d'.get? p = d.get? p) :
    StrAt σ L a b d' := by
  have hw : ∀ o, o + 8 ≤ 24 → ∀ i < 8, d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ hh _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add (by omega))
  refine { h with
    capW := h.capW.of_agree fun i hi ↦ hh _ (inRange_add (by omega))
    ptrW := h.ptrW.of_agree (hw 8 (by omega))
    lenW := h.lenW.of_agree (hw 16 (by omega))
    bytes := fun i hi ↦ (hb _ (inRange_add (Nat.lt_of_lt_of_le hi h.le))).trans (h.bytes i hi) }

/-! ## Along the function -/

/-- What the runtime owns and where the buffer lies is off the stack. -/
theorem WPre.old_off (h : WPre rt S σ0 L a b0 m0) {p : BitVec 64} (hp : σ0.own p ∨ Unm m0 p ∨ b0.In p) :
    ¬scratchRet m0 S p := own_off h.rt (fun p hp ↦ h.off p (.inr hp)) hp

/-- The stack stays data memory. -/
theorem WPre.stk_kept (h : WPre rt S σ0 L a b0 m0) (hk : KeptRel (rtRel (Rl σ0 b0.In)) m0.dmem m.dmem) {p : BitVec 64}
    (hs : scratchRet m0 S p) : (m.dmem.get? p).isSome :=
  hk.getRt (fun h' ↦ h.old_off (old_of_rl h') hs) (mapped_of_scratchRet h.rt.1 hs)

theorem WPre.run (h : WPre rt S σ0 L a b0 m0) : Run rt σ0 L a b0 m0 σ0 b0 m0 where
  df := h.df
  rt := ⟨⟨⟨h.rt.2.1, h.rt.2.2.1, h.rt.2.2.2.2.1⟩, rfl, rfl⟩, fun _ hp ↦ .inl hp⟩
  str := h.str
  buf := fun _ hp ↦ .inr (.inr hp)
  kept := (Kept.refl _).toRel
  hole := HoleKept.refl _

/-- **Writes on the stack** keep it. -/
theorem Run.leaf (h : WPre rt S σ0 L a b0 m0) (hr : Run rt σ0 L a b0 m0 σ b m) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → scratchRet m0 S p) (hso : SameOutside m.dmem m1.dmem W) (hk : Kept m.dmem m1.dmem)
    (hdf : m1.df = m.df) : Run rt σ0 L a b0 m0 σ b m1 := by
  have hown : ∀ p, σ.own p → ¬W p := fun p hp hw ↦ h.old_off (hr.rt.2 p hp) (hW p hw)
  have hbuf : ∀ p, b.In p → ¬W p := fun p hp hw ↦ h.old_off (hr.buf p hp) (hW p hw)
  have hhdr : ∀ p, InRange a 24 p → ¬W p := fun p hp hw ↦ h.off p (.inl hp) (hW p hw)
  refine ⟨hdf.trans hr.df, ⟨⟨⟨rt.inv_frame σ _ _ hr.rt.1.1.1 fun p hp ↦ hso p (hown p hp),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hr.rt.1.1.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hr.rt.1.1.2.2 hso fun l hl i hi hw ↦
      h.rt.2.2.2.2.2 l hl i hi (hW _ hw)⟩, hr.rt.1.2⟩, hr.rt.2⟩,
    hr.str.of_same (fun p hp ↦ hso p (hhdr p hp)) fun p hp ↦ hso p (hbuf p hp), hr.buf, hr.kept.trans hk,
    hr.hole.trans (HoleKept.of_sameOutside hso fun p hp ↦ h.stk_kept hr.kept (hW p hp))⟩

/-- **Writes on the stack, in the header and in the buffer**, after which the header holds the same buffer with the
text `t`. -/
theorem Run.set (h : WPre rt S σ0 L a b0 m0) (hr : Run rt σ0 L a b0 m0 σ b m) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → scratchRet m0 S p ∨ GX a b p) (hso : SameOutside m.dmem m1.dmem W) (hk : Kept m.dmem m1.dmem)
    (hdf : m1.df = false) {t : List UInt8} (hc : WordAt m1.dmem a 8 b.cap)
    (hp : WordAt m1.dmem (a + 8#64) 8 b.ptr.toNat) (hl : WordAt m1.dmem (a + 16#64) 8 t.length)
    (ht : t.length ≤ b.cap) (hb : BytesAt m1.dmem b.ptr t) : Run rt σ0 L a b0 m0 σ ⟨b.cap, b.ptr, t⟩ m1 := by
  have hown : ∀ p, σ.own p → ¬W p := fun p hp hw ↦ (hW p hw).elim (h.old_off (hr.rt.2 p hp)) fun hg ↦
    hg.elim (fun hg ↦ hr.str.own p hg hp) fun hg ↦ (hr.str.buf_ok hr.rt.1.1 hg).2.1 hp
  refine ⟨hdf, ⟨⟨⟨rt.inv_frame σ _ _ hr.rt.1.1.1 fun p hp ↦ hso p (hown p hp),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hr.rt.1.1.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hr.rt.1.1.2.2 hso fun l hl i hi hw ↦ ?_⟩, hr.rt.1.2⟩, hr.rt.2⟩,
    ⟨hc, hp, hl, ht, hr.str.lt, hr.str.ne, hb, hr.str.live, hr.str.own, hr.str.nw, hr.str.got, hr.str.sep⟩, hr.buf,
    hr.kept.trans hk, hr.hole.trans (HoleKept.of_sameOutside hso fun p hp ↦ ?_)⟩
  · exact (hW _ hw).elim (h.rt.2.2.2.2.2 l hl i hi) fun hg ↦ hg.elim (hr.str.got l hl i hi) fun hg ↦
      (hr.str.buf_ok hr.rt.1.1 hg).2.2 l hl i hi rfl
  · refine (hW p hp).elim (h.stk_kept hr.kept) fun hg ↦ hg.elim (fun hg ↦ ?_)
      fun hg ↦ (hr.str.buf_ok hr.rt.1.1 hg).1
    obtain ⟨i, hi, rfl⟩ := InRange.offset hg
    exact hr.str.hdr_mapped i hi

omit [View] in
/-- **Across a call.** -/
theorem Run.trans (h1 : Run rt σ0 L a b0 m0 σ1 b1 m1) (h2 : Run rt σ1 L a b1 m1 σ2 b2 m2) :
    Run rt σ0 L a b0 m0 σ2 b2 m2 := by
  have hold : ∀ p, σ1.own p ∨ Unm m1 p ∨ b1.In p → σ0.own p ∨ Unm m0 p ∨ b0.In p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact h1.rt.2 p hp
    · exact old_of_none h1.kept hp
    · exact h1.buf p hp
  exact ⟨h2.df, ⟨⟨h2.rt.1.1, h1.rt.1.2.trans h2.rt.1.2⟩, fun p hp ↦ hold p (h2.rt.2 p hp)⟩, h2.str, fun p hp ↦ hold p (h2.buf p hp),
    h1.kept.trans_rt h2.kept (fun _ h ↦ h) fun p hp ↦ rl_of_old (hold p (old_of_rl hp)), h1.hole.trans h2.hole⟩

/-- **A callee's precondition**, entered `F` bytes below the entry's RSP. -/
theorem Run.pre (h : WPre rt S σ0 L a b0 m0) (hr : Run rt σ0 L a b0 m0 σ b d1) (hSf : Sf + F ≤ S)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) : WPre rt Sf σ L a b d1 where
  df := hr.df
  rt := rtPre_callee h.rt hSf (fun p hp ↦ h.off p (.inr hp)) hd hr.kept hr.rt
  str := hr.str
  off := fun p hp hs ↦ by
    have hs' := (rtPre_callee_stack h.rt hSf hd hs).1
    exact hp.elim (fun hp ↦ h.off p (.inl hp) hs') fun hp ↦ h.old_off (hr.buf p hp) hs'
  stk := fun p hs ↦ h.stk p (rtPre_callee_stack h.rt hSf hd hs).1
  hdr := h.hdr
  fr := fun p hp ↦ h.fr p (hp.elim (hr.rt.2 p) fun hp ↦ hp.elim (old_of_none hr.kept) (hr.buf p))

/-! ## The bytes a writer reads -/

/-- A byte the function reads is one its callee may read. -/
theorem Run.rd (h : WPre rt S σ0 L a b0 m0) (hr : Run rt σ0 L a b0 m0 σ b d1) (hSf : Sf + F ≤ S)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {p : BitVec 64} (hp : Rd S σ0 a b0 m0 p) :
    Rd Sf σ a b d1 p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  have hold : ¬(σ0.own p ∨ Unm m0 p ∨ b0.In p) := fun hp ↦ by
    rcases hp with hp | hp | hp
    · exact h2 hp
    · unfold Unm at hp
      rw [Option.isNone_iff_eq_none.mp hp] at h1
      cases h1
    · exact h4 (.inr hp)
  exact ⟨hr.kept.getRt (fun h ↦ hold (old_of_rl h)) h1, fun ho ↦ hold (hr.rt.2 p ho), fun hs ↦ h3 (rtPre_callee_stack h.rt hSf hd hs).1,
    fun hg ↦ hg.elim (fun hg ↦ h4 (.inl hg)) fun hg ↦ hold (hr.buf p hg), h5⟩

theorem Run.rdN (h : WPre rt S σ0 L a b0 m0) (hr : Run rt σ0 L a b0 m0 σ b d1) (hSf : Sf + F ≤ S)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {q : BitVec 64} {n : Nat} (hp : RdN S σ0 a b0 m0 q n) :
    RdN Sf σ a b d1 q n := ⟨hp.1, fun i hi ↦ hr.rd h hSf hd (hp.2 i hi)⟩

/-- A byte of the caller's frame, above the callee's return address, is one the callee may read. -/
theorem Run.rd_frame (h : WPre rt S σ0 L a b0 m0) (hr : Run rt σ0 L a b0 m0 σ b d1) (hSf : Sf + F ≤ S)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {i : Nat} (h8 : 8 ≤ i) (hi : i < F) :
    Rd Sf σ a b d1 (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i) := by
  have ht := frame_toNat h.rt.1 (by omega : F ≤ S) (show i < F + 8 by omega)
  have h0 := h.rt.1.1
  have hs : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i) :=
    (scratchRet_iff h.rt.1).mpr (by omega)
  exact ⟨h.stk_kept hr.kept hs, fun ho ↦ h.old_off (hr.rt.2 _ ho) hs,
    fun hs' ↦ by have := (rtPre_callee_stack h.rt hSf hd hs').2; omega,
    fun hg ↦ hg.elim (fun hg ↦ h.off _ (.inl hg) hs) fun hg ↦ h.old_off (hr.buf _ hg) hs,
    View.wr_rd _ (View.stk_wr _ (h.stk _ hs))⟩

/-- A byte the function reads is off what it leaves to its callees. -/
theorem Rd.not_out (hs : StackOk m0 S) (hF : F ≤ S) {p : BitVec 64} (hp : Rd S σ0 a b0 m0 p) :
    ¬Out σ0 S F (GX a b0) m0 p := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hp
  rintro (h | h | h | h)
  · exact h2 h
  · rw [below_iff hs hF] at h
    exact h3 ((scratchRet_iff hs).mpr (by omega))
  · exact h4 h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at h1
    cases h1

/-- What a function changed is no byte it reads. -/
theorem WPost.rd_same {bs : List UInt8} (hs : StackOk m0 S) (h : WPost rt S σ0 L a b0 bs m0 m) {p : BitVec 64}
    (hp : Rd S σ0 a b0 m0 p) : m.dmem.get? p = m0.dmem.get? p := h.same p fun hw ↦ by
  obtain ⟨h1, h2, h3, h4, -⟩ := hp
  rcases hw with hw | hw | hw | hw
  · exact h2 hw
  · exact h3 (scratch_ret hs hw)
  · exact h4 hw
  · rw [Option.isNone_iff_eq_none.mp hw] at h1
    cases h1

/-- What a callee changed is among the bytes left to it. -/
theorem WPost.out {bs : List UInt8} (h : WPre rt S σ0 L a b0 m0) (hr : Run rt σ0 L a b0 m0 σ b d1)
    (hSf : Sf + F ≤ S) (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) (hp : WPost rt Sf σ L a b bs d1 m) :
    SameOutside d1.dmem m.dmem (Out σ0 S F (GX a b0) m0) := hp.same.mono fun p hw ↦ by
  have hold : σ0.own p ∨ Unm m0 p ∨ b0.In p → Out σ0 S F (GX a b0) m0 p := out_of_old fun _ ↦ .inr
  rcases hw with hw | hw | (hw | hw) | hw
  · exact hold (hr.rt.2 p hw)
  · exact .inr (.inl (rtPre_callee_scratch h.rt hSf hd hw).1)
  · exact .inr (.inr (.inl (.inl hw)))
  · exact hold (hr.buf p hw)
  · exact hold (old_of_none hr.kept hw)

end

/-! ## A writer's walks -/

section
variable [Host] [View] {k S Sf F : Nat} {rt : Runtime} {σ0 σ : RtState} {L : List (BitVec 64 × Nat)} {a : BitVec 64}
  {b0 b : SBuf} {m0 : MachineData} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState} {Sy : SState}

/-- **A walk's writes on the frame** keep the runtime and the `String`. -/
theorem wleaf (h : WPre rt S σ0 L a b0 m0) (hF : F ≤ S) (hA : AtF k m0 F (Out σ0 S F (GX a b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In)))
    (h0 : A.rs[0]? = some (17, F + 8)) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy [(0, 0, F)] = true) (hr : Run rt σ0 L a b0 m0 σ b st.data) :
    Run rt σ0 L a b0 m0 σ b st1.data := by
  refine hr.leaf h (fun p hp ↦ ?_) (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) hm.df
  obtain ⟨q, hq, q0, n, hb, h1, h2⟩ := hp
  rw [List.mem_singleton] at hq
  subst hq
  rw [reg0 hA.toAt2 h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have h5 := h.rt.1.1
  have h6 := rsp_sub (x := rspOf m0) (n := F) (by omega)
  dsimp only at h1 h2
  exact (scratchRet_iff h.rt.1).mpr (by omega)

/-- **A byte the function reads, after a walk** whose writes are on the frame, as the cut's are: as at the entry. -/
theorem rd_leaf (h : WPre rt S σ0 L a b0 m0) (hF : F ≤ S) (hA : AtF k m0 F (Out σ0 S F (GX a b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In)))
    (h0 : A.rs[0]? = some (17, F + 8)) (hd : A.dirty.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ F)) = true)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(0, 0, F)] = true) {p : BitVec 64}
    (hp : Rd S σ0 a b0 m0 p) : st1.data.dmem.get? p = m0.dmem.get? p := by
  have hfr : ∀ lim : List (Nat × Nat × Nat), (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ F) →
      ¬InLim (A.envAt k g st.data) lim p := by
    rintro lim hl ⟨q, hq, q0, n, hb, hlo, hhi⟩
    obtain ⟨hz, hle⟩ := hl q hq
    rw [hz, reg0 hA.toAt2 h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have h5 := h.rt.1.1
    have h6 := rsp_sub (x := rspOf m0) (n := F) (by omega)
    exact hp.2.2.1 ((scratchRet_iff h.rt.1).mpr (by omega))
  rw [hm.sameOutside_within hA.wf hw p (hfr _ fun q hq ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, Nat.le_refl _⟩)]
  refine hA.frame p fun hf ↦ ?_
  rcases hf with hf | hf | hf | hf
  · exact hfr _ (fun q hq ↦ by simpa using List.all_eq_true.mp hd q hq) hf
  · exact hf
  · exact hp.not_out h.rt.1 hF hf
  · exact hp.not_out h.rt.1 hF (.inr (.inr (.inr hf)))

/-- **A writer's call** at a walk's leaf, to a cut with the same regions. -/
theorem wcall {tr : Steps} [TakesV tr]
    (h : WPre rt S σ0 L a b0 m0) (hSf : Sf + F ≤ S)
    (hA : AtF k m0 F (Out σ0 S F (GX a b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In))) (h0 : A.rs[0]? = some (17, F + 8)) (hb : A.born = [])
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(0, 0, F)] = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hr : Run rt σ0 L a b0 m0 σ b st.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop} {bs : List UInt8}
    (hspec : SpecOr tr (WStop b (b.text.length + bs.length)) (Kraken.label! l) Pc fun m m' ↦
      WPost rt Sf σ L a b bs m m' ∧ OkRet m') {n : Nat} (hn : b.text.length + bs.length ≤ n) (hc : CapLe b0 b n)
    (hPc : Pc st1.data)
    (hi : B.i = i) {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    (hok : callOk2 σs res [] A B B.rs.length Sy [(0, 0, F)] [] [] = true) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ [(0, 0, F)]).all (covered σs (exOf res []) A B) = true)
    (hP : ∀ d2 σ' b', b'.text = b.text ++ bs → CapLe b0 b' n → Run rt σ0 L a b0 m0 σ' b' d2 → OkRet d2 →
      P' (gC σs res [] (A.envAt k g st.data) d2) d2) :
    Eventually tr (fun st2 ↦ (∃ g', AtF k m0 F (Out σ0 S F (GX a b0) m0) NoH B P' g' st2 (rtRel (Rl σ0 b0.In))) ∨
      WStop b0 n st2) st1 := by
  have hr1 := wleaf h (by omega) hA h0 hm hw hr
  have hd := rsp_leaf hA.toAt2 h0 hm hrsp
  refine Eventually.monoR (callV (fun _ ↦ .inr) hA hb hm hpc hspec hPc hi hok hal hbd (by rw [List.append_nil]; exact hcov)
    (fun d2 hq ↦ ⟨hq.1.saved.1, fun p hp ↦ hq.1.saved.2 p fun h ↦ hp (h.elim (hr1.rt.2 p) (hr1.buf p)),
      (hq.1.out h hr1 hSf hd).mono fun _ h ↦ .inr h⟩) fun d2 hq ↦ ?_)
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) fun h ↦ h.up hn hc
  obtain ⟨σ', b', ht, hc', hr2⟩ := hq.1.run
  exact hP d2 σ' b' ht (hc.trans hc' hn) (hr1.trans hr2) hq.2

/-- **A writer's return.** -/
theorem wret (h : WPre rt S σ0 L a b0 m0) (hF : F ≤ S) (hA : AtF k m0 F (Out σ0 S F (GX a b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In)))
    (h0 : A.rs[0]? = some (17, F + 8)) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : st1.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk F A.toCut Sy (.var 16) [(0, 0, F)] = true)
    (hd : A.dirty.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ F)) = true)
    (hr : Run rt σ0 L a b0 m0 σ b st.data) {bs : List UInt8} (ht : b.text = b0.text ++ bs)
    (hc : CapLe b0 b (b0.text.length + bs.length)) :
    st1.pc = retOf m0 ∧ rspOf st1.data = rspOf m0 + 8#64 ∧ WPost rt S σ0 L a b0 bs m0 st1.data := by
  have hw : writesWithin Sy [(0, 0, F)] = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  obtain ⟨h1, h2, h3, h4⟩ := exit1 h.rt hF hA.toAt2 h0 hm hpc hok (w := fun _ ↦ False) fun q hq ↦ .inl (by
    rcases List.mem_append.mp hq with hq | hq
    · simpa using List.all_eq_true.mp hd q hq
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨rfl, Nat.le_refl _⟩)
  exact ⟨h1, h2, h3, h4.mono fun p hp ↦ hp.imp_right fun hp ↦ hp.imp_right fun hp ↦
    hp.imp_left fun hp ↦ hp.resolve_left not_false, σ, b, ht, hc, wleaf h hF hA h0 hm hw hr⟩

/-- **A writer's tail call**: the frame popped, the callee's postcondition is the function's. -/
theorem wtail {tr : Steps} [TakesV tr]
    (h : WPre rt S σ0 L a b0 m0) (hF : F ≤ S) (hSf : Sf ≤ S)
    (hA : AtF k m0 F (Out σ0 S F (GX a b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In))) (h0 : A.rs[0]? = some (17, F + 8))
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hok : ProverAsm.Commit.X64.Finish.tailOk F A.toCut Sy [(0, 0, F)] = true)
    (hd : A.dirty.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ F)) = true)
    (hr : Run rt σ0 L a b0 m0 σ b st.data) {l : Label} (hpc : st1.pc = Kraken.label! l) {Pc : MachineData → Prop}
    {bs bs' : List UInt8} (hspec : SpecOr tr (WStop b (b.text.length + bs.length)) (Kraken.label! l) Pc
      fun m m' ↦ WPost rt Sf σ L a b bs m m' ∧ OkRet m')
    (hPc : Pc st1.data) (ht : b.text ++ bs = b0.text ++ bs')
    (hc : CapLe b0 b (b0.text.length + bs'.length)) :
    Eventually tr (fun st2 ↦ (st2.pc = retOf m0 ∧ rspOf st2.data = rspOf m0 + 8#64 ∧
      WPost rt S σ0 L a b0 bs' m0 st2.data ∧ OkRet st2.data) ∨ WStop b0 (b0.text.length + bs'.length) st2) st1 := by
  have hln : b.text.length + bs.length = b0.text.length + bs'.length := by
    simpa only [List.length_append] using congrArg List.length ht
  have hw : writesWithin Sy [(0, 0, F)] = true := by
    simp only [ProverAsm.Commit.X64.Finish.tailOk, Bool.and_eq_true] at hok
    exact hok.1.2
  obtain ⟨t1, t2, t3, t4⟩ := ProverAsm.Commit.X64.Finish.At2.tail_rt hA.toAt2 hm hok
  have hr1 := wleaf h hF hA h0 hm hw hr
  have hs := h.rt.1
  have hold : ∀ p, σ0.own p ∨ Unm m0 p ∨ b0.In p →
      σ0.own p ∨ scratch m0 S p ∨ GX a b0 p ∨ (m0.dmem.get? p).isNone := fun p hp ↦
    hp.elim .inl fun hp ↦ hp.elim (fun hp ↦ .inr (.inr (.inr hp))) fun hp ↦ .inr (.inr (.inl (.inr hp)))
  have hfr : ∀ q ∈ A.dirty ++ [(0, 0, F)], q.1 = 0 ∧ q.2.2 ≤ F := fun q hq ↦ by
    rcases List.mem_append.mp hq with hq | hq
    · simpa using List.all_eq_true.mp hd q hq
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨rfl, Nat.le_refl _⟩
  obtain ⟨m1, pc1⟩ := st1
  obtain rfl : pc1 = Kraken.label! l := hpc
  refine Eventually.monoR (hspec m1 hPc) fun st2 hst ↦ hst.imp (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.trans t2, by
    rw [h2, t1], ⟨⟨fun r hr ↦ (h3.saved.1 r hr).trans (t3.regs r hr), (t3.kept.trans_rt h3.saved.2.rel (fun _ h ↦ h) fun p hp ↦
      rl_of_old (hp.elim (hr1.rt.2 p) (hr1.buf p))).off⟩, ?_, ?_⟩, h4⟩) fun h ↦
        h.up (Nat.le_of_eq hln) hc
  · refine (t4.trans h3.same).mono fun p hp ↦ ?_
    rcases hp with (⟨q, hq, q0, n, hb, hlo, hhi⟩ | hp | hp | hp) | hp | hp | (hp | hp) | hp
    · obtain ⟨hz, hle⟩ := hfr q hq
      rw [hz, reg0 hA.toAt2 h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have h5 := hs.1
      have h6 := rsp_sub (x := rspOf m0) (n := F) (by omega)
      exact .inr (.inl ((scratch_iff hs).mpr (by omega)))
    · exact hp.elim
    · rcases hp with hp | hp | hp | hp
      · exact .inl hp
      · exact .inr (.inl ((scratch_iff hs).mpr (by rw [below_iff hs hF] at hp; omega)))
      · exact .inr (.inr (.inl hp))
      · exact .inr (.inr (.inr hp))
    · exact .inr (.inr (.inr hp))
    · exact hold p (hr1.rt.2 p hp)
    · refine .inr (.inl ?_)
      have h5 := hs.1
      rw [scratch_iff hs]
      unfold scratch at hp
      have h7 := (rspOf m0).isLt
      rw [t1, inRange_iff (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)] at hp
      omega
    · exact .inr (.inr (.inl (.inl hp)))
    · exact hold p (hr1.buf p hp)
    · exact hold p (old_of_none t3.kept hp)
  · obtain ⟨σ', b', ht', hc', hr2⟩ := h3.run
    exact ⟨σ', b', ht'.trans ht, hc.trans hc' (Nat.le_of_eq hln), hr1.trans hr2⟩

end

end

end ProverAsm.Runtime.X64.Fmt
