module

public import X86.Pilot.NewCall0CRs

/-!
# `New_call`: the replay's tail, kit

The tables' widths from the image (`tw_word`). `HQ.keep`, and `TQ.keep` through a change inside the stack window off
`HL`'s words, the point's header and frame 56 (`TqOk`), or in the registry, with the registry's entries, RBX, R14
and RBP kept. Frame writes (`LimQ`) and `skip_scalars`' window (`SkW`) are `TqOk`.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit X86.Pilot.PushKit

@[expose] public section

/-- The tables' widths' bytes, eight a word. -/
def twB : List UInt8 := [13, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0,
  0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 92, 0, 0, 0, 0, 0, 0, 0]

/-- **The tables' widths' table**. -/
theorem tw_word [XHostV] {m : MachineData} (h : X86.Code.ImageLoaded m) :
    ∀ k < 6, word m.dmem (KeccakF.tbl twL + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (tableW.getD k 0) :=
  words_of (bs := twB) (Loaded.bytesAt h (by decide +kernel)) (by decide) (by decide)

theorem tqW_zero [XHostV] (m : MachineData) (i : Nat) (v : WS) : tqW m i v 0 = tq0 m i v := by
  unfold tqW
  cases tq0 m i v <;> rfl

/-- Frame writes below 832 missing `HL`'s words, the point's header (480) and frame 56. -/
def LimQ (lim : List (Nat × Nat × Nat)) : Bool :=
  LimL lim && lim.all fun q => decide (q.2.2 ≤ 480 ∨ 504 ≤ q.2.1) && decide (q.2.2 ≤ 56 ∨ 64 ≤ q.2.1)

/-- A byte `TQ` does not depend on: in the stack window, off `HL`'s words (48 to 64 with frame 56), the point's
header. -/
def TqOk [AllocModel] (m : MachineData) (q : BitVec 64) : Prop :=
  (Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
    ¬((R m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 48 ∨ (R m).toNat + 48 ≤ q.toNat ∧
      q.toNat < (R m).toNat + 80 ∨ (R m).toNat + 96 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104) ∧
    ¬((R m).toNat + 480 ≤ q.toNat ∧ q.toNat < (R m).toNat + 504)

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

theorem tqok_lim (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (hl : LimQ lim = true) {q : BitVec 64}
    (h : InLim m lim q) : TqOk m q := by
  obtain ⟨g0, -, g2, g3, -, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  unfold TqOk
  simp only [LimQ, Bool.and_eq_true] at hl
  have := limL_in hl.1 h
  obtain ⟨p, hp, h1, h2⟩ := h
  have := List.all_eq_true.mp hl.2 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

theorem tqok_skw (hpre : Pre m) {q : BitVec 64} (h : SkW m q) : TqOk m q := by
  obtain ⟨g0, -, g2, g3, -, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  unfold TqOk
  unfold SkW at h
  omega

/-- **`HQ` through a change** missing `HLok`'s, the same RBX. -/
theorem HQ.keep (hpre : Pre m) {st st' : MachineState} (h : HQ m i d0 st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y) (hY : ∀ q, Y q → HLok m st q)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : HQ m i d0 st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have kf : ∀ {p : BitVec 64}, FB d0 st.data.dmem p 48 → (∀ q, Y q → ¬InRange p 48 q) → ∀ o, o + 8 ≤ 48 →
      word st'.data.dmem (p + BitVec.ofNat 64 o) = word st.data.dmem (p + BitVec.ofNat 64 o) := by
    intro p hF hp o ho
    have hnw := hF.nw
    unfold NoWrap at hnw
    refine Cfg.keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
    have hn := hp q hq
    rw [toNat_add_ofNat _ _ (by omega)]
    refine Classical.byContradiction fun hc => hn ?_
    rw [inRange_iff hnw]
    omega
  have kw : ∀ o, (32 ≤ o ∧ o + 8 ≤ 48 ∨ 48 ≤ o ∧ o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 80 ∨ 96 ≤ o ∧ o + 8 ≤ 104) →
      word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := (hY q hq).2.2
      rw [r_off hpre (by omega)]
      omega
  have h32 := kw 32 (by decide)
  refine ⟨h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, fun k hk => ?_,
    by rw [hbx]; exact h.blk.keep hk (hlv _ (fb_base h.blk)), by rw [h32]; exact h.hb.keep hk (hlv _ (fb_base h.hb)),
    by rw [hbx, h32]; exact h.ap, fun k hk => ?_, (kw 48 (by decide)).trans h.w48,
    (kw 96 (by decide)).trans h.w96, (kw 64 (by decide)).trans h.w64, (kw 72 (by decide)).trans h.w72,
    (kw 40 (by decide)).trans h.w40⟩
  · rw [hbx, kf h.blk (fun q hq => (hY q hq).1) (8 * k) (by omega)]
    exact h.rw k hk
  · rw [h32, kf h.hb (fun q hq => (hY q hq).2.1) (8 * k) (by omega)]
    exact h.hw k hk

/-- **`TQ` through a change** that is `TqOk`, in the registry or not data memory, the registry's entries, RBX, R14
and RBP kept (the registry at data bytes). -/
theorem TQ.keepL (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st) {r : List E × WS} {v : WS}
    (h : TQ m i d0 r v st) {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → TqOk m q ∨ InRange base size q ∨ st.data.dmem.get? q = none)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : TQ m i d0 r v st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have hmR : Mapped st.data.dmem (R m) 3392 := (mapR hpre hB.cf.kept).1
  have kw : ∀ o, (48 ≤ o ∧ o + 8 ≤ 64 ∨ 480 ≤ o ∧ o + 8 ≤ 504) →
      word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      rw [r_off hpre (by omega)]
      rcases hY q hq with h' | h'
      · unfold TqOk at h'
        omega
      · have := nin_fr hpre hmR h'
        omega
  refine ⟨h.bq, h.ns, h.vf.keep hpre (by decide) hf (fun q hq => ?_) hk hlv hbx, ?_, ?_, ?_,
    h.y4, h.dp, h.hs.keep hpre hf (fun q hq => ?_) hk hlv hbx⟩
  · rcases hY q hq with h' | h'
    · unfold TqOk at h'
      exact ⟨by omega, by omega, fun h0 hi => fresh_Z hpre hB (h.vf.blk h0).fresh hi ⟨h'.1, h'.2.1⟩⟩
    · have := nin_fr hpre hmR h'
      exact ⟨by omega, by omega, fun h0 => nin_blk hpre hB (h.vf.blk h0) (.inr h')⟩
  · rw [h14, kw 480 (by omega)]
    exact h.r14
  · rw [hbp]
    exact h.rbp
  · rw [kw 56 (by omega), kw 488 (by omega)]
    exact h.w56
  · rcases hY q hq with h' | h'
    · unfold TqOk at h'
      exact ⟨fun hi => fresh_Z hpre hB h.hs.blk.fresh hi ⟨h'.1, h'.2.1⟩,
        fun hi => fresh_Z hpre hB h.hs.hb.fresh hi ⟨h'.1, h'.2.1⟩, by omega⟩
    · have := nin_fr hpre hmR h'
      exact ⟨nin_blk hpre hB h.hs.blk (.inr h'), nin_blk hpre hB h.hs.hb (.inr h'), by omega⟩


/-- **`TQ` through a change** that is `TqOk`, in the registry or not data memory, the registry, RBX, R14 and RBP
kept. -/
theorem TQ.keep (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st) {r : List E × WS} {v : WS}
    (h : TQ m i d0 r v st) {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → TqOk m q ∨ InRange base size q ∨ st.data.dmem.get? q = none)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : TQ m i d0 r v st' :=
  h.keepL hpre hB hf hY hk (fun q _ => congrFun hlv q) hbx h14 hbp

end

end X86.Pilot.NewCall0CCuts
