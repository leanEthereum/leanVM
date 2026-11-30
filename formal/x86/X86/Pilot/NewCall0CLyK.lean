module

public import X86.Pilot.NewCall0CBdE
public import X86.Pilot.NewCall0CSs
public import X86.Pilot.NewCall0CHb
public import X86.Pilot.NewCall0CSteps
public import X86.Pilot.NewCall0WBase
public import X86.Code.F.New_call_8b9d0ddb
public import X86.Sym

/-!
# `New_call`: the bus's layers, kit

Writes in the frame below 832 (`LimL`: missing `HL`'s words): the registry kept (`fw_lv`), `HL` kept (`HL.keepF`).
A vector's header through writes missing it (`hdr_keep`); `VF.keep` through writes missing its header, the heights'
pointer and its block; `VA.keep`; an empty vector (`VF.nil`); a positive depth (`lc_pos`).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit X86.Pilot.PushKit

@[expose] public section

/-- Frame writes below 832 missing `HL`'s words (32, 48, 64, 72, 96). -/
def LimL (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => decide (q.2.2 ≤ 832) && decide (q.2.2 ≤ 32 ∨ 48 ≤ q.2.1) && decide (q.2.2 ≤ 48 ∨ 56 ≤ q.2.1) &&
    decide (q.2.2 ≤ 64 ∨ 80 ≤ q.2.1) && decide (q.2.2 ≤ 96 ∨ 104 ≤ q.2.1)

theorem limL_in {m : MachineData} {lim : List (Nat × Nat × Nat)} (hl : LimL lim = true) {q : BitVec 64}
    (h : InLim m lim q) : (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 832 ∧
      ¬((R m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 48 ∨ (R m).toNat + 48 ≤ q.toNat ∧
        q.toNat < (R m).toNat + 56 ∨ (R m).toNat + 64 ≤ q.toNat ∧ q.toNat < (R m).toNat + 80 ∨
        (R m).toNat + 96 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104) := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

/-- Frame writes below 832 missing `HL`'s words and the two vectors' headers (480, 592). -/
def LimK (lim : List (Nat × Nat × Nat)) : Bool :=
  LimL lim && lim.all fun q => decide (q.2.2 ≤ 480 ∨ 504 ≤ q.2.1) && decide (q.2.2 ≤ 592 ∨ 616 ≤ q.2.1)

/-- A write in the stack window missing `HL`'s words and the two vectors' headers. -/
def StkOk [AllocModel] (m : MachineData) (q : BitVec 64) : Prop :=
  (Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
    ¬((R m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 48 ∨ (R m).toNat + 48 ≤ q.toNat ∧
      q.toNat < (R m).toNat + 56 ∨ (R m).toNat + 64 ≤ q.toNat ∧ q.toNat < (R m).toNat + 80 ∨
      (R m).toNat + 96 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104) ∧
    ¬((R m).toNat + 480 ≤ q.toNat ∧ q.toNat < (R m).toNat + 504) ∧
    ¬((R m).toNat + 592 ≤ q.toNat ∧ q.toNat < (R m).toNat + 616)

/-- **A walk's frame writes and a callee's window** are `StkOk`. -/
theorem stk_skw [AllocModel] {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (hl : LimK lim = true)
    {q : BitVec 64} (h : InLim m lim q ∨ SkW m q) : StkOk m q := by
  obtain ⟨g0, -, g2, g3, -, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  unfold StkOk
  rcases h with h | h
  · simp only [LimK, Bool.and_eq_true] at hl
    have := limL_in hl.1 h
    obtain ⟨p, hp, h1, h2⟩ := h
    have := List.all_eq_true.mp hl.2 p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  · unfold SkW at h
    omega


theorem inLim_two {m : MachineData} {a b c d : Nat} {q : BitVec 64} (h : InLim m [(0, a, b), (0, c, d)] q) :
    (R m).toNat + a ≤ q.toNat ∧ q.toNat < (R m).toNat + b ∨ (R m).toNat + c ≤ q.toNat ∧ q.toNat < (R m).toNat + d := by
  obtain ⟨p, hp, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

theorem lc_pos {n : Nat} (h : 2 ≤ n) : 0 < lc n := by
  unfold lc RVKc.log2Ceil RVKc.bitLen
  rw [RVKc.bitLenF]
  simp only [show n - 1 ≠ 0 by omega, ite_false]
  omega

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

theorem fw_lv (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true) {d d' : DataMem}
    (hf : SameOutside d d' (InLim m lim)) : live d' = live d :=
  live_congr fun j hj => hf _ fun hq => by
    have := limT_in hl hq
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl

/-- **A vector's header through writes** missing it. -/
theorem hdr_keep (hpre : Pre m) {o : Nat} (ho : o + 24 ≤ 3392) {d d' : DataMem} {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hY : ∀ q, Y q → ¬((R m).toNat + o ≤ q.toNat ∧ q.toNat < (R m).toNat + o + 24)) :
    capAt d' (vA m o) = capAt d (vA m o) ∧ ptrAt d' (vA m o) = ptrAt d (vA m o) ∧
      lenAt d' (vA m o) = lenAt d (vA m o) := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have kw : ∀ p, o ≤ p → p + 8 ≤ o + 24 → word d' (R m + BitVec.ofNat 64 p) = word d (R m + BitVec.ofNat 64 p) :=
    fun p h1 h2 => Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := hY q hq
      rw [r_off hpre (by omega)]
      omega
  unfold capAt ptrAt lenAt vA
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, kw o (by omega) (by omega),
    kw (o + 8) (by omega) (by omega), kw (o + 16) (by omega) (by omega)]
  exact ⟨rfl, rfl, rfl⟩

/-- **A vector through writes** missing its header, the heights' pointer and its block. -/
theorem VF.keep (hpre : Pre m) {o : Nat} (ho : o + 24 ≤ 3392) {xs : List E} {st st' : MachineState}
    (h : VF m d0 o xs st) {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → ¬((R m).toNat + o ≤ q.toNat ∧ q.toNat < (R m).toNat + o + 24) ∧
      ¬((R m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 40) ∧
      (capAt st.data.dmem (vA m o) ≠ 0 → ¬InRange (ptrAt st.data.dmem (vA m o)) (capAt st.data.dmem (vA m o) * 16) q))
    (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : VF m d0 o xs st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  obtain ⟨hc, hp, hn⟩ := hdr_keep hpre ho hf fun q hq => (hY q hq).1
  have h32 : word st'.data.dmem (R m + BitVec.ofNat 64 32) = word st.data.dmem (R m + BitVec.ofNat 64 32) :=
    Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := (hY q hq).2.1
      rw [r_off hpre (by omega)]
      omega
  refine ⟨⟨by rw [hn]; exact h.len, by rw [hc]; exact h.le, by rw [hc]; exact h.cap, fun h0 => ?_, fun h0 => ?_,
    fun h0 => ?_, fun h0 => ?_⟩, ?_⟩
  · rw [hc] at h0 ⊢
    rw [hp]
    exact (h.blk h0).keep hk (hlv _ (fb_base (h.blk h0)))
  · rw [hc] at h0
    rw [hp]
    exact h.nz h0
  · rw [hc] at h0 ⊢
    rw [hp, hbx]
    exact h.apR h0
  · rw [hc] at h0 ⊢
    rw [hp, h32]
    exact h.apH h0
  · rw [hp, elems_keep hf fun j hj hq => ?_]
    · exact h.el
    · have hle := h.le
      have h0 : capAt st.data.dmem (vA m o) ≠ 0 := by
        intro e
        rw [e] at hle
        have : xs.length = 0 := by omega
        rw [this] at hj
        omega
      have hnw := (h.blk h0).nw
      unfold NoWrap at hnw
      refine (hY _ hq).2.2 h0 ?_
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
      omega

/-- **Two vectors' blocks apart** through writes missing their headers. -/
theorem VA.keep (hpre : Pre m) {o o' : Nat} (ho : o + 24 ≤ 3392) (ho' : o' + 24 ≤ 3392) {st st' : MachineState}
    (h : VA m o o' st) {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → ¬((R m).toNat + o ≤ q.toNat ∧ q.toNat < (R m).toNat + o + 24) ∧
      ¬((R m).toNat + o' ≤ q.toNat ∧ q.toNat < (R m).toNat + o' + 24)) : VA m o o' st' := by
  obtain ⟨hc, hp, -⟩ := hdr_keep hpre ho hf fun q hq => (hY q hq).1
  obtain ⟨hc', hp', -⟩ := hdr_keep hpre ho' hf fun q hq => (hY q hq).2
  unfold VA at h ⊢
  rw [hc, hp, hc', hp']
  exact h

/-- **An empty vector**: capacity and length zero. -/
theorem VF.nil {o : Nat} {st : MachineState} (hc : word st.data.dmem (vA m o) = 0)
    (hl : word st.data.dmem (vA m o + BitVec.ofNat 64 16) = 0) : VF m d0 o [] st := by
  have hc' : capAt st.data.dmem (vA m o) = 0 := by unfold capAt; rw [hc]; rfl
  refine ⟨⟨by unfold lenAt; rw [hl]; rfl, by rw [hc']; exact Nat.le_refl _, by rw [hc']; decide,
    fun h => absurd hc' h, fun h => absurd hc' h, fun h => absurd hc' h, fun h => absurd hc' h⟩, rfl⟩

/-- **A byte of a block fresh since the head** is outside the stack. -/
theorem fresh_Z (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {p q : BitVec 64} {n : Nat}
    (hf : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) (hq : InRange p n q) :
    ¬((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392) := fun h => by
  obtain ⟨g0, -, g2, g3, g4, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hz : InRange (Z m) (stack + KS + 8) q := by
    rw [inRange_iff g4]
    omega
  have := STKAt.mapped_in (hpre.kMap.of_kept hB.k0) hz
  rw [fresh_at hf hq] at this
  exact absurd this (by decide)

/-- **`HL` through `StkOk` writes**. -/
theorem HL.keepK (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st) (h : HL m i d0 st)
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y) (hY : ∀ q, Y q → StkOk m q)
    (hk : Kept st.data.dmem st'.data.dmem) (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) : HL m i d0 st' :=
  h.keep hpre hf (fun q hq => by
    have := hY q hq
    exact ⟨fun hi => fresh_Z hpre hB h.blk.fresh hi ⟨this.1, this.2.1⟩,
      fun hi => fresh_Z hpre hB h.hb.fresh hi ⟨this.1, this.2.1⟩, this.2.2.1⟩) hk (fun q _ => congrFun hlv q)
    hbx h12

/-- **A vector through `StkOk` writes**. -/
theorem VF.keepK (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st) {o : Nat} (ho : o = 480 ∨ o = 592)
    {xs : List E} (h : VF m d0 o xs st) {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → StkOk m q) (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : VF m d0 o xs st' :=
  h.keep hpre (by omega) hf (fun q hq => by
    have := hY q hq
    unfold StkOk at this
    exact ⟨by omega, by omega, fun h0 hi => fresh_Z hpre hB (h.blk h0).fresh hi ⟨this.1, this.2.1⟩⟩) hk
    (fun q _ => congrFun hlv q) hbx

/-- **Two vectors' blocks apart** through `StkOk` writes. -/
theorem VA.keepK (hpre : Pre m) {st st' : MachineState} (h : VA m 480 592 st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y) (hY : ∀ q, Y q → StkOk m q) : VA m 480 592 st' :=
  h.keep hpre (by decide) (by decide) hf fun q hq => by
    have := hY q hq
    unfold StkOk at this
    omega

/-- **`HL` through frame writes** below 832 missing its words. -/
theorem HL.keepF (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st) (h : HL m i d0 st)
    {lim : List (Nat × Nat × Nat)} (hl : LimL lim = true) (hf : SameOutside st.data.dmem st'.data.dmem (InLim m lim))
    (hk : Kept st.data.dmem st'.data.dmem) (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) : HL m i d0 st' :=
  h.keep hpre hf (fun q hq => by
    have := limL_in hl hq
    exact hlok_stk hpre hB h (by omega) this.2.2) hk (fun q _ => congrFun hlv q) hbx h12

end

end X86.Pilot.NewCall0CCuts
