module

public import X86.Pilot.EqTabRecStep

/-!
# `multilinear::eq_table`: what a callee past the recursive call keeps

A change confined to the stack below the frame, the registry and bytes that were not data memory at the entry (outside
`low` and `high`) keeps `Mid` (`Mid.keep`) and the frame's words from offset 8 (`frameW`).
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Pilot.EqTableSerial (El eqT TblAt outOf rP nOf rV)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- What a callee past the recursive call may change. -/
def Cx (D : Nat) (m : MachineData) (q h : BitVec 64) (a : BitVec 64) : Prop :=
  InRange (K D m) (Z D (nOf m) - 112) a ∨ InRange base size a ∨
    (m.dmem.get? a = none ∧ ¬InRange q 16384 a ∧ ¬InRange h (16 * 2 ^ (nOf m - 10)) a)

/-- A byte of the frame from offset 8 is outside `Cx`. -/
theorem frame_notCx {D : Nat} {m : MachineData} (hpre : Pre D m) {q h : BitVec 64} {o : Nat} (h8 : 8 ≤ o)
    (ho : o < 120) : ¬Cx D m q h (B m + BitVec.ofNat 64 o) := by
  obtain ⟨hBN, hBm, hBn, hBG, -⟩ := frame hpre
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hx : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rintro (hc | hc | ⟨hc, -⟩)
  · rw [inRange_iff (by have := hpre.wNw; unfold NoWrap at this; omega), hx, kN] at hc
    omega
  · exact not_inRange_of_apart hBG hBn base_nw ho hc
  · have := hBm o ho
    rw [hc] at this
    exact absurd this (by decide)

/-- A byte of a fresh block outside `Cx` but for the block itself. -/
theorem blk_notCx {D : Nat} {m : MachineData} (hpre : Pre D m) {q h p : BitVec 64} {d : DataMem} {n : Nat}
    (hF : Fresh m.dmem d p n) (hn : 0 < n) (hp : p = q ∧ n = 16384 ∨ p = h ∧ n = 16 * 2 ^ (nOf m - 10)) {o : Nat}
    (ho : o < n) : ¬Cx D m q h (p + BitVec.ofNat 64 o) := by
  have hFn := hF.1
  unfold NoWrap at hFn
  have hx : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hin : InRange p n (p + BitVec.ofNat 64 o) := by rw [inRange_iff hF.1, hx]; omega
  rintro (hc | hc | ⟨-, h1, h2⟩)
  · have aw : Apart p n (K D m) (Z D (nOf m) + 8) :=
      AllocZeroed.fresh_apart hF hn hpre.wMap (by omega) hpre.wNw
    unfold Apart at aw
    rw [inRange_iff (by have := hpre.wNw; unfold NoWrap at this; omega), hx] at hc
    omega
  · exact not_inRange_of_apart hF.2.2.2 hF.1 base_nw ho hc
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 hin
    · exact h2 hin

/-- `Cx`, the frame's first 56 bytes (the return slot, `low`'s header, the closure) or the output. -/
def Cy (D : Nat) (m : MachineData) (q h : BitVec 64) (a : BitVec 64) : Prop :=
  Cx D m q h a ∨ InRange (B m) 56 a ∨ InRange (outOf m) 24 a

theorem frame_notCy {D : Nat} {m : MachineData} (hpre : Pre D m) {q h : BitVec 64} {o : Nat} (h8 : 56 ≤ o)
    (ho : o < 120) : ¬Cy D m q h (B m + BitVec.ofNat 64 o) := by
  obtain ⟨hBN, hBm, hBn, -, hBo, -⟩ := frame hpre
  have hBn' := hBn
  unfold NoWrap at hBn'
  rintro (hc | hc | hc)
  · exact frame_notCx hpre (by omega) ho hc
  · rw [inRange_iff (hBn.mono (by decide)), toNat_add_ofNat _ _ (by omega)] at hc
    omega
  · exact not_inRange_of_apart hBo hBn hpre.oNw ho hc

theorem blk_notCy {D : Nat} {m : MachineData} (hpre : Pre D m) {q h p : BitVec 64} {d : DataMem} {n : Nat}
    (hF : Fresh m.dmem d p n) (hn : 0 < n) (hp : p = q ∧ n = 16384 ∨ p = h ∧ n = 16 * 2 ^ (nOf m - 10)) {o : Nat}
    (ho : o < n) : ¬Cy D m q h (p + BitVec.ofNat 64 o) := by
  obtain ⟨hBN, hBm, hBn, -⟩ := frame hpre
  rintro (hc | hc | hc)
  · exact blk_notCx hpre hF hn hp ho hc
  · have aB : Apart p n (B m) 120 := AllocZeroed.fresh_apart hF hn hBm (by decide) hBn
    exact not_inRange_of_apart aB hF.1 hBn ho (show InRange (B m) 120 _ from Nat.lt_of_lt_of_le hc (by decide))
  · exact not_inRange_of_apart (AllocZeroed.fresh_apart hF hn hpre.oMap (by decide) hpre.oNw) hF.1 hpre.oNw ho hc

/-- **`Mid` through a change confined to `Cy`.** -/
theorem Mid.keep {D : Nat} {m : MachineData} (hpre : Pre D m) {q h : BitVec 64} {d d' : MachineData}
    (hM : Mid D m q h d) (hf : SameOutside d.dmem d'.dmem (Cy D m q h)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) (hlv : ∀ p, (d.dmem.get? p).isSome → live d'.dmem p = live d.dmem p)
    (hcs : ∀ r ∈ [Reg64.rbp, .r13], reg d' r = reg d r) : Mid D m q h d' := by
  have hN := nums hpre
  have zS := hN.zS
  have kN := hN.kN
  have hq0 : (d.dmem.get? q).isSome := by have := hM.qF.2.2.1 0 (by decide); rwa [BitVec.add_zero] at this
  have hpos : 0 < 16 * 2 ^ (nOf m - 10) := by have := Nat.two_pow_pos (nOf m - 10); omega
  have hh0 : (d.dmem.get? h).isSome := by have := hM.hF.2.2.1 0 hpos; rwa [BitVec.add_zero] at this
  have fw : ∀ o, 56 ≤ o → o + 8 ≤ 120 →
      word d'.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf.word fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_notCy hpre (by omega) (by omega)
  have bw : ∀ {p : BitVec 64} {n : Nat}, Fresh m.dmem d.dmem p n → 0 < n →
      (p = q ∧ n = 16384 ∨ p = h ∧ n = 16 * 2 ^ (nOf m - 10)) → ∀ o, o + 8 ≤ n →
      word d'.dmem (p + BitVec.ofNat 64 o) = word d.dmem (p + BitVec.ofNat 64 o) := fun hF hn hp o ho =>
    hf.word fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact blk_notCy hpre hF hn hp (by omega)
  refine ⟨hM.q0, ⟨hM.qF.1, hM.qF.2.1, hM.qF.2.2.1.of_kept hk, hM.qF.2.2.2⟩, by rw [hlv q hq0]; exact hM.lq,
    ⟨hM.hF.1, hM.hF.2.1, hM.hF.2.2.1.of_kept hk, hM.hF.2.2.2⟩, by rw [hlv h hh0]; exact hM.lh,
    fun p h1 h2 h3 => (hlv p (hM.cf.kept p h3)).trans (hM.lv p h1 h2 h3), (hM.frame.trans hf).mono fun a ha => ?_,
    hM.cf.keep hf (fun p hp j hj => ?_) hdf hk, fun r hr => (hcs r hr).trans (hM.cs r hr),
    (fw 56 (by decide) (by decide)).trans hM.h0, (fw 64 (by decide) (by decide)).trans hM.h8,
    (fw 72 (by decide) (by decide)).trans hM.h16, fun j hj => ?_, fun j hj => ?_, hM.hnz, hM.qh⟩
  · have w0 := hpre.wNw
    unfold NoWrap at w0
    rcases ha with ha | (ha | ha | ⟨ha, -⟩) | ha | ha
    · exact ha
    · refine .inr (.inl ?_)
      rw [inRange_iff (x := K D m) (n := Z D (nOf m) - 112) (by omega)] at ha
      rw [inRange_iff (x := K D m) (n := Z D (nOf m)) (by omega)]
      omega
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
    · obtain ⟨hBN, -, hBn, -⟩ := X86.Pilot.EqTab.frame hpre
      have hBn' := hBn
      unfold NoWrap at hBn'
      refine .inr (.inl ?_)
      rw [inRange_iff (hBn.mono (by decide))] at ha
      rw [inRange_iff (x := K D m) (n := Z D (nOf m)) (by omega), kN]
      omega
    · exact .inl ha
  · have ho : 80 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame_notCy hpre (by omega) (by omega)
  · obtain ⟨e0, e8⟩ := hM.htbl j hj
    have hj' : 16 * j + 16 ≤ 16 * 2 ^ (nOf m - 10) := by omega
    refine ⟨(bw hM.hF hpos (.inr ⟨rfl, rfl⟩) (16 * j) (by omega)).trans e0, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e8 ⊢
    exact (bw hM.hF hpos (.inr ⟨rfl, rfl⟩) (16 * j + 8) (by omega)).trans e8
  · obtain ⟨e0, e8⟩ := hM.ltbl j hj
    refine ⟨(bw hM.qF (by decide) (.inl ⟨rfl, rfl⟩) (16 * j) (by omega)).trans e0, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e8 ⊢
    exact (bw hM.qF (by decide) (.inl ⟨rfl, rfl⟩) (16 * j + 8) (by omega)).trans e8

/-- **The frame's words from offset 8 through a change confined to `Cx`.** -/
theorem frameW {D : Nat} {m : MachineData} (hpre : Pre D m) {q h : BitVec 64} {d d' : DataMem}
    (hf : SameOutside d d' (Cx D m q h)) {o : Nat} (h1 : 8 ≤ o) (h2 : o + 8 ≤ 120) :
    word d' (B m + BitVec.ofNat 64 o) = word d (B m + BitVec.ofNat 64 o) :=
  hf.word fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame_notCx hpre (by omega) (by omega)

end

end

end X86.Pilot.EqTab
