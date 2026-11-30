module

public import X86.Pilot.ADChild3
public import X86.Pilot.ADWalks
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Sym
public import X86.Pilot.ADEqT
public import X86.Pilot.GFrSearch
public import X86.Pilot.CovArith

/-!
# `aggregate_deferred_claims`'s grind: the kit

`first_nonce`'s test on the clone (the transcript with `(0, 0)` absorbed, tag four, the nonce in its lane) is
`ADModel.passes` (`good_fs`), and a batch's result the nonce or nothing (`batch_fs`). What the grind's points keep
(`GB`, carried by `gb_keep`); `absorb` on a part of the frame (`ab_preO`, `ab_fsO`); `first_nonce`'s precondition
(`fn_pre`), its masks from the loaded image (`masks_body`, `masks_lo`).
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.KeccakF (tbl rcL)

@[expose] public section

/-! ## `first_nonce`'s test -/

theorem lane_fsA4 {f : Fs} (h4 : f.pend.toNat = 4) (c0 c1 tag : BitVec 64) {j : Nat} (hj : j < 25) :
    lane (ADModel.fsAbsorb f c0 c1 tag).state j = UInt64.ofBitVec (if j < 4 then entryL c0 c1 tag j
      else if j < 16 then 0 else (lane (keccakF1600 f.state) j).toBitVec) := by
  unfold ADModel.fsAbsorb
  rw [ite_eq_left h4]
  exact lane_ofFn hj

theorem lane_fsA {f : Fs} (h4 : f.pend.toNat ≠ 4) (c0 c1 tag : BitVec 64) {j : Nat} (hj : j < 25) :
    lane (ADModel.fsAbsorb f c0 c1 tag).state j = UInt64.ofBitVec
      (if 4 * f.pend.toNat ≤ j ∧ j < 4 * f.pend.toNat + 4 then entryL c0 c1 tag (j - 4 * f.pend.toNat)
        else (lane f.state j).toBitVec) := by
  unfold ADModel.fsAbsorb
  rw [ite_eq_right h4]
  exact lane_ofFn hj

theorem pend_fsA {f : Fs} (hn : f.pend.toNat ≤ 4) (c0 c1 tag : BitVec 64) :
    (ADModel.fsAbsorb f c0 c1 tag).pend.toNat = if f.pend.toNat = 4 then 1 else f.pend.toNat + 1 := by
  unfold ADModel.fsAbsorb
  by_cases h4 : f.pend.toNat = 4
  · rw [ite_eq_left h4, ite_eq_left h4]; rfl
  · rw [ite_eq_right h4, ite_eq_right h4]
    show (BitVec.ofNat 64 (f.pend.toNat + 1)).toNat = _
    rw [BitVec.toNat_ofNat]
    omega

theorem state_ext {a b : KeccakState} (h : ∀ j < 25, lane a j = lane b j) : a = b :=
  Vector.ext fun j hj => by rw [← lane_eq hj, ← lane_eq hj]; exact h j hj

theorem entryL_succ (c0 c0' c1 tag : BitVec 64) {t : Nat} (ht : t ≠ 0) :
    entryL c0 c1 tag t = entryL c0' c1 tag t := by
  unfold entryL
  rcases t with _ | t
  · exact absurd rfl ht
  · rfl

/-- **The clone with the nonce in its lane is the transcript with the nonce absorbed.** -/
theorem setLane_fs {f : Fs} (hn : f.pend.toNat ≤ 4) (v : BitVec 64) :
    FirstNonce.setLane (ADModel.fsAbsorb f 0 0 4).state (4 * (ADModel.fsAbsorb f 0 0 4).pend.toNat - 4)
      (UInt64.ofBitVec v) = (ADModel.fsAbsorb f v 0 4).state := by
  refine state_ext fun j hj => ?_
  unfold FirstNonce.setLane
  rw [lane_ofFn hj, pend_fsA hn]
  dsimp only
  by_cases h4 : f.pend.toNat = 4
  · rw [ite_eq_left h4, lane_fsA4 h4 _ _ _ hj, lane_fsA4 h4 _ _ _ hj]
    by_cases h0 : j = 0
    · subst h0; rfl
    · rw [ite_eq_right (by omega), entryL_succ 0 v 0 4 h0]
  · rw [ite_eq_right h4, lane_fsA h4 _ _ _ hj, lane_fsA h4 _ _ _ hj]
    by_cases h0 : j = 4 * f.pend.toNat
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), h0, Nat.sub_self]; rfl
    · rw [ite_eq_right (by omega)]
      by_cases hr : 4 * f.pend.toNat ≤ j ∧ j < 4 * f.pend.toNat + 4
      · rw [ite_eq_left hr, ite_eq_left hr, entryL_succ 0 v 0 4 (by omega)]
      · rw [ite_eq_right hr, ite_eq_right hr]

/-- **`first_nonce`'s test is `passes`.** -/
theorem good_fs {f : Fs} (hn : f.pend.toNat ≤ 4) (g : Nat) :
    FirstNonce.good (ADModel.fsAbsorb f 0 0 4).state (4 * (ADModel.fsAbsorb f 0 0 4).pend.toNat - 4)
      (BitVec.ofNat 64 3) g ↔ ADModel.passes f lamBits g := by
  unfold FirstNonce.good FirstNonce.lane2 ADModel.passes ADModel.permN lamBits
  rw [setLane_fs hn, show BitVec.ofNat 64 3 = (1 : BitVec 64) <<< 2 - 1 by decide]
  exact GFr.and_mask (by decide) _

/-- The nonce's lane. -/
theorem laneN_fs {f : Fs} (hn : f.pend.toNat ≤ 4) : 4 * (ADModel.fsAbsorb f 0 0 4).pend.toNat - 4 ≤ 16 := by
  rw [pend_fsA hn]
  split <;> omega

/-- **What batch `b ≤ n / 64` finds**: the range `64 b` to its end (`64 b + 64`, saturated). -/
theorem batch_fs {f : Fs} {n b e : Nat} {P : Nat → Prop} (hn : IsNonce f lamBits n) (hb : b ≤ n / 64)
    (he1 : b = n / 64 → n < e) (he2 : e ≤ 64 * b + 64) (hP : ∀ g, P g ↔ ADModel.passes f lamBits g)
    {rax rdx : BitVec 64} (hres : (rax = 1 ∧ ∃ g, rdx = BitVec.ofNat 64 g ∧ 64 * b ≤ g ∧ g < e ∧ P g ∧
      ∀ g', 64 * b ≤ g' → g' < g → ¬P g') ∨ (rax = 0 ∧ ∀ g, 64 * b ≤ g → g < e → ¬P g)) :
    (rax = 1 ∧ rdx = BitVec.ofNat 64 n) ∨ (rax = 0 ∧ b < n / 64) := by
  obtain ⟨-, hpn, hlt⟩ := hn
  rcases hres with ⟨h1, g, hg, hs, he, hpg, hmin⟩ | ⟨h0, hno⟩
  · refine .inl ⟨h1, ?_⟩
    have hgn : n ≤ g := Nat.le_of_not_lt fun h => hlt g h ((hP g).mp hpg)
    have hbq : b = n / 64 := by
      refine Nat.le_antisymm hb (Nat.le_of_not_lt fun h => ?_)
      have : 64 * b + 64 ≤ n := by omega
      omega
    have hng : g = n := Nat.le_antisymm (Nat.le_of_not_lt fun h => hmin n (by omega) h ((hP n).mpr hpn)) hgn
    rw [hg, hng]
  · refine .inr ⟨h0, Nat.lt_of_le_of_ne hb fun h => hno n (by omega) (he1 h) ((hP n).mpr hpn)⟩

end

end X86.Pilot.ADGrind
