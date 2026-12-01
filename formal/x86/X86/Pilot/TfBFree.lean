module

public import X86.Pilot.TfBLayCall

/-!
# `transform_block`: `free`, to the recursive calls' loop

From 104 (`At104`): walk `w104` to `free(v)` (`CallFrame.free`, the `Vec` owned), walk `w106` to the division at 113
(`rows >> g = 2^(r - g)` nonzero), the division (`2^r / 2^(r - g) = 2^g`, the count `min(2^g, 2^g)`), walk `w114` to
the recursive calls' loop head at turn 0 (`lyFree`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Transform_block_d4d1c2fa
open X86.Cfg X86.Pilot.NC35FinDiv

@[expose] public section

theorem ws_av104 (m : MachineData) : wordsAvoid (ws m) 0 216 [(0, 32, 40)] = true := rfl
theorem fwB_av104 (m : MachineData) : wordsAvoid (fwB m) 0 216 [(0, 32, 40)] = true := rfl
theorem ws_av114 (m : MachineData) : wordsAvoid (ws m) 0 216 [(0, 48, 104)] = true := rfl
theorem fw_av114 (m : MachineData) : wordsAvoid [(104, vtOf m), (120, cloOf m)] 0 216 [(0, 48, 104)] = true := rfl

section
variable [AllocModel] [XHostV]

/-- `free`'s frame at RSP `Bm + 32`: its window, the registry, the freed `Vec`. -/
def FX (m : MachineData) (v : BitVec 64) (d : MachineData) (q : BitVec 64) : Prop :=
  InRange v (16 * cnt m) q ∨ InRange base size q ∨ InRange (win d) stack q

theorem win_toNat {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = Bm m + BitVec.ofNat 64 32) :
    (win d).toNat = (rspOf m).toNat - 144 - stack := by
  have g := hpre.geo
  have gs := g.sp
  have gws := g.ws
  have hsp' : (rspOf d).toNat = (rspOf m).toNat - 144 := by
    rw [hsp, bm_sub m 32 (by omega) (by omega), toNat_below (by omega)]
  unfold win; rw [toNat_below (by rw [hsp']; omega), hsp']

/-- A frame byte from 32 misses `free`'s frame. -/
theorem FX.missB {m d : MachineData} (hpre : Pre m) {v : BitVec 64} (hsp : rspOf d = Bm m + BitVec.ofNat 64 32)
    (hF : ∀ i < 16 * cnt m, m.dmem.get? (v + BitVec.ofNat 64 i) = none) {o i : Nat} (ho : 32 ≤ o) (hi : o + i < 216) :
    ¬FX m v d (Bm m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gws := g.ws
  have gt := g.top
  have hw := win_toNat hpre hsp
  obtain ⟨rM, rN, rG, -, -⟩ := hpre.bm
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rintro (h | h | h)
  · exact fresh_miss hF (rM _ hi) h
  · exact not_inRange_of_apart rG rN base_nw hi h
  · unfold NoWrap at rN
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega

/-- A block byte misses `free`'s frame. -/
theorem FX.missBlk {m d : MachineData} (hpre : Pre m) {v : BitVec 64} (hsp : rspOf d = Bm m + BitVec.ofNat 64 32)
    (hF : ∀ i < 16 * cnt m, m.dmem.get? (v + BitVec.ofNat 64 i) = none) {i : Nat} (hi : i < 8 * lenOf m) :
    ¬FX m v d (blkOf m + BitVec.ofNat 64 i) := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  have hw := win_toNat hpre hsp
  obtain ⟨kM, kN, -, -, -⟩ := hpre.win (b := win d) (k := stack) (by omega) (by unfold wN; omega)
  rintro (h | h | h)
  · exact fresh_miss hF (hpre.bMap _ hi) h
  · exact not_inRange_of_apart hpre.bG hpre.bNw base_nw hi h
  · exact not_inRange_of_apart (apart_sub hpre.bW (Nat.le_refl _) (Nat.le_refl _) (by omega) (by unfold wN; omega))
      hpre.bNw kN hi h

/-- `free`'s frame is in `Fr`. -/
theorem FX.fr {m d : MachineData} (hpre : Pre m) {v : BitVec 64} (hsp : rspOf d = Bm m + BitVec.ofNat 64 32)
    (hF : ∀ i < 16 * cnt m, m.dmem.get? (v + BitVec.ofNat 64 i) = none) {q : BitVec 64} (h : FX m v d q) :
    Fr m q := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  have hw := win_toNat hpre hsp
  rcases h with h | h | h
  · refine .inr (.inr (.inr (.inr ?_)))
    have e : v + BitVec.ofNat 64 (q - v).toNat = q := by
      rw [ofNat_toNat64, BitVec.add_comm]; exact BitVec.sub_add_cancel q v
    have := hF _ h
    rwa [e] at this
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl (inR_sub (hpre.wNw.mono (by unfold wN; omega)) (by unfold NoWrap; omega) (by omega)
      (by omega) h)))

/-- The frame from 32 is in `Fr`. -/
theorem fr32' {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (Bm m + BitVec.ofNat 64 32) 144 q) :
    Fr m q := frS_fr (w32in hpre h)

/-- A block byte misses the frame from 32. -/
theorem blk_miss32 {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 8 * lenOf m) :
    ¬InRange (Bm m + BitVec.ofNat 64 32) 144 (blkOf m + BitVec.ofNat 64 i) := fun h => by
  obtain ⟨-, rN, -, rB, -⟩ := hpre.bm
  exact not_inRange_of_apart rB.symm hpre.bNw rN hi (h.widen0 (by omega) rN)

end

end

end X86.Pilot.TfB
