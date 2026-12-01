module

public import X86.Pilot.PairValuesCallKit
public import X86.Pilot.PairValuesTurn

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): what the written path's calls keep, and the pair's tail

Frame bytes outside `transpose_bytes`' output and stack (`tb_notin`) and outside `map_sums`' frame and output
(`ms_notin`); the rows' bytes off our stack (`rows_notWl`). `pair_tail`: from the call of `Summand::pair` over the
rows' halves (RSP at `F0 + 24`, the output at frame 96), through 244, to the tail.
-/

namespace X86.Pilot.PairValuesRoundKit

open X86.Sym X86.Code.F.Table_pair_values_4db91217 X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesStore X86.Pilot.PairValuesTurn
open X86.Pilot.PairValuesCongr (Xo V_congr RowsOk_congr)

@[expose] public section

variable [XHostV]

theorem fb_nat {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 5632) :
    (FB m + BitVec.ofNat 64 o).toNat = (F0 m).toNat + 32 + o := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame byte outside `transpose_bytes`' output (frame 448 to 1472) is not written by it. -/
theorem tb_notin {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = F0 m + BitVec.ofNat 64 24)
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 448) {o : Nat} (ho : o < 448 ∨ 1472 ≤ o) (ho' : o < 5632) :
    ¬(InRange (TransposeBytes.outOf d) 1024 (FB m + BitVec.ofNat 64 o) ∨
      InRange (TransposeBytes.W d) 4304 (FB m + BitVec.ofNat 64 o)) := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  have hs : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hW : (TransposeBytes.W d).toNat = (F0 m).toNat - 4280 := by
    unfold TransposeBytes.W
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    omega
  have hf := fb_nat hpre (o := o) (by omega)
  have h448 := fb_nat hpre (o := 448) (by omega)
  rintro (h | h)
  · rw [show TransposeBytes.outOf d = FB m + BitVec.ofNat 64 448 from hdi, inRange_iff (by omega), hf, h448] at h
    omega
  · rw [inRange_iff (by omega), hf, hW] at h
    omega

/-- A frame byte is not written by `map_sums` (its frame below `FB - 8`, its output in the rows). -/
theorem ms_notin {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = F0 m + BitVec.ofNat 64 24)
    {P : BitVec 64} (h9 : d.regs.get64 .r9 = P) (hP : P.toNat + 1024 ≤ 2 ^ 64)
    (hPf : Apart P 1024 (F0 m) 5664) {o : Nat} (ho : o < 5632) :
    ¬(InRange (MapSums.Fb d) 6472 (FB m + BitVec.ofNat 64 o) ∨
      InRange (MapSums.outA d) 1024 (FB m + BitVec.ofNat 64 o)) := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  have hs : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hFb : (MapSums.Fb d).toNat = (F0 m).toNat - 6448 := by
    unfold MapSums.Fb
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    omega
  have hf := fb_nat hpre (o := o) (by omega)
  unfold Apart at hPf
  rintro (h | h)
  · rw [inRange_iff (by omega), hf, hFb] at h
    omega
  · rw [show MapSums.outA d = P from h9, inRange_iff hP, hf] at h
    omega

/-- The rows' bytes are off our stack. -/
theorem rows_notWl {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 16 * rowsN m) :
    ¬Wl m (rowsP m + BitVec.ofNat 64 o) := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  have rk := hpre.rK
  have rn := hpre.rNw
  unfold Apart at rk
  unfold NoWrap at rn
  rw [Wl, toNat_add_ofNat _ _ (by omega)]
  omega

end

end X86.Pilot.PairValuesRoundKit
