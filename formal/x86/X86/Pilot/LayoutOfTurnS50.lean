module

public import X86.Pilot.LayoutOfTurnDefs
public import X86.Pilot.LayoutOfKappaCk
public import X86.Pilot.ImageFacts

/-!
# `cpu::layout::layout_of`: a turn's `Table::padding`

From the tables' loop head at `t`: the order's byte `t`, `Table::padding(t)` into the frame's 344 (`stepT50`, to
`P55`). `Table::padding`'s precondition at the call (`padPre`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- A one-byte load of the environment. -/
theorem load1b [Labels] (E : Env) (r off : Nat) :
    E.load r off 1 = BitVec.ofNat 64 ((E.mem0.get? (E.base r + BitVec.ofNat 64 off)).getD 0).toNat := by
  show BitVec.ofInt 64 (Int.ofBytes [(E.mem0.get? (E.base r + BitVec.ofNat 64 (off + 0))).getD 0]) = _
  rw [ofBytes_natCast, BitVec.ofInt_natCast, Nat.add_zero]
  show BitVec.ofNat 64 (Nat.ofBytes [] * 256 + _) = _
  rw [show Nat.ofBytes [] = 0 from rfl, Nat.zero_mul, Nat.zero_add]

theorem zext_t {t : Nat} (ht : t < 6) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (UInt8.ofNat t).toNat) = BitVec.ofNat 64 t := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem width_get (t : Nat) (ht : t < 6) :
    BitVec.ofNat 64 (Nat.ofBytes ((ColKappa.widthsBytes.drop (8 * t)).take 8)) =
      BitVec.ofNat 64 (Padding.widths.getD t 0) := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem widths_eq : Padding.widths = widths := rfl

variable [XHost] [AllocModel]

/-- **`Table::padding`'s precondition** at its entry `d1` (RSP 8 below the frame, `out` the frame's 344). -/
theorem padPre {m : MachineData} (hpre : Pre m) {d1 : MachineData} (hfr : SameOutside m.dmem d1.dmem (Wr m))
    (hk : Kept m.dmem d1.dmem) (hdf : d1.df = false) (hsp : rspOf d1 = F m - 8#64)
    (hdi : reg d1 .rdi = F m + 344#64) {t : Nat} (ht : t < 6) (hsi : reg d1 .rsi = BitVec.ofNat 64 t) :
    Padding.Pre d1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hs : (rspOf d1).toNat = (F m).toNat - 8 := by
    rw [hsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hW : (Padding.W d1).toNat = (W m).toNat + 1960 := by
    unfold Padding.W; rw [toNat_below (by omega), hs]; omega
  have hWe : Padding.W d1 = W m + BitVec.ofNat 64 1960 :=
    BitVec.eq_of_toNat_eq (by rw [hW, toNat_add_ofNat _ _ (by omega)])
  have hO : (Padding.outOf d1).toNat = (F m).toNat + 344 := by
    unfold Padding.outOf; rw [hdi]; exact toNat_add_ofNat _ _ (by omega)
  have hoM : Mapped d1.dmem (Padding.outOf d1) 24 := by
    unfold Padding.outOf
    rw [hdi]
    have := hpre.wMap.shift (o := wN - 936 + 344) (n' := 24) (by omega)
    rw [show W m + BitVec.ofNat 64 (wN - 936 + 344) = F m + BitVec.ofNat 64 344 from
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)] at this
    exact this.of_kept hk
  have hwb : BytesAt d1.dmem (lab widthsL) ColKappa.widthsBytes :=
    ob_bytes hpre hfr (o := .widths) trivial rfl hpre.widthsAt
  have hrb := ob_bytes hpre hfr (o := .rc) trivial rfl hpre.rcAt
  have hwa : Apart (oAt .widths).1 (oAt .widths).2 (Padding.W d1) (stack + 1200) :=
    ob_apart hpre (o := .widths) trivial (by rw [hW]; omega) (by rw [hW]; omega)
  have hra : Apart (oAt .rc).1 (oAt .rc).2 (Padding.W d1) (stack + 1200) :=
    ob_apart hpre (o := .rc) trivial (by rw [hW]; omega) (by rw [hW]; omega)
  exact {
    t6 := by unfold Padding.tOf; rw [hsi, BitVec.toNat_ofNat]; omega
    sp := by omega
    al := by have := hpre.al; omega
    wMap := by rw [hWe]; exact (hpre.wMap.shift (by omega)).of_kept hk
    wNw := by unfold NoWrap; omega
    wG := by unfold Apart; omega
    df := hdf
    oMap := hoM
    oNw := by unfold NoWrap; omega
    oW := by unfold Apart; omega
    oG := by unfold Apart; omega
    nMap := fun i hi => by
      have := hwb i (by rw [show ColKappa.widthsBytes.length = 48 by decide]; exact hi)
      rw [show lab widthsL = KeccakF.tbl Padding.nL from rfl] at this
      rw [this]; rfl
    nNw := hpre.obNw .widths trivial
    nW := hwa
    nAt := fun t ht => by
      rw [show KeccakF.tbl Padding.nL = lab widthsL from rfl, ImageFacts.word_of_bytesAt (hwb.drop (8 * t)) (by
        show 8 ≤ (ColKappa.widthsBytes.drop (8 * t)).length
        rw [List.length_drop, show ColKappa.widthsBytes.length = 48 by decide]; omega)]
      exact width_get t ht
    rcAt := hrb
    rcNw := hpre.obNw .rc trivial
    rcW := hra }

end

end X86.Pilot.LayoutOf
