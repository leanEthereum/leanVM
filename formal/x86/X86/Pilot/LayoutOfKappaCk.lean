module

public import X86.Pilot.LayoutOfKappaKit2

/-!
# `cpu::layout::layout_of`: `col_kappa_sources`' precondition

At the call (RSP 8 below the frame's base, `out` the frame's 144): its stack inside the window, `out` in the frame,
its four tables as at the entry (`ckPre`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [XHostV] [AllocModel]

/-- An object's bytes as at the entry. -/
theorem ob_bytes {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) {o : Ob}
    (ho : o.ok) {bs : List UInt8} (hl : bs.length = (oAt o).2) (hb : BytesAt m.dmem (oAt o).1 bs) :
    BytesAt d (oAt o).1 bs := fun i hi =>
  (ob_get hpre hf (hpre.obMap o ho) (hpre.obNw o ho) (hpre.obW o ho) (hpre.obG o ho) (hpre.obO o ho) i
    (by omega)).trans (hb i hi)

/-- An object apart from a range inside the window. -/
theorem ob_apart {m : MachineData} (hpre : Pre m) {o : Ob} (ho : o.ok) {a : BitVec 64} {n : Nat}
    (h1 : (W m).toNat ≤ a.toNat) (h2 : a.toNat + n ≤ (W m).toNat + wN + 8) : Apart (oAt o).1 (oAt o).2 a n := by
  have hw := hpre.obW o ho
  unfold Apart at hw ⊢
  omega

/-- **`col_kappa_sources`' precondition** at its entry `d1`. -/
theorem ckPre {m : MachineData} (hpre : Pre m) {d1 : MachineData} (hfr : SameOutside m.dmem d1.dmem (Wr m))
    (hk : Kept m.dmem d1.dmem) (hdf : d1.df = false) (hsp : rspOf d1 = F m - 8#64)
    (hdi : reg d1 .rdi = F m + 144#64) : ColKappa.Pre d1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hs : (rspOf d1).toNat = (F m).toNat - 8 := by
    rw [hsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hW : (MallocKit.W 32 d1).toNat = (W m).toNat + 3120 := by
    unfold MallocKit.W; rw [toNat_below (by omega), hs]; omega
  have hWe : MallocKit.W 32 d1 = W m + BitVec.ofNat 64 3120 :=
    BitVec.eq_of_toNat_eq (by rw [hW, toNat_add_ofNat _ _ (by omega)])
  have hO : (ColKappa.outOf d1).toNat = (F m).toNat + 144 := by
    unfold ColKappa.outOf; rw [hdi]; exact toNat_add_ofNat _ _ (by omega)
  have oa : ∀ {o : Ob}, o.ok → Apart (oAt o).1 (oAt o).2 (ColKappa.outOf d1) 24 := fun ho =>
    ob_apart hpre ho (by omega) (by omega)
  have ow : ∀ {o : Ob}, o.ok → Apart (oAt o).1 (oAt o).2 (MallocKit.W 32 d1) (stack + 40) := fun ho =>
    ob_apart hpre ho (by omega) (by omega)
  have ap : ∀ {o o' : Ob}, o.ok → o'.ok → o ≠ o' → Apart (oAt o).1 (oAt o).2 (oAt o').1 (oAt o').2 :=
    fun ho ho' hne => hpre.obAp _ _ ho ho' hne
  have hoM : Mapped d1.dmem (ColKappa.outOf d1) 24 := by
    unfold ColKappa.outOf
    rw [hdi]
    have := hpre.wMap.shift (o := wN - 936 + 144) (n' := 24) (by omega)
    rw [show W m + BitVec.ofNat 64 (wN - 936 + 144) = F m + BitVec.ofNat 64 144 from
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)] at this
    exact this.of_kept hk
  exact {
    stk := ⟨by omega, by rw [hWe]; exact (hpre.wMap.shift (by omega)).of_kept hk, by unfold NoWrap; omega,
      by unfold Apart; omega, hdf⟩
    oMap := hoM
    oNw := by unfold NoWrap; omega
    oW := by unfold Apart; omega
    oG := by unfold Apart; omega
    bAt := ob_bytes hpre hfr (o := .bases) trivial rfl hpre.basesAt
    bNw := hpre.obNw .bases trivial
    bW := ow (o := .bases) trivial
    bG := hpre.obG .bases trivial
    bO := oa (o := .bases) trivial
    wAt := ob_bytes hpre hfr (o := .widths) trivial rfl hpre.widthsAt
    wNw := hpre.obNw .widths trivial
    wW := ow (o := .widths) trivial
    wG := hpre.obG .widths trivial
    wO := oa (o := .widths) trivial
    pAt := ob_bytes hpre hfr (o := .ck2) trivial rfl hpre.ck2At
    pNw := hpre.obNw .ck2 trivial
    pW := ow (o := .ck2) trivial
    pG := hpre.obG .ck2 trivial
    pO := oa (o := .ck2) trivial
    qAt := ob_bytes hpre hfr (o := .ck3) trivial rfl hpre.ck3At
    qNw := hpre.obNw .ck3 trivial
    qW := ow (o := .ck3) trivial
    qG := hpre.obG .ck3 trivial
    qO := oa (o := .ck3) trivial
    bw := ap (o := .bases) (o' := .widths) trivial trivial (by decide)
    bp := ap (o := .bases) (o' := .ck2) trivial trivial (by decide)
    bq := ap (o := .bases) (o' := .ck3) trivial trivial (by decide)
    wp := ap (o := .widths) (o' := .ck2) trivial trivial (by decide)
    wq := ap (o := .widths) (o' := .ck3) trivial trivial (by decide)
    pq := ap (o := .ck2) (o' := .ck3) trivial trivial (by decide) }

end

end X86.Pilot.LayoutOf
