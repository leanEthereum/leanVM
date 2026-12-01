module

public import X86.Pilot.LayoutOfEntKit

/-!
# `cpu::layout::layout_of`: `boundary_blocks`' precondition at its calls

At a call from the frame (RSP `F - 8`, the result at a frame header `F + o`), after writes the function may do, the
callee's window, the result, its constants and `g_pow`'s tables are as `Boundary.Pre` needs (`bpre`): all inside, or
apart from, the function's window, as `Pre` gives them. A read-only object's bytes as at the entry (`bytes_keep`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Cfg

@[expose] public section

theorem apart_sub {a b b' : BitVec 64} {n k k' : Nat} (h : Apart a n b k) (h1 : b.toNat ≤ b'.toNat)
    (h2 : b'.toNat + k' ≤ b.toNat + k) : Apart a n b' k' := by
  unfold Apart at *; omega

variable [AllocModel] [XHostV]

/-- A read-only object's bytes after writes the function may do. -/
theorem bytes_keep {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) {o : Ob}
    (hok : o.ok) {bs : List UInt8} (hb : BytesAt m.dmem (oAt o).1 bs) (hl : bs.length ≤ (oAt o).2) :
    BytesAt d (oAt o).1 bs := fun i hi => by
  rw [ob_get hpre hf (hpre.obMap o hok) (hpre.obNw o hok) (hpre.obW o hok) (hpre.obG o hok) (hpre.obO o hok) i
    (by omega)]
  exact hb i hi

/-- **`boundary_blocks`' precondition** at a call from the frame, its result at `F + o`. -/
theorem bpre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (Wr m)) (hdf : d.df = m.df) (hsp : rspOf d = F m - 8#64) {o : Nat}
    (ho1 : 272 ≤ o) (ho2 : o + 24 ≤ 344) (hdi : reg d .rdi = F m + BitVec.ofNat 64 o) : Boundary.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hs1 : (rspOf d).toNat = (F m).toNat - 8 := by
    rw [hsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hWb : (Boundary.W d).toNat = (F m).toNat - 8 - (stack + 200 + 128) := by
    unfold Boundary.W winBase; rw [toNat_below (by omega), hs1]
  have hWbe : Boundary.W d = W m + BitVec.ofNat 64 (wN - 944 - (stack + 200 + 128)) :=
    BitVec.eq_of_toNat_eq (by rw [hWb, toNat_add_ofNat _ _ (by omega)]; omega)
  have hFo : (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hFoe : F m + BitVec.ofNat 64 o = W m + BitVec.ofNat 64 (wN - 936 + o) :=
    BitVec.eq_of_toNat_eq (by rw [hFo, toNat_add_ofNat _ _ (by omega)]; omega)
  have h128 : (rspOf d - BitVec.ofNat 64 128).toNat = (F m).toNat - 8 - 128 := by
    rw [toNat_below (by omega), hs1]
  have h128e : rspOf d - BitVec.ofNat 64 128 = W m + BitVec.ofNat 64 (wN - 936 - 8 - 128) :=
    BitVec.eq_of_toNat_eq (by rw [h128, toNat_add_ofNat _ _ (by omega)]; omega)
  have hob : ∀ (x : Ob), x.ok → (oAt x).1.toNat + (oAt x).2 ≤ (W m).toNat ∨ (W m).toNat + (wN + 8) ≤ (oAt x).1.toNat :=
    fun x hx => hpre.obW x hx
  have hobG : ∀ (x : Ob), x.ok → (oAt x).1.toNat + (oAt x).2 ≤ base.toNat ∨ base.toNat + size ≤ (oAt x).1.toNat :=
    fun x hx => hpre.obG x hx
  have hobN : ∀ (x : Ob), x.ok → (oAt x).1.toNat + (oAt x).2 ≤ 2 ^ 64 := fun x hx => hpre.obNw x hx
  have hap : ∀ {x y : Ob}, x.ok → y.ok → x ≠ y → Apart (oAt x).1 (oAt x).2 (oAt y).1 (oAt y).2 :=
    fun hx hy hne => hpre.obAp _ _ hx hy hne
  have aW : ∀ (x : Ob), x.ok → Apart (oAt x).1 (oAt x).2 (Boundary.W d) (stack + 336) := fun x hx => by
    have := hob x hx; unfold Apart; omega
  have aO : ∀ (x : Ob), x.ok → Apart (oAt x).1 (oAt x).2 (Boundary.outOf d) 24 := fun x hx => by
    have := hob x hx; unfold Apart Boundary.outOf; rw [hdi, hFo]; omega
  have hmap : ∀ (x : Ob), x.ok → Mapped d.dmem (oAt x).1 (oAt x).2 := fun x hx => (hpre.obMap x hx).of_kept hk
  have hal := fb_al hpre
  have hFb : (Fb m).toNat + 16 = (F m).toNat := by omega_only [g1, g2, g3, g5]
  refine ⟨⟨by omega_only [hs1, g1, g3, g5], ?_,
    by unfold NoWrap; rw [show winBase d 128 200 = Boundary.W d from rfl, hWb]; omega_only [g1, g3, g4, g5],
    by unfold Apart; rw [show winBase d 128 200 = Boundary.W d from rfl, hWb]; omega_only [hwG, g0, g1, g3, g5],
    hdf.trans hpre.df⟩, ?_, by rw [hs1]; omega_only [hal, hFb, g1, g3, g5], ?_,
    by unfold NoWrap Boundary.outOf; rw [hdi, hFo]; omega_only [g1, g4, ho2],
    by unfold Apart Boundary.outOf; rw [hdi, hFo, hWb]; omega_only [g1, g3, g5, ho1],
    by unfold Apart Boundary.outOf; rw [hdi, hFo]; omega_only [hwG, g0, g1, g3, g5, ho1, ho2],
    bytes_keep hpre hf (o := .bA) trivial hpre.bAAt (by show Boundary.aBytes.length ≤ 32; decide),
    hpre.obNw .bA trivial, aW .bA trivial,
    hpre.obG .bA trivial, aO .bA trivial, bytes_keep hpre hf (o := .bC) trivial hpre.bCAt
      (by show Boundary.cBytes.length ≤ 4; decide),
    hpre.obNw .bC trivial, aW .bC trivial, hpre.obG .bC trivial, aO .bC trivial, hap (x := .bA) (y := .bC) trivial
      trivial (by decide), hmap .gLo trivial, hpre.obNw .gLo trivial, hmap .gHi trivial, hpre.obNw .gHi trivial,
    bytes_keep hpre hf (o := .gM) trivial hpre.gMAt (by show GPow.mBytes.length ≤ 8; decide),
    hpre.obNw .gM trivial, aW .gLo trivial,
    aW .gHi trivial, aW .gM trivial, hap (x := .gLo) (y := .gHi) trivial trivial (by decide)⟩
  · rw [show winBase d 128 200 = Boundary.W d from rfl, hWbe]; exact (hpre.wMap.shift (by omega)).of_kept hk
  · rw [h128e]; exact (hpre.wMap.shift (by omega)).of_kept hk
  · unfold Boundary.outOf; rw [hdi, hFoe]; exact (hpre.wMap.shift (by omega)).of_kept hk

end

end X86.Pilot.LayoutOf
