module

public import X86.Pilot.EqTabDisp

/-!
# `multilinear::eq_table`: words kept, as numbers

A word or a table outside a change, the change stated on addresses as numbers (`wkeep`, `tbl_keep`).
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel
open X86.Pilot.EqTableSerial (El TblAt)

@[expose] public section

/-- A word outside a change. -/
theorem wkeep {d d' : DataMem} {R : BitVec 64 → Prop} (hf : SameOutside d d' R) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (h : ∀ x : BitVec 64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → ¬R x) :
    word d' a = word d a :=
  hf.word fun j hj => h _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega)

/-- A table outside a change. -/
theorem tbl_keep {d d' : DataMem} {R : BitVec 64 → Prop} (hf : SameOutside d d' R) {o : BitVec 64} {f : Nat → El}
    {N : Nat} (hN : o.toNat + 16 * N ≤ 2 ^ 64)
    (hR : ∀ x : BitVec 64, o.toNat ≤ x.toNat → x.toNat < o.toNat + 16 * N → ¬R x) (ht : TblAt d o f N) :
    TblAt d' o f N := fun j hj => by
  obtain ⟨e0, e8⟩ := ht j hj
  have h1 : (o + BitVec.ofNat 64 (16 * j)).toNat = o.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have h2 : (o + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8).toNat = o.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat _ _ (by omega), h1]
  refine ⟨(wkeep hf (by omega) fun x x1 x2 => hR x (by omega) (by omega)).trans e0,
    (wkeep hf (by omega) fun x x1 x2 => hR x (by omega) (by omega)).trans e8⟩

/-- A mapped range outside what a call freed. -/
theorem mapped_out {d d' : DataMem} {R : BitVec 64 → Prop}
    (hk : ∀ x, ¬R x → (d.get? x).isSome → (d'.get? x).isSome) {a : BitVec 64} {n : Nat} (hm : Mapped d a n)
    (hn : NoWrap a n) (hR : ∀ x : BitVec 64, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → ¬R x) : Mapped d' a n :=
  fun i hi => by
    unfold NoWrap at hn
    exact hk _ (hR _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
      (hm i hi)

section
variable [XHostV] [AllocModel]

open X86.Pilot.EqTableSerial (outOf nOf)

/-- The numbers of the exit. -/
structure XN (D : Nat) (m : MachineData) : Prop where
  bN : (B m).toNat = (rspOf m).toNat - 112
  zR : Z D (nOf m) ≤ (rspOf m).toNat
  r8 : (rspOf m).toNat + 8 ≤ 2 ^ 64
  kN : (K D m).toNat = (rspOf m).toNat - Z D (nOf m)
  zB : 112 + stack + D + 176 ≤ Z D (nOf m)
  bg : base.toNat + size ≤ 2 ^ 64
  hBG : (B m).toNat + 120 ≤ base.toNat ∨ base.toNat + size ≤ (B m).toNat
  hBo : (B m).toNat + 120 ≤ (outOf m).toNat ∨ (outOf m).toNat + 24 ≤ (B m).toNat
  oG : (outOf m).toNat + 24 ≤ base.toNat ∨ base.toNat + size ≤ (outOf m).toNat
  oW : (outOf m).toNat + 24 ≤ (K D m).toNat ∨ (K D m).toNat + (Z D (nOf m) + 8) ≤ (outOf m).toNat
  oN : (outOf m).toNat + 24 ≤ 2 ^ 64
  wN : (K D m).toNat + (Z D (nOf m) + 8) ≤ 2 ^ 64

theorem xn {D : Nat} {m : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m) : XN D m := by
  obtain ⟨hBN, -, -, hBG, hBo, -⟩ := frame hpre
  have hN := nums hpre
  have hz := z_rec D (n := nOf m) (by omega)
  have zS := hN.zS
  have zB : 112 + stack + D + 176 ≤ Z D (nOf m) := by
    have : 1 ≤ nOf m / 10 := by omega
    unfold Z
    omega
  have bg := base_nw (self := ‹AllocModel›)
  have oG := hpre.oG
  have oW := hpre.oW
  have oN := hpre.oNw
  have wN := hpre.wNw
  unfold Apart at hBG hBo oG oW
  unfold NoWrap at bg oN wN
  exact ⟨hBN, hN.zR, hN.r8, hN.kN, zB, bg, hBG, hBo, oG, oW, oN, wN⟩

/-- A block fresh against the entry, as numbers: apart from the stack, the output and the registry. -/
theorem blkN {D : Nat} {m : MachineData} (hpre : Pre D m) {d : DataMem} {p : BitVec 64} {n : Nat}
    (hF : Fresh m.dmem d p n) (hn : 0 < n) :
    p.toNat + n ≤ 2 ^ 64 ∧
      (p.toNat + n ≤ (K D m).toNat ∨ (K D m).toNat + (Z D (nOf m) + 8) ≤ p.toNat) ∧
      (p.toNat + n ≤ (outOf m).toNat ∨ (outOf m).toNat + 24 ≤ p.toNat) ∧
      (p.toNat + n ≤ base.toNat ∨ base.toNat + size ≤ p.toNat) := by
  have hN := nums hpre
  have zS := hN.zS
  have a1 := AllocZeroed.fresh_apart hF hn hpre.wMap (by omega) hpre.wNw
  have a2 := AllocZeroed.fresh_apart hF hn hpre.oMap (by decide) hpre.oNw
  have a3 := hF.2.2.2
  have a0 := hF.1
  unfold Apart at a1 a2 a3
  unfold NoWrap at a0
  exact ⟨a0, a1, a2, a3⟩

end

end

end X86.Pilot.EqTab
