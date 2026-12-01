module

public import X86.Pilot.TWPCDefs
public import X86.Pilot.PairValuesCalls

/-!
# `write_pairs`' task semantics from `pair_values`: what a call reads, through `Same`

At a call `c` with `Same c c0` (its arguments `c0`'s, its bytes on `c0`'s objects `c0`'s), everything
`pair_values`' model reads from the call is `c0`'s: `Source`'s words, the branch, the table's elements, the layer's
words, the block, the maps, the padding.
-/

namespace X86.Pilot.TWPC

open X86 X86.Sym X86.Pilot.PairValuesModel
open X86.Pilot.PairValuesCalls (elem_eq)

@[expose] public section

variable [XHostV] {c c0 : MachineData}

theorem Same.get (hS : Same c c0) {a : BitVec 64} {n : Nat} (ho : (a, n) ∈ objs c0) {k : Nat} (hk : k < n) :
    c.dmem.get? (a + BitVec.ofNat 64 k) = c0.dmem.get? (a + BitVec.ofNat 64 k) :=
  hS.mem _ ho k hk

theorem Same.word (hS : Same c c0) {a : BitVec 64} {n : Nat} (ho : (a, n) ∈ objs c0) {o : Nat} (h : o + 8 ≤ n) :
    X86.word c.dmem (a + BitVec.ofNat 64 o) = X86.word c0.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    rw [← add_ofNat_add]
    exact hS.mem _ ho (o + j) (by show o + j < n; omega)

theorem Same.word0 (hS : Same c c0) {a : BitVec 64} {n : Nat} (ho : (a, n) ∈ objs c0) (h : 8 ≤ n) :
    X86.word c.dmem a = X86.word c0.dmem a := by
  have := hS.word ho (o := 0) h
  rwa [BitVec.add_zero] at this

/-! ## The arguments and `Source` -/

section
variable (hS : Same c c0)
include hS

theorem e_src : srcP c = srcP c0 := hS.rdx
theorem e_sm : smP c = smP c0 := hS.rsi
theorem e_rowsP : rowsP c = rowsP c0 := hS.r8
theorem e_rowsN : rowsN c = rowsN c0 := congrArg BitVec.toNat hS.r9
theorem e_pN : pN c = pN c0 := congrArg BitVec.toNat hS.rcx
theorem e_nch : nch c = nch c0 := by unfold nch; rw [e_rowsN hS]

theorem e_sw {o : Nat} (h : o + 8 ≤ 160) : sw c o = sw c0 o := by
  unfold sw
  rw [e_src hS]
  exact hS.word m_src h

theorem e_tab : IsTab c ↔ IsTab c0 := by
  unfold IsTab
  rw [e_src hS, show wordN c.dmem (srcP c0) 4 = wordN c0.dmem (srcP c0) 4 from
    wordN_congr fun j hj => hS.get m_src (by omega)]

theorem e_tblP : tblP c = tblP c0 := e_sw hS (by decide)
theorem e_tblN : tblN c = tblN c0 := congrArg BitVec.toNat (e_sw hS (by decide))
theorem e_layP : layP c = layP c0 := e_sw hS (by decide)
theorem e_foldP : foldP c = foldP c0 := e_sw hS (by decide)
theorem e_padP : padP c = padP c0 := e_sw hS (by decide)
theorem e_padN : padN c = padN c0 := congrArg BitVec.toNat (e_sw hS (by decide))
theorem e_chW (e : Nat) {h : Nat} (hh : h < 2) : chW c e h = chW c0 e h := e_sw hS (by omega)

/-! ## The layer -/

section
variable (hR : Req c0) (ht : ¬IsTab c0)
include ht

theorem e_l0 : l0 c = l0 c0 := by
  unfold l0
  rw [e_layP hS]
  exact hS.word0 (m_lay ht) (by decide)

theorem e_l1 : l1 c = l1 c0 := by
  unfold l1
  rw [e_layP hS]
  exact hS.word (m_lay ht) (by decide)

theorem e_lw {o : Nat} (h : o + 8 ≤ 56) : lw c o = lw c0 o := by
  unfold lw
  rw [e_l0 hS ht]
  exact hS.word (m_hdr ht) h

theorem e_lg : lg c = lg c0 := by
  unfold lg
  rw [e_l0 hS ht, hS.get (m_hdr ht) (by decide : 24 < 56)]

theorem e_nb : nb c = nb c0 := by unfold nb; rw [e_lg hS ht]
theorem e_seg : seg c = seg c0 := by unfold seg; rw [e_pN hS, e_nb hS ht]
theorem e_gI : gI c = gI c0 := by unfold gI; rw [e_pN hS, e_nb hS ht]
theorem e_segs : segs c = segs c0 := by unfold segs; rw [e_lw hS ht (by decide)]
theorem e_wrt : wrt c = wrt c0 := by unfold wrt; rw [e_lw hS ht (by decide)]
theorem e_matW {t r : Nat} (ht' : t < 32) (hr : r < 16) : matW c t r = matW c0 t r := by
  unfold matW
  rw [e_foldP hS]
  exact hS.word (m_fold ht) (by omega)

/-! ## A written block -/

section
variable (hs : seg c0 < segs c0) (hw : gI c0 < wrt c0)
include hs hw

omit hs hw in
theorem e_elA : elA c = elA c0 := by unfold elA; rw [e_lw hS ht (by decide), e_gI hS ht]

theorem e_elW {o : Nat} (h : o + 8 ≤ 24) :
    X86.word c.dmem (lw c 8 + BitVec.ofNat 64 (24 * gI c + o)) =
      X86.word c0.dmem (lw c0 8 + BitVec.ofNat 64 (24 * gI c0 + o)) := by
  rw [add_ofNat_add, add_ofNat_add, show lw c 8 + BitVec.ofNat 64 (24 * gI c) = elA c from rfl,
    show lw c0 8 + BitVec.ofNat 64 (24 * gI c0) = elA c0 from rfl, e_elA hS ht]
  exact hS.word (m_elem ht hs hw) h

theorem e_blkP : blkP c = blkP c0 := by
  unfold blkP
  simp only [elem_eq]
  rw [← add_ofNat_add, ← add_ofNat_add, e_elW hS ht hs hw (by decide), e_seg hS ht, e_lw hS ht (by decide),
    e_l1 hS ht]

theorem e_blkB {x : Nat} (hx : x < 102400) : blkB c x = blkB c0 x := by
  unfold blkB X86.Pilot.VecBytes.memByte
  rw [e_blkP hS ht hs hw, hS.get (m_blk ht hs hw) hx]

theorem e_foldB {i b : Nat} (hi : i < 3200) (hb : b < 16) : foldB c i b = foldB c0 i b := by
  unfold foldB foldBit
  congr 1
  funext q
  rw [X86.Pilot.Gf2Affine.xorBits_congr fun t ht' => by
    rw [e_matW hS ht ht' hb, e_blkB hS ht hs hw (by omega)]]

end

/-! ## A padding block -/

section
variable (hs : seg c0 < segs c0) (hw : wrt c0 ≤ gI c0)
include hR hs hw

omit hR hs hw in
theorem e_padE : padE c = padE c0 := by unfold padE; rw [e_padP hS, e_seg hS ht]

theorem e_arrW {o : Nat} (h : o + 8 ≤ 56) : X86.word c.dmem (padE c + BitVec.ofNat 64 o) =
    X86.word c0.dmem (padE c0 + BitVec.ofNat 64 o) := by
  have hl := hR.lt ht hs hw
  rw [e_padE hS ht]
  unfold padE
  rw [← add_ofNat_add]
  exact hS.word (m_arr ht hs hw) (by omega)

theorem e_pvP : pvP c = pvP c0 := e_arrW hS hR ht hs hw (by decide)
theorem e_pvN : pvN c = pvN c0 := congrArg BitVec.toNat (e_arrW hS hR ht hs hw (by decide))
theorem e_padV {k cc : Nat} (hk : k < 2) (hc : cc < 2) : padV c k cc = padV c0 k cc :=
  e_arrW hS hR ht hs hw (by omega)

theorem e_padRow {i h : Nat} (hi : i < rowsN c0) (hh : h < 2) : padRow c i h = padRow c0 i h := by
  unfold padRow el
  rw [e_pvP hS hR ht hs hw]
  exact hS.word (m_pvr ht hs hw) (by omega)

end

end

/-! ## The table -/

section
variable (hR : Req c0) (ht : IsTab c0)
include hR ht

theorem e_tabLo {i h : Nat} (hi : i < 1600 * nch c0) (hh : h < 2) : tabLo c i h = tabLo c0 i h := by
  have hb := hR.bound ht
  unfold tabLo el
  rw [e_tblP hS, e_pN hS]
  unfold nch at hi
  exact hS.word (m_tbl ht) (by omega)

theorem e_tabHi {i h : Nat} (hi : i < 1600 * nch c0) (hh : h < 2) : tabHi c i h = tabHi c0 i h := by
  have hb := hR.bound ht
  unfold tabHi el
  rw [e_tblP hS, e_pN hS]
  unfold nch at hi
  exact hS.word (m_tbl ht) (by omega)

theorem e_tabW {i h : Nat} (hi : i < 1600 * nch c0) (hh : h < 2) : tabW c i h = tabW c0 i h := by
  unfold tabW tabAcc
  rw [e_tabLo hS hR ht hi hh, e_chW hS i (by decide : 0 < 2), e_chW hS i (by decide : 1 < 2),
    e_tabLo hS hR ht hi (by decide : 0 < 2), e_tabLo hS hR ht hi (by decide : 1 < 2),
    e_tabHi hS hR ht hi (by decide : 0 < 2), e_tabHi hS hR ht hi (by decide : 1 < 2)]

end

end

end

end X86.Pilot.TWPC
