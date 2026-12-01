module

public import X86.Pilot.ExecScalarsSetupSKit
public import X86.Pilot.ExecScalarsSetupWalks2
public import X86.Pilot.ExecScalarsReadPre
public import X86.Pilot.ExecScalarsLinkBGoi
public import X86.Pilot.ExecScalarsLinkBGoiM
public import X86.Pilot.ExecScalarsLinkBGrowPre
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the inline `GPow::new` and `get_or_insert` (`S79Ok`)

`w58` from `malloc`'s return: the powers' buffer's word 1, the header at frame offset 64 (`hdrW`), then
`get_or_insert(Fr + 120, 1, 0)` on the empty coarse map; after it (`GPowX.MapOk.post`, `mapOf_step`) the map is
the model's step on the empty one, its table fresh, and the header `GNewHdr`.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars_3f9f3033
open X86.Pilot.RustAllocKit

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- The empty map decodes to `mapE`. -/
theorem mapOf_empty {d : DataMem} {h : BitVec 64} (hn : GPowX.mN d h = 0) (hl : GPowX.mL d h = 0) :
    mapOf d h = mapE := by
  unfold mapOf mapE
  rw [hn, hl]
  simp

/-- An empty map's header (cap 0, pointer 8, size 0, length 0) is `MapOk`. -/
theorem mapOk_empty {d : DataMem} {h : BitVec 64} (hM : Mapped d h 32) (hN : NoWrap h 32) (hG : Apart h 32 base size)
    (h0 : word d h = 0#64) (h16 : word d (h + BitVec.ofNat 64 16) = 0#64)
    (h24 : word d (h + BitVec.ofNat 64 24) = 0#64) : GPowX.MapOk d h := by
  have hn : GPowX.mN d h = 0 := by unfold GPowX.mN; rw [h16]; rfl
  have hl : GPowX.mL d h = 0 := by unfold GPowX.mL; rw [h24]; rfl
  refine ⟨hM, hN, hG, h0.trans h16.symm, fun h => absurd hn h, by rw [hn]; decide, by rw [hl]; decide, ?_,
    fun h => absurd hn h⟩
  rw [hn, hl]
  exact Nat.le_refl _

omit [AllocModel] in
theorem andz0 {x : BitVec 64} (h : x ≠ 0) : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) 0#64 = false := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.and_self]
  simpa using h

omit [AllocModel] in
/-- A fresh range is apart from a mapped one. -/
theorem apF {d : DataMem} {p b : BitVec 64} {n k : Nat} (hnw : NoWrap p n) (hn : 0 < n) (hk : 0 < k)
    (hfr : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (hb : Mapped d b k) : Apart p n b k :=
  ExecGrow.apart_fresh hnw hn hk hfr hb

omit [AllocModel] in
/-- A byte of a fresh range is not data memory. -/
theorem inF {d : DataMem} {p q : BitVec 64} {n : Nat} (hfr : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (h : InRange p n q) : d.get? q = none := by
  obtain ⟨hi, hq⟩ := inRange_eq h
  rw [← hq]
  exact hfr _ hi

omit [AllocModel] in
theorem nk {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some b =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

omit [AllocModel] in
theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  obtain ⟨hi, hq⟩ := inRange_eq h
  rw [← hq]
  exact hm _ hi

omit [AllocModel] in
theorem add2 (a : BitVec 64) (o i : Nat) : a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]


section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

/-- `F8 + o` as a number. -/
theorem f8o {o : Nat} (h : o < 1752) : (F8 m + BitVec.ofNat 64 o).toNat = (F8 m).toNat + o := by
  have hF := (f8_ok hs).2
  unfold NoWrap at hF
  exact X86.Sym.toNat_add_ofNat _ _ (by omega)

/-- A window byte is data memory at the entry. -/
theorem win_some {q : BitVec 64} (h : InRange (Wn m) nWn q) : (m.dmem.get? q).isSome := by
  obtain ⟨hi, hq⟩ := inRange_eq h
  rw [← hq]
  exact hs.wMap _ (by unfold nWn at hi; omega)

/-- `Fr + o` from `F8`. -/
theorem fr_f8 (o : Nat) : at' (Fr m) o = F8 m + BitVec.ofNat 64 (8 + o) := (f8_at hs o).symm

/-- A `get_or_insert`'s stack byte (called from `F8`) is below `F8`. -/
theorem wr_below {d1 : MachineData} (hr : rspOf d1 = F8 m) {q : BitVec 64} (h : InRange (WR 160 d1) (stack + 192) q) :
    InRange (Wn m) nWn q ∧ q.toNat < (F8 m).toNat := by
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have ew : (WR 160 d1).toNat = (F8 m).toNat - (stack + 192) := by
    unfold WR; rw [hr, toNat_below (by omega)]
  rw [X86.Sym.inRange_iff (by omega)] at h
  exact ⟨win_of hs (by omega) (by omega), by omega⟩

end

variable [XHostV]

end

end X86.Pilot.ExecScalarsSetup
