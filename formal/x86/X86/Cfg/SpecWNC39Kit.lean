module

public import X86.Cfg.SpecWNC39Iface
public import X86.Cfg.SpecWKit
public import X86.Cfg.Tac2
public import X86.Pilot.NC39AKit

/-!
# `eq_sums`' fold block task: the confined steps' covers

What every walk of the task writes, inside `NC39Iface.Wt`: the frame's words (`wtG`), an element of a vector's block
(not data memory at the entry, `wtBlk`), output slot `b` (`wtOut`).
-/

namespace X86.Pilot.NC39Model

open X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

omit [XHostV] in
/-- A block allocated since the entry: its bytes were not data memory then. -/
theorem blk_none {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hB : Blk m d p n) {q : BitVec 64}
    (hq : InRange p n q) : m.dmem.get? q = none := by
  have h := hB.fresh _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h

/-- The frame's words below the pushes' end: in the stack window. -/
theorem wtG {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (G m).toNat + 8 ≤ a.toNat)
    (h2 : a.toNat < (G m).toNat + 328) : NC39Iface.Wt m a := by
  have hs := hpre.sp
  have hk := hpre.kNw
  unfold NoWrap at hk
  have e1 : (G m).toNat = (rspOf m).toNat - 328 := toNat_below (show 328 ≤ (rspOf m).toNat by omega_only [hs])
  have e2 : (T m).toNat = (rspOf m).toNat - (stack + 400) := toNat_below hs
  exact .inr (.inl (inRange_of_nat hk (by omega_only [e1, e2, h1, hs]) (by omega_only [e1, e2, h2, hs])))

omit [XHostV] in
/-- Bytes `[o, o + 16)` of a block of `n ≥ o + 16` bytes allocated since the entry: not data memory at the entry. -/
theorem wtBlk {m : MachineData} {d : DataMem} {p : BitVec 64} {n o : Nat} (hB : Blk m d p n) (ho : o + 16 ≤ n)
    (a : BitVec 64) (h1 : (p + BitVec.ofNat 64 o).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (p + BitVec.ofNat 64 o).toNat + 16) : NC39Iface.Wt m a := by
  have hnw := hB.nw
  unfold NoWrap at hnw
  have e : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega_only [hnw, ho])
  exact .inr (.inr (blk_none hB (inRange_of_nat hnw (by omega_only [e, h1]) (by omega_only [e, h2, ho]))))

/-- Output slot `b` of the range. -/
theorem wtOut {m : MachineData} (hpre : Pre m) {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m) (a : BitVec 64)
    (h1 : (outE m b).toNat + 0 ≤ a.toNat) (h2 : a.toNat < (outE m b).toNat + 24) : NC39Iface.Wt m a := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have e := NC39A.out_nat hpre hs hb (o := 0) (by decide)
  rw [BitVec.add_zero] at e
  have hie : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  exact .inl (inRange_of_nat o0 (by omega_only [e, h1]) (by omega_only [e, h2, hie]))

end

end X86.Pilot.NC39Model
