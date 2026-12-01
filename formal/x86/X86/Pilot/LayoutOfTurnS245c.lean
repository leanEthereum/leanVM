module

public import X86.Pilot.LayoutOfTurnS245b

/-!
# `cpu::layout::layout_of`: a count column's store

From a count column's `malloc(32)` (`CM`) to the next column's head (`CL`) or, after the last, the first
`table_blocks`' setup (262, `C262`) (`stepT245`): the column's `Vec<Coord>` of one `Coord::Col` in its slot.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS)
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

/-- A slot's bytes lie in its buffer. -/
theorem slot_sub {p a : BitVec 64} {n j : Nat} (hnw : p.toNat + 24 * n ≤ 2 ^ 64) (hj : j < n)
    (h : InRange (p + BitVec.ofNat 64 (24 * j)) 24 a) : InRange p (24 * n) a := by
  have e : (p + BitVec.ofNat 64 (24 * j)).toNat = p.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e]; omega), e] at h
  rw [inRange_iff hnw]
  omega

/-- Two slots' bytes are apart. -/
theorem slot_ne {p : BitVec 64} {n j c : Nat} (hnw : p.toNat + 24 * n ≤ 2 ^ 64) (hj : j < n) (hc : c < n)
    (hne : c ≠ j) {o : Nat} (ho : o < 24) :
    ¬InRange (p + BitVec.ofNat 64 (24 * j)) 24 (p + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 o) := by
  have e : (p + BitVec.ofNat 64 (24 * j)).toNat = p.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e]; omega), e, off2, toNat_add_ofNat _ _ (by omega)]
  omega

variable [XHostV] [AllocModel]

/-- **Past the last count column** (262, `.L61`): RBP `t`, R15 the count, every column stored. -/
structure C262 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 262)
  fs : FSC m t d0 (hs3 m) st
  rsp : rspOf st.data = F m
  cb : CB d0 st.data.dmem p (nCc t)
  ap : CBap m st.data.dmem p (nCc t)
  w504 : word st.data.dmem (F m + 504#64) = BitVec.ofNat 64 (nCc t)
  w512 : word st.data.dmem (F m + 512#64) = p
  rbp : reg st.data .rbp = BitVec.ofNat 64 t
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nCc t)
  el : ∀ c < nCc t, VCAt m d0 st.data.dmem (hs3 m) (p + BitVec.ofNat 64 (24 * c)) [colC t c]

end

end X86.Pilot.LayoutOf
