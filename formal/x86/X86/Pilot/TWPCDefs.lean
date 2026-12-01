module

public import X86.Pilot.PairValuesCongr
public import X86.Pilot.NC6TWPView

/-!
# `write_pairs`' task semantics from `pair_values`: the canonical call and the objects it reads

`c0 m i`: `pair_values`' call for chunk `i` as `New_call_6` makes it under `write_pairs`' entry `m` (`&Summand`,
`&Source`, `p = i`, chunk `i`'s rows), with `m`'s memory. `objs c`: the read-only objects `pair_values` reads at a
call `c` (`Source`, `Summand`, its weights, the tables, then the branch's: the table, or the layer, its header, the
fold, and a written block's element and block or the padding and its rows). `Req c`: each object data memory, not
wrapping, and the precondition's bounds on what the objects hold. `Same c c0`: `c`'s arguments are `c0`'s and its
memory agrees with `c0`'s on `c0`'s objects.
-/

namespace X86.Pilot.TWPC

open X86 X86.Sym X86.Pilot.PairValuesModel
open X86.Pilot.TWP (rowA)
open X86.Pilot.NC6TWP (rL)

@[expose] public section

/-- The canonical call's registers. -/
def c0R (m : MachineData) (i : Nat) : Reg64s :=
  ((m.regs.set64 .rcx (BitVec.ofNat 64 i)).set64 .r8 (rowA m i)).set64 .r9 (BitVec.ofNat 64 (rL m i))

/-- **The canonical call** for chunk `i` from `write_pairs`' entry `m`. -/
def c0 (m : MachineData) (i : Nat) : MachineData := { m with regs := c0R m i }

theorem c0_rsi (m : MachineData) (i : Nat) : (c0 m i).regs.get64 .rsi = reg m .rsi := rfl
theorem c0_rdx (m : MachineData) (i : Nat) : (c0 m i).regs.get64 .rdx = reg m .rdx := rfl
theorem c0_rcx (m : MachineData) (i : Nat) : (c0 m i).regs.get64 .rcx = BitVec.ofNat 64 i := rfl
theorem c0_r8 (m : MachineData) (i : Nat) : (c0 m i).regs.get64 .r8 = rowA m i := rfl
theorem c0_r9 (m : MachineData) (i : Nat) : (c0 m i).regs.get64 .r9 = BitVec.ofNat 64 (rL m i) := rfl
theorem c0_dmem (m : MachineData) (i : Nat) : (c0 m i).dmem = m.dmem := rfl

section
variable [XHostV]

/-- A written block's `Layer::state` element. -/
def elA (c : MachineData) : BitVec 64 := lw c 8 + BitVec.ofNat 64 (24 * gI c)

/-- **The objects `pair_values` reads** at `c`: address and size. -/
def objs (c : MachineData) : List (BitVec 64 × Nat) :=
  [(srcP c, 160), (smP c, 25616), (word c.dmem (smP c), 25600), (T1, 32), (T2, 8), (TG, 16)] ++
    if IsTab c then [(tblP c, 16 * tblN c)] else
      [(layP c, 16), (l0 c, 56), (foldP c, 4096)] ++
        (if seg c < segs c ∧ gI c < wrt c then [(elA c, 24), (blkP c, 102400)] else []) ++
        (if seg c < segs c ∧ wrt c ≤ gI c then [(padP c, 56 * padN c), (pvP c, 16 * rowsN c)] else [])

/-- A byte of an object. -/
def InObjs (c : MachineData) (p : BitVec 64) : Prop := ∃ o ∈ objs c, InRange o.1 o.2 p

/-- **What `pair_values` requires of its objects** at `c`: each data memory, not wrapping; the weights at least
`BITS` long; the tables' bytes; each branch's bounds and the apartness of the witness' objects. -/
structure Req (c : MachineData) : Prop where
  ok : ∀ o ∈ objs c, Mapped c.dmem o.1 o.2 ∧ NoWrap o.1 o.2
  wLo : 1600 ≤ (word c.dmem (smP c + BitVec.ofNat 64 8)).toNat
  t1At : BytesAt c.dmem T1
    [8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  t1Al : T1.toNat % 32 = 0
  t2At : BytesAt c.dmem T2 [1, 2, 4, 8, 16, 32, 64, 128]
  t12 : Apart T1 32 T2 8
  tg0 : word c.dmem TG = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  tg1 : word c.dmem (TG + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  bound : IsTab c → 6400 * pN c + 2 * rowsN c ≤ tblN c
  al : IsTab c → (srcP c).toNat % 32 = 0
  sl : ¬IsTab c → Apart (srcP c) 160 (layP c) 16
  sh : ¬IsTab c → Apart (srcP c) 160 (l0 c) 56
  lh : ¬IsTab c → Apart (layP c) 16 (l0 c) 56
  nb0 : ¬IsTab c → nb c ≠ 0
  hi : ¬IsTab c → seg c < segs c → gI c < wrt c → gI c < (lw c 16).toNat
  ho : ¬IsTab c → seg c < segs c → gI c < wrt c →
    (18446744073709538816#64 + ((BitVec.ofNat 64 (seg c) + 1) * lw c 32 - l1 c) * 12800#64).toNat ≤
      (word c.dmem (lw c 8 + BitVec.ofNat 64 (24 * gI c + 16))).toNat
  hr : ¬IsTab c → seg c < segs c → gI c < wrt c →
    12800 ≤ (word c.dmem (lw c 8 + BitVec.ofNat 64 (24 * gI c + 16)) -
      (18446744073709538816#64 + ((BitVec.ofNat 64 (seg c) + 1) * lw c 32 - l1 c) * 12800#64)).toNat
  rows : ¬IsTab c → seg c < segs c → gI c < wrt c → 3200 ≤ rowsN c
  lt : ¬IsTab c → seg c < segs c → wrt c ≤ gI c → seg c < padN c
  sp : ¬IsTab c → seg c < segs c → wrt c ≤ gI c → Apart (srcP c) 160 (padP c) (56 * padN c)
  len : ¬IsTab c → seg c < segs c → wrt c ≤ gI c → pvN c = rowsN c

/-- **`c` as the call `c0`**: the same arguments, the same bytes on `c0`'s objects. -/
structure Same (c c0 : MachineData) : Prop where
  rsi : c.regs.get64 .rsi = c0.regs.get64 .rsi
  rdx : c.regs.get64 .rdx = c0.regs.get64 .rdx
  rcx : c.regs.get64 .rcx = c0.regs.get64 .rcx
  r8 : c.regs.get64 .r8 = c0.regs.get64 .r8
  r9 : c.regs.get64 .r9 = c0.regs.get64 .r9
  mem : ∀ o ∈ objs c0, ∀ k < o.2, c.dmem.get? (o.1 + BitVec.ofNat 64 k) = c0.dmem.get? (o.1 + BitVec.ofNat 64 k)

/-! ## Membership -/

section
variable {c : MachineData}

theorem m_src : (srcP c, 160) ∈ objs c := by simp [objs]
theorem m_sm : (smP c, 25616) ∈ objs c := by simp [objs]
theorem m_wts : (word c.dmem (smP c), 25600) ∈ objs c := by simp [objs]
theorem m_t1 : (T1, 32) ∈ objs c := by simp [objs]
theorem m_t2 : (T2, 8) ∈ objs c := by simp [objs]
theorem m_tg : (TG, 16) ∈ objs c := by simp [objs]
theorem m_tbl (ht : IsTab c) : (tblP c, 16 * tblN c) ∈ objs c := by simp [objs, eq_true ht]
theorem m_lay (ht : ¬IsTab c) : (layP c, 16) ∈ objs c := by simp [objs, eq_false ht]
theorem m_hdr (ht : ¬IsTab c) : (l0 c, 56) ∈ objs c := by simp [objs, eq_false ht]
theorem m_fold (ht : ¬IsTab c) : (foldP c, 4096) ∈ objs c := by simp [objs, eq_false ht]
theorem m_elem (ht : ¬IsTab c) (hs : seg c < segs c) (hw : gI c < wrt c) : (elA c, 24) ∈ objs c := by
  simp [objs, eq_false ht, hs, hw]
theorem m_blk (ht : ¬IsTab c) (hs : seg c < segs c) (hw : gI c < wrt c) : (blkP c, 102400) ∈ objs c := by
  simp [objs, eq_false ht, hs, hw]
theorem m_arr (ht : ¬IsTab c) (hs : seg c < segs c) (hw : wrt c ≤ gI c) : (padP c, 56 * padN c) ∈ objs c := by
  simp [objs, eq_false ht, hs, hw]
theorem m_pvr (ht : ¬IsTab c) (hs : seg c < segs c) (hw : wrt c ≤ gI c) : (pvP c, 16 * rowsN c) ∈ objs c := by
  simp [objs, eq_false ht, hs, hw]

end

end

end

end X86.Pilot.TWPC
