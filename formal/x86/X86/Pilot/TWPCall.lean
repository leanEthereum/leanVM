module

public import X86.Pilot.TWPJoin
public import X86.Pilot.TWPDisp
public meta import X86.Code.F.Table_write_pairs_5f5a922d
public meta import X86.Sym

/-!
# `write_pairs`: the closure and `dispatch`

From the join (`A45`), `w45` writes the task's closure and calls `dispatch(blocks, New_call_6, &closure)` at a dispatch
entry `DAt` (`atCall`); `dispatch`'s contract over `fam X m q` fills every slot and every chunk's rows (`A61`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks X86.Pilot.DispatchKit
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs_5f5a922d
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **After `dispatch`** (61): every slot and every chunk's rows. -/
structure A61 (D k : Nat) (X : Ix) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 61)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  sl : ∀ b < nT m, SlotOk X m q b st.data.dmem
  rows : ∀ i < nC m, X.rows m i st.data.dmem
  r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * nT m)
  r13 : reg st.data .r13 = reg m .r8
  rbx : reg st.data .rbx = B0 m + BitVec.ofNat 64 168
  r15 : reg st.data .r15 = B0 m + BitVec.ofNat 64 136
  r14 : reg st.data .r14 = B0 m + BitVec.ofNat 64 216
  cf : CallFrame m (B0 m) (wsC m q) st.data
  own : 0 < nT m → q ≠ 0 ∧ Fresh m.dmem st.data.dmem q (64 * nT m) ∧ live st.data.dmem q = some (64 * nT m)
  lv : ∀ p, (m.dmem.get? p).isSome → live st.data.dmem p = live m.dmem p
  f : SameOutside m.dmem st.data.dmem (FrO D X m)

/-- `New_call_6`'s label, zero-extended from 32 bits. -/
theorem callE {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) (E : Env) :
    Int64.ofBitVec ((Sym.un .trunc .W32 (.label taskL)).eval E) = Labels.label X86.Code.F.New_call_2f8a699f.sym := by
  have hz : (Labels.label taskL).toBitVec.toNat < 2 ^ 32 := h.z32
  have e : (Sym.un .trunc .W32 (.label taskL)).eval E = (Labels.label taskL).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (Labels.label taskL).toBitVec).toNat = _
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  rw [e]
  rfl

/-- The frame's words at offsets from 24 miss `dispatch`'s writes. -/
theorem dX {D : Nat} {X : Ix} {m md : MachineData} {q : BitVec 64} (h : Pre D X m) (hD : DAt D X m q md) {o : Nat}
    (h1 : 24 ≤ o) (h2 : o + 8 ≤ 352) {j : Nat} (hj : j < 8) :
    ¬((fam X m q).out md 0 (nOf md) (B0 m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      Win D (fam X m q) md (B0 m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  obtain ⟨b0m, b0n, -, -, b0o⟩ := reg0 h
  have hN := nums h
  have zR := hN.zR
  have z336 := hN.z336
  have bN := hN.bN
  have r16 := hN.r16
  have ho := hN.oN
  unfold NoWrap at b0n
  unfold Apart at b0o
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hb : (B0 m + BitVec.ofNat 64 (o + j)).toNat = (B0 m).toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
  rintro (hx | hx)
  · rcases out0 h hD hx with hx | hx
    · have := b0m (o + j) (by omega)
      rw [hx] at this
      exact absurd this (by decide)
    · have := (inRange_iff ho).mp hx
      rw [hb] at this
      omega
  · obtain ⟨hrsp, hW⟩ := winN h hD
    change InRange (stackWin (D + X.S) md) (D + X.S) _ at hx
    have := inN (by omega) hx
    rw [hW, hb] at this
    omega

end

end

end X86.Pilot.TWP
