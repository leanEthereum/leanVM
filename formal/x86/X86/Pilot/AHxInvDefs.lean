module

public import X86.Pilot.AHxInvWalks
public import X86.Pilot.ApplyHintOom
public import X86.Pilot.PBitsMem
public import X86.Pilot.F128Inv
public import X86.Pilot.FieldMul
public import X86.Pilot.EqTableSerialLanes

/-!
# `cpu::execute::apply_hint`, arm 14 (`Inverse`): the contract

`RHint::Inverse { value, dst }` (the `u32`s at `h + 4`, `h + 8`): `v = word_at(m, fp, value)?`, then
`m.put(cell_at(fp, dst)?, if v.is_zero() { F128::ZERO } else { v.inv() })` as a tail call. `c1 = fp + value`,
`c2 = fp + dst`; the cell `word_at` reads is `srcE` (its page through the `Mem`'s page array at `M + 8`, `M + 16`, or
the unwritten cell). The arm's precondition `BP`: the hint, the `Mem` as a `Mem` callee's caller sees it with
`cStk - 8` bytes of stack (`MemAt`: `put` runs at the entry's RSP), what `Mem::cell` needs of the cell (`CellE`),
`F128::inv`'s tables and `lanes::x86::mul`'s (`G_SPILL`, the norm's product), `put` defined on the model. `Q`: past
`MAX_CELLS` a box holding `Fault::OutOfMemory`; else `Ok` and the model's `put` (on its success); the callee-saved
registers and DF kept.
-/

namespace X86.Pilot.AHxInv

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PBits X86.Pilot.PutModel

@[expose] public section

def valOf (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 4) 4
def dstOf (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 8) 4
def fpOf (m : MachineData) : Nat := (reg m .rsi).toNat % 2 ^ 32
def MOf (m : MachineData) : BitVec 64 := reg m .rdx
def c1 (m : MachineData) : Nat := fpOf m + (valOf m).toNat
def c2 (m : MachineData) : Nat := (dstOf m).toNat + fpOf m
def segE (m : MachineData) : Nat := c1 m % 2 ^ 32 / 2 ^ 16
def offE (m : MachineData) : Nat := c1 m % 2 ^ 16
def lenE (m : MachineData) : Nat := (word m.dmem (MOf m + BitVec.ofNat 64 16)).toNat
def pageE (m : MachineData) : BitVec 64 := word m.dmem (MOf m + BitVec.ofNat 64 8) + BitVec.ofNat 64 (24 * segE m)

section
variable [XHostV]

/-- The cell `word_at` reads. -/
def srcE (m : MachineData) : BitVec 64 :=
  if segE m < lenE m then word m.dmem (pageE m + BitVec.ofNat 64 8) + BitVec.ofNat 64 (24 * offE m) else MemCell.lab

/-- Its word, `lo + hi y`. -/
def vE (m : MachineData) : W2 := (word m.dmem (srcE m), word m.dmem (srcE m + BitVec.ofNat 64 8))

/-- The word `put` writes: zero, or the inverse. -/
def xOf (m : MachineData) : W2 := if vE m = (0#64, 0#64) then (0#64, 0#64) else F128Inv.invF128 (vE m).1 (vE m).2

variable [AllocModel]

/-- What `Mem::cell` needs of the cell, apart from the stack. -/
structure CellE (m : MachineData) : Prop where
  page : segE m < lenE m → Mapped m.dmem (pageE m) 24 ∧ NoWrap (pageE m) 24 ∧
    Apart (pageE m) 24 (W (cStk - 8) m) (stack + cStk) ∧ offE m < (word m.dmem (pageE m + BitVec.ofNat 64 16)).toNat
  sMap : Mapped m.dmem (srcE m) 24
  sNw : NoWrap (srcE m) 24
  sW : Apart (srcE m) 24 (W (cStk - 8) m) (stack + cStk)

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 12
  hNw : NoWrap (reg m .rdi) 12
  fh : Apart (R 208 m) 216 (reg m .rdi) 12
  hM : Apart (reg m .rdi) 12 (MOf m) 144
  mem : MemAt (cStk - 8) m (MOf m)
  lab32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32
  cell : c1 m < 2 ^ 28 → CellE m
  gAt : BytesAt m.dmem F128Inv.G F128Inv.gBytes
  gNw : NoWrap F128Inv.G 16
  gAl : F128Inv.G.toNat % 16 = 0
  gW : Apart F128Inv.G 16 (W (cStk - 8) m) (stack + cStk)
  tAt : BytesAt m.dmem F64Inv.T F64Inv.stepBytes
  tNw : NoWrap F64Inv.T 128
  tW : Apart F64Inv.T 128 (W (cStk - 8) m) (stack + cStk)
  fmM : Mapped m.dmem FieldMul.tableAddr 16
  fmV : word128 m.dmem FieldMul.tableAddr = EqTableSerial.gSpill
  fmN : NoWrap FieldMul.tableAddr 16
  fmA : FieldMul.tableAddr.toNat % 16 = 0
  fmW : Apart FieldMul.tableAddr 16 (W (cStk - 8) m) (stack + cStk)
  fit : c1 m < 2 ^ 28 → c2 m < 2 ^ 28 → putE (memOf m.dmem (MOf m)) (c2 m) (xOf m) ≠ none

/-- A fresh block of 56 bytes at `b` with tag `t`, in the registry; every byte outside it, the registry and the
window as at the entry. -/
def BoxW (m d : MachineData) (b : BitVec 64) (t : Nat) : Prop :=
  b ≠ 0 ∧ b.toNat % 16 = 0 ∧ Fresh m.dmem d.dmem b 56 ∧ Adds m.dmem d.dmem b 56 ∧
    wordN d.dmem b 4 = BitVec.ofNat 64 t ∧
    SameOutside m.dmem d.dmem (fun q => InRange b 56 q ∨ InRange base size q ∨ Win m q)

/-- The postcondition: see the module doc. -/
def Q (m m' : MachineData) : Prop :=
  (2 ^ 28 ≤ c1 m → BoxW m m' (reg m' .rax) 6) ∧
    (c1 m < 2 ^ 28 → 2 ^ 28 ≤ c2 m → BoxW m m' (reg m' .rax) 6) ∧
    (c1 m < 2 ^ 28 → c2 m < 2 ^ 28 → ∀ mw, (memOf m.dmem (MOf m)).put (c2 m) (xOf m) = .ok mw →
      reg m' .rax = 0 ∧ MemEff m.dmem m'.dmem (MOf m) (Win m) mw) ∧ Regs m m'

end

section
variable [AllocModel] {m : MachineData}

/-- The arm's window holds `Stk 224`'s. -/
theorem w224_win (hb : MemAt (cStk - 8) m (MOf m)) {q : BitVec 64} (hq : InRange (W 224 m) (stack + 224) q) :
    Win m q := by
  have hsp := hb.stk.sp
  have hw := hb.stk.wNw
  unfold NoWrap at hw
  have hc : cStk = 4096 := rfl
  have e1 : (W 224 m).toNat = (rspOf m).toNat - (stack + 224) := toNat_below (by omega_only [hsp, hc])
  have e2 : (W (cStk - 8) m).toNat = (rspOf m).toNat - (stack + (cStk - 8)) := toNat_below hsp
  unfold Win
  rw [X86.Sym.inRange_iff (by omega_only [hw, hc])]
  rw [X86.Sym.inRange_iff (by omega_only [hw, hc, e1, e2, hsp])] at hq
  omega_only [hq, e1, e2, hsp, hc]

/-- **A box against `Stk 224`'s window** is one against the arm's. -/
theorem BoxAt.win (hb : MemAt (cStk - 8) m (MOf m)) {d : MachineData} {b : BitVec 64} {t : Nat}
    (h : BoxAt m d b t) : BoxW m d b t := by
  obtain ⟨h0, h16, hF, hA, h4, hfr⟩ := h
  exact ⟨h0, h16, hF, hA, h4, hfr.mono fun q h => by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (w224_win hb h))⟩

end

end

end X86.Pilot.AHxInv
