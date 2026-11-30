module

public import X86.Pilot.CovFill
public import X86.Cfg.Sim2HeapLib

/-!
# `coverage::sorted_firsts`: the precondition and the cuts' facts

`sorted_firsts(claims)`: `out` at RDI, `claims` at RSI, their count `n` in RDX; each claim 64 bytes. The frame is 176
bytes below the return address (region 0 of every cut); the callees use `stack + 120` bytes below it (`AllocWin`).
A block born in the function and held across the loops is a heap range of the cuts; `HeapBlk` is what the registry
says of it, `Keep` that the caller's entries stay.
-/

namespace X86.Pilot.Cov

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def clOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat

section
variable [AllocModel]

/-- The precondition: the window, the frame and the return address data memory (`AllocWin`, `fMap`), aligned as at a
call; `64 n < 2 ^ 63`; the claims' `64 n` bytes and `out`'s 24 data memory, not wrapping, apart from the stack, the
registry and each other. -/
structure Pre (m : MachineData) : Prop where
  win : AllocWin m 176 120
  fMap : Mapped m.dmem (rspOf m - BitVec.ofNat 64 176) 184
  al : (rspOf m).toNat % 16 = 8
  nLt : nOf m * 64 < 2 ^ 63
  cMap : Mapped m.dmem (clOf m) (64 * nOf m)
  cNw : NoWrap (clOf m) (64 * nOf m)
  cW : Apart (clOf m) (64 * nOf m) (winBase m 176 120) (stack + 120 + 176 + 8)
  cG : Apart (clOf m) (64 * nOf m) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (winBase m 176 120) (stack + 120 + 176 + 8)
  oG : Apart (outOf m) 24 base size
  oc : Apart (outOf m) 24 (clOf m) (64 * nOf m)

/-- The caller's registry entries kept. -/
def Keep (m0 d : MachineData) : Prop := ∀ q, (m0.dmem.get? q).isSome → live d.dmem q = live m0.dmem q

/-- A block born in the function: live with its size, nonnull, not data memory at the entry. -/
structure HeapBlk (m0 : MachineData) (p : BitVec 64) (len : Nat) (d : MachineData) : Prop where
  lv : live d.dmem p = some len
  nz : p ≠ 0
  born : ∀ i < len, m0.dmem.get? (p + BitVec.ofNat 64 i) = none

/-- Back from `__rust_alloc`: the block at ghost 21, `n` positive. -/
def P16 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m0 d ∧ HeapBlk m0 (g 21) ((g Reg64.rdx.idx).toNat * 8) d ∧ 0 < (g Reg64.rdx.idx).toNat ∧
    (g Reg64.rdx.idx).toNat * 64 < 2 ^ 63

/-- The fill loop's facts: `Fill`, the block at ghost 18. -/
def FillP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CovFill.Fill g d ∧ Keep m0 d ∧ HeapBlk m0 (g 18) ((g Reg64.rdx.idx).toNat * 8) d ∧
    (g Reg64.rdx.idx).toNat * 64 < 2 ^ 63

end

end

end X86.Pilot.Cov
