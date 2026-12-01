module

public import X86.Pilot.ExecScalarsMemCall
public import X86.Pilot.PutModel

/-!
# `cpu::execute::execute_scalars`: the `Mem` callees' contracts, in the model's terms

`Mem::put` and `Mem::bump_access_counts` are proved elsewhere (register level); the loop's steps take their
contracts in this form, as hypotheses (`PutSpec`, `BumpSpec`), to be discharged by bridging lemmas from those
contracts, as `Sponge.absorb_spec` does. At a call from the loop the callee's RSP is `Fr - 8` and its window
`W (cStk - 8)` is the loop's `[Wn, Fr)` (`MemCallAt`); its effect is `MemEff` with that window (and, for
`bump_access_counts`, its output slice) as the extra writes.
-/

namespace X86.Pilot.ExecScalarsMemSpec

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall

@[expose] public section

/-- `Mem::put`. -/
def putL : Label := "_RNvMs6_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7executeNtB5_3Mem3put"
/-- `Mem::bump_access_counts`. -/
def bumpL : Label := "_RNvMs6_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7executeNtB5_3Mem18bump_access_counts"

variable [AllocModel]

/-- What a `Mem` callee may assume at its entry with the `Mem` at `M`: its window (the stack, `cStk - 8` bytes and
the return address), the `Mem`'s invariant, its header mapped, not wrapping, apart from the window and the registry,
its blocks apart from the window and the header, RSP 8 above a multiple of 16 (the ABI's entry alignment). -/
structure MemCallAt (m : MachineData) (M : BitVec 64) : Prop where
  stk : Stk (cStk - 8) m
  inv : MemInv m.dmem M
  hMap : Mapped m.dmem M 144
  hNw : NoWrap M 144
  hW : Apart M 144 (W (cStk - 8) m) (stack + cStk)
  hG : Apart M 144 base size
  win : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → Apart b.1 b.2 (W (cStk - 8) m) (stack + cStk)
  hdr : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → Apart b.1 b.2 M 144
  al : (rspOf m).toNat % 16 = 8

/-- The callee's window. -/
def Win (m : MachineData) (q : BitVec 64) : Prop := InRange (W (cStk - 8) m) (stack + cStk) q

/-- What every `Mem` callee keeps: the callee-saved registers, DF. -/
def Regs (m m' : MachineData) : Prop :=
  (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = m.df

/-- `Mem::put(&mut self = RDI, cell = ESI, value = RDX:RCX)`, its propagation defined (`PutModel.putE`: no index out
of range, no cyclic chain), as a step's `putS` that succeeds gives (`ExecScalarsPutLink.putS_ok`). -/
def PutPre (m : MachineData) : Prop :=
  MemCallAt m (reg m .rdi) ∧ (reg m .rsi).toNat < 2 ^ 32 ∧
    PutModel.putE (memOf m.dmem (reg m .rdi)) (reg m .rsi).toNat (reg m .rdx, reg m .rcx) ≠ none

/-- On the model's success, `Ok(())` (RAX zero) and the model's `Mem`. -/
def PutPost (m m' : MachineData) : Prop :=
  (∀ mw, (memOf m.dmem (reg m .rdi)).put (reg m .rsi).toNat (reg m .rdx, reg m .rcx) = .ok mw →
    reg m' .rax = 0 ∧ MemEff m.dmem m'.dmem (reg m .rdi) (Win m) mw) ∧ Regs m m'

/-- **`Mem::put`'s contract**, a hypothesis of the steps. -/
def PutSpec [XHostV] : Prop := Spec (Labels.label putL) PutPre PutPost

/-- The cells `bump_access_counts` reads: `n = RDX` `u32`s at RSI. -/
def cellsOf (m : MachineData) : List Nat := u32s m.dmem (reg m .rsi) (reg m .rdx).toNat

/-- `Mem::bump_access_counts(&mut self = RDI, cells = (RSI, RDX), out = RCX)`: at least one cell (the loop is a
do-while); the cells and the output slice mapped, not wrapping, apart from each other, from the `Mem`'s header and
blocks, the window and the registry (`Mem::at` writes those before the next cell is read). -/
def BumpPre (m : MachineData) : Prop :=
  MemCallAt m (reg m .rdi) ∧ 0 < (reg m .rdx).toNat ∧ (reg m .rdx).toNat < 2 ^ 32 ∧
    Mapped m.dmem (reg m .rsi) (4 * (reg m .rdx).toNat) ∧ NoWrap (reg m .rsi) (4 * (reg m .rdx).toNat) ∧
    Mapped m.dmem (reg m .rcx) (4 * (reg m .rdx).toNat) ∧ NoWrap (reg m .rcx) (4 * (reg m .rdx).toNat) ∧
    Apart (reg m .rcx) (4 * (reg m .rdx).toNat) (reg m .rdi) 144 ∧
    (∀ q, InRange (reg m .rcx) (4 * (reg m .rdx).toNat) q →
      ¬InMem m.dmem (reg m .rdi) q ∧ ¬Win m q ∧ ¬InRange base size q) ∧
    Apart (reg m .rsi) (4 * (reg m .rdx).toNat) (reg m .rdi) 144 ∧
    (∀ q, InRange (reg m .rsi) (4 * (reg m .rdx).toNat) q →
      ¬InMem m.dmem (reg m .rdi) q ∧ ¬Win m q ∧ ¬InRange base size q) ∧
    Apart (reg m .rsi) (4 * (reg m .rdx).toNat) (reg m .rcx) (4 * (reg m .rdx).toNat)

/-- The model's counts written to the output slice, the model's `Mem`. -/
def BumpPost (m m' : MachineData) : Prop :=
  let r := MemW.bump (cellsOf m) (memOf m.dmem (reg m .rdi))
  MemEff m.dmem m'.dmem (reg m .rdi) (fun q => Win m q ∨ InRange (reg m .rcx) (4 * (reg m .rdx).toNat) q) r.2 ∧
    u32s m'.dmem (reg m .rcx) (reg m .rdx).toNat = r.1 ∧ Regs m m'

/-- **`Mem::bump_access_counts`' contract**, a hypothesis of the steps. -/
def BumpSpec [XHostV] : Prop := Spec (Labels.label bumpL) BumpPre BumpPost

end

end X86.Pilot.ExecScalarsMemSpec
