module

public import X86.Pilot.SweepHint6Program
public import X86.Pilot.SweepBumpProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.ExecScalarsSetOk
public import X86.Pilot.ExecScalarsRowOk
public import X86.Pilot.ExecScalarsXorOk
public import X86.Pilot.ExecScalarsMulOk
public import X86.Pilot.ExecScalarsBackOk
public import X86.Pilot.ExecScalarsJumpOk
public import X86.Pilot.ExecScalarsDerefPost
public import X86.Pilot.ExecScalarsDerefStep1
public import X86.Pilot.ExecScalarsDerefAOk
public import X86.Pilot.ExecScalarsDerefMOk
public import X86.Pilot.ExecScalarsDerefC3
public import X86.Pilot.ExecScalarsLinkOk
public import X86.Code.F.Field_g_pow
public import X86.Code.F.Cell
public import X86.Code.F.Inv_2
public import X86.Code.F.Field_mul
public import X86.Pilot.SweepReadSProgram
public import X86.Code.F.Grow_amortized_2
public import X86.Code.Placed

/-!
# `cpu::execute::execute_scalars`' steps in the program

The steps whose callees' contracts are proved, with them discharged: `SET`'s arm (`Mem::put` by `putSpec`,
`bump_access_counts`), `XOR`'s (also `Mem::read` by `readSpec`), `MUL`'s (also `field::mul` by `fieldMul`, and the
back-solve's `Mem::cell` by `memCell`, `F128::inv` by `f128Inv`; the model's product and inverse laws taken), `JUMP`'s
(`GPow::log_below` in the model's terms taken), `DEREF`'s but the `Cell` mode's link (`field::g_pow` by `fieldGPow`,
`Mem::cell` by `memCell`; `note` and the `GPow`'s representation laws taken), and the row (`grow_amortized`,
`memcpy`), libc's allocator succeeding.
-/

namespace X86.Pilot.ExecScalarsProgram

open X86 X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec

@[expose] public section

variable [XHost] [AllocModel]

/-- **`SET`'s arm** in the program. -/
theorem setOkP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SetOk GR X86.Code.F.Execute_execute_scalars.offset :=
  ExecScalarsSetOk.setOk GR (X86.Code.F.Execute_execute_scalars.placed h) (putSpec h hlibc)
    (bumpAccessCounts h hlibc)

/-- **The row and the back edge** in the program. -/
theorem rowOkP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    RowOk GR X86.Code.F.Execute_execute_scalars.offset :=
  ExecScalarsRowOk.rowOk GR (X86.Code.F.Execute_execute_scalars.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (GrowNN.growAmortized3 h hlibc))
    (X86.Pilot.memcpy h)

/-- **`XOR`'s arm** in the program. -/
theorem xorOkP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    XorOk GR X86.Code.F.Execute_execute_scalars.offset :=
  ExecScalarsXorOk.xorOk GR (X86.Code.F.Execute_execute_scalars.placed h) (readSpec h hlibc) (putSpec h hlibc)
    (bumpAccessCounts h hlibc)

/-- **`MUL`'s arm** in the program, given the model's product and inverse laws (`Sem`'s instantiation). -/
theorem mulOkP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hlaw : ExecScalarsMulDefs.MulLaw S) (hinv : ExecScalarsBack.InvLaw S) :
    MulOk GR X86.Code.F.Execute_execute_scalars.offset :=
  have hfm := Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h)
  ExecScalarsMulOk.mulOk GR (X86.Code.F.Execute_execute_scalars.placed h) (readSpec h hlibc) (putSpec h hlibc)
    (bumpAccessCounts h hlibc) hfm hlaw
    (ExecScalarsBack.mulBack GR (X86.Code.F.Execute_execute_scalars.placed h)
      (Spec.at_entry (X86.Code.F.Cell.placed h) X86.Code.F.Cell.entry_at (memCell h))
      (Spec.at_entry (X86.Code.F.Inv_2.placed h) X86.Code.F.Inv_2.entry_at (f128Inv h)) hfm (putSpec h hlibc) hlaw
      hinv)

/-- **`JUMP`'s arm** in the program, given `GPow::log_below`'s contract in the model's terms and the model's law that
a log is below its bound. -/
theorem jumpOkP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hlog : ExecScalarsJumpDefs.LogSpec GR) (hlaw : ExecScalarsJumpDefs.LogLaw S) :
    JumpOk GR X86.Code.F.Execute_execute_scalars.offset :=
  ExecScalarsJumpOk.jumpOk GR (X86.Code.F.Execute_execute_scalars.placed h) (readSpec h hlibc)
    (bumpAccessCounts h hlibc) hlog hlaw

/-- **`DEREF`'s arm** in the program, given `GPow::log_below`'s and `GPow::note`'s contracts in the model's terms,
the model's laws (a log below its bound, `g_pow`, `K`'s product), the `GPow` representation's laws (`NoteLaw`,
`PowLaw`) and, for the `Cell` mode's inlined `Mem::link`, `Mem::at`'s, `get_or_insert`'s and `grow_one`'s contracts in
the model's terms. -/
theorem derefOkP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hlog : ExecScalarsJumpDefs.LogSpec GR) (hlaw : ExecScalarsJumpDefs.LogLaw S)
    (hgl : ExecScalarsDerefA.GPowLaw S) (hml : ExecScalarsDerefA.MulKLaw S) (hnote : ExecScalarsDerefM.NoteSpec GR)
    (hnl : ExecScalarsDerefM.NoteLaw GR) (hpl : ExecScalarsDerefM.PowLaw GR)
    (hat : ExecScalarsLink.AtSpec) (hgoi : ExecScalarsLink.GoiSpec) (hgrow : ExecScalarsLink.GrowPSpec) :
    DerefOk GR X86.Code.F.Execute_execute_scalars.offset :=
  have hp := X86.Code.F.Execute_execute_scalars.placed h
  ExecScalarsDerefPost.derefOk GR hp (bumpAccessCounts h hlibc)
    (ExecScalarsDerefStep1.derefPre GR hp (readSpec h hlibc)
      (ExecScalarsDerefA.derefAddrOk GR hp hlog
        (Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h)) hlaw hgl
        hml))
    (ExecScalarsDerefM.derefModeOk GR hp (putSpec h hlibc) hnote hnl hpl
      (ExecScalarsDerefM.derefCellOk GR hp (Spec.at_entry (X86.Code.F.Cell.placed h) X86.Code.F.Cell.entry_at
        (memCell h)) (putSpec h hlibc) (ExecScalarsLink.derefLinkOk GR hp hat hgoi hgrow)))

end

end X86.Pilot.ExecScalarsProgram
