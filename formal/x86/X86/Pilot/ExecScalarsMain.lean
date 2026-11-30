module

public import X86.Pilot.ExecScalarsProgram
public import X86.Pilot.ExecScalarsLoop
public import X86.Pilot.ExecScalarsHead
public import X86.Pilot.ExecScalarsFetchOk
public import X86.Pilot.ExecScalarsImg
public import X86.Pilot.ExecScalarsFinOk
public import X86.Pilot.ExecScalarsRestOk

/-!
# `cpu::execute::execute_scalars` in the program

The contract (`ExecScalarsLoop.Post`) at the function's address, from its steps: the head, the fetch, the six arms
and the row with their callees discharged (`ExecScalarsProgram`), the read-only tables from the image
(`ExecScalarsImg.jtOk_img`), the end (`maxOk`, `copyOk`, `ExecScalarsRest.restOk`). Left as hypotheses: the entry
(`SetupOk`), the hints' step (`HintOk`), the `GPow`'s callees in the model's terms (`GrowSpec`, `GrowSkip`,
`LogSpec`, `NoteSpec`) and the model's laws (the `Sem`'s and `GRep`'s instantiation, `GDropLaw` for the drop).
-/

namespace X86.Pilot.ExecScalarsMain

open X86 X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsLoop
open X86.Pilot.ExecScalarsProgram

@[expose] public section

variable [XHost] [AllocModel]

/-- **`execute_scalars`' contract** in the program, for a precondition `BP` that places the image, given the steps
and the instantiation hypotheses left. -/
theorem execScalarsP {S : Sem} (GR : GRep S) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {BP : MachineData → Prop} (himg : ∀ m, BP m → ExecScalarsImg.ImgOk m)
    (hs : SetupOk (GR := GR) X86.Code.F.Execute_execute_scalars.offset BP)
    (hi : HintOk GR X86.Code.F.Execute_execute_scalars.offset)
    (hout : ∀ m, BP m → ExecScalarsFinCopy.OutOk m)
    (hdl : ExecScalarsRest.GDropLaw GR)
    (hgrow : ExecScalarsGSpec.GrowSpec GR) (hskip : ExecScalarsGSpec.GrowSkip GR)
    (hlog : ExecScalarsJumpDefs.LogSpec GR) (hnote : ExecScalarsDerefM.NoteSpec GR)
    (hll : ExecScalarsJumpDefs.LogLaw S) (hgl : ExecScalarsDerefA.GPowLaw S) (hml : ExecScalarsDerefA.MulKLaw S)
    (hmul : ExecScalarsMulDefs.MulLaw S) (hinv : ExecScalarsBack.InvLaw S) (hnl : ExecScalarsDerefM.NoteLaw GR)
    (hpl : ExecScalarsDerefM.PowLaw GR) :
    Spec (Host.addrOf X86.Code.F.Execute_execute_scalars.offset)
      (fun m => BP m ∧ ∃ sF, runW S (ctx m) (piOf m) = .ok sF) (Post S) :=
  have hp := X86.Code.F.Execute_execute_scalars.placed h
  spec (fun m hm => ExecScalarsImg.jtOk_img (himg m hm)) hs (ExecScalarsHeadStep.headOk GR hp) hi
    (ExecScalarsFetch.fetchOk GR hp hgrow hskip)
    ⟨xorOkP GR h hlibc, mulOkP GR h hlibc hmul hinv, setOkP GR h hlibc,
      derefOkP GR h hlibc hlog hll hgl hml hnote hnl hpl, jumpOkP GR h hlibc hlog hll, keccakOkP GR h hlibc⟩
    (rowOkP GR h hlibc)
    (ExecScalarsFinOk.finOk GR (ExecScalarsFinMax.maxOk GR hp)
      (ExecScalarsFinCopy.copyOk GR hp (X86.Pilot.memcpy h)) hout (ExecScalarsRest.restOk h hlibc hdl))

end

end X86.Pilot.ExecScalarsMain
