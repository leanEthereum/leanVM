module

public import X86.Pilot.SOCCallKit
public import X86.Pilot.AddScalarsDefs
public import X86.Code.F.Add_scalars_7c6020c4

/-!
# `stack_open::commit`: `add_scalars` of the root (`S48`), the walk and the precondition

Walk `w48`: `add_scalars(ps, frame 64, 2)`; the machine at the call (`C48`) and `add_scalars`' precondition there
(`pre48`): the root's two scalars at frame 64, the stream's block the entry's.
-/

namespace X86.Pilot.SOCS48

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit_c6308359
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

/-- `add_scalars`' label. -/
def asL : Label := X86.Code.F.Add_scalars_7c6020c4.sym

section
variable [XHostV] [AllocModel]

/-- `add_scalars`' contract keeping the registry's invariant. -/
def ASPost (m m' : MachineData) : Prop := AddScalars.Post m m' ∧ (RegInv m.dmem → RegInv m'.dmem)

/-- The machine at `add_scalars`' call. -/
structure C48 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rdi : reg d .rdi = psA m
  rsi : reg d .rsi = B m + BitVec.ofNat 64 64
  rdx : reg d .rdx = BitVec.ofNat 64 2
  kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], reg d r = reg st.data r
  rbp : reg d .rbp = B m + BitVec.ofNat 64 64
  cf : CallFrame st.data (B m) (ws m) d
  fr : SameOutside st.data.dmem d.dmem (InRange (B m + BitVec.ofNat 64 16) 8)
  lv : ∀ q, live d.dmem q = live st.data.dmem q

end

end

end X86.Pilot.SOCS48
