module

public import X86.Pilot.SOCS55c
public import X86.Pilot.SOCKeep
public import X86.Code.F.Multilinear_eq_sums_30834eaa

/-!
# `stack_open::commit`: `eq_sums(&low_point, &[stack])` (`S60`), the walk

Walk `w60`: the column header (the stack's pointer and length) at frame 160, `eq_sums` into frame 64; the machine at
the call (`C60`).
-/

namespace X86.Pilot.SOCS60

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit_c6308359
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE)

@[expose] public section

/-- `eq_sums`' label. -/
def esL : Label := X86.Code.F.Multilinear_eq_sums_30834eaa.sym

section
variable [XHostV] [AllocModel]

/-- The machine at `eq_sums`' call. -/
structure C60 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rdi : reg d .rdi = B m + BitVec.ofNat 64 64
  rsi : reg d .rsi = word st.data.dmem (B m + BitVec.ofNat 64 48)
  rdx : reg d .rdx = word st.data.dmem (B m + BitVec.ofNat 64 56)
  rcx : reg d .rcx = B m + BitVec.ofNat 64 160
  r8 : reg d .r8 = BitVec.ofNat 64 1
  kr : ∀ r ∈ [Reg64.rbx, .r9, .r10, .r11, .r12, .r14, .r15], reg d r = reg st.data r
  r13 : reg d .r13 = B m + BitVec.ofNat 64 64
  rbp : reg d .rbp = B m + BitVec.ofNat 64 40
  w160 : word d.dmem (B m + BitVec.ofNat 64 160) = stP m
  w168 : word d.dmem (B m + BitVec.ofNat 64 168) = reg m .rcx
  cf : CallFrame st.data (B m) (ws m) d
  fr : SameOutside st.data.dmem d.dmem
    (fun q => InRange (B m + BitVec.ofNat 64 16) 8 q ∨ InRange (B m + BitVec.ofNat 64 160) 16 q)
  lv : ∀ q, live d.dmem q = live st.data.dmem q

end

end

end X86.Pilot.SOCS60
