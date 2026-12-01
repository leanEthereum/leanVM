module

public import X86.Pilot.SOCKit
public import X86.Pilot.SOCWalks
public import X86.Pilot.SOCArith
public meta import X86.Pilot.SOCWalks

/-!
# `stack_open::commit`: the entry to `commit_words`' call (`w0`)

The pushes, the frame, `whir::commit`'s four assertions (each a `ud2` the precondition excludes), the spill of the
stack's pointer at frame 32, `commit_words`' arguments and its two stack arguments: `C0`, the machine at the call.
-/

namespace X86.Pilot.SOCS0

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.SOCModel X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCArith X86.Code.F.Stack_open_commit_c6308359
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- `commit_words`' label. -/
def cwL : Label := "_RNvNtCs7AEUeLLfiuW_10stable_pcs4whir12commit_words"

section
variable [XHostV] [AllocModel]

/-- **The machine at `commit_words`' call**: its arguments (the result at frame 96, the stack, `n_lanes`, 64,
`log_domain`, `log_inv_rate` and `true` at frame 8 and 16), the registers the body keeps, the stack's pointer at
frame 32, the caller's words; nothing written but the frame below the return address, the registry as at the entry. -/
structure C0 (m d : MachineData) : Prop where
  rsp : rspOf d = B m
  rdi : reg d .rdi = at' (B m) 96
  rsi : reg d .rsi = stP m
  rdx : reg d .rdx = reg m .rcx
  rcx : reg d .rcx = BitVec.ofNat 64 (nLanes m)
  r8 : reg d .r8 = BitVec.ofNat 64 64
  r9 : reg d .r9 = BitVec.ofNat 64 (lnOf m - 6 + rtOf m)
  r12 : reg d .r12 = psA m
  r13 : reg d .r13 = reg m .rcx
  r14 : reg d .r14 = reg m .r8
  r15 : reg d .r15 = outP m
  rbx : reg d .rbx = reg m .r9
  w8 : word d.dmem (at' (B m) 8) = reg m .r9
  w16 : word d.dmem (at' (B m) 16) = BitVec.ofNat 64 1
  w32 : word d.dmem (at' (B m) 32) = stP m
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem (InRange (B m) 224)
  lv : ∀ q, live d.dmem q = live m.dmem q
  rbp : reg d .rbp = at' (B m) 96

end

end

end X86.Pilot.SOCS0
