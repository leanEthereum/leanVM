module

public import X86.Pilot.StackOpenHeadKit2
public import X86.Pilot.Reg0Inv

/-!
# `stack_open::open`'s head: the claims' `Vec` allocated (`H26`)

Walk `w26`: `derive_config`'s `Err` (the capacity word `-1`) refuted by the levels' block not wrapping; the config
copied to the body's slots (`CfgF`); `__rust_alloc(8 n + 8, 8)` by its contract, nonnull, to `At47` (`RegInv` by
`regInv_adds`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Code.F.Stack_open_open_f2283302

@[expose] public section

/-- `__rust_alloc`'s label. -/
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.StackOpenHead
