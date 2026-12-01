module

public import X86.Pilot.StackOpenBasis283
public import X86.Pilot.StackOpenHead26

/-!
# `stack_open::open`'s basis: the assertions and the claims' blocks (`b288`, cut 288 to 309)

Walk `w288b`: `lane_vars = log_n - 6` to frame 624, the powers' pointer to 136; the three panics refuted
(`len - p` does not borrow and is `n + 1`, `lane_vars > 5` as `log_n ≥ 16`), the empty branch by `n + 1 ≠ 0`; then
`__rust_alloc(40 (n + 1), 8)` by its contract (nonnull), the block fresh. The rest by `Fix281.moveC`, the powers by
`OwnV.keepC`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksB X86.Code.F.Stack_open_open_f2283302 X86.Pilot.StackOpenHead

@[expose] public section

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.StackOpenBasis
