module

public import NativeRustcVmArm.Whir.WhirLevels.Stages
public meta import NativeRustcVmArm.Whir.WhirLevels.Exec

/-! Kernel checks of the literal ARM dispatcher blocks. -/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.WhirLevels NativeRustcVmArm.Whir
open NativeRustcVmArm.Ring

set_option Elab.async false

public theorem ok_b0 : slotsOk (after b0 entryS) slots = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 112) ∧
    (after b0 entryS).sp = .ptr 0 0 ∧ (after b0 entryS).reg .X29 = some (.reg .X29) := by
  decide +kernel

public theorem ok_b8 : FoldOk 1 32 (after b8 (foldS 32 .X23 .X19)) = true := by decide +kernel
public theorem ok_b15 : FoldOk 2 56 (after b15 (foldS 56 .X23 .X19)) = true := by decide +kernel
public theorem ok_b22 : FoldOk 3 80 (after b22 (foldS 80 .X23 .X19)) = true := by decide +kernel
public theorem ok_b29 : FoldOk 4 104 (after b29 (foldS 104 .X23 .X19)) = true := by decide +kernel
public theorem ok_b36 : FoldOk 5 128 (after b36 (foldS 128 .X23 .X19)) = true := by decide +kernel
public theorem ok_b43 : FoldOk 6 152 (after b43 (foldS 152 .X23 .X19)) = true := by decide +kernel

public theorem ok_b3 : WOk (after b3 wS) = true := by decide +kernel
public theorem ok_b10 : WOk (after b10 wS) = true := by decide +kernel
public theorem ok_b17 : WOk (after b17 wS) = true := by decide +kernel
public theorem ok_b24 : WOk (after b24 wS) = true := by decide +kernel
public theorem ok_b31 : WOk (after b31 wS) = true := by decide +kernel
public theorem ok_b38 : WOk (after b38 wS) = true := by decide +kernel
public theorem ok_b45 : WOk (after b45 wS) = true := by decide +kernel

public theorem ok_b6 : NextOk 0 48 (after b6 (argS 48)) = true := by decide +kernel
public theorem ok_b12 : NextOk 1 72 (after b12 (argS 72)) = true := by decide +kernel
public theorem ok_b19 : NextOk 2 96 (after b19 (argS 96)) = true := by decide +kernel
public theorem ok_b26 : NextOk 3 120 (after b26 (argS 120)) = true := by decide +kernel
public theorem ok_b33 : NextOk 4 144 (after b33 (argS 144)) = true := by decide +kernel
public theorem ok_b40 : NextOk 5 168 (after b40 (argS 168)) = true := by decide +kernel

public theorem ok_b13 : RegsOk (after b13 regsS) = true := by decide +kernel
public theorem ok_b20 : RegsOk (after b20 regsS) = true := by decide +kernel
public theorem ok_b27 : RegsOk (after b27 regsS) = true := by decide +kernel
public theorem ok_b34 : RegsOk (after b34 regsS) = true := by decide +kernel
public theorem ok_b41 : RegsOk (after b41 regsS) = true := by decide +kernel

public theorem ok_b18 : JumpOk (.bin .add .W64 (.reg .X23) (.lit 48)) (after b18 regsS) = true := by decide +kernel
public theorem ok_b25 : JumpOk (.bin .add .W64 (.reg .X23) (.lit 72)) (after b25 regsS) = true := by decide +kernel
public theorem ok_b32 : JumpOk (.bin .add .W64 (.reg .X23) (.lit 96)) (after b32 regsS) = true := by decide +kernel
public theorem ok_b39 : JumpOk (.bin .add .W64 (.reg .X23) (.lit 120)) (after b39 regsS) = true := by decide +kernel
public theorem ok_b46 : JumpOk (.reg .X27) (after b46 regsS) = true := by decide +kernel

public theorem cbz_b7 : b7 = b2 := by decide +kernel
public theorem cbz_b9 : b9 = b2 := by decide +kernel
public theorem cbz_b14 : b14 = b2 := by decide +kernel
public theorem cbz_b16 : b16 = b2 := by decide +kernel
public theorem cbz_b21 : b21 = b2 := by decide +kernel
public theorem cbz_b23 : b23 = b2 := by decide +kernel
public theorem cbz_b28 : b28 = b2 := by decide +kernel
public theorem cbz_b30 : b30 = b2 := by decide +kernel
public theorem cbz_b35 : b35 = b2 := by decide +kernel
public theorem cbz_b37 : b37 = b2 := by decide +kernel
public theorem cbz_b42 : b42 = b2 := by decide +kernel
public theorem cbz_b44 : b44 = b2 := by decide +kernel

end NativeRustcVmArm.Whir.WhirLevels
