module

public import NativeRustcVmArm.Code.Vm.ScaledMul.Names
public import NativeRustcVmArm.Code.Vm.ScaledFill.Names
public import NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.FoldRow
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.FoldFill
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exec2

/-!
# `keccak_open`'s fold: round 2's rows 0 to 3
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm.Field (ScaledAt)

public section

variable [NativeRustcArm.Host] {k : Nat} {c : Cx} {m0 : MachineData} {rows : Array (Array EW)}

/-- **Round 2's rows 0 and 1.** -/
theorem round2_0 (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (ok : Ok c.a m0) (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b21Offset)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 (varsOf c.v 0) kF s.data)
    (hrw : ElemsAt s.data.dmem (rwA m0) (F c.sl rows 2 0 0) 4096)
    (hsc : ScaledAt s.data.dmem (scA m0) (Scaled.fill (c.sl.getD 2 0))) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b31Offset) ∧
      Mid c m0 s'.data ∧ KAt m0 (varsOf c.v 0) k22 s'.data ∧
      ElemsAt s'.data.dmem (rwA m0) (F c.sl rows 2 2 0) 4096 ∧
      ScaledAt s'.data.dmem (scA m0) (Scaled.fill (c.sl.getD 2 0))) s := by
  refine (rowD hp hsmul hmemcpy ok hsz hrow (t := 2) (i := 0) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b21_in_code (List.cons_ne_nil _ _) run_b21 (ksA' := k21)
    (vA := .ptr 2 0) (by decide) (evP2 0)
    (by decide) (by decide) rfl b22_in_code (List.cons_ne_nil _ _) run_b22 (ksB' := k22)
    (vB := .ptr 2 1024) (by decide) (evP2 1024)
    (by decide) (by decide) rfl b23_in_code (List.cons_ne_nil _ _) run_b23 rfl (ksZ' := k23)
    (by decide) (kI := k22) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b24_in_code (List.cons_ne_nil _ _) run_b24 (by decide) rfl rfl (by decide) rfl rfl
    rfl b25_in_code (List.cons_ne_nil _ _) run_b25 (lblAt hp b24_in_code) rfl rfl rfl
    (by decide) rfl hpc hmid hk hrw hsc).bind
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, hsc1⟩ ↦ ?_
  exact rowD hp hsmul hmemcpy ok hsz hrow (t := 2) (i := 1) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b26_in_code (List.cons_ne_nil _ _) run_b26 (ksA' := k22)
    (vA := .ptr 2 2048) (by decide) (evP2 2048)
    (by decide) (by decide) rfl b27_in_code (List.cons_ne_nil _ _) run_b27 (ksB' := k22)
    (vB := .ptr 2 3072) (by decide) (evP2 3072)
    (by decide) (by decide) rfl b28_in_code (List.cons_ne_nil _ _) run_b28 rfl (ksZ' := k23)
    (by decide) (kI := k22) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b29_in_code (List.cons_ne_nil _ _) run_b29 (by decide) rfl rfl (by decide) rfl rfl
    rfl b30_in_code (List.cons_ne_nil _ _) run_b30 (lblAt hp b29_in_code) rfl rfl rfl
    (by decide) rfl hpc1 hmid1 hk1 hrw1 hsc1

/-- **Round 2's rows 2 and 3.** -/
theorem round2_1 (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (ok : Ok c.a m0) (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b31Offset)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 (varsOf c.v 0) k22 s.data)
    (hrw : ElemsAt s.data.dmem (rwA m0) (F c.sl rows 2 2 0) 4096)
    (hsc : ScaledAt s.data.dmem (scA m0) (Scaled.fill (c.sl.getD 2 0))) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b41Offset) ∧
      Mid c m0 s'.data ∧ KAt m0 (varsOf c.v 0) k37 s'.data ∧
      ElemsAt s'.data.dmem (rwA m0) (F c.sl rows 2 4 0) 4096 ∧
      ScaledAt s'.data.dmem (scA m0) (Scaled.fill (c.sl.getD 2 0))) s := by
  refine (rowD hp hsmul hmemcpy ok hsz hrow (t := 2) (i := 2) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b31_in_code (List.cons_ne_nil _ _) run_b31 (ksA' := k31)
    (vA := .ptr 2 4096) (by decide) (evP2 4096)
    (by decide) (by decide) rfl b32_in_code (List.cons_ne_nil _ _) run_b32 (ksB' := k32)
    (vB := .ptr 2 5120) (by decide) (evP2 5120)
    (by decide) (by decide) rfl b33_in_code (List.cons_ne_nil _ _) run_b33 rfl (ksZ' := k33)
    (by decide) (kI := k32) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b34_in_code (List.cons_ne_nil _ _) run_b34 (by decide) rfl rfl (by decide) rfl rfl
    rfl b35_in_code (List.cons_ne_nil _ _) run_b35 (lblAt hp b34_in_code) rfl rfl rfl
    (by decide) rfl hpc hmid hk hrw hsc).bind
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, hsc1⟩ ↦ ?_
  exact rowD hp hsmul hmemcpy ok hsz hrow (t := 2) (i := 3) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b36_in_code (List.cons_ne_nil _ _) run_b36 (ksA' := k36)
    (vA := .ptr 2 6144) (by decide) (evP2 6144)
    (by decide) (by decide) rfl b37_in_code (List.cons_ne_nil _ _) run_b37 (ksB' := k37)
    (vB := .ptr 2 7168) (by decide) (evP2 7168)
    (by decide) (by decide) rfl b38_in_code (List.cons_ne_nil _ _) run_b38 rfl (ksZ' := k38)
    (by decide) (kI := k37) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b39_in_code (List.cons_ne_nil _ _) run_b39 (by decide) rfl rfl (by decide) rfl rfl
    rfl b40_in_code (List.cons_ne_nil _ _) run_b40 (lblAt hp b39_in_code) rfl rfl rfl
    (by decide) rfl hpc1 hmid1 hk1 hrw1 hsc1

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
