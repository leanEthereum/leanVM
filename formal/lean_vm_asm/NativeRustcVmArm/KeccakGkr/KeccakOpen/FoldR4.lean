module

public import NativeRustcVmArm.Code.Vm.ScaledMul.Names
public import NativeRustcVmArm.Code.Vm.ScaledFill.Names
public import NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.FoldR3

/-!
# `keccak_open`'s fold: round 4
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm.Field (ScaledAt)

public section

variable [NativeRustcArm.Host] {k : Nat} {c : Cx} {m0 : MachineData} {rows : Array (Array EW)}

/-- **Round 4's rows 0 and 1.** -/
theorem round4_0 (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (ok : Ok c.a m0) (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b83Offset)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 (varsOf c.v 0) k81 s.data)
    (hrw : ElemsAt s.data.dmem (rwA m0) (F c.sl rows 4 0 0) 4096)
    (hsc : ScaledAt s.data.dmem (scA m0) (Scaled.fill (c.sl.getD 4 0))) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b93Offset) ∧
      Mid c m0 s'.data ∧ KAt m0 (varsOf c.v 0) k81 s'.data ∧
      ElemsAt s'.data.dmem (rwA m0) (F c.sl rows 4 2 0) 4096 ∧
      ScaledAt s'.data.dmem (scA m0) (Scaled.fill (c.sl.getD 4 0))) s := by
  refine (rowD hp hsmul hmemcpy ok hsz hrow (t := 4) (i := 0) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b83_in_code (List.cons_ne_nil _ _) run_b83 (ksA' := k81)
    (vA := .ptr 2 0) (by decide) (evP2 0)
    (by decide) (by decide) rfl b84_in_code (List.cons_ne_nil _ _) run_b84 (ksB' := k81)
    (vB := .ptr 2 1024) (by decide) (evP2 1024)
    (by decide) (by decide) rfl b85_in_code (List.cons_ne_nil _ _) run_b85 rfl (ksZ' := k85)
    (by decide) (kI := k81) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b86_in_code (List.cons_ne_nil _ _) run_b86 (by decide) rfl rfl (by decide) rfl rfl
    rfl b87_in_code (List.cons_ne_nil _ _) run_b87 (lblAt hp b86_in_code) rfl rfl rfl
    (by decide) rfl hpc hmid hk hrw hsc).bind
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, hsc1⟩ ↦ ?_
  exact rowD hp hsmul hmemcpy ok hsz hrow (t := 4) (i := 1) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b88_in_code (List.cons_ne_nil _ _) run_b88 (ksA' := k81)
    (vA := .ptr 2 2048) (by decide) (evP2 2048)
    (by decide) (by decide) rfl b89_in_code (List.cons_ne_nil _ _) run_b89 (ksB' := k81)
    (vB := .ptr 2 3072) (by decide) (evP2 3072)
    (by decide) (by decide) rfl b90_in_code (List.cons_ne_nil _ _) run_b90 rfl (ksZ' := k85)
    (by decide) (kI := k81) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b91_in_code (List.cons_ne_nil _ _) run_b91 (by decide) rfl rfl (by decide) rfl rfl
    rfl b92_in_code (List.cons_ne_nil _ _) run_b92 (lblAt hp b91_in_code) rfl rfl rfl
    (by decide) rfl hpc1 hmid1 hk1 hrw1 hsc1

/-- **Round 4**: its `Scaled` (`b82`) and its 2 rows, to `b93`. -/
theorem round4 (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (ok : Ok c.a m0) (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b82Offset)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 (varsOf c.v 0) k81 s.data)
    (hrw : ElemsAt s.data.dmem (rwA m0) (Fr c.sl rows 4) 4096) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b93Offset) ∧ Mid c m0 s'.data ∧
      KAt m0 (varsOf c.v 0) k81 s'.data ∧
      ElemsAt s'.data.dmem (rwA m0) (Fr c.sl rows 5) 4096) s := by
  refine (fillRound hp hfill ok (ks' := k81) (by decide) rfl b82_in_code
    (List.cons_ne_nil _ _) run_b82 (t := 4) (by decide) (by decide) hpc hmid hk).bind
    fun s0 ⟨hpc0, hmid0, hk0, hsc0, hrw0⟩ ↦ ?_
  rw [← F_zero] at hrw
  refine (round4_0 hp hsmul hmemcpy ok hsz hrow (hpc0.trans (by rw [Nat.add_assoc]; rfl)) hmid0 hk0 (hrw0 _ hrw) hsc0).mono
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, _⟩ ↦ ⟨hpc1, hmid1, hk1, ?_⟩
  rw [show (2 : Nat) = half 4 from rfl, F_half] at hrw1
  exact hrw1

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
