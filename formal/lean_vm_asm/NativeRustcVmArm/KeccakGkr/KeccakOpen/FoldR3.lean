module

public import NativeRustcVmArm.Code.Vm.ScaledMul.Names
public import NativeRustcVmArm.Code.Vm.ScaledFill.Names
public import NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.FoldR2
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exec3

/-!
# `keccak_open`'s fold: round 3
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm.Field (ScaledAt)

public section

variable [NativeRustcArm.Host] {k : Nat} {c : Cx} {m0 : MachineData} {rows : Array (Array EW)}

/-- **Round 3's rows 0 and 1.** -/
theorem round3_0 (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (ok : Ok c.a m0) (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b62Offset)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 (varsOf c.v 0) k37 s.data)
    (hrw : ElemsAt s.data.dmem (rwA m0) (F c.sl rows 3 0 0) 4096)
    (hsc : ScaledAt s.data.dmem (scA m0) (Scaled.fill (c.sl.getD 3 0))) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b72Offset) ∧
      Mid c m0 s'.data ∧ KAt m0 (varsOf c.v 0) k37 s'.data ∧
      ElemsAt s'.data.dmem (rwA m0) (F c.sl rows 3 2 0) 4096 ∧
      ScaledAt s'.data.dmem (scA m0) (Scaled.fill (c.sl.getD 3 0))) s := by
  refine (rowD hp hsmul hmemcpy ok hsz hrow (t := 3) (i := 0) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b62_in_code (List.cons_ne_nil _ _) run_b62 (ksA' := k37)
    (vA := .ptr 2 0) (by decide) (evP2 0)
    (by decide) (by decide) rfl b63_in_code (List.cons_ne_nil _ _) run_b63 (ksB' := k37)
    (vB := .ptr 2 1024) (by decide) (evP2 1024)
    (by decide) (by decide) rfl b64_in_code (List.cons_ne_nil _ _) run_b64 rfl (ksZ' := k38)
    (by decide) (kI := k37) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b65_in_code (List.cons_ne_nil _ _) run_b65 (by decide) rfl rfl (by decide) rfl rfl
    rfl b66_in_code (List.cons_ne_nil _ _) run_b66 (lblAt hp b65_in_code) rfl rfl rfl
    (by decide) rfl hpc hmid hk hrw hsc).bind
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, hsc1⟩ ↦ ?_
  exact rowD hp hsmul hmemcpy ok hsz hrow (t := 3) (i := 1) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b67_in_code (List.cons_ne_nil _ _) run_b67 (ksA' := k37)
    (vA := .ptr 2 2048) (by decide) (evP2 2048)
    (by decide) (by decide) rfl b68_in_code (List.cons_ne_nil _ _) run_b68 (ksB' := k37)
    (vB := .ptr 2 3072) (by decide) (evP2 3072)
    (by decide) (by decide) rfl b69_in_code (List.cons_ne_nil _ _) run_b69 rfl (ksZ' := k38)
    (by decide) (kI := k37) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b70_in_code (List.cons_ne_nil _ _) run_b70 (by decide) rfl rfl (by decide) rfl rfl
    rfl b71_in_code (List.cons_ne_nil _ _) run_b71 (lblAt hp b70_in_code) rfl rfl rfl
    (by decide) rfl hpc1 hmid1 hk1 hrw1 hsc1

/-- **Round 3's rows 2 and 3.** -/
theorem round3_1 (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (ok : Ok c.a m0) (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b72Offset)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 (varsOf c.v 0) k37 s.data)
    (hrw : ElemsAt s.data.dmem (rwA m0) (F c.sl rows 3 2 0) 4096)
    (hsc : ScaledAt s.data.dmem (scA m0) (Scaled.fill (c.sl.getD 3 0))) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b82Offset) ∧
      Mid c m0 s'.data ∧ KAt m0 (varsOf c.v 0) k81 s'.data ∧
      ElemsAt s'.data.dmem (rwA m0) (F c.sl rows 3 4 0) 4096 ∧
      ScaledAt s'.data.dmem (scA m0) (Scaled.fill (c.sl.getD 3 0))) s := by
  refine (rowD hp hsmul hmemcpy ok hsz hrow (t := 3) (i := 2) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b72_in_code (List.cons_ne_nil _ _) run_b72 (ksA' := k37)
    (vA := .ptr 2 4096) (by decide) (evP2 4096)
    (by decide) (by decide) rfl b73_in_code (List.cons_ne_nil _ _) run_b73 (ksB' := k73)
    (vB := .ptr 2 5120) (by decide) (evP2 5120)
    (by decide) (by decide) rfl b74_in_code (List.cons_ne_nil _ _) run_b74 rfl (ksZ' := k74)
    (by decide) (kI := k76) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b75_in_code (List.cons_ne_nil _ _) run_b75 (by decide) rfl rfl (by decide) rfl rfl
    rfl b76_in_code (List.cons_ne_nil _ _) run_b76 (lblAt hp b75_in_code) rfl rfl rfl
    (by decide) rfl hpc hmid hk hrw hsc).bind
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, hsc1⟩ ↦ ?_
  exact rowD hp hsmul hmemcpy ok hsz hrow (t := 3) (i := 3) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b77_in_code (List.cons_ne_nil _ _) run_b77 (ksA' := k77)
    (vA := .ptr 2 6144) (by decide) (evP2 6144)
    (by decide) (by decide) rfl b78_in_code (List.cons_ne_nil _ _) run_b78 (ksB' := k78)
    (vB := .ptr 2 7168) (by decide) (evP2 7168)
    (by decide) (by decide) rfl b79_in_code (List.cons_ne_nil _ _) run_b79 rfl (ksZ' := k79)
    (by decide) (kI := k81) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b80_in_code (List.cons_ne_nil _ _) run_b80 (by decide) rfl rfl (by decide) rfl rfl
    rfl b81_in_code (List.cons_ne_nil _ _) run_b81 (lblAt hp b80_in_code) rfl rfl rfl
    (by decide) rfl hpc1 hmid1 hk1 hrw1 hsc1

/-- **Round 3**: its `Scaled` (`b61`) and its 4 rows, to `b82`. -/
theorem round3 (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (ok : Ok c.a m0) (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b61Offset)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 (varsOf c.v 0) k37 s.data)
    (hrw : ElemsAt s.data.dmem (rwA m0) (Fr c.sl rows 3) 4096) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b82Offset) ∧ Mid c m0 s'.data ∧
      KAt m0 (varsOf c.v 0) k81 s'.data ∧
      ElemsAt s'.data.dmem (rwA m0) (Fr c.sl rows 4) 4096) s := by
  refine (fillRound hp hfill ok (ks' := k37) (by decide) rfl b61_in_code
    (List.cons_ne_nil _ _) run_b61 (t := 3) (by decide) (by decide) hpc hmid hk).bind
    fun s0 ⟨hpc0, hmid0, hk0, hsc0, hrw0⟩ ↦ ?_
  rw [← F_zero] at hrw
  refine (round3_0 hp hsmul hmemcpy ok hsz hrow (hpc0.trans (by rw [Nat.add_assoc]; rfl)) hmid0 hk0 (hrw0 _ hrw) hsc0).bind
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, hsc1⟩ ↦ ?_
  refine (round3_1 hp hsmul hmemcpy ok hsz hrow hpc1 hmid1 hk1 hrw1 hsc1).mono
    fun s2 ⟨hpc2, hmid2, hk2, hrw2, _⟩ ↦ ⟨hpc2, hmid2, hk2, ?_⟩
  rw [show (4 : Nat) = half 3 from rfl, F_half] at hrw2
  exact hrw2

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
