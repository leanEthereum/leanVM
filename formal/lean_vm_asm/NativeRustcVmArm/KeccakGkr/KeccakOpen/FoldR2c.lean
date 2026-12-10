module

public import NativeRustcVmArm.Code.Vm.ScaledMul.Names
public import NativeRustcVmArm.Code.Vm.ScaledFill.Names
public import NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.FoldR2

/-!
# `keccak_open`'s fold: round 2's rows 4 to 7, the round
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm.Field (ScaledAt)

public section

variable [NativeRustcArm.Host] {k : Nat} {c : Cx} {m0 : MachineData} {rows : Array (Array EW)}

/-- **Round 2's rows 4 and 5.** -/
theorem round2_2 (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (ok : Ok c.a m0) (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b41Offset)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 (varsOf c.v 0) k37 s.data)
    (hrw : ElemsAt s.data.dmem (rwA m0) (F c.sl rows 2 4 0) 4096)
    (hsc : ScaledAt s.data.dmem (scA m0) (Scaled.fill (c.sl.getD 2 0))) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b51Offset) ∧
      Mid c m0 s'.data ∧ KAt m0 (varsOf c.v 0) k37 s'.data ∧
      ElemsAt s'.data.dmem (rwA m0) (F c.sl rows 2 6 0) 4096 ∧
      ScaledAt s'.data.dmem (scA m0) (Scaled.fill (c.sl.getD 2 0))) s := by
  refine (rowD hp hsmul hmemcpy ok hsz hrow (t := 2) (i := 4) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b41_in_code (List.cons_ne_nil _ _) run_b41 (ksA' := k37)
    (vA := .ptr 2 8192) (by decide) (evP2 8192)
    (by decide) (by decide) rfl b42_in_code (List.cons_ne_nil _ _) run_b42 (ksB' := k37)
    (vB := .ptr 2 9216) (by decide) (evP2 9216)
    (by decide) (by decide) rfl b43_in_code (List.cons_ne_nil _ _) run_b43 rfl (ksZ' := k38)
    (by decide) (kI := k37) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b44_in_code (List.cons_ne_nil _ _) run_b44 (by decide) rfl rfl (by decide) rfl rfl
    rfl b45_in_code (List.cons_ne_nil _ _) run_b45 (lblAt hp b44_in_code) rfl rfl rfl
    (by decide) rfl hpc hmid hk hrw hsc).bind
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, hsc1⟩ ↦ ?_
  exact rowD hp hsmul hmemcpy ok hsz hrow (t := 2) (i := 5) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b46_in_code (List.cons_ne_nil _ _) run_b46 (ksA' := k37)
    (vA := .ptr 2 10240) (by decide) (evP2 10240)
    (by decide) (by decide) rfl b47_in_code (List.cons_ne_nil _ _) run_b47 (ksB' := k37)
    (vB := .ptr 2 11264) (by decide) (evP2 11264)
    (by decide) (by decide) rfl b48_in_code (List.cons_ne_nil _ _) run_b48 rfl (ksZ' := k38)
    (by decide) (kI := k37) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b49_in_code (List.cons_ne_nil _ _) run_b49 (by decide) rfl rfl (by decide) rfl rfl
    rfl b50_in_code (List.cons_ne_nil _ _) run_b50 (lblAt hp b49_in_code) rfl rfl rfl
    (by decide) rfl hpc1 hmid1 hk1 hrw1 hsc1

/-- **Round 2's rows 6 and 7.** -/
theorem round2_3 (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (ok : Ok c.a m0) (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b51Offset)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 (varsOf c.v 0) k37 s.data)
    (hrw : ElemsAt s.data.dmem (rwA m0) (F c.sl rows 2 6 0) 4096)
    (hsc : ScaledAt s.data.dmem (scA m0) (Scaled.fill (c.sl.getD 2 0))) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b61Offset) ∧
      Mid c m0 s'.data ∧ KAt m0 (varsOf c.v 0) k37 s'.data ∧
      ElemsAt s'.data.dmem (rwA m0) (F c.sl rows 2 8 0) 4096 ∧
      ScaledAt s'.data.dmem (scA m0) (Scaled.fill (c.sl.getD 2 0))) s := by
  refine (rowD hp hsmul hmemcpy ok hsz hrow (t := 2) (i := 6) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b51_in_code (List.cons_ne_nil _ _) run_b51 (ksA' := k37)
    (vA := .ptr 2 12288) (by decide) (evP2 12288)
    (by decide) (by decide) rfl b52_in_code (List.cons_ne_nil _ _) run_b52 (ksB' := k37)
    (vB := .ptr 2 13312) (by decide) (evP2 13312)
    (by decide) (by decide) rfl b53_in_code (List.cons_ne_nil _ _) run_b53 rfl (ksZ' := k38)
    (by decide) (kI := k37) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b54_in_code (List.cons_ne_nil _ _) run_b54 (by decide) rfl rfl (by decide) rfl rfl
    rfl b55_in_code (List.cons_ne_nil _ _) run_b55 (lblAt hp b54_in_code) rfl rfl rfl
    (by decide) rfl hpc hmid hk hrw hsc).bind
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, hsc1⟩ ↦ ?_
  exact rowD hp hsmul hmemcpy ok hsz hrow (t := 2) (i := 7) (vars := varsOf c.v 0)
    (by decide) (by decide) rfl
    (by decide) (by decide) b56_in_code (List.cons_ne_nil _ _) run_b56 (ksA' := k37)
    (vA := .ptr 2 14336) (by decide) (evP2 14336)
    (by decide) (by decide) rfl b57_in_code (List.cons_ne_nil _ _) run_b57 (ksB' := k37)
    (vB := .ptr 2 15360) (by decide) (evP2 15360)
    (by decide) (by decide) rfl b58_in_code (List.cons_ne_nil _ _) run_b58 rfl (ksZ' := k38)
    (by decide) (kI := k37) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    rfl b59_in_code (List.cons_ne_nil _ _) run_b59 (by decide) rfl rfl (by decide) rfl rfl
    rfl b60_in_code (List.cons_ne_nil _ _) run_b60 (lblAt hp b59_in_code) rfl rfl rfl
    (by decide) rfl hpc1 hmid1 hk1 hrw1 hsc1

/-- **Round 2**: its `Scaled` (`b20`) and its 8 rows, to `b61`. -/
theorem round2 (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (ok : Ok c.a m0) (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b20Offset)) (hmid : Mid c m0 s.data)
    (hk : KAt m0 (varsOf c.v 0) kF s.data)
    (hrw : ElemsAt s.data.dmem (rwA m0) (Fr c.sl rows 2) 4096) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b61Offset) ∧ Mid c m0 s'.data ∧
      KAt m0 (varsOf c.v 0) k37 s'.data ∧
      ElemsAt s'.data.dmem (rwA m0) (Fr c.sl rows 3) 4096) s := by
  refine (fillRound hp hfill ok (ks' := kF) (by decide) rfl b20_in_code
    (List.cons_ne_nil _ _) run_b20 (t := 2) (by decide) (by decide) hpc hmid hk).bind
    fun s0 ⟨hpc0, hmid0, hk0, hsc0, hrw0⟩ ↦ ?_
  rw [← F_zero] at hrw
  refine (round2_0 hp hsmul hmemcpy ok hsz hrow (hpc0.trans (by rw [Nat.add_assoc]; rfl)) hmid0 hk0 (hrw0 _ hrw) hsc0).bind
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, hsc1⟩ ↦ ?_
  refine (round2_1 hp hsmul hmemcpy ok hsz hrow hpc1 hmid1 hk1 hrw1 hsc1).bind
    fun s2 ⟨hpc2, hmid2, hk2, hrw2, hsc2⟩ ↦ ?_
  refine (round2_2 hp hsmul hmemcpy ok hsz hrow hpc2 hmid2 hk2 hrw2 hsc2).bind
    fun s3 ⟨hpc3, hmid3, hk3, hrw3, hsc3⟩ ↦ ?_
  refine (round2_3 hp hsmul hmemcpy ok hsz hrow hpc3 hmid3 hk3 hrw3 hsc3).mono
    fun s4 ⟨hpc4, hmid4, hk4, hrw4, _⟩ ↦ ⟨hpc4, hmid4, hk4, ?_⟩
  rw [show (8 : Nat) = half 2 from rfl, F_half] at hrw4
  exact hrw4

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
