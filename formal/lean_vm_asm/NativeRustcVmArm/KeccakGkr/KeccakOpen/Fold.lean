module

public import NativeRustcVmArm.Code.Vm.ScaledMul.Names
public import NativeRustcVmArm.Code.Vm.ScaledFill.Names
public import NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.FoldR01
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.FoldR2c
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.FoldR5

/-!
# `keccak_open`: the fold

From the start of round 0's loop (`b6`, after `b5`) to `b99`: the rows folded six times, round by
round (`round0`, round 1's `Scaled` (`b12`) and start (`b13`), `round1`, `round2` to `round5`).
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen

public section

variable [NativeRustcArm.Host] {k : Nat}

/-- **The fold**: from `b6` with round 0's row `0` to `b99`, the rows folded. -/
theorem fold_run (hp : Placed code k)
    (hsmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {c : Cx} {m0 : MachineData} {rows : Array (Array EW)} (ok : Ok c.a m0)
    (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b6Offset))
    (hI : LoopI c m0 rows 0 0 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b99Offset) ∧ Mid c m0 s'.data ∧
      s'.data.regs.getXReg .X27 = c.v.c0 ∧
      ElemsAt s'.data.dmem (rwA m0) (Fr c.sl rows 6) 4096) s := by
  -- round 0
  refine (round0 hp hsmul hmemcpy ok hsz hrow hpc hI).bind
    fun s1 ⟨hpc1, hmid1, hk1, hrw1, _⟩ ↦ ?_
  -- `b12`: round 1's `Scaled`
  refine (fillRound hp hfill ok (ks := kF) (ks' := kF) (vars := varsOf c.v 0) (by decide) rfl
    b12_in_code (List.cons_ne_nil _ _) run_b12 (t := 1) (by decide) (by decide) hpc1 hmid1
    (KAt.revar (hk1.sub (show subK kF kO = true by decide)) (by decide))).bind
    fun s2 ⟨hpc2, hmid2, hk2, hsc2, hrw2⟩ ↦ ?_
  -- `b13`: round 1's start
  refine (zeroBlock hp ok (ks' := kS1) (by decide) rfl b13_in_code (List.cons_ne_nil _ _)
    run_b13 rfl (by decide) (hpc2.trans (by rw [Nat.add_assoc]; rfl)) hmid2 hk2).bind
    fun s3 ⟨hpc3, hmid3, hk3, hd3⟩ ↦ ?_
  have hrw3 : ElemsAt s3.data.dmem (rwA m0) (F c.sl rows 1 0 0) 4096 := by
    rw [hd3, F_zero, ← F_half]
    exact hrw2 _ hrw1
  refine (round1 hp hsmul hmemcpy ok hsz hrow (hpc3.trans (by rw [Nat.add_assoc]; rfl))
    ⟨hmid3, kO_zero hk3, hrw3, by rw [hd3]; exact hsc2⟩).bind
    fun s4 ⟨hpc4, hmid4, hk4, hrw4, _⟩ ↦ ?_
  rw [show (16 : Nat) = half 1 from rfl, F_half] at hrw4
  -- rounds 2 to 5
  refine (round2 hp hsmul hmemcpy ok hsz hrow hfill hpc4 hmid4
    (KAt.revar (hk4.sub (show subK kF kO = true by decide)) (by decide)) hrw4).bind
    fun s5 ⟨hpc5, hmid5, hk5, hrw5⟩ ↦ ?_
  refine (round3 hp hsmul hmemcpy ok hsz hrow hfill hpc5 hmid5 hk5 hrw5).bind
    fun s6 ⟨hpc6, hmid6, hk6, hrw6⟩ ↦ ?_
  refine (round4 hp hsmul hmemcpy ok hsz hrow hfill hpc6 hmid6 hk6 hrw6).bind
    fun s7 ⟨hpc7, hmid7, hk7, hrw7⟩ ↦ ?_
  exact round5 hp hsmul hmemcpy hfill ok hsz hrow hpc7 hmid7 hk7 hrw7

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
