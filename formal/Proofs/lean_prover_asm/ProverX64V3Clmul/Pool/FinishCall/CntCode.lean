module

public import ProverX64V3Clmul.Pool.FinishCall.FixWalks
public import ProverX64V3Clmul.Pool.FinishCall.PassPool
public meta import ProverX64V3Clmul.Pool.FinishCall.FixWalks
public meta import Elf.X64.Sym.WalkCmd

/-!
# The count pass of `finish` in `segments::run`: its dispatch's walks, run by the symbolic executor (x86-64)

- `cL` (`3965`): from `POOL`'s test to the store that opens the dispatch (`3994`); the task count is the frame's word at `80`, the dispatch lock's
  address goes to the one at `128`;
- `cR` (`4024`, the end of the wait): both locks released, to `L731` (`4565`);
- `cS` (`3847`, `L608`), `cT` (`4565`, `L731`): `IN_TASK`'s address, the frame's word at `64`, read into RAX.

`cntCode` is the count pass's dispatch (`PassCode`), with the window and the wait of `cntWin`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Cnt

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

/-- The count pass's jumps, from `jumpTable code`. -/
def cjt : List (Nat × Nat) :=
  [(3852, 3924), (3861, 4967), (3863, 3877), (3876, 4249), (3883, 3899), (3898, 3892), (3902, 3920),
    (3919, 3907), (3923, 3927), (3949, 5191), (3954, 4452), (3960, 4070), (3964, 4070), (3967, 4491),
    (3975, 4495), (3979, 4503), (3984, 5142), (3998, 5119), (4002, 4220), (4013, 4008), (4018, 4024),
    (4023, 4019), (4029, 4532), (4033, 4539), (4038, 5159), (4044, 4049), (4048, 4769), (4053, 4546),
    (4055, 4061), (4060, 4775), (4066, 4556), (4068, 4565), (4069, 5169), (4072, 4565), (4075, 4080),
    (4079, 4565), (4084, 5127), (4090, 4095), (4094, 4099), (4103, 4076), (4111, 4076), (4116, 4076),
    (4124, 4131), (4125, 4186), (4130, 4186), (4140, 4154), (4152, 4143), (4153, 4156), (4158, 4184),
    (4183, 4160), (4189, 4126), (4190, 4076), (4224, 4229), (4228, 4003), (4232, 4225), (4235, 4225),
    (4240, 4225), (4248, 4225), (4251, 4254), (4253, 4307), (4302, 4265), (4304, 3920), (4306, 3879),
    (4328, 4316), (4330, 3920), (4331, 3879), (4334, 4339)]

/-- The count pass's job's vtable. -/
def cntVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.22"

/-- The cuts of the dispatch: the opening, `L731`, and the blocks behind the slow paths. -/
def cntCuts : List Nat := [3994, 4565, 4491, 4495, 4503, 5142, 4532, 4539, 5159, 4769, 4775, 4556, 5169]

end

set_option Elab.async false

sym_walk cL := run code cjt cntCuts 3965 lockS
sym_walk cR := run code cjt cntCuts 4024 (unlockS 128)
sym_walk cS := run code cjt [3849] 3847 Fix.frS
sym_walk cT := run code cjt [4567] 4565 Fix.frS

@[expose] public section

theorem cS_eq : run code cjt [3849] 3847 Fix.frS = some [⟨[], cS.S0, .at 3849⟩] := by rw [cS]

theorem cT_eq : run code cjt [4567] 4565 Fix.frS = some [⟨[], cT.S0, .at 4567⟩] := by rw [cT]

theorem cS_S : cS.S0.reg .rsp = some (.ptr 0 8) ∧ cS.S0.reg .rax = some (.load 0 72 8) ∧ cS.S0.mem = [] := by decide +kernel

theorem cT_S : cT.S0.reg .rsp = some (.ptr 0 8) ∧ cT.S0.reg .rax = some (.load 0 72 8) ∧ cT.S0.mem = [] := by decide +kernel

/-- **The count pass's lock.** -/
def cntLock : LockCode where
  jt := cjt
  cuts := cntCuts
  start := 3965
  opn := 3994
  lo := 128
  ed := 704
  vt := cntVt
  nS := .load 0 88 8
  sPool := 4491
  sGpc := 4503
  sPoison := 5142
  sLock := 4495
  s0 := cL.S0
  s1 := cL.S1
  s2 := cL.S2
  s3 := cL.S3
  s4 := cL.S4
  eq := by rw [cL]; rfl
  out := by decide +kernel
  wrote := by decide +kernel
  low := by decide

/-- **The count pass's release**, to `L731`. -/
def cntUnlock : UnlockCode where
  jt := cjt
  cuts := cntCuts
  start := 4024
  out := 4565
  lo := 128
  sGpc := 4539
  sPoison := 5159
  sGpc2 := 4769
  sGpc3 := 4775
  sWake := 4556
  sPay := 5169
  sLock := 4532
  jne := false
  kb := false
  s0 := cR.S0
  s1 := cR.S1
  s2 := cR.S2
  s3 := cR.S3
  s4 := cR.S4
  s5 := cR.S5
  s6 := cR.S6
  eq := by rw [cR]; rfl
  rel := by decide +kernel
  low := by decide

/-- **The count pass's dispatch code.** -/
def cntCode : PassCode := ⟨cntLock, cntWin, cntUnlock, rfl, rfl, rfl, rfl⟩

end

end ProverX64V3Clmul.Pool.FinishCall.Cnt
