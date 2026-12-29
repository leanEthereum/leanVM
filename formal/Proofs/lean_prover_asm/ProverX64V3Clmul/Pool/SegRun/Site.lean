module

public import ProverX64V3Clmul.Pool.FinishCall.FixWalks
public import ProverX64V3Clmul.Pool.FinishCall.PassPool
public meta import ProverX64V3Clmul.Pool.FinishCall.FixWalks
public meta import ProverX64V3Clmul.Trace.Common
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd

/-!
# The segments' dispatch in `segments::run`: its code (x86-64)

`dispatch` (`segments.rs`) runs the segments by `parallel::map_collect`, at directives `2006` to `2131` of the pinned `segments::run`:

- `sH` (`2006`): `IN_TASK` tested clear and set, `TOPOLOGY`'s threads: fewer than two, the inline path (`2019`); else `POOL`'s test (`2024`);
- `sL` (`2024`): the dispatch lock taken, the job's words written, to the store that opens the dispatch (`2054`); the lock's address goes to the
  frame's word at `16`, the task count is the word at `72`, the environment is at `448`;
- `segWin`: the window (`2054` to `drain`'s call at `2065`, with the wake loop `3642` to `3669`) and the wait (`2066` to `2083`);
- `sU` (`2083`): the panic lock taken, no payload, both locks released, to `2128`;
- `sC` (`2128`): `IN_TASK` cleared, to `2131`.

It is the third site of `segments::run`, with the code shape of `finish`'s two: `segCode` is its instance of the kit (`PassPool`). `TOPOLOGY`'s and
`POOL`'s setups (`4377`, `4380`) are cuts: the kit's context has the pool set up.
-/

namespace ProverX64V3Clmul.Pool.SegRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Pool.FinishCall.Fix (headS cTopo cIn tSum)
open ProverX64V3Clmul.Trace (writesIn)

@[expose] public section

/-- The segments' job's vtable. -/
def segVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.13"

/-- The segment worker, `map_collect`'s range closure: the inline path's callee and the vtable's `call` slot. -/
def segTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectINtNtCskADBYZwJmSU_4core6option6OptionTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute3RunNtNtB1C_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3VecAyj19_EEENCNCNvB2z_8dispatchs0_00E0E0B1E_"

/-- The site's jumps, from `jumpTable code`. -/
def jt : List (Nat × Nat) :=
  [(2008, 5037), (2013, 4377), (2018, 2024), (2027, 4380), (2035, 4383), (2039, 4390), (2044, 5043),
    (2088, 4398), (2092, 4405), (2097, 5054), (2103, 2108), (2107, 4432), (2112, 4412),
    (2114, 2120), (2119, 4438), (2125, 4422), (2127, 5081)]

/-- The site's cuts: the inline path, `POOL`'s test, the opening, the release's end, the site's end, and the blocks behind the slow paths. -/
def cuts : List Nat := [2019, 2024, 2054, 2128, 2131, 4377, 4380, 4383, 4390, 4398, 4405, 4412, 4422, 4432, 4438, 5037, 5043, 5054, 5081]

/-- Two threads or more. -/
def cT2 : SBool := (SBool.cmp .ult .W64 tSum (.lit 2)).not

/-- At the clear: the frame, and `IN_TASK`'s byte, whose address is the frame's word at `64`. -/
def clearS : SState := initRo [] [2456, 1] [(.rsp, .ptr 0 8)] [] [] [(.load 0 72 8, 1, 0)]

end

set_option Elab.async false

sym_walk sH := run code jt cuts 2006 headS
sym_walk sL := run code jt cuts 2024 lockS
sym_walk sU := run code jt cuts 2083 (unlockS 16)
sym_walk sC := run code jt cuts 2128 clearS

@[expose] public section

theorem sH_eq : run code jt cuts 2006 headS = some
    [⟨[(cIn, true)], sH.S0, .at 5037⟩, ⟨[(cTopo, true), (cIn, false)], sH.S1, .at 4377⟩,
     ⟨[(cT2, true), (cTopo, false), (cIn, false)], sH.S2, .at 2024⟩,
     ⟨[(cT2, false), (cTopo, false), (cIn, false)], sH.S2, .at 2019⟩] := by
  rw [sH]; rfl

theorem sH_S : sH.S2.reg .rsp = some (.ptr 0 8) ∧ sH.S2.mem = [⟨2, 0, 1, .lit 1⟩] ∧ sH.S2.reg .rbx = some (.reg .rbx) ∧
    writesIn [2] sH.S2 = true := by
  decide +kernel

theorem sC_eq : run code jt cuts 2128 clearS = some [⟨[], sC.S0, .at 2131⟩] := by
  rw [sC]

theorem sC_S : sC.S0.reg .rsp = some (.ptr 0 8) ∧ sC.S0.mem = [⟨1, 0, 1, .lit 0⟩] ∧ sC.S0.reg .rbx = some (.reg .rbx) ∧
    writesIn [1] sC.S0 = true := by
  decide +kernel

/-- **The segments' lock.** -/
def segLock : LockCode where
  jt := jt
  cuts := cuts
  start := 2024
  opn := 2054
  lo := 16
  ed := 448
  vt := segVt
  nS := .load 0 80 8
  sPool := 4380
  sGpc := 4390
  sPoison := 5043
  sLock := 4383
  s0 := sL.S0
  s1 := sL.S1
  s2 := sL.S2
  s3 := sL.S3
  s4 := sL.S4
  eq := by rw [sL]; rfl
  out := by decide +kernel
  wrote := by decide +kernel
  low := by decide

/-- The segments' certificate: `drain`'s call, the read of a worker's flag, the loop's counter R12, no own slot, the labels. -/
def segCert : Open.Cert := ⟨2065, 3652, [.r12], [], [], [(".LSegmentsRun_571", 3642), (".LSegmentsRun_572", 3647),
  (".LSegmentsRun_573", 3651), (".LSegmentsRun_285", 2063), (".LSegmentsRun_829", 5064)]⟩

/-- **The segments' window and wait.** -/
def segWin : Window where
  opn := 2054
  ret := 2066
  cert := segCert
  fin := Open.finalsOf segCert code 60 [] (headOf segCert 2054)
  kb := true
  call := rfl
  rd := rfl
  wr := rfl
  check := by decide +kernel
  fixed := by decide +kernel
  regs := by decide +kernel
  wait := by decide +kernel
  waitOut := by decide +kernel
  last := by decide +kernel

/-- **The segments' release**, to `2128`. -/
def segUnlock : UnlockCode where
  jt := jt
  cuts := cuts
  start := 2083
  out := 2128
  lo := 16
  sGpc := 4405
  sPoison := 5054
  sGpc2 := 4432
  sGpc3 := 4438
  sWake := 4422
  sPay := 5081
  sLock := 4398
  jne := true
  kb := true
  s0 := sU.S0
  s1 := sU.S1
  s2 := sU.S2
  s3 := sU.S3
  s4 := sU.S4
  s5 := sU.S5
  s6 := sU.S6
  eq := by rw [sU]; rfl
  rel := by decide +kernel
  low := by decide

/-- **The segments' dispatch code.** -/
def segCode : PassCode := ⟨segLock, segWin, segUnlock, rfl, rfl, rfl, rfl⟩

/-- **The segments' job**, but for its bytes: `n` segments, the environment at the frame's `448`, a claim's code the segment worker. `J` are the job's bytes,
`Rd` and `W` those that a claim reads and writes, `Wr` all that the claims write, but for the blocks that they allocate. -/
abbrev segJob (n : Nat) (J Rd Wr : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop) : PassJob where
  vt := segVt
  entry := segTrampoline
  n := n
  ed := 448
  J := J
  Rd := Rd
  Wr := Wr
  W := W

end

end ProverX64V3Clmul.Pool.SegRun
