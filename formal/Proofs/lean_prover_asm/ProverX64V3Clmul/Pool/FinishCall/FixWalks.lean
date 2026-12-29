module

public import ProverX64V3Clmul.Pool.FinishCall.LockCode
public meta import ProverX64V3Clmul.Pool.FinishCall.LockCode
public meta import ProverX64V3Clmul.Trace.Common
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd

/-!
# `finish`'s first pass in `segments::run`, run by the symbolic executor (x86-64)

The fixups' pass, but for the window from its opening to the end of its wait (`Window`), in walks from cut to cut:

- `hA`, `hA64` (`3625`, `L567`): `TOPOLOGY`'s threads, the count `⌈L / 32·T⌉` by a 64- or 32-bit `div`;
- `hB`, `hB32`, `hB64` (`3674`, `L578`): the chunk width, the environment's chain in the frame, the task count by a second `div`;
- `hC` (`3713`, `L581`): the chain's last words, `IN_TASK` set;
- `pA` (`3728`, `L583`): fewer than two tasks or one thread, the inline path (`L606`, `3839`); else `POOL`'s test (`3735`);
- `pL` (`3735`): the dispatch lock taken, the job's words written, the counter and `Pool::exited` `0`, to the store that opens the
  dispatch (`3763`);
- `pU` (`3793`, `L596`, the end of the wait): the panic lock taken, no payload, both locks released, to `L608` (`3847`);
- `pI` (`3839`): the inline call of the trampoline on all the tasks, unless there is none, to `L608`.

The slow paths and the stop blocks are cuts: each is excluded by the facts at its walk's start, but for a claim's panic. Region 0 is
`run`'s frame from `R - 8`, so the frame's word at `R + o` is `load 0 (o + 8)`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Fix

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (keepsAll)
open ProverAsm.Runtime (topologyLabel finishFixupsTrampoline)
open ProverX64V3Clmul.Trace (writesIn)

@[expose] public section

/-- The fixups' job's vtable. -/
def fixVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.21"

/-- `TOPOLOGY`'s label, as the code names it. -/
def topoL : Label := "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY"

/-- The pass's jumps, from `jumpTable code`. -/
def jt : List (Nat × Nat) :=
  [(3628, 4444), (3633, 5179), (3637, 3670), (3641, 3674), (3702, 3708), (3707, 3713),
    (3722, 5184), (3727, 4448), (3730, 3839), (3734, 3839), (3737, 4456), (3745, 4460),
    (3749, 4468), (3754, 5099), (3798, 4477), (3802, 4484), (3807, 5132), (3813, 3818), (3817, 4757),
    (3822, 4512), (3824, 3830), (3829, 4763), (3835, 4522), (3837, 3847), (3838, 5154), (3841, 3847)]

/-- The pass's cuts: `L578`, `L581`, `L583`, `POOL`'s test, the opening, the inline path (`L606`), `L608`, and the blocks behind the slow
paths. -/
def cuts : List Nat := [3674, 3713, 3728, 3735, 3763, 3839, 3847, 4444, 4448, 4456, 4460, 4468, 4477, 4484, 4512, 4522, 4757, 4763,
  5099, 5132, 5154, 5179, 5184]

/-- The frame (RSP at its offset 8), `TOPOLOGY` and the `IN_TASK` byte. -/
def headS : SState :=
  initRo [1] [2456, 20, 1] [(.rsp, .ptr 0 8)] [(topoL, 1)] [] [(.load 0 72 8, 2, 0)]

/-- After a `div`: RAX and RDX the variables `0` and `1`, the flags unknown. -/
def afterDiv (S : SState) : SState :=
  ((S.setReg .rax (some (.var 0))).setReg .rdx (some (.var 1))).setFlags unknownFlags

/-- `TOPOLOGY` not initialized (its `Once` word not `0`). -/
def cTopo : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0)).not

/-- `32 · num_threads()`, the chunks per thread's count. -/
def tS : Sym := .bin .shl .W64 (.bin .add .W64 (.load 1 8 8) (.load 1 0 8)) (.lit 5)

/-- The divisor is zero. -/
def cT0 : SBool := .cmp .eq .W64 tS (.lit 0)

/-- The outputs' count `L` (the frame's word at `16`). -/
def LS : Sym := .load 0 24 8

/-- `L` and `32 · T` below `2 ^ 32`. -/
def cSmall : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 LS tS) (.lit 32)) (.lit 0)

/-- The chunks' count `⌈L / 32·T⌉` from the quotient and the remainder (RAX, RDX at `L578`). -/
def qS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))

/-- At least `64`. -/
def w0S : Sym := .ite (.cmp .ult .W64 qS (.lit 65)) (.lit 64) qS

/-- `max L 1`. -/
def maxS : Sym := .bin .add .W64 LS (.ite (.cmp .ult .W64 LS (.lit 1)) (.lit 1) (.lit 0))

/-- The chunk width `min (max L 1) w0`. -/
def wS : Sym := .ite (.not (.cmp .ult .W64 maxS w0S)) w0S maxS

/-- `L + w - 1`. -/
def mS : Sym := .bin .sub .W64 (.bin .add .W64 LS wS) (.lit 1)

/-- `L + w - 1` and `w` below `2 ^ 32`. -/
def cSmall2 : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 mS wS) (.lit 32)) (.lit 0)

/-- The environment's chain's first words: at `1024` the view (the outputs' base, `w`, `L`), at
`664` the width, at `448` the closure's two references, at `672` its address. -/
def chainA : List Write :=
  [⟨0, 1048, 8, LS⟩, ⟨0, 1040, 8, wS⟩, ⟨0, 1032, 8, .load 0 32 8⟩, ⟨0, 680, 8, .ptr 0 456⟩,
    ⟨0, 464, 8, .ptr 0 672⟩, ⟨0, 456, 8, .ptr 0 319⟩, ⟨0, 672, 8, wS⟩]

/-- `IN_TASK` set. -/
def cIn : SBool := (SBool.cmp .eq .W8 (.load 2 0 1) (.lit 0)).not

/-- The chain's last words: at `800` the closure's and the view's addresses, at `704` the
environment's word; `IN_TASK` set. -/
def chainB : List Write :=
  [⟨2, 0, 1, .lit 1⟩, ⟨0, 712, 8, .ptr 0 808⟩, ⟨0, 816, 8, .ptr 0 1032⟩, ⟨0, 808, 8, .ptr 0 680⟩]

/-- The job: region 0 the frame, region 1 `TOPOLOGY` (read-only). -/
def pubS : SState := initRo [1] [2456, 20] [(.rsp, .ptr 0 8)] [(topologyLabel, 1)]

/-- The frame alone. -/
def frS : SState := initRo [] [2456] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk hA := run code jt cuts 3625 headS
sym_walk hB := run code jt cuts 3674 headS
sym_walk hC := run code jt cuts 3713 headS
sym_walk hA64 := run code jt cuts 3641 (afterDiv hA.S2)
sym_walk hB32 := run code jt cuts 3712 (afterDiv hB.S0)
sym_walk hB64 := run code jt cuts 3706 (afterDiv hB.S1)
sym_walk pA := run code jt cuts 3728 pubS
sym_walk pL := run code jt cuts 3735 lockS
sym_walk pI := run code jt cuts 3839 frS
sym_walk pU := run code jt cuts 3793 (unlockS 80)

@[expose] public section

/-! ## The head -/

/-- The registers the head keeps. -/
def headKeep : List Reg64 := [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13]

theorem hA_eq : run code jt cuts 3625 headS = some
    [⟨[(cTopo, true)], hA.S0, .at 4444⟩, ⟨[(cT0, true), (cTopo, false)], hA.S1, .at 5179⟩,
     ⟨[(cSmall, true), (cT0, false), (cTopo, false)], hA.S2, .stuck 3673⟩,
     ⟨[(cSmall, false), (cT0, false), (cTopo, false)], hA.S2, .stuck 3640⟩] := by
  rw [hA]; rfl

theorem hA_S2 : hA.S2.reg .rax = some LS ∧ hA.S2.reg .rcx = some tS ∧
    hA.S2.reg .rdx = some (.lit 0) ∧ hA.S2.reg .rsp = some (.ptr 0 8) ∧ hA.S2.mem = [] := by
  decide +kernel

theorem aD1 : (afterDiv hA.S2).reg .rsp = some (.ptr 0 8) ∧ (afterDiv hA.S2).mem = [] ∧
    keepsAll (afterDiv hA.S2) headKeep = true ∧ (afterDiv hA.S2).reg .rax = some (.var 0) ∧
    (afterDiv hA.S2).reg .rdx = some (.var 1) := by
  decide +kernel

theorem hA64_eq : run code jt cuts 3641 (afterDiv hA.S2) = some
    [⟨[], hA64.S0, .at 3674⟩] := by
  rw [hA64]

theorem hA_keep : keepsAll hA.S2 headKeep = true := by decide +kernel

theorem hA64_S0 : hA64.S0.reg .rsp = some (.ptr 0 8) ∧ hA64.S0.mem = [] ∧
    hA64.S0.reg .rax = some (.var 0) ∧ hA64.S0.reg .rdx = some (.var 1) ∧
    keepsAll hA64.S0 headKeep = true := by
  decide +kernel

theorem hB_eq : run code jt cuts 3674 headS = some
    [⟨[(cSmall2, true)], hB.S0, .stuck 3711⟩, ⟨[(cSmall2, false)], hB.S1, .stuck 3705⟩] := by
  rw [hB]; rfl

theorem hB_S0 : hB.S0.reg .rax = some (.un .trunc .W32 mS) ∧ hB.S0.reg .rdx = some (.lit 0) ∧
    hB.S0.reg .r15 = some wS ∧ hB.S0.reg .rsp = some (.ptr 0 8) ∧ hB.S0.mem = chainA := by
  decide +kernel

theorem hB_S1 : hB.S1.reg .rax = some mS ∧ hB.S1.reg .rdx = some (.lit 0) ∧
    hB.S1.reg .r15 = some wS ∧ hB.S1.reg .rsp = some (.ptr 0 8) ∧ hB.S1.mem = chainA := by
  decide +kernel

theorem hB32_eq : run code jt cuts 3712 (afterDiv hB.S0) = some
    [⟨[], hB32.S0, .at 3713⟩] := by
  rw [hB32]

theorem hB64_eq : run code jt cuts 3706 (afterDiv hB.S1) = some
    [⟨[], hB64.S0, .at 3713⟩] := by
  rw [hB64]

/-- At `L581`: RBX the task count, R15 the width, the chain's first words. -/
theorem hB32_S0 : hB32.S0.reg .rbx = some (.un .trunc .W32 (.var 0)) ∧
    hB32.S0.reg .r15 = some wS ∧ hB32.S0.reg .r14 = some mS ∧ hB32.S0.reg .rsp = some (.ptr 0 8) ∧ hB32.S0.mem = chainA ∧
    keepsAll hB32.S0 headKeep = true := by
  decide +kernel

theorem hB64_S0 : hB64.S0.reg .rbx = some (.var 0) ∧
    hB64.S0.reg .r15 = some wS ∧ hB64.S0.reg .r14 = some mS ∧ hB64.S0.reg .rsp = some (.ptr 0 8) ∧ hB64.S0.mem = chainA ∧
    keepsAll hB64.S0 headKeep = true := by
  decide +kernel

/-- The `div`s. -/
theorem div1_32 : Execute.SegmentsRun.code[3673]? = some (divDir .W32 .rcx) := by
  decide +kernel
theorem div1_64 : Execute.SegmentsRun.code[3640]? = some (divDir .W64 .rcx) := by
  decide +kernel
theorem div2_32 : Execute.SegmentsRun.code[3711]? = some (divDir .W32 .r15) := by
  decide +kernel
theorem div2_64 : Execute.SegmentsRun.code[3705]? = some (divDir .W64 .r15) := by
  decide +kernel

theorem hC_eq : run code jt cuts 3713 headS = some
    [⟨[(cIn, true)], hC.S0, .at 5184⟩, ⟨[(cTopo, true), (cIn, false)], hC.S1, .at 4448⟩,
     ⟨[(cTopo, false), (cIn, false)], hC.S1, .at 3728⟩] := by
  rw [hC]; rfl

/-- At `L583`: the chain's last words, `IN_TASK` set, the registers but RAX kept. -/
theorem hC_S2 : hC.S1.reg .rsp = some (.ptr 0 8) ∧ hC.S1.mem = chainB ∧
    keepsAll hC.S1 (.rbx :: .r14 :: .r15 :: headKeep) = true := by
  decide +kernel

/-! ## The job's head -/

/-- Fewer than two tasks. -/
def cN2 : SBool := .cmp .ult .W64 (.reg .rbx) (.lit 2)

/-- `num_threads()`. -/
def tSum : Sym := .bin .add .W64 (.load 1 8 8) (.load 1 0 8)

/-- One thread or none. -/
def cT1 : SBool := .or (.cmp .ult .W64 tSum (.lit 1)) (.cmp .eq .W64 tSum (.lit 1))

/-- The registers the job's walks keep. -/
def pubKeep : List Reg64 :=
  [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

theorem pA_eq : run code jt cuts 3728 pubS = some
    [⟨[(cN2, true)], pA.S0, .at 3839⟩, ⟨[(cT1, true), (cN2, false)], pA.S1, .at 3839⟩,
     ⟨[(cT1, false), (cN2, false)], pA.S1, .at 3735⟩] := by
  rw [pA]; rfl

theorem pA_S : pA.S0.reg .rsp = some (.ptr 0 8) ∧ pA.S0.mem = [] ∧ keepsAll pA.S0 pubKeep = true ∧
    pA.S1.reg .rsp = some (.ptr 0 8) ∧ pA.S1.mem = [] ∧ keepsAll pA.S1 pubKeep = true := by
  decide +kernel

/-! ## The inline path -/

/-- The chunks empty: the width above the last index. -/
def cEmpty : SBool := .and (.not (.cmp .ult .W64 (.reg .r15) (.reg .r14)))
  (.not (.cmp .eq .W64 (.reg .r15) (.reg .r14)))

theorem pI_eq : run code jt cuts 3839 frS = some
    [⟨[(cEmpty, true)], pI.S0, .at 3847⟩, ⟨[(cEmpty, false)], pI.S1, .call finishFixupsTrampoline 3847⟩] := by
  rw [pI]; rfl

theorem pI_S : pI.S0.reg .rsp = some (.ptr 0 8) ∧ pI.S0.mem = [] ∧
    pI.S1.reg .rsp = some (.ptr 0 0) ∧ pI.S1.reg .rdi = some (.ptr 0 712) ∧
    pI.S1.reg .rsi = some (.lit 0) ∧ pI.S1.reg .rdx = some (.reg .rbx) ∧
    pI.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧ writesIn [0] pI.S1 = true := by
  decide +kernel

/-! ## The dispatch -/

/-- **The fixups' lock.** -/
def fixLock : LockCode where
  jt := jt
  cuts := cuts
  start := 3735
  opn := 3763
  lo := 80
  ed := 704
  vt := fixVt
  nS := .reg .rbx
  sPool := 4456
  sGpc := 4468
  sPoison := 5099
  sLock := 4460
  s0 := pL.S0
  s1 := pL.S1
  s2 := pL.S2
  s3 := pL.S3
  s4 := pL.S4
  eq := by rw [pL]; rfl
  out := by decide +kernel
  wrote := by decide +kernel
  low := by decide

/-- **The fixups' release**, to `L608`. -/
def fixUnlock : UnlockCode where
  jt := jt
  cuts := cuts
  start := 3793
  out := 3847
  lo := 80
  sGpc := 4484
  sPoison := 5132
  sGpc2 := 4757
  sGpc3 := 4763
  sWake := 4522
  sPay := 5154
  sLock := 4477
  jne := false
  kb := false
  s0 := pU.S0
  s1 := pU.S1
  s2 := pU.S2
  s3 := pU.S3
  s4 := pU.S4
  s5 := pU.S5
  s6 := pU.S6
  eq := by rw [pU]; rfl
  rel := by decide +kernel
  low := by decide

end

end ProverX64V3Clmul.Pool.FinishCall.Fix
