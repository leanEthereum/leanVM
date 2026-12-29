module

public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.Fixups.States
public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public meta import ProverX64V3Clmul.Pool.Basic
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd

/-!
# `finish` from its passes to `RowSet::append`'s call, run by the symbolic executor (x86-64)

After the count pass (`L731`, directive `4567`), `finish` clears `IN_TASK`, appends each output's
Keccak steps to `steps` (`L735` to `L734`: `memcpy`, after `do_reserve_and_handle` when short),
allocates the parts (`L739`), fills them (`L744`, `L746`) and calls `RowSet::append` (`L747`).

Frame offsets: region 0 is `run`'s frame from `R - 8`, so the frame's word at `R + o` is
`load 0 (o + 8)`: `[R + 16]` the outputs' count `L`, `[R + 24]` their base, `[R + 104]` their end,
`[R + 272]` `steps`' address, `[R + 992]` the run's `RowSet`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (keepsAll)

@[expose] public section

/-- The tail's jumps, from `jumpTable code`. -/
def tjt : List (Nat × Nat) :=
  [(4570, 4628), (4575, 4591), (4590, 4613), (4597, 4601), (4599, 4576), (4600, 4584), (4612, 4576),
    (4622, 5174), (4625, 4631), (4627, 4654), (4630, 4663), (4651, 4639), (4653, 4663), (4671, 4674),
    (4676, 4679)]

/-- The tail's cuts. -/
def tailCuts : List Nat := [4576, 4584, 4591, 4601, 4609, 4613, 4621, 4639, 4654, 4663, 4669, 4674, 4679, 5174]

/-- `RowSet::append`'s label. -/
def rowSetAppendL : Label :=
  "_RNvMs0_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceNtB5_6RowSet6append"

/-- The frame (RSP at its offset 8). -/
def tailFr : SState := initRo [] [2456] [(.rsp, .ptr 0 8)]

/-- At `L731`: the frame, `IN_TASK` (RAX), `steps`' header (the frame's word at `272`). -/
def tail0S : SState := initRo [] [2456, 1, 24] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)] [] []
  [(.load 0 280 8, 2, 0)]

/-- At `L735`: the frame, output `R15` (read-only). -/
def tailLS : SState := initRo [1] [2456, 584] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]

/-- After `do_reserve_and_handle`, at `memcpy`'s call and after it: the frame, `steps`' header, `memcpy`'s
GOT slot. -/
def tailHS : SState := (initRo [2] [2456, 24, 8] [(.rsp, .ptr 0 8)] [] []
  [(.load 0 280 8, 1, 0), (.label "memcpy@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "memcpy")

/-- At `L744`: two parts' entries at `RDX - 40`, two outputs' words from `RSI - 600`. -/
def tailPS : SState := initRo [2] [2456, 48, 600] [(.rsp, .ptr 0 8), (.rdx, .ptr 1 40), (.rsi, .ptr 2 600)]

/-- At `L746`: part `RAX`'s entry, output `RAX`'s words at `32`. -/
def tailTS : SState := initRo [2] [2456, 24, 16] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg .rbx)
      (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8)), 1, 0),
    (.bin .add .W64 (.load 0 32 8) (.bin .mul .W64 (.reg .rax) (.lit 584)), 2, -32)]

end

set_option Elab.async false

sym_walk t0 := run code tjt tailCuts 4567 tail0S
sym_walk tL := run code tjt tailCuts 4591 tailLS
sym_walk tV := run code tjt tailCuts 4601 tailFr
sym_walk tR := run code tjt tailCuts 4609 tailHS
sym_walk tY := run code tjt tailCuts 4576 tailHS
sym_walk tM := run code tjt tailCuts 4584 tailHS
sym_walk tB := run code tjt tailCuts 4613 tailFr
sym_walk tA := run code tjt tailCuts 4621 tailFr
sym_walk tP := run code tjt tailCuts 4639 tailPS
sym_walk tT := run code tjt tailCuts 4654 tailTS
sym_walk tC := run code tjt tailCuts 4663 tailFr
sym_walk tE := run code tjt tailCuts 5174 tailFr

@[expose] public section

/-- The outputs' count `L` (the frame's word at `16`). -/
def LS' : Sym := .load 0 24 8

/-- No output (the outputs' end, at `104`, their base). -/
def cNone : SBool := .cmp .eq .W64 (.load 0 32 8) (.load 0 112 8)

/-- A null block. -/
def cNull : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

/-- `do_reserve_and_handle`'s label, `lean_vm_core`'s copy. -/
def coreReserveL : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- Output `R15`'s lanes' count (its word at `576`). -/
def nL : Sym := .load 1 576 8

/-- `steps`' room: its capacity (R13) less its length (RBX). -/
def room : Sym := .bin .sub .W64 (.reg .r13) (.reg .rbx)

/-- More lanes than room. -/
def cShort : SBool := .and (.not (.cmp .ult .W64 nL room)) (.not (.cmp .eq .W64 nL room))

/-- Some lanes. -/
def cSome : SBool := .not (.cmp .eq .W64 (.bin .and .W64 nL nL) (.lit 0))

/-- The last output: the next one is the outputs' end (the frame's word at `104`). -/
def cLastO : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 584) (.reg .r15)) (.load 0 112 8)

/-- More than one output. -/
def cNotOne : SBool := .not (.cmp .eq .W64 (.load 0 24 8) (.lit 1))

/-- The pair loop's end. -/
def cPairs : SBool := .not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 2) (.reg .rax)))

/-- An even output count. -/
def cEven : SBool := .cmp .eq .W8 (.bin .and .W8 (.load 0 24 1) (.lit 1)) (.lit 0)

theorem t0_eq : run code tjt tailCuts 4567 tail0S = some
    [⟨[(cNone, true)], t0.S0, .at 4663⟩, ⟨[(cNone, false)], t0.S1, .at 4591⟩] := by
  rw [t0]; rfl

theorem tL_eq : run code tjt tailCuts 4591 tailLS = some
    [⟨[(cShort, true)], tL.S0, .at 4601⟩, ⟨[(cSome, true), (cShort, false)], tL.S1, .at 4576⟩,
     ⟨[(cSome, false), (cShort, false)], tL.S1, .at 4584⟩] := by
  rw [tL]; rfl

theorem tV_eq : run code tjt tailCuts 4601 tailFr = some [⟨[], tV.S0, .call coreReserveL 4609⟩] := by
  rw [tV]; rfl

theorem tR_eq : run code tjt tailCuts 4609 tailHS = some [⟨[], tR.S0, .at 4576⟩] := by
  rw [tR]

theorem tY_eq : run code tjt tailCuts 4576 tailHS = some [⟨[], tY.S0, .call "memcpy" 4584⟩] := by
  rw [tY]

theorem tM_eq : run code tjt tailCuts 4584 tailHS = some
    [⟨[(cLastO, true)], tM.S0, .at 4613⟩, ⟨[(cLastO, false)], tM.S0, .at 4591⟩] := by
  rw [tM]; rfl

theorem tB_eq : run code tjt tailCuts 4613 tailFr = some
    [⟨[], tB.S0, .call ProverAsm.Runtime.rustAllocLabel 4621⟩] := by
  rw [tB]; rfl

theorem tA_eq : run code tjt tailCuts 4621 tailFr = some
    [⟨[(cNull, true)], tA.S0, .at 5174⟩, ⟨[(cNotOne, true), (cNull, false)], tA.S1, .at 4639⟩,
     ⟨[(cNotOne, false), (cNull, false)], tA.S2, .at 4654⟩] := by
  rw [tA]; rfl

theorem tP_eq : run code tjt tailCuts 4639 tailPS = some
    [⟨[(cPairs, true)], tP.S0, .at 4639⟩, ⟨[(cEven, true), (cPairs, false)], tP.S1, .at 4663⟩,
     ⟨[(cEven, false), (cPairs, false)], tP.S1, .at 4654⟩] := by
  rw [tP]; rfl

theorem tT_eq : run code tjt tailCuts 4654 tailTS = some [⟨[], tT.S0, .at 4663⟩] := by
  rw [tT]

theorem tC_eq : run code tjt tailCuts 4663 tailFr = some [⟨[], tC.S0, .call rowSetAppendL 4669⟩] := by
  rw [tC]; rfl


/-- At `L735`: R12 output `R15`'s lanes, R14 their count; memory as it was. -/
theorem tL_S : tL.S0.reg .rsp = some (.ptr 0 8) ∧ tL.S0.reg .r12 = some (.load 1 568 8) ∧
    tL.S0.reg .r14 = some (.load 1 576 8) ∧ tL.S0.reg .r15 = some (.ptr 1 0) ∧ tL.S0.mem = [] ∧
    keepsAll tL.S0 [.rbx, .rbp, .r13] = true ∧
    tL.S1.reg .rsp = some (.ptr 0 8) ∧ tL.S1.reg .r12 = some (.load 1 568 8) ∧
    tL.S1.reg .r14 = some (.load 1 576 8) ∧ tL.S1.reg .r15 = some (.ptr 1 0) ∧ tL.S1.mem = [] ∧
    keepsAll tL.S1 [.rbx, .rbp, .r13] = true := by
  decide +kernel

/-- `do_reserve_and_handle(steps, len, n, 8, 200)`. -/
theorem tV_S : tV.S0.reg .rsp = some (.ptr 0 0) ∧ tV.S0.reg .rdi = some (.load 0 280 8) ∧
    tV.S0.reg .rsi = some (.reg .rbx) ∧ tV.S0.reg .rdx = some (.reg .r14) ∧
    tV.S0.reg .rcx = some (.lit 8) ∧ tV.S0.reg .r8 = some (.lit 200) ∧
    tV.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧ keepsAll tV.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

/-- After the reserve: `steps`' capacity in R13, its length in RBX. -/
theorem tR_S : tR.S0.reg .rsp = some (.ptr 0 8) ∧ tR.S0.reg .rbx = some (.load 1 16 8) ∧
    tR.S0.reg .r13 = some (.load 1 0 8) ∧ tR.S0.mem = [] ∧
    keepsAll tR.S0 [.rbp, .r12, .r14, .r15] = true := by
  decide +kernel

/-- `memcpy(steps.ptr + 200 len, lanes, 200 n)`. -/
theorem tY_S : tY.S0.reg .rsp = some (.ptr 0 0) ∧
    tY.S0.reg .rdi = some (.bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.reg .rbx) (.lit 200))) ∧
    tY.S0.reg .rsi = some (.reg .r12) ∧ tY.S0.reg .rdx = some (.bin .mul .W64 (.reg .r14) (.lit 200)) ∧
    tY.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧ keepsAll tY.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

/-- The next output: the length `len + n` written, R15 the next output. -/
theorem tM_S : tM.S0.reg .rsp = some (.ptr 0 8) ∧
    tM.S0.reg .rbx = some (.bin .add .W64 (.reg .r14) (.reg .rbx)) ∧
    tM.S0.reg .r15 = some (.bin .add .W64 (.lit 584) (.reg .r15)) ∧
    tM.S0.mem = [⟨1, 16, 8, .bin .add .W64 (.reg .r14) (.reg .rbx)⟩] ∧
    keepsAll tM.S0 [.rbp, .r12, .r13, .r14] = true := by
  decide +kernel


theorem tE_eq : run code tjt tailCuts 5174 tailFr = some
    [⟨[], tE.S0, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 5178⟩] := by
  rw [tE]

/-- `IN_TASK` cleared; no output: RBX `8` (the parts' dangling pointer), to `L747`; else `steps`'
length, capacity and the first output in RBX, R13, R15, to `L735`. -/
theorem t0_S : t0.S0.reg .rsp = some (.ptr 0 8) ∧ t0.S0.reg .rbx = some (.lit 8) ∧
    t0.S0.mem = [⟨1, 0, 1, .lit 0⟩] ∧
    t0.S1.reg .rsp = some (.ptr 0 8) ∧ t0.S1.reg .rbx = some (.load 2 16 8) ∧
    t0.S1.reg .r13 = some (.load 2 0 8) ∧ t0.S1.reg .r15 = some (.load 0 32 8) ∧
    t0.S1.mem = [⟨1, 0, 1, .lit 0⟩] := by
  decide +kernel

/-- `__rust_alloc(24 L, 8)`. -/
theorem tB_S : tB.S0.reg .rsp = some (.ptr 0 0) ∧
    tB.S0.reg .rdi = some (.bin .add .W64 (.bin .mul .W64 LS' (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 LS' (.lit 8)) (.lit 2))) ∧
    tB.S0.reg .rsi = some (.lit 8) ∧ tB.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    keepsAll tB.S0 [.rbx, .rbp, .r12, .r13, .r15] = true := by
  decide +kernel

/-- After the allocation: a null block; else RBX the block, RAX `0`, for two outputs or more RCX
the pairs' count `L & -2` (the frame's word at `984`), RDX the block plus `40`, RSI the outputs'
base plus `632`. -/
theorem tA_S : tA.S0.reg .rsp = some (.ptr 0 8) ∧ tA.S0.mem = [] ∧
    tA.S1.reg .rsp = some (.ptr 0 8) ∧ tA.S1.reg .rax = some (.lit 0) ∧ tA.S1.reg .rbx = some (.reg .rax) ∧
    tA.S1.reg .rcx = some (.bin .and .W64 (.load 0 24 8) (.load 0 992 8)) ∧
    tA.S1.reg .rdx = some (.bin .add .W64 (.lit 40) (.reg .rax)) ∧
    tA.S1.reg .rsi = some (.bin .add .W64 (.load 0 32 8) (.lit 632)) ∧ tA.S1.mem = [] ∧
    tA.S2.reg .rsp = some (.ptr 0 8) ∧ tA.S2.reg .rax = some (.lit 0) ∧ tA.S2.reg .rbx = some (.reg .rax) ∧
    tA.S2.mem = [] := by
  decide +kernel

/-- A pair of entries: from outputs `RAX` and `RAX + 1`. -/
theorem tP_S : ∀ S ∈ [tP.S0, tP.S1], S.reg .rsp = some (.ptr 0 8) ∧
    S.reg .rax = some (.bin .add .W64 (.lit 2) (.reg .rax)) ∧ S.reg .rdx = some (.ptr 1 88) ∧
    S.reg .rsi = some (.ptr 2 1768) ∧
    S.mem = [⟨1, 40, 8, .load 2 592 8⟩, ⟨1, 32, 8, .load 2 584 8⟩, ⟨1, 24, 8, .ptr 2 600⟩,
      ⟨1, 16, 8, .load 2 8 8⟩, ⟨1, 8, 8, .load 2 0 8⟩, ⟨1, 0, 8, .ptr 2 16⟩] ∧
    keepsAll S [.rbx, .rcx] = true := by
  decide +kernel

/-- The last entry, from output `RAX`. -/
theorem tT_S : tT.S0.reg .rsp = some (.ptr 0 8) ∧
    tT.S0.mem = [⟨1, 16, 8, .load 2 8 8⟩, ⟨1, 8, 8, .load 2 0 8⟩,
      ⟨1, 0, 8, .bin .add .W64 (.lit 48) (.bin .add .W64 (.load 0 32 8) (.bin .mul .W64 (.reg .rax) (.lit 584)))⟩] ∧
    keepsAll tT.S0 [.rbx] = true := by
  decide +kernel

/-- `RowSet::append(rows, parts, L)`. -/
theorem tC_S : tC.S0.reg .rsp = some (.ptr 0 0) ∧ tC.S0.reg .rdi = some (.load 0 1000 8) ∧
    tC.S0.reg .rsi = some (.reg .rbx) ∧ tC.S0.reg .rdx = some (.load 0 24 8) ∧
    tC.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧ keepsAll tC.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

end

end ProverX64V3Clmul.Pool.FinishCall
