module

public import NativeRustcVmX64.Layout.BuildFrame
public import Bridge.NativeRustcVmX64.Code.Vm.PlacementsOf
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PlacementsOf.Names
public import Bridge.NativeRustcVmX64.Code.Vm.StackOffsets.Names
import NativeVm.Math.Layout
import NativeRustcVm.Layout.Rep
public meta import Bridge.NativeRustcVmX64.Code.Vm.PlacementsOf
public meta import NativeRustcVmX64.Layout.BuildFrame

/-!
# `placements_of`'s blocks, run by the symbolic executor (x86-64)

Region 0 of `entryS`/`bodyS` is the 4512-byte frame below the entry's RSP and the return address
(RSP at offset `8` in the body, a callee's return address at `0`): `block_sizes` at `16`,
`block_cols` at `800`, `block_offsets` at `1584`, `offsets` at `2368`, the six pushed registers from
`4464`. The other states keep RSP an atom and name one or two words by aliases: `tabS i o` the byte
of `KECCAK_VIRTUAL` at `RBP + I`, `colS o` (`b7`, `b10`: the column and its size stored, `kappas`
read), `rdS` a word of the frame at `RSP + 8 RAX`, `st19` (`b19`: a block's offset copied into
`offsets`), `ldS` (`b22`, `b27`: a column's log-size and offset), `plS` (`b23`: a placement
stored), `plS0` (`b28`: a placement stored and the next column's byte), `sizS` (`b32`:
`block_sizes` at the byte offset RSI, bounded), `outS` (`b37`: the result stored).
-/

namespace NativeRustcVmX64.Layout.PlacementsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PlacementsOf NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame (Keeps AOk)
open NativeRustcVm.Layout (columnCountW kappasBytes)
open NativeVm.Math.Layout (stackedCount)

@[expose] public section

/-- The frame's slots: the pushed registers. -/
def slots : Slots :=
  [(4504, .rbp), (4496, .r15), (4488, .r14), (4480, .r13), (4472, .r12), (4464, .rbx)]

/-- The callee-saved registers. -/
def cs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- `p + 8 i`. -/
def idx (p i : Reg64) : Sym := .bin .add .W64 (.reg p) (.bin .mul .W64 (.reg i) (.lit 8))

def entryS : SState :=
  (init [4520, 8] [(.rsp, .ptr 0 4512)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
def bodyS : SState := init [4520] [(.rsp, .ptr 0 8)]
/-- The cached `memset` address, preserved in R13 across the first call. -/
def cachedS : SState := init [4520] [(.rsp, .ptr 0 8), (.r13, .label "memset")]
/-- The frame and the ordinary-memory GOT slot read by a call. -/
def gotS : SState :=
  (init [4520, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
/-- `I + RBP`. -/
def bx (i : Reg64) : Sym := .bin .add .W64 (.reg i) (.reg .rbp)
def tabS (i : Reg64) (o : Int) : SState := init [1] (aliases := [(bx i, (0, o))])
def colS (o : Int) : SState :=
  init [792, 8] (aliases := [(idx .rsp .r14, (0, -8)), (idx .r12 .rcx, (1, o))])
def rdS : SState := init [8] (aliases := [(idx .rsp .rax, (0, -792))])
def st19 : SState :=
  init [8, 8] (aliases := [(idx .rsp .rax, (0, -1576)), (idx .rsp .rcx, (1, -2360))])
def ldS (o o' : Int) : SState :=
  init [8, 8] (aliases := [(idx .r12 .rax, (0, o)), (idx .rsp .rax, (1, o'))])
def plS : SState := init [24] [(.r15, .ptr 0 16)]
def plS0 : SState := init [24, 1] [(.r15, .ptr 0 40)] (aliases := [(bx .rax, (1, 0))])
def sizS : SState := init [4520] [(.rsp, .ptr 0 8)] (bounds := [(.reg .rsi, lit% (8 * stackedCount))])
def outS : SState := init [24] [(.rbx, .ptr 0 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 cachedS
sym_block run_b2 := exec b2 bodyS
sym_block run_b4 := exec b4 bodyS
sym_block run_b5 := exec b5 (tabS .rcx 1)
sym_block run_b6 := exec b6 bodyS
sym_block run_b7 := exec b7 (colS 8)
sym_block run_b8 := exec b8 (tabS .rcx 0)
sym_block run_b9 := exec b9 bodyS
sym_block run_b10 := exec b10 (colS 0)
sym_block run_b11 := exec b11 gotS
sym_block run_b12 := exec b12 bodyS
sym_block run_b13 := exec b13 bodyS
sym_block run_b14 := exec b14 bodyS
sym_block run_b15 := exec b15 gotS
sym_block run_b16 := exec b16 bodyS
sym_block run_b17 := exec b17 bodyS
sym_block run_b18 := exec b18 rdS
sym_block run_b19 := exec b19 st19
sym_block run_b20 := exec b20 bodyS
sym_block run_b22 := exec b22 (ldS 0 (-2360))
sym_block run_b23 := exec b23 plS
sym_block run_b24 := exec b24 (tabS .rax 1)
sym_block run_b25 := exec b25 bodyS
sym_block run_b27 := exec b27 (ldS 8 (-2352))
sym_block run_b28 := exec b28 plS0
sym_block run_b29 := exec b29 bodyS
sym_block run_b30 := exec b30 bodyS
sym_block run_b31 := exec b31 bodyS
sym_block run_b32 := exec b32 sizS
sym_block run_b33 := exec b33 bodyS
sym_block run_b35 := exec b35 bodyS
sym_block run_b36 := exec b36 bodyS
sym_block run_b37 := exec b37 outS
sym_block run_b39 := exec b39 bodyS

public theorem exit_b0 : exec b0 entryS =
    some (after b0 entryS,
      .call NativeRustcVmX64.Vm.Memset.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : ProOk 4512 0 slots (after b0 entryS) = true ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 800) ∧
    (after b0 entryS).reg .rsi = some (.lit 0) ∧
    (after b0 entryS).reg .rdx = some (.lit lit% (8 * stackedCount)) ∧
    (after b0 entryS).reg .r12 = some (.reg .rsi) ∧
    (after b0 entryS).reg .r15 = some (.reg .rdx) ∧
    (after b0 entryS).reg .r14 = some (.lit 0) ∧
    (after b0 entryS).reg .rbx = some (.reg .rdi) ∧
    (after b0 entryS).reg .r13 = some (.label "memset") := by
  decide +kernel

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 4512 := by
  decide +kernel

public theorem exit_b1 : exec b1 cachedS =
    some (after b1 cachedS,
      .call "memset") :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : MidOk 4512 0 slots (after b1 cachedS) = true ∧
    (after b1 cachedS).reg .rdi = some (.ptr 0 16) ∧
    (after b1 cachedS).reg .rsi = some (.lit 0) ∧
    (after b1 cachedS).reg .rdx = some (.lit lit% (8 * stackedCount)) ∧
    (∀ w ∈ (after b1 cachedS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    Keeps (after b1 cachedS) [.rbx, .r12, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b2 : exec b2 bodyS =
    some (after b2 bodyS,
      .jump NativeRustcVmX64.Vm.PlacementsOf.label_2) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : MidOk 4512 8 slots (after b2 bodyS) = true ∧
    (after b2 bodyS).mem = [] ∧
    (after b2 bodyS).reg .rcx = some (.lit 1) ∧
    (after b2 bodyS).reg .rax = some (.lit lit% kappasBytes) ∧
    (after b2 bodyS).reg .rbp = some (.label (NativeRustcVmX64.itemLabel .keccakVirtual)) ∧
    Keeps (after b2 bodyS) [.rbx, .r12, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b4 : exec b4 bodyS =
    some (after b4 bodyS,
      .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551600) (.reg .rax)) (.lit 0))
      NativeRustcVmX64.Vm.PlacementsOf.label_9) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : MidOk 4512 8 slots (after b4 bodyS) = true ∧
    (after b4 bodyS).mem = [] ∧
    (after b4 bodyS).reg .rcx = some (.bin .add .W64 (.lit 2) (.reg .rcx)) ∧
    (after b4 bodyS).reg .rax = some (.bin .add .W64 (.lit 18446744073709551600) (.reg .rax)) ∧
    Keeps (after b4 bodyS) [.rbx, .rbp, .r12, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b5 : exec b5 (tabS .rcx 1) =
    some (after b5 (tabS .rcx 1),
      .cond (SBool.cmp .eq .W8 (.load 0 0 1) (.lit 0)).not
        NativeRustcVmX64.Vm.PlacementsOf.label_5) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : AOk slots (after b5 (tabS .rcx 1)) = true ∧
    (after b5 (tabS .rcx 1)).mem = [] ∧
    Keeps (after b5 (tabS .rcx 1)) (.rcx :: .rax :: cs) = true := by
  decide +kernel

public theorem exit_b6 : exec b6 bodyS =
    some (after b6 bodyS,
      .cond (SBool.cmp .ult .W64 (.reg .r14) (.lit lit% stackedCount)).not
        NativeRustcVmX64.Vm.PlacementsOf.label_31) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem ok_b6 : MidOk 4512 8 slots (after b6 bodyS) = true ∧
    (after b6 bodyS).mem = [] ∧
    Keeps (after b6 bodyS) (.rcx :: .rax :: cs) = true := by
  decide +kernel

public theorem exit_b7 : exec b7 (colS 8) =
    some (after b7 (colS 8),
      .fall) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem ok_b7 : AOk slots (after b7 (colS 8)) = true ∧
    (∀ w ∈ (after b7 (colS 8)).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ lit% (8 * stackedCount) ≤ w.off ∧ w.off + w.n ≤ 792)) ∧
    (∀ t < 8, findWrite 0 (lit% (8 * stackedCount) + t) (after b7 (colS 8)).mem =
        some (.bin .add .W64 (.reg .rcx) (.lit 18446744073709551615), t)) ∧
    (∀ t < 8, findWrite 0 (t) (after b7 (colS 8)).mem = some (.load 1 0 8, t)) ∧
    (after b7 (colS 8)).reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    Keeps (after b7 (colS 8)) [.rcx, .rax, .rbx, .rbp, .r12, .r15] = true := by
  decide +kernel

public theorem exit_b8 : exec b8 (tabS .rcx 0) =
    some (after b8 (tabS .rcx 0),
      .cond (SBool.cmp .eq .W8 (.load 0 0 1) (.lit 0)).not
        NativeRustcVmX64.Vm.PlacementsOf.label_1) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem ok_b8 : AOk slots (after b8 (tabS .rcx 0)) = true ∧
    (after b8 (tabS .rcx 0)).mem = [] ∧
    Keeps (after b8 (tabS .rcx 0)) (.rcx :: .rax :: cs) = true := by
  decide +kernel

public theorem exit_b9 : exec b9 bodyS =
    some (after b9 bodyS,
      .cond ((SBool.cmp .ult .W64 (.reg .r14) (.lit 97)).not.and
      (SBool.cmp .eq .W64 (.reg .r14) (.lit 97)).not) NativeRustcVmX64.Vm.PlacementsOf.label_31) :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem ok_b9 : MidOk 4512 8 slots (after b9 bodyS) = true ∧
    (after b9 bodyS).mem = [] ∧
    Keeps (after b9 bodyS) (.rcx :: .rax :: cs) = true := by
  decide +kernel

public theorem exit_b10 : exec b10 (colS 0) =
    some (after b10 (colS 0),
      .jump NativeRustcVmX64.Vm.PlacementsOf.label_1) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem ok_b10 : AOk slots (after b10 (colS 0)) = true ∧
    (∀ w ∈ (after b10 (colS 0)).mem, w.r = 0 ∧
        (w.off + w.n ≤ 8 ∨ lit% (8 * stackedCount) ≤ w.off ∧ w.off + w.n ≤ 792)) ∧
    (∀ t < 8, findWrite 0 (lit% (8 * stackedCount) + t) (after b10 (colS 0)).mem = some (.reg .rcx, t)) ∧
    (∀ t < 8, findWrite 0 (t) (after b10 (colS 0)).mem = some (.load 1 0 8, t)) ∧
    (after b10 (colS 0)).reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    Keeps (after b10 (colS 0)) [.rcx, .rax, .rbx, .rbp, .r12, .r15] = true := by
  decide +kernel

public theorem exit_b11 : exec b11 gotS =
    some (after b11 gotS,
      .call "memset") :=
  run_b11.trans (by rw [after_eq run_b11])
public theorem ok_b11 : MidOk 4512 0 slots (after b11 gotS) = true ∧
    (after b11 gotS).reg .rdi = some (.ptr 0 1584) ∧
    (after b11 gotS).reg .rsi = some (.lit 0) ∧
    (after b11 gotS).reg .rdx = some (.lit lit% (8 * stackedCount)) ∧
    (∀ w ∈ (after b11 gotS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    Keeps (after b11 gotS) cs = true := by
  decide +kernel

public theorem exit_b12 : exec b12 bodyS =
    some (after b12 bodyS,
      .cond (SBool.cmp .ult .W64 (.reg .r14) (.lit 99)).not
        NativeRustcVmX64.Vm.PlacementsOf.label_31) :=
  run_b12.trans (by rw [after_eq run_b12])
public theorem ok_b12 : MidOk 4512 8 slots (after b12 bodyS) = true ∧
    (after b12 bodyS).mem = [] ∧
    Keeps (after b12 bodyS) cs = true := by
  decide +kernel

public theorem exit_b13 : exec b13 bodyS =
    some (after b13 bodyS,
      .call NativeRustcVmX64.Vm.StackOffsets.entryLabel) :=
  run_b13.trans (by rw [after_eq run_b13])
public theorem ok_b13 : MidOk 4512 0 slots (after b13 bodyS) = true ∧
    (after b13 bodyS).reg .rdi = some (.ptr 0 16) ∧
    (after b13 bodyS).reg .rsi = some (.reg .r14) ∧
    (after b13 bodyS).reg .rdx = some (.ptr 0 1584) ∧
    (after b13 bodyS).reg .rcx = some (.lit lit% stackedCount) ∧
    (∀ w ∈ (after b13 bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    Keeps (after b13 bodyS) cs = true := by
  decide +kernel

public theorem exit_b14 : exec b14 bodyS =
    some (after b14 bodyS,
      .cond (SBool.cmp .eq .W64 (.reg .rax) (.lit 1)).not
        NativeRustcVmX64.Vm.PlacementsOf.label_31) :=
  run_b14.trans (by rw [after_eq run_b14])
public theorem ok_b14 : MidOk 4512 8 slots (after b14 bodyS) = true ∧
    (after b14 bodyS).mem = [] ∧
    Keeps (after b14 bodyS) (.rdx :: cs) = true := by
  decide +kernel

public theorem exit_b15 : exec b15 gotS =
    some (after b15 gotS,
      .call "memset") :=
  run_b15.trans (by rw [after_eq run_b15])
public theorem ok_b15 : MidOk 4512 0 slots (after b15 gotS) = true ∧
    (after b15 gotS).reg .rdi = some (.ptr 0 2368) ∧
    (after b15 gotS).reg .rsi = some (.lit 0) ∧
    (after b15 gotS).reg .rdx = some (.lit lit% kappasBytes) ∧
    (after b15 gotS).reg .r13 = some (.reg .rdx) ∧
    (∀ w ∈ (after b15 gotS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    Keeps (after b15 gotS) [.rbx, .rbp, .r12, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b16 : exec b16 bodyS =
    some (after b16 bodyS,
      .cond (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0))
      NativeRustcVmX64.Vm.PlacementsOf.label_15) :=
  run_b16.trans (by rw [after_eq run_b16])
public theorem ok_b16 : MidOk 4512 8 slots (after b16 bodyS) = true ∧
    (after b16 bodyS).mem = [] ∧
    Keeps (after b16 bodyS) cs = true := by
  decide +kernel

public theorem exit_b17 : exec b17 bodyS =
    some (after b17 bodyS,
      .fall) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem ok_b17 : MidOk 4512 8 slots (after b17 bodyS) = true ∧
    (after b17 bodyS).mem = [] ∧
    (after b17 bodyS).reg .rax = some (.lit 0) ∧
    Keeps (after b17 bodyS) cs = true := by
  decide +kernel

public theorem exit_b18 : exec b18 rdS =
    some (after b18 rdS,
      .cond (SBool.cmp .ult .W64 (.load 0 0 8) (.lit lit% columnCountW)).not
        NativeRustcVmX64.Vm.PlacementsOf.label_31) :=
  run_b18.trans (by rw [after_eq run_b18])
public theorem ok_b18 : AOk slots (after b18 rdS) = true ∧
    (after b18 rdS).mem = [] ∧
    (after b18 rdS).reg .rcx = some (.load 0 0 8) ∧
    Keeps (after b18 rdS) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b19 : exec b19 st19 =
    some (after b19 st19,
      .cond (SBool.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.reg .rax) (.lit 1))).not
      NativeRustcVmX64.Vm.PlacementsOf.label_13) :=
  run_b19.trans (by rw [after_eq run_b19])
public theorem ok_b19 : AOk slots (after b19 st19) = true ∧
    (∀ w ∈ (after b19 st19).mem, w.r = 1) ∧
    (∀ t < 8, findWrite 1 (t) (after b19 st19).mem = some (.load 0 0 8, t)) ∧
    (after b19 st19).reg .rax = some (.bin .add .W64 (.reg .rax) (.lit 1)) ∧
    Keeps (after b19 st19) cs = true := by
  decide +kernel

public theorem exit_b20 : exec b20 bodyS =
    some (after b20 bodyS,
      .jump NativeRustcVmX64.Vm.PlacementsOf.label_18) :=
  run_b20.trans (by rw [after_eq run_b20])
public theorem ok_b20 : MidOk 4512 8 slots (after b20 bodyS) = true ∧
    (after b20 bodyS).mem = [] ∧
    (after b20 bodyS).reg .rax = some (.lit 1) ∧
    (after b20 bodyS).reg .r15 = some (.bin .add .W64 (.lit 40) (.reg .r15)) ∧
    Keeps (after b20 bodyS) [.rbx, .rbp, .r12, .r13, .r14] = true := by
  decide +kernel

public theorem exit_b22 : exec b22 (ldS 0 (-2360)) =
    some (after b22 (ldS 0 (-2360)),
      .fall) :=
  run_b22.trans (by rw [after_eq run_b22])
public theorem ok_b22 : AOk slots (after b22 (ldS 0 (-2360))) = true ∧
    (after b22 (ldS 0 (-2360))).mem = [] ∧
    (after b22 (ldS 0 (-2360))).reg .rsi = some (.lit 1) ∧
    (after b22 (ldS 0 (-2360))).reg .rcx = some (.load 0 0 8) ∧
    (after b22 (ldS 0 (-2360))).reg .rdx = some (.load 1 0 8) ∧
    Keeps (after b22 (ldS 0 (-2360))) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b23 : exec b23 plS =
    some (after b23 plS,
      .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 2) (.reg .rax)) (.lit 263))
      NativeRustcVmX64.Vm.PlacementsOf.label_24) :=
  run_b23.trans (by rw [after_eq run_b23])
public theorem ok_b23 : AOk slots (after b23 plS) = true ∧
    (∀ w ∈ (after b23 plS).mem, w.r = 0) ∧
    (∀ t < 8, findWrite 0 (t) (after b23 plS).mem = some (.reg .rsi, t)) ∧
    (∀ t < 8, findWrite 0 (8 + t) (after b23 plS).mem = some (.reg .rcx, t)) ∧
    (∀ t < 8, findWrite 0 (16 + t) (after b23 plS).mem = some (.reg .rdx, t)) ∧
    (after b23 plS).reg .rax = some (.bin .add .W64 (.lit 2) (.reg .rax)) ∧
    (after b23 plS).reg .r15 = some (.ptr 0 64) ∧
    Keeps (after b23 plS) [.rbx, .rbp, .r12, .r13, .r14] = true := by
  decide +kernel

public theorem exit_b24 : exec b24 (tabS .rax 1) =
    some (after b24 (tabS .rax 1),
      .cond (SBool.cmp .eq .W8 (.load 0 0 1) (.lit 0)) NativeRustcVmX64.Vm.PlacementsOf.label_20) :=
  run_b24.trans (by rw [after_eq run_b24])
public theorem ok_b24 : AOk slots (after b24 (tabS .rax 1)) = true ∧
    (after b24 (tabS .rax 1)).mem = [] ∧
    Keeps (after b24 (tabS .rax 1)) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b25 : exec b25 bodyS =
    some (after b25 bodyS,
      .jump NativeRustcVmX64.Vm.PlacementsOf.label_21) :=
  run_b25.trans (by rw [after_eq run_b25])
public theorem ok_b25 : MidOk 4512 8 slots (after b25 bodyS) = true ∧
    (after b25 bodyS).mem = [] ∧
    (after b25 bodyS).reg .rsi = some (.lit 0) ∧
    (after b25 bodyS).reg .rcx = some (.lit 0) ∧
    (after b25 bodyS).reg .rdx = some (.lit 0) ∧
    Keeps (after b25 bodyS) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b27 : exec b27 (ldS 8 (-2352)) =
    some (after b27 (ldS 8 (-2352)),
      .fall) :=
  run_b27.trans (by rw [after_eq run_b27])
public theorem ok_b27 : AOk slots (after b27 (ldS 8 (-2352))) = true ∧
    (after b27 (ldS 8 (-2352))).mem = [] ∧
    (after b27 (ldS 8 (-2352))).reg .rsi = some (.lit 1) ∧
    (after b27 (ldS 8 (-2352))).reg .rcx = some (.load 0 0 8) ∧
    (after b27 (ldS 8 (-2352))).reg .rdx = some (.load 1 0 8) ∧
    Keeps (after b27 (ldS 8 (-2352))) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b28 : exec b28 plS0 =
    some (after b28 plS0,
      .cond (SBool.cmp .eq .W8 (.load 1 0 1) (.lit 0)) NativeRustcVmX64.Vm.PlacementsOf.label_16) :=
  run_b28.trans (by rw [after_eq run_b28])
public theorem ok_b28 : AOk slots (after b28 plS0) = true ∧
    (∀ w ∈ (after b28 plS0).mem, w.r = 0) ∧
    (∀ t < 8, findWrite 0 (t) (after b28 plS0).mem = some (.reg .rsi, t)) ∧
    (∀ t < 8, findWrite 0 (8 + t) (after b28 plS0).mem = some (.reg .rcx, t)) ∧
    (∀ t < 8, findWrite 0 (16 + t) (after b28 plS0).mem = some (.reg .rdx, t)) ∧
    (after b28 plS0).reg .r15 = some (.ptr 0 40) ∧
    Keeps (after b28 plS0) [.rax, .rbx, .rbp, .r12, .r13, .r14] = true := by
  decide +kernel

public theorem exit_b29 : exec b29 bodyS =
    some (after b29 bodyS,
      .jump NativeRustcVmX64.Vm.PlacementsOf.label_17) :=
  run_b29.trans (by rw [after_eq run_b29])
public theorem ok_b29 : MidOk 4512 8 slots (after b29 bodyS) = true ∧
    (after b29 bodyS).mem = [] ∧
    (after b29 bodyS).reg .rsi = some (.lit 0) ∧
    (after b29 bodyS).reg .rcx = some (.lit 0) ∧
    (after b29 bodyS).reg .rdx = some (.lit 0) ∧
    Keeps (after b29 bodyS) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b30 : exec b30 bodyS =
    some (after b30 bodyS,
      .fall) :=
  run_b30.trans (by rw [after_eq run_b30])
public theorem ok_b30 : MidOk 4512 8 slots (after b30 bodyS) = true ∧
    (after b30 bodyS).mem = [] ∧
    (after b30 bodyS).reg .rax =
        some (.ite (SBool.cmp .ult .W64 (.reg .r13) (.lit 17)).not (.reg .r13) (.lit 16)) ∧
    (after b30 bodyS).reg .r14 = some (.bin .shl .W64 (.reg .r14) (.lit 3)) ∧
    (after b30 bodyS).reg .rdx = some (.lit 0) ∧
    (after b30 bodyS).reg .rsi = some (.lit 0) ∧
    Keeps (after b30 bodyS) [.rbx, .rbp, .r12, .r13, .r15] = true := by
  decide +kernel

public theorem exit_b31 : exec b31 bodyS =
    some (after b31 bodyS,
      .cond (SBool.cmp .eq .W64 (.reg .r14) (.reg .rsi))
        NativeRustcVmX64.Vm.PlacementsOf.label_28) :=
  run_b31.trans (by rw [after_eq run_b31])
public theorem ok_b31 : MidOk 4512 8 slots (after b31 bodyS) = true ∧
    (after b31 bodyS).mem = [] ∧
    Keeps (after b31 bodyS) (.rax :: .rdx :: .rsi :: cs) = true := by
  decide +kernel

public theorem exit_b32 : exec b32 sizS =
    some (after b32 sizS,
      .cond (SBool.cmp .ult .W64 (.loadx 0 16 (.reg .rsi) 8) (.lit 64)).not
      NativeRustcVmX64.Vm.PlacementsOf.label_31) :=
  run_b32.trans (by rw [after_eq run_b32])
public theorem ok_b32 : MidOk 4512 8 slots (after b32 sizS) = true ∧
    (after b32 sizS).mem = [] ∧
    (after b32 sizS).reg .rcx = some (.loadx 0 16 (.reg .rsi) 8) ∧
    Keeps (after b32 sizS) (.rax :: .rdx :: .rsi :: cs) = true := by
  decide +kernel

public theorem exit_b33 : exec b33 bodyS =
    some (after b33 bodyS,
      .cond (SBool.cmp .addC .W64 (.bin .shl .W64 (.lit 1) (.reg .rcx)) (.reg .rdx)).not
      NativeRustcVmX64.Vm.PlacementsOf.label_25) :=
  run_b33.trans (by rw [after_eq run_b33])
public theorem ok_b33 : MidOk 4512 8 slots (after b33 bodyS) = true ∧
    (after b33 bodyS).mem = [] ∧
    (after b33 bodyS).reg .rdx =
        some (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.reg .rcx)) (.reg .rdx)) ∧
    (after b33 bodyS).reg .rsi = some (.bin .add .W64 (.lit 8) (.reg .rsi)) ∧
    Keeps (after b33 bodyS) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b35 : exec b35 bodyS =
    some (after b35 bodyS,
      .cond (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rax) (.lit 18446744073709551610)) (.lit 64)).not
      NativeRustcVmX64.Vm.PlacementsOf.label_31) :=
  run_b35.trans (by rw [after_eq run_b35])
public theorem ok_b35 : MidOk 4512 8 slots (after b35 bodyS) = true ∧
    (after b35 bodyS).mem = [] ∧
    (after b35 bodyS).reg .rcx = some (.bin .add .W64 (.reg .rax) (.lit 18446744073709551610)) ∧
    Keeps (after b35 bodyS) (.rax :: .rdx :: cs) = true := by
  decide +kernel

public theorem exit_b36 : exec b36 bodyS =
    some (after b36 bodyS,
      .cond (SBool.cmp .addC .W64 (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.reg .rcx)))
      (.reg .rdx)) NativeRustcVmX64.Vm.PlacementsOf.label_31) :=
  run_b36.trans (by rw [after_eq run_b36])
public theorem ok_b36 : MidOk 4512 8 slots (after b36 bodyS) = true ∧
    (after b36 bodyS).mem = [] ∧
    (after b36 bodyS).reg .rdx = some (.bin .add .W64
      (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.reg .rcx))) (.reg .rdx)) ∧
    Keeps (after b36 bodyS) (.rax :: .rcx :: cs) = true := by
  decide +kernel

public theorem exit_b37 : exec b37 outS =
    some (after b37 outS,
      .jump NativeRustcVmX64.Vm.PlacementsOf.label_32) :=
  run_b37.trans (by rw [after_eq run_b37])
public theorem ok_b37 : AOk slots (after b37 outS) = true ∧
    (∀ w ∈ (after b37 outS).mem, w.r = 0) ∧
    (∀ t < 8, findWrite 0 (t) (after b37 outS).mem = some (.lit 1, t)) ∧
    (∀ t < 8, findWrite 0 (8 + t) (after b37 outS).mem = some (.reg .rax, t)) ∧
    (∀ t < 8, findWrite 0 (16 + t) (after b37 outS).mem =
        some (.bin .shr .W64 (.reg .rdx) (.reg .rcx), t)) ∧
    Keeps (after b37 outS) [.rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b39 : exec b39 bodyS =
    some (after b39 bodyS,
      .ret (.load 0 4512 8)) :=
  run_b39.trans (by rw [after_eq run_b39])
public theorem ok_b39 : EpiOk 4512 slots (after b39 bodyS) = true ∧
    (after b39 bodyS).mem = [] := by
  decide +kernel

end NativeRustcVmX64.Layout.PlacementsOf
