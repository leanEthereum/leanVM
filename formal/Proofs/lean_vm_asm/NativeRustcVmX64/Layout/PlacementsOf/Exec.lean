module

public import NativeRustcVmX64.Layout.BuildFrame
public import Bridge.NativeRustcVmX64.Code.Vm.PlacementsOf
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PlacementsOf.Names
public import Bridge.NativeRustcVmX64.Code.Vm.StackOffsets.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.PlacementsOf
public meta import NativeRustcVmX64.Layout.BuildFrame

/-!
# `placements_of`'s blocks, run by the symbolic executor (x86-64)

Region 0 of `entryS`/`bodyS` is the 4352-byte frame below the entry's RSP and the return address
(RSP at offset `8` in the body, a callee's return address at `0`): the result's address at `16`,
the stack's log-size at `24`, `block_sizes` at `32`, `block_cols` at `896`, `block_offsets` at
`1760`, `offsets` at `2624`, the six pushed registers from `4304`. The other states keep RSP an atom
and name one or two words by aliases: `tabS r i` a byte of the read-only array at R indexed by I,
`colS` (`b8`: the column and its size stored, `kappas[c]` read), `rdS o` a word of the frame at
`RSP + 8 RAX`, `st17` (`b17`: a block's offset copied into `offsets`), `kapS` (`kappas[c]`), `plS`
(`b21`: a placement stored), `sizS` (`b31`: `block_sizes` at the byte offset RSI, bounded), `outS`
(`b36b`: the result stored).
-/

namespace NativeRustcVmX64.Layout.PlacementsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PlacementsOf NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame (Keeps AOk)

@[expose] public section

/-- The frame's slots: the pushed registers. -/
def slots : Slots :=
  [(4344, .rbp), (4336, .r15), (4328, .r14), (4320, .r13), (4312, .r12), (4304, .rbx)]

/-- The callee-saved registers. -/
def cs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- `p + 8 i`. -/
def idx (p i : Reg64) : Sym := .bin .add .W64 (.reg p) (.bin .mul .W64 (.reg i) (.lit 8))

def entryS : SState :=
  (init [4360, 8] [(.rsp, .ptr 0 4352)] [] [] [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
def bodyS : SState := init [4360] [(.rsp, .ptr 0 8)]
/-- The cached `memset` address, preserved in RBX across the first call. -/
def cachedS : SState := init [4360] [(.rsp, .ptr 0 8), (.rbx, .label "memset")]
/-- The frame and the ordinary-memory GOT slot read by a call. -/
def gotS : SState :=
  (init [4360, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
def tabS (r i : Reg64) : SState :=
  init [210] (aliases := [(.reg r, (0, 0))]) (bounds := [(.reg i, 210)])
def colS : SState :=
  init [872, 8] (aliases := [(idx .rsp .r14, (0, -24)), (idx .r12 .rcx, (1, 0))])
def rdS (o : Int) : SState := init [8] (aliases := [(idx .rsp .rax, (0, o))])
def st17 : SState :=
  init [8, 8] (aliases := [(idx .rsp .rax, (0, -1752)), (idx .rsp .rcx, (1, -2616))])
def kapS : SState := init [8] (aliases := [(idx .r12 .rax, (0, 0))])
def plS : SState := init [24] [(.r15, .ptr 0 16)]
def sizS : SState := init [4360] [(.rsp, .ptr 0 8)] (bounds := [(.reg .rsi, 864)])
def outS : SState := init [24] [(.rcx, .ptr 0 0)]

def b22a : List Directive := b22.take 2
def b22b : List Directive := b22.drop 2
def b36a : List Directive := b36.take 2
def b36b : List Directive := b36.drop 2

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 cachedS
sym_block run_b2 := exec b2 bodyS
sym_block run_b4 := exec b4 bodyS
sym_block run_b5 := exec b5 (tabS .rbp .rcx)
sym_block run_b6 := exec b6 (tabS .r13 .rcx)
sym_block run_b7 := exec b7 bodyS
sym_block run_b8 := exec b8 colS
sym_block run_b9 := exec b9 gotS
sym_block run_b10 := exec b10 bodyS
sym_block run_b11 := exec b11 bodyS
sym_block run_b12 := exec b12 bodyS
sym_block run_b13 := exec b13 gotS
sym_block run_b14 := exec b14 bodyS
sym_block run_b15 := exec b15 bodyS
sym_block run_b16 := exec b16 (rdS (-888))
sym_block run_b17 := exec b17 st17
sym_block run_b18 := exec b18 bodyS
sym_block run_b19 := exec b19 bodyS
sym_block run_b20 := exec b20 (rdS (-2616))
sym_block run_b21 := exec b21 plS
sym_block run_b22a := exec b22a kapS
sym_block run_b22b := exec b22b (tabS .rbp .rax)
sym_block run_b23 := exec b23 bodyS
sym_block run_b24 := exec b24 bodyS
sym_block run_b27 := exec b27 (tabS .r13 .rax)
sym_block run_b28 := exec b28 bodyS
sym_block run_b29 := exec b29 bodyS
sym_block run_b30 := exec b30 bodyS
sym_block run_b31 := exec b31 sizS
sym_block run_b32 := exec b32 bodyS
sym_block run_b34 := exec b34 bodyS
sym_block run_b35 := exec b35 bodyS
sym_block run_b36a := exec b36a bodyS
sym_block run_b36b := exec b36b outS
sym_block run_b38 := exec b38 bodyS

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .call NativeRustcVmX64.Vm.Memset.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : ProOk 4352 0 slots (after b0 entryS) = true ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 896) ∧ (after b0 entryS).reg .rsi = some (.lit 0) ∧
    (after b0 entryS).reg .rdx = some (.lit 864) ∧ (after b0 entryS).reg .r12 = some (.reg .rsi) ∧
    (after b0 entryS).reg .r15 = some (.reg .rdx) ∧ (after b0 entryS).reg .r14 = some (.lit 0) := by
  decide +kernel

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 4352 := by
  decide +kernel

public theorem b0_out : ∀ t < 8, findWrite 0 (16 + t) (after b0 entryS).mem = some (.reg .rdi, t) := by
  decide +kernel

public theorem b0_target : (after b0 entryS).reg .rbx = some (.label "memset") := by
  decide +kernel

public theorem exit_b1 : exec b1 cachedS = some (after b1 cachedS, .call "memset") :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : MidOk 4352 0 slots (after b1 cachedS) = true ∧
    (after b1 cachedS).reg .rdi = some (.ptr 0 32) ∧ (after b1 cachedS).reg .rsi = some (.lit 0) ∧
    (after b1 cachedS).reg .rdx = some (.lit 864) ∧
    (∀ w ∈ (after b1 cachedS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    Keeps (after b1 cachedS) [.rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b2 : exec b2 bodyS = some (after b2 bodyS, .jump NativeRustcVmX64.Vm.PlacementsOf.label_1) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : MidOk 4352 8 slots (after b2 bodyS) = true ∧ (after b2 bodyS).mem = [] ∧
    (after b2 bodyS).reg .rcx = some (.lit 0) ∧
    (after b2 bodyS).reg .rax = some (.lit 1680) ∧
    (after b2 bodyS).reg .rbp = some (.label (NativeRustcVmX64.itemLabel .keccakSlot)) ∧
    (after b2 bodyS).reg .r13 = some (.label (NativeRustcVmX64.itemLabel .keccakVirtual)) ∧
    Keeps (after b2 bodyS) [.rbx, .r12, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b4 : exec b4 bodyS = some (after b4 bodyS,
    .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.reg .rax)) (.lit 0))
      NativeRustcVmX64.Vm.PlacementsOf.label_4) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : MidOk 4352 8 slots (after b4 bodyS) = true ∧ (after b4 bodyS).mem = [] ∧
    (after b4 bodyS).reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧
    (after b4 bodyS).reg .rax = some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rax)) ∧
    Keeps (after b4 bodyS) [.rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b5 : exec b5 (tabS .rbp .rcx) = some (after b5 (tabS .rbp .rcx),
    .cond (SBool.cmp .eq .W8 (.loadx 0 0 (.reg .rcx) 1) (.lit 18446744073709551615)).not
      NativeRustcVmX64.Vm.PlacementsOf.label_3) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : AOk slots (after b5 (tabS .rbp .rcx)) = true ∧ (after b5 (tabS .rbp .rcx)).mem = [] ∧
    Keeps (after b5 (tabS .rbp .rcx)) (.rcx :: .rax :: cs) = true := by
  decide +kernel

public theorem exit_b6 : exec b6 (tabS .r13 .rcx) = some (after b6 (tabS .r13 .rcx),
    .cond (SBool.cmp .eq .W8 (.loadx 0 0 (.reg .rcx) 1) (.lit 1)) NativeRustcVmX64.Vm.PlacementsOf.label_3) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem ok_b6 : AOk slots (after b6 (tabS .r13 .rcx)) = true ∧ (after b6 (tabS .r13 .rcx)).mem = [] ∧
    Keeps (after b6 (tabS .r13 .rcx)) (.rcx :: .rax :: cs) = true := by
  decide +kernel

public theorem exit_b7 : exec b7 bodyS = some (after b7 bodyS,
    .cond (SBool.cmp .ult .W64 (.reg .r14) (.lit 108)).not NativeRustcVmX64.Vm.PlacementsOf.label_16) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem ok_b7 : MidOk 4352 8 slots (after b7 bodyS) = true ∧ (after b7 bodyS).mem = [] ∧
    Keeps (after b7 bodyS) (.rcx :: .rax :: cs) = true := by
  decide +kernel

public theorem exit_b8 : exec b8 colS = some (after b8 colS, .jump NativeRustcVmX64.Vm.PlacementsOf.label_3) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem ok_b8 : AOk slots (after b8 colS) = true ∧
    (∀ w ∈ (after b8 colS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 864 ≤ w.off ∧ w.off + w.n ≤ 872)) ∧
    (∀ t < 8, findWrite 0 (864 + t) (after b8 colS).mem = some (.reg .rcx, t)) ∧
    (∀ t < 8, findWrite 0 t (after b8 colS).mem = some (.load 1 0 8, t)) ∧
    (after b8 colS).reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    Keeps (after b8 colS) [.rcx, .rax, .rbp, .r12, .r13, .r15] = true := by
  decide +kernel

public theorem exit_b9 : exec b9 gotS = some (after b9 gotS, .call "memset") :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem ok_b9 : MidOk 4352 0 slots (after b9 gotS) = true ∧
    (after b9 gotS).reg .rdi = some (.ptr 0 1760) ∧ (after b9 gotS).reg .rsi = some (.lit 0) ∧
    (after b9 gotS).reg .rdx = some (.lit 864) ∧
    (∀ w ∈ (after b9 gotS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    Keeps (after b9 gotS) cs = true := by
  decide +kernel

public theorem exit_b10 : exec b10 bodyS = some (after b10 bodyS,
    .cond (SBool.cmp .ult .W64 (.reg .r14) (.lit 109)).not NativeRustcVmX64.Vm.PlacementsOf.label_16) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem ok_b10 : MidOk 4352 8 slots (after b10 bodyS) = true ∧ (after b10 bodyS).mem = [] ∧
    Keeps (after b10 bodyS) cs = true := by
  decide +kernel

public theorem exit_b11 : exec b11 bodyS = some (after b11 bodyS,
    .call NativeRustcVmX64.Vm.StackOffsets.entryLabel) :=
  run_b11.trans (by rw [after_eq run_b11])
public theorem ok_b11 : MidOk 4352 0 slots (after b11 bodyS) = true ∧
    (after b11 bodyS).reg .rdi = some (.ptr 0 32) ∧
    (after b11 bodyS).reg .rsi = some (.reg .r14) ∧
    (after b11 bodyS).reg .rdx = some (.ptr 0 1760) ∧ (after b11 bodyS).reg .rcx = some (.lit 108) ∧
    (∀ w ∈ (after b11 bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    Keeps (after b11 bodyS) cs = true := by
  decide +kernel

public theorem exit_b12 : exec b12 bodyS = some (after b12 bodyS,
    .cond (SBool.cmp .eq .W64 (.reg .rax) (.lit 1)).not NativeRustcVmX64.Vm.PlacementsOf.label_16) :=
  run_b12.trans (by rw [after_eq run_b12])
public theorem ok_b12 : MidOk 4352 8 slots (after b12 bodyS) = true ∧ (after b12 bodyS).mem = [] ∧
    Keeps (after b12 bodyS) (.rdx :: cs) = true := by
  decide +kernel

public theorem exit_b13 : exec b13 gotS = some (after b13 gotS, .call "memset") :=
  run_b13.trans (by rw [after_eq run_b13])
public theorem ok_b13 : MidOk 4352 0 slots (after b13 gotS) = true ∧
    (after b13 gotS).reg .rdi = some (.ptr 0 2624) ∧ (after b13 gotS).reg .rsi = some (.lit 0) ∧
    (after b13 gotS).reg .rdx = some (.lit 1680) ∧
    (∀ w ∈ (after b13 gotS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 24 ≤ w.off ∧ w.off + w.n ≤ 32)) ∧
    (∀ t < 8, findWrite 0 (24 + t) (after b13 gotS).mem = some (.reg .rdx, t)) ∧
    Keeps (after b13 gotS) [.rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b14 : exec b14 bodyS = some (after b14 bodyS,
    .cond (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0))
      NativeRustcVmX64.Vm.PlacementsOf.label_11) :=
  run_b14.trans (by rw [after_eq run_b14])
public theorem ok_b14 : MidOk 4352 8 slots (after b14 bodyS) = true ∧ (after b14 bodyS).mem = [] ∧
    Keeps (after b14 bodyS) cs = true := by
  decide +kernel

public theorem exit_b15 : exec b15 bodyS = some (after b15 bodyS, .fall) :=
  run_b15.trans (by rw [after_eq run_b15])
public theorem ok_b15 : MidOk 4352 8 slots (after b15 bodyS) = true ∧ (after b15 bodyS).mem = [] ∧
    (after b15 bodyS).reg .rax = some (.lit 0) ∧ Keeps (after b15 bodyS) cs = true := by
  decide +kernel

public theorem exit_b16 : exec b16 (rdS (-888)) = some (after b16 (rdS (-888)),
    .cond (SBool.cmp .ult .W64 (.load 0 0 8) (.lit 210)).not NativeRustcVmX64.Vm.PlacementsOf.label_16) :=
  run_b16.trans (by rw [after_eq run_b16])
public theorem ok_b16 : AOk slots (after b16 (rdS (-888))) = true ∧
    (after b16 (rdS (-888))).mem = [] ∧ (after b16 (rdS (-888))).reg .rcx = some (.load 0 0 8) ∧
    Keeps (after b16 (rdS (-888))) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b17 : exec b17 st17 = some (after b17 st17,
    .cond (SBool.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.reg .rax) (.lit 1))).not
      NativeRustcVmX64.Vm.PlacementsOf.label_8) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem ok_b17 : AOk slots (after b17 st17) = true ∧
    (∀ w ∈ (after b17 st17).mem, w.r = 1) ∧
    (∀ t < 8, findWrite 1 t (after b17 st17).mem = some (.load 0 0 8, t)) ∧
    (after b17 st17).reg .rax = some (.bin .add .W64 (.reg .rax) (.lit 1)) ∧
    Keeps (after b17 st17) cs = true := by
  decide +kernel

public theorem exit_b18 : exec b18 bodyS = some (after b18 bodyS, .fall) :=
  run_b18.trans (by rw [after_eq run_b18])
public theorem ok_b18 : MidOk 4352 8 slots (after b18 bodyS) = true ∧ (after b18 bodyS).mem = [] ∧
    (after b18 bodyS).reg .rbx = some (.load 0 2664 8) ∧
    Keeps (after b18 bodyS) [.rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b19 : exec b19 bodyS = some (after b19 bodyS, .jump NativeRustcVmX64.Vm.PlacementsOf.label_12) :=
  run_b19.trans (by rw [after_eq run_b19])
public theorem ok_b19 : MidOk 4352 8 slots (after b19 bodyS) = true ∧ (after b19 bodyS).mem = [] ∧
    (after b19 bodyS).reg .rax = some (.lit 0) ∧
    (after b19 bodyS).reg .r15 = some (.bin .add .W64 (.lit 16) (.reg .r15)) ∧
    Keeps (after b19 bodyS) [.rbx, .rbp, .r12, .r13, .r14] = true := by
  decide +kernel

public theorem exit_b20 : exec b20 (rdS (-2616)) = some (after b20 (rdS (-2616)), .fall) :=
  run_b20.trans (by rw [after_eq run_b20])
public theorem ok_b20 : AOk slots (after b20 (rdS (-2616))) = true ∧ (after b20 (rdS (-2616))).mem = [] ∧
    (after b20 (rdS (-2616))).reg .rdx = some (.load 0 0 8) ∧
    (after b20 (rdS (-2616))).reg .rsi = some (.lit 1) ∧
    Keeps (after b20 (rdS (-2616))) (.rax :: .rcx :: cs) = true := by
  decide +kernel

public theorem exit_b21 : exec b21 plS = some (after b21 plS,
    .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 210))
      NativeRustcVmX64.Vm.PlacementsOf.label_18) :=
  run_b21.trans (by rw [after_eq run_b21])
public theorem ok_b21 : AOk slots (after b21 plS) = true ∧
    (∀ w ∈ (after b21 plS).mem, w.r = 0) ∧
    (∀ t < 8, findWrite 0 t (after b21 plS).mem = some (.reg .rsi, t)) ∧
    (∀ t < 8, findWrite 0 (8 + t) (after b21 plS).mem = some (.reg .rcx, t)) ∧
    (∀ t < 8, findWrite 0 (16 + t) (after b21 plS).mem = some (.reg .rdx, t)) ∧
    (after b21 plS).reg .rax = some (.bin .add .W64 (.reg .rax) (.lit 1)) ∧
    (after b21 plS).reg .r15 = some (.ptr 0 40) ∧
    Keeps (after b21 plS) [.rbx, .rbp, .r12, .r13, .r14] = true := by
  decide +kernel

public theorem exit_b22a : exec b22a kapS = some (after b22a kapS, .fall) :=
  run_b22a.trans (by rw [after_eq run_b22a])
public theorem ok_b22a : AOk slots (after b22a kapS) = true ∧ (after b22a kapS).mem = [] ∧
    (after b22a kapS).reg .rcx = some (.load 0 0 8) ∧
    Keeps (after b22a kapS) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b22b : exec b22b (tabS .rbp .rax) = some (after b22b (tabS .rbp .rax),
    .cond (SBool.cmp .eq .W64 (.un (.zext .W8) .W32 (.loadx 0 0 (.reg .rax) 1)) (.lit 255))
      NativeRustcVmX64.Vm.PlacementsOf.label_13) :=
  run_b22b.trans (by rw [after_eq run_b22b])
public theorem ok_b22b : AOk slots (after b22b (tabS .rbp .rax)) = true ∧
    (after b22b (tabS .rbp .rax)).mem = [] ∧
    (after b22b (tabS .rbp .rax)).reg .rdx = some (.un (.zext .W8) .W32 (.loadx 0 0 (.reg .rax) 1)) ∧
    Keeps (after b22b (tabS .rbp .rax)) (.rax :: .rcx :: cs) = true := by
  decide +kernel

public theorem exit_b23 : exec b23 bodyS = some (after b23 bodyS,
    .cond (SBool.cmp .ult .W64 (.reg .rcx) (.lit 64)).not NativeRustcVmX64.Vm.PlacementsOf.label_16) :=
  run_b23.trans (by rw [after_eq run_b23])
public theorem ok_b23 : MidOk 4352 8 slots (after b23 bodyS) = true ∧ (after b23 bodyS).mem = [] ∧
    Keeps (after b23 bodyS) (.rax :: .rcx :: .rdx :: cs) = true := by
  decide +kernel

public theorem exit_b24 : exec b24 bodyS = some (after b24 bodyS,
    .cond (SBool.cmp .addC .W64 (.reg .rbx) (.bin .shl .W64 (.reg .rdx) (.reg .rcx))).not
      NativeRustcVmX64.Vm.PlacementsOf.label_27) :=
  run_b24.trans (by rw [after_eq run_b24])
public theorem ok_b24 : MidOk 4352 8 slots (after b24 bodyS) = true ∧ (after b24 bodyS).mem = [] ∧
    (after b24 bodyS).reg .rdx =
      some (.bin .add .W64 (.reg .rbx) (.bin .shl .W64 (.reg .rdx) (.reg .rcx))) ∧
    (after b24 bodyS).reg .rsi = some (.lit 1) ∧
    Keeps (after b24 bodyS) (.rax :: .rcx :: cs) = true := by
  decide +kernel

public theorem exit_b27 : exec b27 (tabS .r13 .rax) = some (after b27 (tabS .r13 .rax),
    .cond (SBool.cmp .eq .W8 (.loadx 0 0 (.reg .rax) 1) (.lit 0)) NativeRustcVmX64.Vm.PlacementsOf.label_26) :=
  run_b27.trans (by rw [after_eq run_b27])
public theorem ok_b27 : AOk slots (after b27 (tabS .r13 .rax)) = true ∧
    (after b27 (tabS .r13 .rax)).mem = [] ∧ Keeps (after b27 (tabS .r13 .rax)) (.rax :: .rcx :: cs) = true := by
  decide +kernel

public theorem exit_b28 : exec b28 bodyS = some (after b28 bodyS, .jump NativeRustcVmX64.Vm.PlacementsOf.label_27) :=
  run_b28.trans (by rw [after_eq run_b28])
public theorem ok_b28 : MidOk 4352 8 slots (after b28 bodyS) = true ∧ (after b28 bodyS).mem = [] ∧
    (after b28 bodyS).reg .rsi = some (.lit 0) ∧ (after b28 bodyS).reg .rcx = some (.lit 0) ∧
    (after b28 bodyS).reg .rdx = some (.lit 0) ∧ Keeps (after b28 bodyS) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b29 : exec b29 bodyS = some (after b29 bodyS, .fall) :=
  run_b29.trans (by rw [after_eq run_b29])
public theorem ok_b29 : MidOk 4352 8 slots (after b29 bodyS) = true ∧ (after b29 bodyS).mem = [] ∧
    (after b29 bodyS).reg .rax =
      some (.ite (SBool.cmp .ult .W64 (.load 0 24 8) (.lit 17)).not (.load 0 24 8) (.lit 16)) ∧
    (after b29 bodyS).reg .r14 = some (.bin .shl .W64 (.reg .r14) (.lit 3)) ∧
    (after b29 bodyS).reg .rdx = some (.lit 0) ∧ (after b29 bodyS).reg .rsi = some (.lit 0) ∧
    Keeps (after b29 bodyS) [.rbx, .rbp, .r12, .r13, .r15] = true := by
  decide +kernel

public theorem exit_b30 : exec b30 bodyS = some (after b30 bodyS,
    .cond (SBool.cmp .eq .W64 (.reg .r14) (.reg .rsi)) NativeRustcVmX64.Vm.PlacementsOf.label_22) :=
  run_b30.trans (by rw [after_eq run_b30])
public theorem ok_b30 : MidOk 4352 8 slots (after b30 bodyS) = true ∧ (after b30 bodyS).mem = [] ∧
    Keeps (after b30 bodyS) (.rax :: .rdx :: .rsi :: cs) = true := by
  decide +kernel

public theorem exit_b31 : exec b31 sizS = some (after b31 sizS,
    .cond (SBool.cmp .ult .W64 (.loadx 0 32 (.reg .rsi) 8) (.lit 64)).not
      NativeRustcVmX64.Vm.PlacementsOf.label_16) :=
  run_b31.trans (by rw [after_eq run_b31])
public theorem ok_b31 : MidOk 4352 8 slots (after b31 sizS) = true ∧ (after b31 sizS).mem = [] ∧
    (after b31 sizS).reg .rcx = some (.loadx 0 32 (.reg .rsi) 8) ∧
    Keeps (after b31 sizS) (.rax :: .rdx :: .rsi :: cs) = true := by
  decide +kernel

public theorem exit_b32 : exec b32 bodyS = some (after b32 bodyS,
    .cond (SBool.cmp .addC .W64 (.bin .shl .W64 (.lit 1) (.reg .rcx)) (.reg .rdx)).not
      NativeRustcVmX64.Vm.PlacementsOf.label_19) :=
  run_b32.trans (by rw [after_eq run_b32])
public theorem ok_b32 : MidOk 4352 8 slots (after b32 bodyS) = true ∧ (after b32 bodyS).mem = [] ∧
    (after b32 bodyS).reg .rdx =
      some (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.reg .rcx)) (.reg .rdx)) ∧
    (after b32 bodyS).reg .rsi = some (.bin .add .W64 (.lit 8) (.reg .rsi)) ∧
    Keeps (after b32 bodyS) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b34 : exec b34 bodyS = some (after b34 bodyS,
    .cond (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rax) (.lit 18446744073709551610)) (.lit 64)).not
      NativeRustcVmX64.Vm.PlacementsOf.label_16) :=
  run_b34.trans (by rw [after_eq run_b34])
public theorem ok_b34 : MidOk 4352 8 slots (after b34 bodyS) = true ∧ (after b34 bodyS).mem = [] ∧
    (after b34 bodyS).reg .rcx = some (.bin .add .W64 (.reg .rax) (.lit 18446744073709551610)) ∧
    Keeps (after b34 bodyS) (.rax :: .rdx :: cs) = true := by
  decide +kernel

public theorem exit_b35 : exec b35 bodyS = some (after b35 bodyS,
    .cond (SBool.cmp .addC .W64 (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.reg .rcx)))
      (.reg .rdx)) NativeRustcVmX64.Vm.PlacementsOf.label_16) :=
  run_b35.trans (by rw [after_eq run_b35])
public theorem ok_b35 : MidOk 4352 8 slots (after b35 bodyS) = true ∧ (after b35 bodyS).mem = [] ∧
    (after b35 bodyS).reg .rdx = some (.bin .add .W64
      (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.reg .rcx))) (.reg .rdx)) ∧
    Keeps (after b35 bodyS) (.rax :: .rcx :: cs) = true := by
  decide +kernel

public theorem exit_b36a : exec b36a bodyS = some (after b36a bodyS, .fall) :=
  run_b36a.trans (by rw [after_eq run_b36a])
public theorem ok_b36a : MidOk 4352 8 slots (after b36a bodyS) = true ∧ (after b36a bodyS).mem = [] ∧
    (after b36a bodyS).reg .rcx = some (.load 0 16 8) ∧
    (after b36a bodyS).reg .rdx = some (.bin .shr .W64 (.reg .rdx) (.reg .rcx)) ∧
    Keeps (after b36a bodyS) (.rax :: cs) = true := by
  decide +kernel

public theorem exit_b36b : exec b36b outS = some (after b36b outS,
    .jump NativeRustcVmX64.Vm.PlacementsOf.label_25) :=
  run_b36b.trans (by rw [after_eq run_b36b])
public theorem ok_b36b : AOk slots (after b36b outS) = true ∧
    (∀ w ∈ (after b36b outS).mem, w.r = 0) ∧
    (∀ t < 8, findWrite 0 t (after b36b outS).mem = some (.lit 1, t)) ∧
    (∀ t < 8, findWrite 0 (8 + t) (after b36b outS).mem = some (.reg .rax, t)) ∧
    (∀ t < 8, findWrite 0 (16 + t) (after b36b outS).mem = some (.reg .rdx, t)) ∧
    Keeps (after b36b outS) cs = true := by
  decide +kernel

public theorem exit_b38 : exec b38 bodyS = some (after b38 bodyS, .ret (.load 0 4352 8)) :=
  run_b38.trans (by rw [after_eq run_b38])
public theorem ok_b38 : EpiOk 4352 slots (after b38 bodyS) = true ∧ (after b38 bodyS).mem = [] := by
  decide +kernel

end NativeRustcVmX64.Layout.PlacementsOf
