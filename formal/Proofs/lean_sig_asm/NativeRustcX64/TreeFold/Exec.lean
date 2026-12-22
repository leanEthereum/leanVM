module

public import Elf.X64.Sym
public import Bridge.NativeRustcX64.Code.Sphincs.TreeFold
public meta import Bridge.NativeRustcX64.Code.Sphincs.TreeFold

namespace NativeRustcX64.TreeFold

open NativeRustcX64.Sym NativeRustcX64.Sphincs.TreeFold

@[expose] public section

def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

/-- At the entry: region 0 the frame (RSP at 592), 1 the key, 2 the leaf. -/
def entryS : SState := initRo [1, 2] [600, 24, 20] [(.rsp, .ptr 0 592), (.rdx, .ptr 1 0), (.rcx, .ptr 2 0)]

/-- At the loop head: region 0 the frame, 1 the path node, 2 the memset slot. -/
def headS : SState :=
  (initRo [1, 2] [600, 20, 8]
    [(.rsp, .ptr 0 8), (.rbp, .ptr 0 200), (.r14, .ptr 0 108), (.r15, .ptr 1 0)]
    (aliases := [(.label "memset@GOTPCREL", 2, 0)])).withKnownBytes 2 0 8 (.label "memset")

/-- Between the calls: the frame, RSP at 8, RBP the hasher. -/
def midS : SState := initRo [] [600] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 200)]

/-- At the epilogue: the frame and the output, whose pointer the frame holds. -/
def exitS : SState := init [600, 20] [(.rsp, .ptr 0 8)] (aliases := [(.load 0 64 8, 1, 0)])

theorem after_eq {ds : List Directive} {S S₁ : SState} {x : Exit} (h : exec ds S = some (S₁, x)) :
    after ds S = S₁ := by
  rw [after, h]

/-- The slots of the pushed registers in the frame. -/
def pushSlots : List (Nat × Reg64) :=
  [(544, .rbx), (552, .r12), (560, .r13), (568, .r14), (576, .r15), (584, .rbp)]

/-- The condition that bit `z` of the leaf index (RBX) is clear, `z` in R13. -/
def condS : SBool :=
  .cmp .eq .W32 (.bin .and .W32 (.bin .shl .W64 (.lit 1) (.un .trunc .W32 (.reg .r13))) (.reg .rbx)) (.lit 0)

end

set_option Elab.async false
sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 headS
sym_block run_b2 := exec b2 midS
sym_block run_b3 := exec b3 midS
sym_block run_b4 := exec b4 midS
sym_block run_b5 := exec b5 midS
sym_block run_b6 := exec b6 midS
sym_block run_b7 := exec b7 exitS


public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 592 := by decide +kernel

public theorem b0_layer : ∀ i < 1, findWrite 0 (15 + i) (after b0 entryS).mem =
    some (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 1 0 1)), i) := by decide +kernel

public theorem b0_c16 : ∀ i < 8, findWrite 0 (16 + i) (after b0 entryS).mem = some (.load 2 0 8, i) := by
  decide +kernel
public theorem b0_c24 : ∀ i < 8, findWrite 0 (24 + i) (after b0 entryS).mem = some (.load 2 8 8, i) := by
  decide +kernel
public theorem b0_c32 : ∀ i < 4, findWrite 0 (32 + i) (after b0 entryS).mem = some (.load 2 16 4, i) := by
  decide +kernel

public theorem b0_o : ∀ i < 8, findWrite 0 (64 + i) (after b0 entryS).mem = some (.reg .rdi, i) := by
  decide +kernel
public theorem b0_s : ∀ i < 8, findWrite 0 (72 + i) (after b0 entryS).mem = some (.reg .rsi, i) := by
  decide +kernel
public theorem b0_n : ∀ i < 8, findWrite 0 (80 + i) (after b0 entryS).mem = some (.reg .r9, i) := by
  decide +kernel

public theorem b0_pushes : ∀ p ∈ pushSlots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by decide +kernel

public theorem b1_mem : ∀ w ∈ (after b1 headS).mem, w.r = 0 ∧ w.off + w.n ≤ 200 := by decide +kernel

public theorem b1_layer : ∀ i < 1, findWrite 0 (42 + i) (after b1 headS).mem =
    some (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 0 15 1)), i) := by decide +kernel
public theorem b1_tree : ∀ i < 8, findWrite 0 (43 + i) (after b1 headS).mem = some (.reg .r12, i) := by
  decide +kernel
public theorem b1_type : ∀ i < 1, findWrite 0 (51 + i) (after b1 headS).mem = some (.lit 2, i) := by
  decide +kernel
public theorem b1_kp : ∀ i < 4, findWrite 0 (52 + i) (after b1 headS).mem = some (.lit 0, i) := by
  decide +kernel
public theorem b1_w2 : ∀ i < 4, findWrite 0 (56 + i) (after b1 headS).mem =
    some (.un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r13) (.lit 1)))), i) := by
  decide +kernel
public theorem b1_w3 : ∀ i < 4, findWrite 0 (60 + i) (after b1 headS).mem =
    some (.un .trunc .W32 (.un .bswap .W32 (.bin .shr .W32
      (.bin .shr .W64 (.reg .rbx) (.un .trunc .W32 (.reg .r13))) (.lit 1))), i) := by
  decide +kernel

public theorem b1_c88 : ∀ i < 8, findWrite 0 (88 + i) (after b1 headS).mem =
    some (.ite condS (.load 0 16 8) (.load 1 0 8), i) := by decide +kernel
public theorem b1_c96 : ∀ i < 8, findWrite 0 (96 + i) (after b1 headS).mem =
    some (.ite condS (.load 0 24 8) (.load 1 8 8), i) := by decide +kernel
public theorem b1_c104 : ∀ i < 4, findWrite 0 (104 + i) (after b1 headS).mem =
    some (.un .trunc .W32 (.ite condS (.load 0 32 4) (.load 1 16 4)), i) := by decide +kernel
public theorem b1_c108 : ∀ i < 8, findWrite 0 (108 + i) (after b1 headS).mem =
    some (.ite condS (.load 1 0 8) (.load 0 16 8), i) := by decide +kernel
public theorem b1_c116 : ∀ i < 8, findWrite 0 (116 + i) (after b1 headS).mem =
    some (.ite condS (.load 1 8 8) (.load 0 24 8), i) := by decide +kernel
public theorem b1_c124 : ∀ i < 4, findWrite 0 (124 + i) (after b1 headS).mem =
    some (.un .trunc .W32 (.ite condS (.load 1 16 4) (.load 0 32 4)), i) := by decide +kernel

public theorem b1_zones : ∀ w ∈ (after b1 headS).mem, w.r = 0 ∧ (w.off + w.n ≤ 15 ∨
    (42 ≤ w.off ∧ w.off + w.n ≤ 64) ∨ (88 ≤ w.off ∧ w.off + w.n ≤ 200)) := by decide +kernel

public theorem b2_mem : ∀ w ∈ (after b2 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by decide +kernel
public theorem b3_mem : ∀ w ∈ (after b3 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by decide +kernel
public theorem b4_mem : ∀ w ∈ (after b4 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by decide +kernel
public theorem b5_mem : ∀ w ∈ (after b5 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by decide +kernel
public theorem b6_mem : ∀ w ∈ (after b6 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 48 := by decide +kernel

public theorem b6_zone : ∀ w ∈ (after b6 midS).mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 36 := by
  decide +kernel

public theorem b6_c16 : ∀ i < 8, findWrite 0 (16 + i) (after b6 midS).mem = some (.load 0 128 8, i) := by
  decide +kernel
public theorem b6_c24 : ∀ i < 8, findWrite 0 (24 + i) (after b6 midS).mem = some (.load 0 136 8, i) := by
  decide +kernel
public theorem b6_c32 : ∀ i < 4, findWrite 0 (32 + i) (after b6 midS).mem = some (.load 0 144 4, i) := by
  decide +kernel

public theorem b7_mem : ∀ w ∈ (after b7 exitS).mem, w.r = 1 ∧ w.off + w.n ≤ 20 := by decide +kernel
public theorem b7_c0 : ∀ i < 8, findWrite 1 (0 + i) (after b7 exitS).mem = some (.load 0 16 8, i) := by
  decide +kernel
public theorem b7_c8 : ∀ i < 8, findWrite 1 (8 + i) (after b7 exitS).mem = some (.load 0 24 8, i) := by
  decide +kernel
public theorem b7_c16 : ∀ i < 4, findWrite 1 (16 + i) (after b7 exitS).mem = some (.load 0 32 4, i) := by
  decide +kernel

end NativeRustcX64.TreeFold
