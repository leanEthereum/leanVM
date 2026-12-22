module

public import Bridge.NativeRustcVmX64.Code.Vm.EachRowOfFinalLevel
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Frame
public meta import Bridge.NativeRustcVmX64.Code.Vm.EachRowOfFinalLevel
public meta import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Frame

/-! Symbolic blocks of the final row iterator. Region 0 contains the 2496-byte frame and
return slot. The prologue also reads the stack argument, and some blocks have one extra
read-only region for the loader slot, closure, query word or subspace table. -/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EachRowOfFinalLevel

@[expose] public section

abbrev F : Nat := 2496
abbrev A : Nat := 8
abbrev N : Nat := eachRowFinalStack
abbrev slots : List (Nat × Reg64) :=
  [(2448, .rbx), (2456, .r12), (2464, .r13), (2472, .r14), (2480, .r15), (2488, .rbp)]

abbrev entryS : SState :=
  (init [F + 8 + A, 8] [(.rsp, .ptr 0 F)] [] [] [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "memset")

abbrev frameS : SState := init [F + 8] [(.rsp, .ptr 0 8)]
abbrev closureS : SState := init [F + 8, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
abbrev queryAddr : Sym := .bin .add .W64 (.load 0 72 8) (.reg .r14)
abbrev queryS : SState := init [F + 8, 8] [(.rsp, .ptr 0 8)] [] [] [(queryAddr, 1, 0)]
abbrev tableS : SState := init [F + 8, 504] [(.rsp, .ptr 0 8)] [] [] [(.load 0 40 8, 1, 0)]

abbrev RegFacts (S : SState) (rs : List (Reg64 × Sym)) : Prop := ∀ p ∈ rs, S.reg p.1 = some p.2
abbrev StoreWord (S : SState) (p : Nat × Sym) : Prop := ∀ j < 8, findWrite 0 (p.1 + j) S.mem = some (p.2, j)
abbrev onlyCallSlot (S : SState) : Bool := S.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 8)

abbrev qBytesSym : Sym := .bin .shl .W64 (.reg .r14) (.lit 3)
abbrev tabPtrSym : Sym := .bin .add .W64 (.lit 8) (.load 1 0 8)
abbrev tableGuard : SBool := .cmp .ult .W64 (.load 1 0 8) (.lit 32)
abbrev whatGuard : SBool := .cmp .ult .W64 (.load 0 1680 8) (.lit 32)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 closureS
sym_block run_b2 := exec b2 frameS
sym_block run_b3 := exec b3 queryS
sym_block run_b4 := exec b4 frameS
sym_block run_b5 := exec b5 frameS
sym_block run_b6 := exec b6 frameS
sym_block run_b7 := exec b7 tableS
sym_block run_b8 := exec b8 frameS
sym_block run_b9 := exec b9 frameS
sym_block run_b10 := exec b10 frameS
sym_block run_b11 := exec b11 frameS
sym_block run_b12 := exec b12 frameS
sym_block run_b13 := exec b13 frameS
public section

theorem b0_ok : (after b0 entryS).reg .rsp = some (.ptr 0 0) ∧
    (∀ p ∈ slots, p.1 + 8 ≤ F ∧ StoreWord (after b0 entryS) (p.1, .reg p.2)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (∀ p ∈ [(48, .reg .rdi), (56, .reg .r8), (64, .reg .r9), (72, .reg .rsi), (80, .reg .rcx)],
      StoreWord (after b0 entryS) p) := by
  rw [after_eq run_b0]; decide

theorem b1_ok : (after b1 closureS).reg .rsp = some (.ptr 0 8) ∧
    (after b1 closureS).mem.all (fun w ↦ w.r == 0 && decide (8 ≤ w.off) && decide (w.off + w.n ≤ 1680)) = true ∧
    (∀ p ∈ [(8, qBytesSym), (16, .load 1 16 8), (24, tabPtrSym), (32, .load 1 8 8), (40, .load 1 0 8)],
      StoreWord (after b1 closureS) p) ∧
    (∀ p ∈ [48, 56, 64, 72, 80], firstOverlap 0 p 8 (after b1 closureS).mem = none) := by
  rw [after_eq run_b1]; decide +kernel

end


end NativeRustcVmX64.Whir.EachRowOfFinalLevel
