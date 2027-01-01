module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Defs
public import Bridge.NativeRustcVmX64.Code.Vm.KeccakOpen
public import Bridge.NativeRustcVmX64.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.KeccakOpen
public meta import NativeRustcVmX64.Transcript.Frame

/-! Certificates for the final opening arithmetic and all three equality limbs. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen

@[expose] public section

abbrev checkS : SState := init [F + 8] [(.rsp, .ptr 0 8)]
abbrev claimS : SState := init [F + 8, 1144] [(.rsp, .ptr 0 8)] [] [] [(.load 0 136 8, 1, 0)]

abbrev muLt : SBool := .cmp .ult .W64 (.load 1 24 8) (.lit 17)

abbrev loc (o : Nat) : Sym := .ptr 0 (Int.ofNat (o + 8))
abbrev word (o : Nat) : Sym := .load 0 (o + 8) 8

abbrev checkCond : SBool := .cmp .eq .W64
  (.bin .or .W64
    (.bin .xor .W64 (.bin .xor .W64 (word 336) (word 312)) (word 168))
    (.bin .or .W64
      (.bin .xor .W64 (.bin .xor .W64 (word 328) (word 304)) (word 232))
      (.bin .xor .W64 (.bin .xor .W64 (word 320) (word 296)) (word 184)))) (.lit 0)

abbrev CheckWrites (lo : Nat) (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ lo

abbrev CheckRegs (S : SState) (rs : List (Reg64 × Sym)) : Prop := ∀ p ∈ rs, S.reg p.1 = some p.2

abbrev CheckMiddle (S : SState) (rs : List (Reg64 × Sym)) : Prop :=
  MidOk F 0 slots S = true ∧ CheckWrites 8 S ∧ CheckRegs S rs

end

sym_block check_run39 := exec b39 claimS
sym_block check_run40 := exec b40 checkS
sym_block check_run41 := exec b41 checkS
sym_block check_run42 := exec b42 checkS
sym_block check_run43 := exec b43 checkS
sym_block check_run44 := exec b44 checkS
sym_block check_run45 := exec b45 checkS
sym_block check_run46 := exec b46 checkS
sym_block check_run47 := exec b47 checkS
sym_block check_run48 := exec b48 checkS

public section

theorem check_ok39 : CheckMiddle (after b39 claimS)
    [(.rdi, loc 144), (.rsi, .ite muLt (.load 1 24 8) (.lit 0)),
      (.rdx, .ite muLt (.bin .add .W64 (.lit 32) (word 128)) (.lit 8)),
      (.rcx, .ite muLt (.load 1 24 8) (.lit 0)), (.r8, word 120), (.r9, .lit 4),
      (.rbx, loc 144), (.r12, word 120)] := by
  rw [after_eq check_run39]; decide

theorem check_ok40 : CheckMiddle (after b40 checkS)
    [(.rdi, loc 24), (.rsi, word 112), (.rdx, word 192), (.rcx, word 104), (.r8, word 192),
      (.r14, loc 24), (.rbx, .reg .rbx), (.r12, .reg .r12)] := by
  rw [after_eq check_run40]; decide

theorem check_ok41 : CheckMiddle (after b41 checkS)
    [(.rdi, loc 344), (.rsi, .reg .rbx), (.rdx, .reg .r14), (.r15, loc 344), (.r12, .reg .r12)] := by
  rw [after_eq check_run41]; decide

theorem check_ok42 : CheckMiddle (after b42 checkS)
    [(.rdi, loc 368), (.rsi, word 240), (.rdx, word 136), (.rcx, .reg .r12), (.r8, word 136),
      (.rbx, loc 368), (.r15, .reg .r15)] := by
  rw [after_eq check_run42]; decide

theorem check_ok43 : CheckMiddle (after b43 checkS)
    [(.rdi, loc 24), (.rsi, word 176), (.rdx, .lit 64), (.rcx, word 224), (.r8, .lit 64),
      (.r14, loc 24), (.r12, word 224), (.r15, .reg .r15), (.rbx, .reg .rbx)] := by
  rw [after_eq check_run43]; decide

theorem check_ok44 : CheckMiddle (after b44 checkS)
    [(.rdi, loc 296), (.rsi, .reg .r15), (.rdx, .reg .r14), (.r12, .reg .r12), (.rbx, .reg .rbx)] := by
  rw [after_eq check_run44]; decide

theorem check_ok45 : CheckMiddle (after b45 checkS)
    [(.rdi, loc 144), (.rsi, .reg .rbx), (.rdx, loc 248), (.r14, loc 144), (.r12, .reg .r12)] := by
  rw [after_eq check_run45]; decide

theorem check_ok46 : CheckMiddle (after b46 checkS)
    [(.rdi, loc 24), (.rsi, word 56), (.rdx, .lit 64), (.rcx, .reg .r12), (.r8, .lit 64),
      (.rbx, loc 24), (.r14, .reg .r14)] := by
  rw [after_eq check_run46]; decide

theorem check_ok47 : CheckMiddle (after b47 checkS)
    [(.rdi, loc 320), (.rsi, .reg .r14), (.rdx, .reg .rbx)] := by
  rw [after_eq check_run47]; decide

theorem check_ok48 : MidOk F 8 slots (after b48 checkS) = true ∧
    (after b48 checkS).mem = [] ∧ (after b48 checkS).reg .rax = some
      (.bin .merge .W8 (.bin .xor .W64 (.bin .xor .W64 (word 320) (word 296)) (word 184))
        (.ite checkCond (.lit 1) (.lit 0))) := by
  rw [after_eq check_run48]; decide

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
