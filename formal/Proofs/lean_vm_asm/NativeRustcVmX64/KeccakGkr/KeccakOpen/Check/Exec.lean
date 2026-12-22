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
    (.bin .xor .W64 (.bin .xor .W64 (word 336) (word 312)) (word 176))
    (.bin .or .W64
      (.bin .xor .W64 (.bin .xor .W64 (word 328) (word 304)) (.reg .r13))
      (.bin .xor .W64 (.bin .xor .W64 (word 320) (word 296)) (.reg .rbp)))) (.lit 0)

abbrev CheckWrites (lo : Nat) (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ lo

abbrev CheckRegs (S : SState) (rs : List (Reg64 × Sym)) : Prop := ∀ p ∈ rs, S.reg p.1 = some p.2

abbrev CheckMiddle (S : SState) (rs : List (Reg64 × Sym)) : Prop :=
  MidOk F 0 slots S = true ∧ CheckWrites 8 S ∧ CheckRegs S ((.rbp, .reg .rbp) :: (.r13, .reg .r13) :: rs)

end

sym_block check_run37 := exec b37 claimS
sym_block check_run38 := exec b38 checkS
sym_block check_run39 := exec b39 checkS
sym_block check_run40 := exec b40 checkS
sym_block check_run41 := exec b41 checkS
sym_block check_run42 := exec b42 checkS
sym_block check_run43 := exec b43 checkS
sym_block check_run44 := exec b44 checkS
sym_block check_run45 := exec b45 checkS
sym_block check_run46 := exec b46 checkS

public section

theorem check_ok37 : CheckMiddle (after b37 claimS)
    [(.rdi, loc 144), (.rsi, .ite muLt (.load 1 24 8) (.lit 0)),
      (.rdx, .ite muLt (.bin .add .W64 (.lit 32) (word 128)) (.lit 8)),
      (.rcx, .ite muLt (.load 1 24 8) (.lit 0)), (.r8, word 224), (.r9, .lit 4),
      (.rbx, loc 144), (.r12, word 224), (.r15, .reg .r15)] := by
  rw [after_eq check_run37]; native_decide

theorem check_ok38 : CheckMiddle (after b38 checkS)
    [(.rdi, loc 16), (.rsi, word 88), (.rdx, word 96), (.rcx, .reg .r15), (.r8, word 96),
      (.r14, loc 16), (.rbx, .reg .rbx), (.r12, .reg .r12)] := by
  rw [after_eq check_run38]; native_decide

theorem check_ok39 : CheckMiddle (after b39 checkS)
    [(.rdi, loc 344), (.rsi, .reg .rbx), (.rdx, .reg .r14), (.r15, loc 344), (.r12, .reg .r12)] := by
  rw [after_eq check_run39]; native_decide

theorem check_ok40 : CheckMiddle (after b40 checkS)
    [(.rdi, loc 368), (.rsi, word 240), (.rdx, word 136), (.rcx, .reg .r12), (.r8, word 136),
      (.rbx, loc 368), (.r15, .reg .r15)] := by
  rw [after_eq check_run40]; native_decide

theorem check_ok41 : CheckMiddle (after b41 checkS)
    [(.rdi, loc 16), (.rsi, word 168), (.rdx, .lit 64), (.rcx, word 216), (.r8, .lit 64),
      (.r14, loc 16), (.r12, word 216), (.r15, .reg .r15), (.rbx, .reg .rbx)] := by
  rw [after_eq check_run41]; native_decide

theorem check_ok42 : CheckMiddle (after b42 checkS)
    [(.rdi, loc 296), (.rsi, .reg .r15), (.rdx, .reg .r14), (.r12, .reg .r12), (.rbx, .reg .rbx)] := by
  rw [after_eq check_run42]; native_decide

theorem check_ok43 : CheckMiddle (after b43 checkS)
    [(.rdi, loc 144), (.rsi, .reg .rbx), (.rdx, loc 248), (.r14, loc 144), (.r12, .reg .r12)] := by
  rw [after_eq check_run43]; native_decide

theorem check_ok44 : CheckMiddle (after b44 checkS)
    [(.rdi, loc 16), (.rsi, word 48), (.rdx, .lit 64), (.rcx, .reg .r12), (.r8, .lit 64),
      (.rbx, loc 16), (.r14, .reg .r14)] := by
  rw [after_eq check_run44]; native_decide

theorem check_ok45 : CheckMiddle (after b45 checkS)
    [(.rdi, loc 320), (.rsi, .reg .r14), (.rdx, .reg .rbx)] := by
  rw [after_eq check_run45]; native_decide

theorem check_ok46 : MidOk F 8 slots (after b46 checkS) = true ∧
    (after b46 checkS).mem = [] ∧ (after b46 checkS).reg .rax = some
      (.bin .merge .W8 (.bin .xor .W64 (.bin .xor .W64 (word 320) (word 296)) (.reg .rbp))
        (.ite checkCond (.lit 1) (.lit 0))) := by
  rw [after_eq check_run46]; native_decide

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
