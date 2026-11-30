module

public import Kraken.X64.Syntax
public import X86.Infix

/-!
# A perturbed `New_call_40`, for the robustness test

`New_call_40` (`g_powers`' pool task) as another compilation of the same Rust could give it: other registers (`i` in
R13, `e` in R12, `i + 1` in RBX), `add` for `lea`, the compare's operands swapped, and the slot reached through a
pointer `p = base + 8 i` kept in RBP and stepped by 8 (strength reduction) instead of an indexed store. Same frame,
same callee.
-/

namespace X86.Auto.GPowVarCode

@[expose] public section

def code : List Directive := [
  @Kraken.Directive.label Instr ConstExpr "gpow_var",  -- 0: gpow_var:
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.cmp Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg
    Width.W64 (Reg.low Reg64.rdx Width.W64))))),  -- 1: cmpq %rdx, %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nc
    ".LGPowVar_4")),  -- 2: jae .LGPowVar_4
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64
    (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64))))),  -- 3: pushq %rbp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64
    (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64))))),  -- 4: pushq %r13
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64
    (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64))))),  -- 5: pushq %r12
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64
    (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- 6: pushq %rbx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64
    (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- 7: pushq %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg
    Width.W64 (Reg.low Reg64.rdx Width.W64))))),  -- 8: movq %rdx, %r12
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg
    Width.W64 (Reg.low Reg64.rsi Width.W64))))),  -- 9: movq %rsi, %r13
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem
    Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rdi)) (@Option.none AddrIndex)
    (ConstExpr.int64 (0 : Int64))))))),  -- 10: movq (%rdi), %rbp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low
    Reg64.rbp Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rbp)) (@Option.some AddrIndex
    (AddrIndex.mk Reg64.rsi Width.W64)) (ConstExpr.int64 (0 : Int64))))),  -- 11: leaq (%rbp,%rsi,8), %rbp
  @Kraken.Directive.label Instr ConstExpr ".LGPowVar_2",  -- 12: .LGPowVar_2:
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg
    Width.W64 (Reg.low Reg64.r13 Width.W64))))),  -- 13: movq %r13, %rbx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.add Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (1 :
    Int64))))),  -- 14: addq $1, %rbx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32
    (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdi Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg
    Width.W32 (Reg.low Reg64.r13 Width.W32))))),  -- 15: movl %r13d, %edi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64
    (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvNtCsbGroKH0PH6o_3isa7program5g_pow")
    ConstExpr.after_current_instruction)))),  -- 16: callq g_pow
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64
    (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rbp)) (@Option.none
    AddrIndex) (ConstExpr.int64 (0 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low
    Reg64.rax Width.W64))))),  -- 17: movq %rax, (%rbp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.add Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (8 :
    Int64))))),  -- 18: addq $8, %rbp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg
    Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- 19: movq %rbx, %r13
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.cmp Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg
    Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- 20: cmpq %rbx, %r12
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz
    ".LGPowVar_2")),  -- 21: jne .LGPowVar_2
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.add Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsp Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (8 :
    Int64))))),  -- 22: addq $8, %rsp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.pop Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64)))),  -- 23: popq %rbx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.pop Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64)))),  -- 24: popq %r12
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.pop Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64)))),  -- 25: popq %r13
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.pop Width.W64
    (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64)))),  -- 26: popq %rbp
  @Kraken.Directive.label Instr ConstExpr ".LGPowVar_4",  -- 27: .LGPowVar_4:
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.ret Width.W64))  -- 28: retq
]

def jumps : List (Nat × Nat) := [(2, 27), (21, 12)]

end

end X86.Auto.GPowVarCode
