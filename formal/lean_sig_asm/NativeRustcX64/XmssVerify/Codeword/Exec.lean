module

public import NativeRustcX64.XmssVerify.Codeword.Checks
public import NativeRustcX64.XmssVerify.Codeword.Digits
meta import NativeRustcX64.Code.Xmss.XmssVerify.Part0
meta import NativeRustcX64.XmssVerify.Frame

/-!
# The codeword's blocks, run by the symbolic executor

Each block runs in the frame (`Run.frameState`), and the kernel checks the executor's result once:
`b11` then `b12` (`headOk`: the branch to `b51` on `cwCond` of the digest's words, RDX and RSI those
words, RAX `0`, RDI the frame's byte `1681`, no write); turn `j < 32` of the loop `b13` from RAX
`4 j`, RDI the frame's byte `1681 + 2 j` (`loopOk`: the digits `2 j`, `2 j + 1` stored at `1680 + 2 j`
as `byteS`, no other write below `1744`, back to the loop's head but after the last turn); `b14`
(`b14Ok`: RDX `0`, R15 hasher B, RBX `memset`, R12 `memcpy`, R13 at `128`, the jump to `b17`).
-/

namespace NativeRustcX64.XmssVerifyProof.Codeword

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

@[expose] public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- `b11` then `b12`, from the frame: the test, then the loop's start. -/
def headOk : Bool :=
  match exec b11 (Run.frameState []) with
  | some (S, x) =>
    x == .cond (cwCond (.load 0 1776 8) (.load 0 1784 8)) label_28 &&
      S.reg .rsp == some (.ptr 0 0) && Run.frameWrites S &&
      match exec b12 S with
      | some (S', x') =>
        x' == .fall && S'.mem == [] && S'.reg .rsp == some (.ptr 0 0) &&
          S'.reg .rdx == some (.load 0 1776 8) && S'.reg .rsi == some (.load 0 1784 8) &&
          S'.reg .rax == some (.lit 0) && S'.reg .rdi == some (.ptr 0 ((1681 : Nat) : Int)) &&
          S'.reg .r13 == some (.reg .r13) && S'.reg .rbp == some (.reg .rbp)
      | none => false
  | none => false

theorem headOk_eq : headOk = true := by decide +kernel

/-- Turn `j`'s start: RAX `4 j`, RDI the frame's byte `1681 + 2 j`. -/
def loopInit (j : Nat) : SState :=
  Run.frameState [(.rax, .lit (4 * j)), (.rdi, .ptr 0 ((1681 + 2 * j : Nat) : Int))]

/-- Turn `j` as the executor runs it: back to the loop's head unless last, RAX and RDI on, RDX,
RSI, R13, RBP and RSP kept, the two digits written and nothing else below `1744`. -/
def loopOk (j : Nat) : Bool :=
  match exec b13 (loopInit j) with
  | some (S, x) =>
    x == .cond (.lit (j + 1 != 32)) label_4 && S.reg .rax == some (.lit (4 * j + 4)) &&
      S.reg .rdi == some (.ptr 0 ((1683 + 2 * j : Nat) : Int)) &&
      S.reg .rdx == some (.reg .rdx) && S.reg .rsi == some (.reg .rsi) &&
      S.reg .r13 == some (.reg .r13) && S.reg .rbp == some (.reg .rbp) &&
      S.reg .rsp == some (.ptr 0 0) && Run.frameWrites S &&
      covers S.mem 0 (1680 + 2 * j) 1 (byteS (4 * j)) &&
      covers S.mem 0 (1681 + 2 * j) 1 (byteS (4 * j + 2)) &&
      Run.noWriteIn S 0 (1680 + 2 * j) && Run.noWriteIn S 1744 3032
  | none => false

theorem loopOk_all : ∀ j < 32, loopOk j = true := by decide +kernel

/-- `b14`, from the frame: the chains' registers, R13 at `128`, the jump to `b17`. -/
def b14Ok : Bool :=
  match exec b14 (Run.frameState []) with
  | some (S, x) =>
    x == .jump label_6 && S.reg .rdx == some (.lit 0) && S.reg .r15 == some (.ptr 0 ((280 : Nat) : Int)) &&
      S.reg .rbx == some (.label "memset") && S.reg .r12 == some (.label "memcpy") &&
      S.reg .r13 == some (.reg .r13) && S.reg .rbp == some (.reg .rbp) &&
      S.reg .rsp == some (.ptr 0 0) && Run.frameWrites S && covers S.mem 0 128 8 (.reg .r13) &&
      Run.noWriteIn S 0 128 && Run.noWriteIn S 136 4640
  | none => false

theorem b14Ok_eq : b14Ok = true := by decide +kernel

end

end NativeRustcX64.XmssVerifyProof.Codeword
