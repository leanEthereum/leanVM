module

public import NativeRustcX64.XmssVerify.Codeword.Checks
public import NativeRustcX64.XmssVerify.Codeword.Digits
meta import NativeRustcX64.Code.Xmss.XmssVerify.Part0
meta import NativeRustcX64.XmssVerify.Frame

/-!
# The codeword's blocks, run by the symbolic executor

Each block runs in the frame (`Run.frameState`), and the kernel checks the executor's result once:
`b6` then `b7` (`headOk`: the branch to `b82` on `cwCond` of the digest's lanes at `360`, `368`
and `376`, no write; then the sum stored at `168`, RDX and RSI `0`); turn `j < 36` of the loop
`b8` from RSI `2 j`, RDX `4 j` (`loopOk`: the digits `2 j`, `2 j + 1` stored at `2032 + 2 j` as
`digS` of the digest's byte `j / 2`, no other write, back to the loop's head but after the last
turn); `b9` (`b9Ok`: RAX `0`, R12 the frame's byte `704`, R14 `memset`, RBP's word at `208`, the
jump to `b12`).
-/

namespace NativeRustcX64.XmssVerifyProof.Codeword

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

@[expose] public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- `b6`'s sum over the digest's lanes. -/
def sumS : Sym := cwSum (.load 0 360 8) (.load 0 368 8) (.load 0 376 4)

/-- `b6` then `b7`, from the frame: the test, then the sum stored and the loop's start. -/
def headOk : Bool :=
  match exec b6 (Run.frameState []) with
  | some (S, x) =>
    x == .cond (cwCond (.load 0 360 8) (.load 0 368 8) (.load 0 376 4)) label_25 &&
      S.mem == [] && S.reg .rsp == some (.ptr 0 0) &&
      match exec b7 S with
      | some (S', x') =>
        x' == .fall && S'.mem == [⟨0, 168, 4, .un .trunc .W32 sumS⟩] &&
          S'.reg .rsp == some (.ptr 0 0) && S'.reg .rdx == some (.lit 0) &&
          S'.reg .rsi == some (.lit 0) && S'.reg .rbp == some (.reg .rbp) &&
          S'.reg .r13 == some (.reg .r13) && S'.reg .r15 == some (.reg .r15)
      | none => false
  | none => false

theorem headOk_eq : headOk = true := by decide +kernel

/-- Turn `j`'s start: RSI `2 j`, RDX `4 j`. -/
def loopInit (j : Nat) : SState :=
  Run.frameState [(.rsi, .lit (2 * j)), (.rdx, .lit (4 * j))]

/-- Turn `j` as the executor runs it: back to the loop's head unless last, RSI and RDX on, RBP,
R13, R15 and RSP kept, the two digits written and nothing else. -/
def loopOk (j : Nat) : Bool :=
  match exec b8 (loopInit j) with
  | some (S, x) =>
    x == .cond (.lit (j + 1 != 36)) label_4 && S.reg .rsi == some (.lit (2 * j + 2)) &&
      S.reg .rdx == some (.lit (4 * j + 4)) && S.reg .rbp == some (.reg .rbp) &&
      S.reg .r13 == some (.reg .r13) && S.reg .r15 == some (.reg .r15) &&
      S.reg .rsp == some (.ptr 0 0) && Run.frameWrites S &&
      covers S.mem 0 (2032 + 2 * j) 1 (digS (360 + j / 2) (6 - 4 * (j % 2))) &&
      covers S.mem 0 (2033 + 2 * j) 1 (digS (360 + j / 2) (4 - 4 * (j % 2))) &&
      Run.noWriteIn S 0 (2032 + 2 * j) && Run.noWriteIn S (2034 + 2 * j) (3606 - 2 * j)
  | none => false

theorem loopOk_all : ∀ j < 36, loopOk j = true := by decide +kernel

/-- `b9`, from the frame: the chains' registers, RBP's word at `208`, the jump to `b12`. -/
def b9Ok : Bool :=
  match exec b9 (Run.frameState []) with
  | some (S, x) =>
    x == .jump label_7 && S.reg .rax == some (.lit 0) &&
      S.reg .r12 == some (.ptr 0 ((704 : Nat) : Int)) && S.reg .r14 == some (.label "memset") &&
      S.reg .r13 == some (.reg .r13) && S.reg .r15 == some (.reg .r15) &&
      S.reg .rsp == some (.ptr 0 0) && Run.frameWrites S && covers S.mem 0 208 8 (.reg .rbp) &&
      Run.noWriteIn S 0 208 && Run.noWriteIn S 216 5424
  | none => false

theorem b9Ok_eq : b9Ok = true := by decide +kernel

end

end NativeRustcX64.XmssVerifyProof.Codeword
