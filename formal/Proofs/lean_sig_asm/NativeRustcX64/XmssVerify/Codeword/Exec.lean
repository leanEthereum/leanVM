module

public import NativeRustcX64.XmssVerify.Codeword.Checks
public import NativeRustcX64.XmssVerify.Codeword.Digits
meta import Bridge.NativeRustcX64.Code.Xmss.XmssVerify.Part0
meta import Bridge.NativeRustcX64.Code.Xmss.XmssVerify.Part1
meta import NativeRustcX64.XmssVerify.Frame

/-!
# The codeword's blocks, run by the symbolic executor

Each block runs in the frame (`Run.frameState`), and the kernel checks the executor's result once:
`b6` (`b6Ok`: RSI and RDX `0`, no write); turn `j < 40` of the loop `b7` from RSI `2 j`, RDX
`4 j` (`loopOk`: the digits `2 j`, `2 j + 1` stored at `2736 + 2 j` as `digS` of the digest's byte
`j / 2` at `432`, no other write, back to the loop's head but after the last turn); `b8` then
`b9` (`sumOk`, the two run one after the other, `b9` from the state `b8` leaves).

`b8` adds the digits at `2736 ..` into R14 in a tree of sums (`sumLeaves`: its leaves are the 80
bytes), writes the sum at `632`, and branches to the failing return (`label_25`) unless it is
`160`. Its writes are the bytes it keeps as words, at `16 ..`, `224`, `256`, `264` and from `632` to `1104`.
`b9` copies the 80 digits, from those words, to `72 ..` (`covers` of the byte `2736 + i`,
zero-extended and truncated), sets RAX `0`, R13 the frame's byte `1336`, R12 `memcpy`, RBP
`memset`, and jumps to the chains' head (`label_7`).
-/

namespace NativeRustcX64.XmssVerifyProof.Codeword

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

@[expose] public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- The registers `S` leaves as they were. -/
def keeps (S : SState) (rs : List Reg64) : Bool := rs.all fun y ↦ S.reg y == some (.reg y)

/-- `b6`, from the frame: RSI and RDX `0`, no write. -/
def b6Ok : Bool :=
  match exec b6 (Run.frameState []) with
  | some (S, x) =>
    x == .fall && S.mem == [] && S.reg .rsi == some (.lit 0) && S.reg .rdx == some (.lit 0) &&
      S.reg .rsp == some (.ptr 0 0) &&
      keeps S [.rax, .rbx, .rcx, .rbp, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  | none => false

theorem b6Ok_eq : b6Ok = true := by decide +kernel

/-- Turn `j`'s start: RSI `2 j`, RDX `4 j`. -/
def loopInit (j : Nat) : SState :=
  Run.frameState [(.rsi, .lit (2 * j)), (.rdx, .lit (4 * j))]

/-- Turn `j` as the executor runs it: back to the loop's head unless last, RSI and RDX on, the
registers it does not use kept, the two digits written and nothing else. -/
def loopOk (j : Nat) : Bool :=
  match exec b7 (loopInit j) with
  | some (S, x) =>
    x == .cond (.lit (j + 1 != 40)) label_3 && S.reg .rsi == some (.lit (2 * j + 2)) &&
      S.reg .rdx == some (.lit (4 * j + 4)) && S.reg .rsp == some (.ptr 0 0) &&
      keeps S [.rbx, .rbp, .r12, .r13, .r14, .r15] && Run.frameWrites S &&
      covers S.mem 0 (2736 + 2 * j) 1 (digS (432 + j / 2) (6 - 4 * (j % 2))) &&
      covers S.mem 0 (2737 + 2 * j) 1 (digS (432 + j / 2) (4 - 4 * (j % 2))) &&
      Run.noWriteIn S 0 (2736 + 2 * j) && Run.noWriteIn S (2738 + 2 * j) (3862 - 2 * j)
  | none => false

theorem loopOk_all : ∀ j < 40, loopOk j = true := by decide +kernel

/-- `b8` then `b9`, from the frame: the sum `t` of the 80 bytes at `2736`, written at `632`, the
branch on it; then the digits copied to `72`, the chains' registers, the jump to the chains. -/
def sumOk : Bool :=
  match exec b8 (Run.frameState []) with
  | some (S, x) =>
    match S.reg .r14 with
    | some t =>
      (match sumLeaves t with
        | some ks => ks.isPerm (List.range' 2736 80)
        | none => false) &&
      x == .cond (.not (.cmp .eq .W64 t (.lit 160))) label_25 && S.reg .rsp == some (.ptr 0 0) &&
        Run.frameWrites S && covers S.mem 0 632 8 t &&
      match exec b9 S with
      | some (S', x') =>
        x' == .jump label_7 && S'.reg .rax == some (.lit 0) &&
          S'.reg .r13 == some (.ptr 0 1336) && S'.reg .r12 == some (.label "memcpy") &&
          S'.reg .rbp == some (.label "memset") && S'.reg .rsp == some (.ptr 0 0) &&
          keeps S' [.r15] && Run.frameWrites S' &&
          (List.range 80).all
            (fun i ↦ covers S'.mem 0 (72 + i) 1 (.un .trunc .W8 (zbS (2736 + i)))) &&
          covers S'.mem 0 632 8 t && Run.noWriteIn S' 0 16 && Run.noWriteIn S' 152 72 &&
          Run.noWriteIn S' 232 24 && Run.noWriteIn S' 272 360 && Run.noWriteIn S' 640 8 &&
          Run.noWriteIn S' 1104 5496
      | none => false
    | none => false
  | none => false

theorem sumOk_eq : sumOk = true := by decide +kernel

end

end NativeRustcX64.XmssVerifyProof.Codeword
