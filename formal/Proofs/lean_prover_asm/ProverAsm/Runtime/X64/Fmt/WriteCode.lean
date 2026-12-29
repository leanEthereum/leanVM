module

public import ProverAsm.Runtime.X64.Fmt.Disp
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite

/-!
# `core::fmt::write`: its cuts

`write(writer, table, template, arguments)` (RDI, RSI, RDX, RCX) runs through the template's pieces: a length below 128
and that many bytes, which `write_str` writes; `0xc0`, the next argument with no options, whose `Display::fmt` gets a
`Formatter` on the frame; `0`, the end. The other forms, `0x80` (a long literal) and an argument with options, are not
in a covered template (`FmtPiece`).

The cuts: `cT` before a piece's first byte is loaded, `cL` after, `cW` after a literal's `write_str`, `cG` before an
argument's call, `cR` after it, `cD` at the return of `Ok`.

Ghosts: 20 the piece's first byte, 21 the template's pointer, 22 the number of arguments written, 23 the table, 24 an
argument's offset or a literal's address, 25 an argument's address, 26 a literal's length, 30 a call's result.
-/

namespace ProverAsm.Runtime.X64.Fmt.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.FmtWrite

set_option Elab.async false

@[expose] public section

/-- `core::fmt::write`. -/
def writeSym : Label := "_RNvNtCskADBYZwJmSU_4core3fmt5write"

/-- The caller's registers on the frame. -/
def saves : List Write :=
  [⟨0, 112, 8, .var 16⟩, ⟨0, 104, 8, .var 7⟩, ⟨0, 96, 8, .var 15⟩, ⟨0, 88, 8, .var 14⟩, ⟨0, 80, 8, .var 13⟩,
    ⟨0, 72, 8, .var 12⟩, ⟨0, 64, 8, .var 1⟩]

/-- The entry: region 1 the template's first byte, region 2 the table. -/
def cE : Cut2 := Cut2.entry 112 [(3, 1), (4, 32)] [] [⟨2, 24, 8, .label writeStrLabel⟩] 0 [1, 2]

/-- A cut after the entry, at `i`: a call returns to `ret`; the regions `rs` besides the frame, with the aliases `al`;
the registers `regs` besides the frame's, the writer and the arguments; the words `ws`. -/
def mid (i ret : Nat) (rs : List (Nat × Nat)) (al : List (Sym × Nat × Int)) (regs : List (Reg64 × Sym))
    (ws : List Write) : Cut2 where
  i := i
  rs := (17, 120) :: rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.r14, .var 5), (.rbx, .var 2)] ++ regs
  words := saves ++ [⟨0, 56, 8, .var 22⟩, ⟨0, 48, 8, .var 23⟩, ⟨0, 16, 8, .label writeStrLabel⟩] ++ ws
  aliases := al
  dirty := [(0, 0, 112)]
  ret := ret
  ro := (List.range rs.length).map (· + 1)

/-- Before a piece's first byte is loaded. -/
def cT : Cut2 := mid 25 0 [(21, 1)] [] [(.r12, .ptr 1 0)] []

/-- After a piece's first byte is loaded. -/
def cL : Cut2 := mid 30 39 [] [] [(.rax, .var 20), (.r13, .var 21)] []

/-- After a literal's `write_str`. -/
def cW : Cut2 := mid 39 0 [] [] [(.rax, .var 30), (.r12, .var 24), (.r15, .var 26)] []

/-- Before an argument's call. -/
def cG : Cut2 := mid 113 120 [(25, 16)] [(.bin .add .W64 (.var 2) (.var 24), 1, 0)]
  [(.rax, .var 24), (.r12, .var 21), (.r15, .var 22)] [⟨0, 40, 8, .lit 1610612768⟩]

/-- After an argument's call. -/
def cR : Cut2 := mid 120 0 [] [] [(.rax, .var 30), (.r12, .var 21), (.r15, .var 22)] []

/-- The return of `Ok`. -/
def cD : Cut2 where
  i := 145
  rs := [(17, 120)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104)]
  words := saves
  dirty := [(0, 0, 112)]

/-- A piece's first byte, as loaded. -/
def byteS : Sym := .un (.zext .W8) .W32 (.load 1 0 1)

/-- An argument's offset. -/
def offS : Sym := .bin .shl .W64 (.var 22) (.lit 4)

def sE : List (Nat × Sym) := [(20, byteS), (21, .ptr 1 0), (22, .lit 0), (23, .ptr 2 0)]
def sT : List (Nat × Sym) := [(20, byteS), (21, .ptr 1 0)]
def sW : List (Nat × Sym) := [(24, .bin .add .W64 (.var 21) (.lit 1)), (26, .un (.zext .W8) .W32 (.var 20))]
def sWT : List (Nat × Sym) := [(21, .bin .add .W64 (.var 26) (.var 24))]
def sG : List (Nat × Sym) :=
  [(21, .bin .add .W64 (.var 21) (.lit 1)), (24, offS), (25, .bin .add .W64 (.var 2) offS)]
def sR : List (Nat × Sym) := [(22, .bin .add .W64 (.var 22) (.lit 1))]

end

end ProverAsm.Runtime.X64.Fmt.Write
