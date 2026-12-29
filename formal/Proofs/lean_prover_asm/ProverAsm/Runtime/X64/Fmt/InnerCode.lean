module

public import ProverAsm.Runtime.X64.Fmt.WriteCode
public import Bridge.ProverX64V3Clmul.Code.Runtime.FormatInner

/-!
# `alloc::fmt::format::format_inner`: its cuts

`format_inner(out, template, arguments)` (RDI, RSI, RDX) scans the template for the sum of its literals' lengths, takes
a buffer of twice that (none for `0`), makes an empty `String` on the frame, calls `core::fmt::write` on it, and moves
it to `out`. The proof needs only that the sum's double is not negative as a signed
number: the template is below `2 ^ 62` bytes.

The cuts of the scan: `cN` before a piece's first byte is loaded, `cB` after, `cO` at an argument's options, `cZ` at the
end. Then `cM` before `malloc`, `cA` after it, `cK` with no buffer, `cW` before `write`, `cC` after it.

Ghosts: 20 the scan's flag, 21 its pointer, 22 the sum or the capacity, 23 the piece's first byte, 24 the buffer, 25
`write`'s result, 26 to 28 the `String`'s words, 29 the template.
-/

namespace ProverAsm.Runtime.X64.Fmt.Inner

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.FormatInner

set_option Elab.async false

@[expose] public section

/-- The caller's registers on the frame, and `malloc`'s GOT slot. -/
def saves : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩, ⟨0, 48, 8, .var 12⟩,
    ⟨0, 40, 8, .var 1⟩, ⟨2, 0, 8, .label "malloc"⟩]

/-- The entry: region 1 the result, region 2 the template's first byte, region 3 `malloc`'s GOT slot. -/
def cE : Cut2 := Cut2.entry 80 [(5, 24), (4, 1)] [(gotLabel "malloc", 8)] [⟨3, 0, 8, .label "malloc"⟩] 0 [2, 3]

/-- A cut after the entry, at `i`: a call returns to `ret`; the regions `rs` besides the frame, the result and the GOT
slot; the registers `regs` besides the frame's, the arguments, the template and the result; the words `ws`. -/
def mid (i ret : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := (17, 88) :: (5, 24) :: (18, 8) :: rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.r14, .var 3), (.r15, .var 29), (.rbx, .ptr 1 0), (.r13, .var 13)] ++
    regs
  words := saves ++ ws
  labels := [(gotLabel "malloc", 2)]
  dirty := [(0, 0, 80)]
  ret := ret
  ro := 2 :: (List.range rs.length).map (3 + ·)

/-- Before a piece's first byte is loaded. -/
def cN : Cut2 := mid 29 0 [(21, 1)] [(.rax, .var 20), (.rcx, .ptr 3 0), (.r12, .var 22)] []
/-- After a piece's first byte is loaded. -/
def cB : Cut2 := mid 33 0 [] [(.rax, .var 20), (.rcx, .var 21), (.r12, .var 22), (.rdx, .var 23)] []
/-- At an argument's options. -/
def cO : Cut2 := mid 45 0 [] [(.rax, .var 20), (.rcx, .var 21), (.r12, .var 22), (.rdx, .var 23)] []
/-- At the scan's end. -/
def cZ : Cut2 := mid 68 123 [] [(.rax, .var 20), (.rcx, .var 21), (.r12, .var 22)] []
/-- Before `malloc`. -/
def cM : Cut2 := mid 78 83 [] [(.r12, .var 22)] []
/-- After `malloc`. -/
def cA : Cut2 := mid 83 88 [] [(.rax, .var 24), (.r12, .var 22)] []
/-- With no buffer. -/
def cK : Cut2 := mid 88 0 [] [] []
/-- Before `write`. -/
def cW : Cut2 := mid 91 100 [] [(.rax, .var 24), (.r12, .var 22)] []
/-- After `write`. -/
def cC : Cut2 :=
  mid 100 0 [] [(.rax, .var 25)] [⟨0, 8, 8, .var 26⟩, ⟨0, 16, 8, .var 27⟩, ⟨0, 24, 8, .var 28⟩]

/-! ## Values that depend on one ghost -/

/-- A value of the ghost `j` alone. -/
def only (j : Nat) : Sym → Bool
  | .lit _ => true
  | .var i => i == j
  | .bin _ _ a b => only j a && only j b
  | .un _ _ a => only j a
  | _ => false

/-- Such a value, the ghost at `v`. -/
def ev (v : BitVec 64) : Sym → BitVec 64
  | .lit n => BitVec.ofNat 64 n
  | .var _ => v
  | .bin op w a b => op.apply w (ev v a) (ev v b)
  | .un op w a => op.apply w (ev v a)
  | _ => 0

/-- The ghost `i` plus values of the ghost `j` alone that sum to `n` where the ghost is `v`: `n`. -/
def sumOf (i j : Nat) (v : BitVec 64) : Sym → Option (BitVec 64)
  | .var k => if k = i then some 0 else none
  | .bin .add .W64 a b =>
    if only j a then (sumOf i j v b).map (· + ev v a) else if only j b then (sumOf i j v a).map (· + ev v b) else none
  | _ => none

end

end ProverAsm.Runtime.X64.Fmt.Inner
