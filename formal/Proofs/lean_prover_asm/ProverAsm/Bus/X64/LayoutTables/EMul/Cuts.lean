module

public import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.Cfg.At2
public import Bridge.ProverX64V3Clmul.Code.Verifier.MulMul
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.MulMul

/-!
# `<verifier::field::E as Mul>::mul`'s cuts

`mul(out, x, y)` of the pinned assembly (`ProverX64V3Clmul.Verifier.MulMul.code`, 118 directives):
the six pushes, 72 bytes of locals and the callees' return slot (the frame, 128 bytes below the
return address), `out` spilled at `64(%rsp)` (the frame's offset 72); the limbs of `x` and `y`
loaded into the callee-saved registers; Karatsuba's six carry-less products by
`verifier::field::clmul` (`a0·b0`, `a1·b1`, `a2·b2`, `(a0+a1)(b0+b1)`, `(a0+a2)(b0+b2)`,
`(a1+a2)(b1+b2)`), each pair of words spilled or kept; then the three reductions, two in vector
lanes, stored at `out`.

Region 0 is the frame. The entry's regions 1 and 2 are `x` (RSI) and `y` (RDX), read-only, which
only the walk to the first call reads; `out` is region 1 of the last cut only (`c6`), new there, as
only the walk to the return writes it. They may overlap: none is apart from the others in the
contract.

The cuts are the six calls' returns, 18, 23, 28, 35, 42, 49 (`c1` to `c6`). Ghosts: 18 to 20 the
limbs of `x`, 21 to 23 those of `y`; 24 to 35 the products' low and high words, in the order above.
-/

namespace ProverAsm.Bus.X64.LayoutTables.EMul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [18, 23, 28, 35, 42, 49]

/-- The entry: the frame, `x` and `y` read-only; the first product returns to 18. -/
def entry : Cut2 := Cut2.entry 128 [(4, 24), (3, 24)] [] [] 18 [1, 2]

/-- The return address and the pushed callee-saved registers, in the frame. -/
def pushW : List Write :=
  [⟨0, 128, 8, .var 16⟩, ⟨0, 120, 8, .var 7⟩, ⟨0, 112, 8, .var 15⟩, ⟨0, 104, 8, .var 14⟩,
    ⟨0, 96, 8, .var 13⟩, ⟨0, 88, 8, .var 12⟩, ⟨0, 80, 8, .var 1⟩]

/-- `out`, spilled. -/
def outW : Write := ⟨0, 72, 8, .var 5⟩

/-- The limbs, in the callee-saved registers: `x`'s in RBP, R14, R15, `y`'s in RBX, R12, R13. -/
def limbR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 19), (.r15, .var 20), (.rbx, .var 21), (.r12, .var 22),
    (.r13, .var 23)]

/-- After `a0·b0`: RAX and RDX its words (ghosts 24, 25). -/
def c1 : Cut2 where
  i := 18
  rs := [(17, 136)]
  regs := limbR ++ [(.rax, .var 24), (.rdx, .var 25)]
  words := pushW ++ [outW]
  dirty := [(0, 0, 128)]
  ret := 23

/-- The products' spills: `a0·b0` at `40(%rsp)` and `24(%rsp)`, the frame's 48 and 32. -/
def spill1 : List Write := [⟨0, 48, 8, .var 24⟩, ⟨0, 32, 8, .var 25⟩]

/-- After `a1·b1` (ghosts 26, 27). -/
def c2 : Cut2 where
  i := 23
  rs := [(17, 136)]
  regs := limbR ++ [(.rax, .var 26), (.rdx, .var 27)]
  words := pushW ++ [outW] ++ spill1
  dirty := [(0, 0, 128)]
  ret := 28

/-- `a1·b1` at `16(%rsp)` and `32(%rsp)`. -/
def spill2 : List Write := spill1 ++ [⟨0, 24, 8, .var 26⟩, ⟨0, 40, 8, .var 27⟩]

/-- After `a2·b2` (ghosts 28, 29). -/
def c3 : Cut2 where
  i := 28
  rs := [(17, 136)]
  regs := limbR ++ [(.rax, .var 28), (.rdx, .var 29)]
  words := pushW ++ [outW] ++ spill2
  dirty := [(0, 0, 128)]
  ret := 35

/-- `a2·b2` at `8(%rsp)` and `0(%rsp)`. -/
def spill3 : List Write := spill2 ++ [⟨0, 16, 8, .var 28⟩, ⟨0, 8, 8, .var 29⟩]

/-- After `(a0+a1)(b0+b1)` (ghosts 30, 31). -/
def c4 : Cut2 where
  i := 35
  rs := [(17, 136)]
  regs := limbR ++ [(.rax, .var 30), (.rdx, .var 31)]
  words := pushW ++ [outW] ++ spill3
  dirty := [(0, 0, 128)]
  ret := 42

/-- `(a0+a1)(b0+b1)` at `48(%rsp)` and `56(%rsp)`. -/
def spill4 : List Write := spill3 ++ [⟨0, 56, 8, .var 30⟩, ⟨0, 64, 8, .var 31⟩]

/-- After `(a0+a2)(b0+b2)` (ghosts 32, 33); RBP and RBX, the sums, no longer needed. -/
def c5 : Cut2 where
  i := 42
  rs := [(17, 136)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 19), (.r15, .var 20), (.r12, .var 22), (.r13, .var 23),
    (.rax, .var 32), (.rdx, .var 33)]
  words := pushW ++ [outW] ++ spill4
  dirty := [(0, 0, 128)]
  ret := 49

/-- After `(a1+a2)(b1+b2)` (ghosts 34, 35), `(a0+a2)(b0+b2)` in RBX and RBP: `out` is region 1. -/
def c6 : Cut2 where
  i := 49
  rs := [(17, 136), (5, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 32), (.rbp, .var 33), (.rax, .var 34), (.rdx, .var 35)]
  words := pushW ++ [⟨0, 72, 8, .ptr 1 0⟩] ++ spill4
  dirty := [(0, 0, 128), (1, 0, 24)]

end

end ProverAsm.Bus.X64.LayoutTables.EMul
