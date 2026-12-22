module

public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Field.F192Lanes
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Reduce
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure7Closure0FromIter

/-!
# `from_iter<F192>` of `prove_bytecode_share`: its cuts

`Vec<F192>::from_iter` of `v.as_chunks::<2>().0.iter().map(|h| interp(h[0], h[1], r))`
(`ProverX64V3Clmul.Bus.Closure7Closure0FromIter.code`): `n = (end - ptr) / 48` by a multiply-high (`mulx`) and a
shift; no pairs returns the empty `Vec`; else `malloc(24 n)` through the GOT, a null block ends at `handle_error`;
`r`'s Karatsuba operands in `xmm0`, `xmm1`, `xmm2`, the table `.LCPI385_0` in `xmm3`; then a loop over the pairs
(`.LClosure7Closure0FromIter_4`): `lo + r·(lo + hi)`, six carry-less products, the reduction by the table, the
output stored; the `Vec` `(n, p, n)` returned.

The frame (region 0) is the five pushes and the callee's return slot: 48 bytes below the return address, RSP at its
offset 8 in the body. Region 1 is the result's 24 bytes at RDI, region 2 the iterator's 24 at RSI (read-only),
region 3 `malloc`'s GOT slot, region 4 the table (both read-only label regions). After the call, region 5 is `r`
(read-only); in the loop, region 5 is the pair (48 bytes, read-only) and region 6 its output's slot (born).

Ghosts: 18, 19 the label regions' bases; 20 the pairs' start `ptr`; 21 `r`'s address; 22 `n`; 23 `24 n`;
25 the block; 27 `24 i` (RCX), 28 `n - i` (RDX), `i` the outputs done; 30, 31, 34 `r`'s limbs, 35 `r0 ^ r1`,
36 `r0 ^ r2`, 37 `r1 ^ r2`; 40 the pair's base, 41 the output's; 50, 51, 52 `lo`'s limbs; 60 to 65 the
product's unreduced coefficients.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverX64V3Clmul.Bus.Closure7Closure0FromIter (code)
open ProverAsm.Bus.X64.ProductsInto.Kernel (xo)

set_option Elab.async false

@[expose] public section

/-- The label regions: `malloc`'s GOT slot and the table. -/
def labs : List (Label × Nat) := [(gotLabel "malloc", 8), (".LCPI385_0", 16)]

/-- The label regions' words. -/
def labW : List Write := [⟨3, 0, 8, .label "malloc"⟩, ⟨4, 0, 8, .lit tab0⟩, ⟨4, 8, 8, .lit tab1⟩]

/-- The entry: the frame, the result (RDI, 24 bytes), the iterator (RSI, 24 bytes, read-only), the label
regions; `malloc` returns to directive 19. -/
def entry : Cut2 := Cut2.entry 48 [(5, 24), (4, 24)] labs labW 19 [2, 3, 4]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 13⟩,
    ⟨0, 16, 8, .var 12⟩, ⟨0, 8, 8, .var 1⟩]

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 56), (5, 24), (4, 24), (18, 8), (19, 16)]

/-- The label regions' places. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 3), (".LCPI385_0", 4)]

/-- After `malloc`: RAX its result (25), R12 `n` (22), R13 the pairs (20), R15 `24 n` (23), RBX the result, R14
the iterator. `handle_error` returns to 105. -/
def pm : Cut2 where
  i := 19
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 25), (.rbx, .ptr 1 0), (.r12, .var 22), (.r13, .var 20),
    (.r14, .ptr 2 0), (.r15, .var 23), (.rbp, .var 7)]
  words := pushW ++ labW
  dirty := [(0, 0, 48)]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 105

/-- The block in hand: RCX `r`'s address (region 5, base 21, read-only); the table aligned. -/
def rc : Cut2 where
  i := 22
  rs := rs0 ++ [(21, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 25), (.rbx, .ptr 1 0), (.r12, .var 22), (.r13, .var 20),
    (.rcx, .ptr 5 0), (.rbp, .var 7)]
  words := pushW ++ labW
  dirty := [(0, 0, 48)]
  labels := labsAt
  ro := [2, 3, 4, 5]
  bounds := [alignFact 4 16]

/-- The pair's address `ptr + 2 · 24 i`, as the code computes it. -/
def pairKey : Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 (.var 27) (.lit 2))

/-- The output's address `p + 24 i`, as the code computes it. -/
def outKey : Sym := .bin .add .W64 (.var 25) (.var 27)

/-- The registers of the loop: RBX the result, RAX the block, RCX `24 i`, RDX `n - i`, R12 `n`, R13 the pairs. -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rax, .var 25), (.rcx, .var 27), (.rdx, .var 28), (.r12, .var 22),
    (.r13, .var 20), (.rbp, .var 7)]

/-- `r`'s Karatsuba operands from its limbs `r0, r1, r2` (ghosts 30, 31, 34), and the table. -/
def loopV : List (RegMm × List Sym) :=
  [(.mm0, [.var 30, .var 31]), (.mm1, [.var 34, xo (.var 31) (.var 30)]),
    (.mm2, [xo (.var 34) (.var 30), xo (.var 34) (.var 31)]), (.mm3, tabV)]

/-- The loop's regions: the pair (read-only, base 40) and the output's slot (born, base 41). -/
def loopRs : List (Nat × Nat) := rs0 ++ [(40, 48), (41, 24)]

/-- The pair and the slot at their addresses. -/
def loopAl : List (Sym × Nat × Int) := [(pairKey, 5, 0), (outKey, 6, 0)]

/-- The loop's head. -/
def hd : Cut2 where
  i := 35
  rs := loopRs
  regs := loopRegs
  vregs := loopV
  words := pushW ++ labW
  dirty := [(0, 0, 48)]
  born := [6]
  labels := labsAt
  ro := [2, 3, 4, 5]
  aliases := loopAl

/-- Before the reduction: `lo`'s limbs (XMM4 50, 51, RSI 52), the unreduced coefficients `c0` (XMM8, 60, 61),
`c1` (XMM5, 62, 63), `c2` (XMM6, 64, 65). -/
def rq : Cut2 where
  i := 58
  rs := loopRs
  regs := loopRegs ++ [(.rsi, .var 52)]
  vregs := loopV ++ [(.mm4, [.var 50, .var 51]), (.mm8, [.var 60, .var 61]), (.mm5, [.var 62, .var 63]),
    (.mm6, [.var 64, .var 65])]
  words := pushW ++ labW
  dirty := [(0, 0, 48)]
  born := [6]
  labels := labsAt
  ro := [2, 3, 4, 5]
  aliases := loopAl

/-- The cuts' directives. -/
def cuts : List Nat := [19, 22, 35, 58]

/-- The jump table, `jumpTable code` written out. -/
def jt : List (Nat × Nat) := [(12, 88), (20, 101), (86, 34), (87, 91)]

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
