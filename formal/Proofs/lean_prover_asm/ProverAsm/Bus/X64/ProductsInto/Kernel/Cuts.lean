module

public import Elf.X64.Sym.Cfg.Got

/-!
# `vertical::products_into`'s closure: its cuts

The closure (`ProverX64V3Clmul.Bus.ProductsIntoClosure0.code`, 451 instructions, straight-line)
computes `(a·b)·(c·d)` on two `F192x4` halves in three products of `E` elements, each six carry-less
products (`vpclmulqdq`) in Karatsuba's network, then the reduction of each 128-bit coefficient by
the nibble table `.LCPI311_0` (`vpshufb`). One walk of the whole body builds terms that hold each
product's terms hundreds of times over (the reduction reads the high word in every table byte's
choice), so the body is cut where the values are few:

- `entry` (directive 0): the frame (region 0, 392 bytes below the return address: the 264-byte
  frame and the 128-byte red zone below it), the result at RDI (region 1), the operands at RSI,
  RDX, RCX, R8 (regions 2 to 5, read-only), the table (region 6, a label region);
- `q1` (82), `q2` (233), `q3` (375): a product's six unreduced coefficients (12 vectors, in vector
  registers and the frame), ghosts `68` on;
- `p1` (155): `a·b` reduced, 6 vectors in the frame, ghosts `20` on;
- `p2` (301): `a·b` and `c·d` reduced, `c·d` ghosts `44` on.

A cut's ghost lanes are given at its edge by the leaf's own values (`σOf`).
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The table's two words, `reduceNibbles` as little-endian words. -/
def tab0 : Nat := 7815787534036572928
def tab1 : Nat := 14112292170975327407

/-- The table's words, twice. -/
def tabW : List Write :=
  [⟨6, 0, 8, .lit tab0⟩, ⟨6, 8, 8, .lit tab1⟩, ⟨6, 16, 8, .lit tab0⟩, ⟨6, 24, 8, .lit tab1⟩]

/-- The six buffers' and the table's alignment. -/
def alignK : List (Sym × Nat) :=
  [alignFact 1 32, alignFact 2 32, alignFact 3 32, alignFact 4 32, alignFact 5 32, alignFact 6 32]

/-- The entry: the frame, the five buffers, the table. -/
def entry : Cut2 :=
  { Cut2.entry 392 [(Reg64.rdi.idx, 192), (Reg64.rsi.idx, 192), (Reg64.rdx.idx, 192),
      (Reg64.rcx.idx, 192), (Reg64.r8.idx, 192)] [(".LCPI311_0", 32)] tabW 0 [2, 3, 4, 5, 6] with
    bounds := alignK }

/-- A vector register whose four lanes are ghosts `g` to `g + 3`. -/
def vg (r : RegMm) (g : Nat) : RegMm × List Sym := (r, (List.range 4).map fun j => .var (g + j))

/-- A vector in the frame at `off` whose four lanes are ghosts `g` to `g + 3`. -/
def wg (off g : Nat) : List Write := (List.range 4).map fun j => ⟨0, off + 8 * j, 8, .var (g + j)⟩

/-- A cut of the body: RSP 264 below the entry's, the callee-saved registers, the result's and the
last two operands' pointers, the vectors `vr` and `ws`. -/
def mk (i : Nat) (vr : List (RegMm × Nat)) (ws : List (Nat × Nat)) : Cut2 where
  i := i
  rs := entry.rs
  regs := [(.rsp, .ptr 0 128), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13),
    (.r14, .var 14), (.r15, .var 15), (.rdi, .ptr 1 0), (.rcx, .ptr 4 0), (.r8, .ptr 5 0)]
  vregs := vr.map fun p => vg p.1 p.2
  words := ⟨0, 392, 8, .var 16⟩ :: tabW ++ ws.flatMap fun p => wg p.1 p.2
  bounds := alignK
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, 392)]

/-- `a·b`'s unreduced coefficients. -/
def q1 : Cut2 :=
  mk 82 [(.mm11, 68), (.mm8, 72), (.mm0, 76), (.mm12, 80), (.mm10, 84), (.mm9, 88)]
    [(128, 92), (256, 96), (288, 100), (64, 104), (0, 108), (32, 112)]

/-- `a·b` reduced. -/
def abW : List (Nat × Nat) := [(128, 20), (96, 24), (224, 28), (288, 32), (256, 36), (64, 40)]

def p1 : Cut2 := mk 155 [] abW

/-- `c·d`'s unreduced coefficients, `a·b` reduced. -/
def q2 : Cut2 :=
  mk 233 [(.mm15, 68), (.mm14, 72), (.mm0, 76), (.mm1, 80), (.mm12, 84), (.mm2, 88)]
    ([(192, 92), (0, 96), (320, 100), (32, 104), (160, 108), (352, 112)] ++ abW)

/-- `a·b` and `c·d` reduced. -/
def p2 : Cut2 :=
  mk 301 [(.mm8, 44), (.mm11, 48), (.mm15, 52), (.mm13, 56), (.mm12, 60)] ((160, 64) :: abW)

/-- `(a·b)·(c·d)`'s unreduced coefficients. -/
def q3 : Cut2 :=
  mk 375 [(.mm11, 68), (.mm15, 72), (.mm7, 76), (.mm5, 80), (.mm14, 84), (.mm1, 88)]
    [(192, 92), (0, 96), (32, 100), (128, 104), (224, 108), (96, 112)]

/-- The lanes the leaf `S` gives `B`'s ghost lanes: its vector registers' and its frame words'. -/
def σOf (S : SState) (B : Cut2) : List (Nat × Sym) :=
  (B.vregs.flatMap fun p => (p.2.zipIdx.filterMap fun q => match q.1 with
      | .var g => some (g, vlaneAt ((S.vreg p.1).getD []) q.2)
      | _ => none)) ++
  (B.words.filterMap fun w => match w.r, w.v with
      | 0, .var g => if 20 ≤ g then
          (match findWrite 0 w.off (S.mem ++ S.known) with
            | some (v, 0) => some (g, v)
            | _ => none) else none
      | _, _ => none)

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
