module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Cuts
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Norm
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.ProductsIntoClosure0
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.ProductsInto.Kernel.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.ProductsIntoClosure0

/-!
# `vertical::products_into`'s closure: the walks and their edges

Each product in two walks: its carry-less products (`wE` for `a·b`, `wP1` for `c·d`, `wP2` for
`(a·b)·(c·d)`), then its coefficients' reduction (`wQ1`, `wQ2`, `wQ3`, the last to the return with
the result stored). Each edge's ghosts are the leaf's lanes (`σOf`); each reduced lane is `redS` of
its unreduced words (`redP1`, `redP2`, `redOut`, the result's word `k` at byte `8 k`).
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.ProductsIntoClosure0 (code)

@[expose] public section

/-- The word a leaf `S` has at byte `8 k` of region `r`. -/
def wordIn (S : SState) (r k : Nat) : Option Sym :=
  match findWrite r (8 * k) (S.mem ++ S.known) with
  | some (v, 0) => some v
  | _ => none

/-- `a·b`'s reductions: `p1`'s ghosts from `q1`'s. -/
def redsP1 : List (Nat × Nat × List Sym × Nat) :=
  redsOf 20 92 68 ++ redsOf 24 96 72 ++ redsOf 28 100 104 ++ redsOf 32 108 80 ++ redsOf 36 112 84 ++
    redsOf 40 76 88

/-- `c·d`'s reductions: `p2`'s ghosts from `q2`'s. -/
def redsP2 : List (Nat × Nat × List Sym × Nat) :=
  redsOf 44 92 68 ++ redsOf 48 96 100 ++ redsOf 52 104 108 ++ redsOf 56 72 76 ++ redsOf 64 112 80 ++
    redsOf 60 84 88

/-- The result's reductions: its words from `q3`'s ghosts. -/
def redsOut : List (Nat × Nat × List Sym × Nat) :=
  redsOf 0 92 68 ++ redsOf 4 96 72 ++ redsOf 8 100 104 ++ redsOf 12 108 76 ++ redsOf 16 112 80 ++
    redsOf 20 84 88

/-- `a·b`'s ghosts, limb `m` of half `h`. -/
def abG (h m : Nat) : Nat := 20 + 4 * (3 * h + m)

/-- `c·d`'s ghosts, limb `m` of half `h`. -/
def cdG (h m : Nat) : Nat := [44, 48, 52, 56, 64, 60].getD (3 * h + m) 0

/-- Limb `m` of lane `i` of half `h` of the operand at region `r`. -/
def ld (r h i m : Nat) : Sym := .load r (96 * h + 32 * m + 8 * i) 8

/-- The unreduced vectors: ghosts from, coefficient, half, odd lanes. -/
def vecsQ1 : List (Nat × Nat × Nat × Bool) :=
  [(68, 0, 0, true), (72, 1, 0, true), (76, 2, 1, false), (80, 0, 1, true), (84, 1, 1, true),
    (88, 2, 1, true), (92, 0, 0, false), (96, 1, 0, false), (100, 2, 0, false), (104, 2, 0, true),
    (108, 0, 1, false), (112, 1, 1, false)]

def vecsQ2 : List (Nat × Nat × Nat × Bool) :=
  [(68, 0, 0, true), (72, 0, 1, false), (76, 0, 1, true), (80, 1, 1, true), (84, 2, 1, false),
    (88, 2, 1, true), (92, 0, 0, false), (96, 1, 0, false), (100, 1, 0, true), (104, 2, 0, false),
    (108, 2, 0, true), (112, 1, 1, false)]

def vecsQ3 : List (Nat × Nat × Nat × Bool) :=
  [(92, 0, 0, false), (68, 0, 0, true), (96, 1, 0, false), (72, 1, 0, true), (100, 2, 0, false),
    (104, 2, 0, true), (108, 0, 1, false), (76, 0, 1, true), (112, 1, 1, false), (80, 1, 1, true),
    (84, 2, 1, false), (88, 2, 1, true)]

end

set_option Elab.async false

sym_walk wE := run code (jumpTable code) [q1.i] entry.i entry.S
sym_walk wQ1 := run code (jumpTable code) [p1.i] q1.i q1.S
sym_walk wP1 := run code (jumpTable code) [q2.i] p1.i p1.S
sym_walk wQ2 := run code (jumpTable code) [p2.i] q2.i q2.S
sym_walk wP2 := run code (jumpTable code) [q3.i] p2.i p2.S
sym_walk wQ3 := run code (jumpTable code) [] q3.i q3.S

public section

theorem okEQ1 : edgeOk2 (σOf wE.S0 q1) entry q1 7 wE.S0 [(0, 0, 392)] = true := by decide +kernel
theorem okQ1P1 : edgeOk2 (σOf wQ1.S0 p1) q1 p1 7 wQ1.S0 [(0, 0, 392)] = true := by decide +kernel
theorem okP1Q2 : edgeOk2 (σOf wP1.S0 q2) p1 q2 7 wP1.S0 [(0, 0, 392)] = true := by decide +kernel
theorem okQ2P2 : edgeOk2 (σOf wQ2.S0 p2) q2 p2 7 wQ2.S0 [(0, 0, 392)] = true := by decide +kernel
theorem okP2Q3 : edgeOk2 (σOf wP2.S0 q3) p2 q3 7 wP2.S0 [(0, 0, 392)] = true := by decide +kernel

theorem redP1 : redOk (fun g => List.lookup g (σOf wQ1.S0 p1)) redsP1 = true := by decide +kernel
theorem redP2 : redOk (fun g => List.lookup g (σOf wQ2.S0 p2)) redsP2 = true := by decide +kernel
theorem redOut : redOk (wordIn wQ3.S0 1) redsOut = true := by decide +kernel

theorem prodQ1 : prodOk (fun g => List.lookup g (σOf wE.S0 q1)) vecsQ1 (ld 2) (ld 3) = true := by
  decide +kernel
theorem prodQ2 : prodOk (fun g => List.lookup g (σOf wP1.S0 q2)) vecsQ2 (ld 4) (ld 5) = true := by
  decide +kernel
theorem prodQ3 : prodOk (fun g => List.lookup g (σOf wP2.S0 q3)) vecsQ3
    (fun h i m => .var (abG h m + i)) (fun h i m => .var (cdG h m + i)) = true := by
  decide +kernel

theorem okQ3 : exitOk 392 q3.toCut wQ3.S0 (.var 16) [(0, 0, 392), (1, 0, 192)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
