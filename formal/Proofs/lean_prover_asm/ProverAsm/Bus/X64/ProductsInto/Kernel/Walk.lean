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

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.ProductsIntoClosure0 (code)

@[expose] public section

/-- The word a leaf `S` wrote at byte `8 k` of region `r`, all 8 bytes of it. -/
def wordIn (S : SState) (r k : Nat) : Option Sym :=
  match findWrite r (8 * k) S.mem with
  | some (v, 0) =>
    if (List.range 8).all (fun t => findWrite r (8 * k + t) S.mem == some (v, t)) then some v else none
  | _ => none

/-- A product's stage: per coefficient `m` of half `h`, its reduced lanes' ghosts or words from
`g`, its unreduced vectors' ghosts from `x` (lanes `0, 2`) and `y` (lanes `1, 3`). -/
abbrev Stage := List (Nat × Nat × Nat × Nat × Nat)

/-- A stage's unreduced vectors. -/
def vecsOf (st : Stage) : List (Nat × Nat × Nat × Bool) :=
  st.flatMap fun e => [(e.2.2.2.1, e.2.1, e.2.2.1, false), (e.2.2.2.2, e.2.1, e.2.2.1, true)]

/-- A stage's reductions. -/
def redsSt (st : Stage) : List (Nat × Nat × List Sym × Nat) :=
  st.flatMap fun e => redsOf e.1 e.2.2.2.1 e.2.2.2.2

/-- `a·b`: `p1`'s ghosts from `q1`'s. -/
def st1 : Stage :=
  [(20, 0, 0, 92, 68), (24, 1, 0, 96, 72), (28, 2, 0, 100, 104), (32, 0, 1, 108, 80),
    (36, 1, 1, 112, 84), (40, 2, 1, 76, 88)]

/-- `c·d`: `p2`'s ghosts from `q2`'s. -/
def st2 : Stage :=
  [(44, 0, 0, 92, 68), (48, 1, 0, 96, 100), (52, 2, 0, 104, 108), (56, 0, 1, 72, 76),
    (64, 1, 1, 112, 80), (60, 2, 1, 84, 88)]

/-- `(a·b)·(c·d)`: the result's words from `q3`'s ghosts. -/
def st3 : Stage :=
  [(0, 0, 0, 92, 68), (4, 1, 0, 96, 72), (8, 2, 0, 100, 104), (12, 0, 1, 108, 76),
    (16, 1, 1, 112, 80), (20, 2, 1, 84, 88)]

/-- `a·b`'s ghosts, limb `m` of half `h`. -/
def abG (h m : Nat) : Nat := 20 + 4 * (3 * h + m)

/-- `c·d`'s ghosts, limb `m` of half `h`. -/
def cdG (h m : Nat) : Nat := [44, 48, 52, 56, 64, 60].getD (3 * h + m) 0

/-- Limb `m` of lane `i` of half `h` of the operand at region `r`. -/
def ld (r h i m : Nat) : Sym := .load r (96 * h + 32 * m + 8 * i) 8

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

theorem redP1 : redOk (fun g => List.lookup g (σOf wQ1.S0 p1)) (redsSt st1) = true := by decide +kernel
theorem redP2 : redOk (fun g => List.lookup g (σOf wQ2.S0 p2)) (redsSt st2) = true := by decide +kernel
theorem redOut : redOk (wordIn wQ3.S0 1) (redsSt st3) = true := by decide +kernel

theorem prodQ1 : prodOk (fun g => List.lookup g (σOf wE.S0 q1)) (vecsOf st1) (ld 2) (ld 3) = true := by
  decide +kernel
theorem prodQ2 : prodOk (fun g => List.lookup g (σOf wP1.S0 q2)) (vecsOf st2) (ld 4) (ld 5) = true := by
  decide +kernel
theorem prodQ3 : prodOk (fun g => List.lookup g (σOf wP2.S0 q3)) (vecsOf st3)
    (fun h i m => .var (abG h m + i)) (fun h i m => .var (cdG h m + i)) = true := by
  decide +kernel

/-- The edges' ghosts are `20` on. -/
theorem keysE : (σOf wE.S0 q1).all (fun q => decide (20 ≤ q.1)) = true := by decide +kernel
theorem keysQ1 : (σOf wQ1.S0 p1).all (fun q => decide (20 ≤ q.1)) = true := by decide +kernel
theorem keysP1 : (σOf wP1.S0 q2).all (fun q => decide (20 ≤ q.1)) = true := by decide +kernel
theorem keysQ2 : (σOf wQ2.S0 p2).all (fun q => decide (20 ≤ q.1)) = true := by decide +kernel
theorem keysP2 : (σOf wP2.S0 q3).all (fun q => decide (20 ≤ q.1)) = true := by decide +kernel

/-- `a·b`'s ghosts carried through `q2` and `p2`. -/
theorem keepP1 : (List.range 24).all (fun j => (σOf wP1.S0 q2).lookup (20 + j) == some (.var (20 + j))) = true := by
  decide +kernel
theorem keepQ2 : (List.range 24).all (fun j => (σOf wQ2.S0 p2).lookup (20 + j) == some (.var (20 + j))) = true := by
  decide +kernel

theorem okQ3 : exitOk 392 q3.toCut wQ3.S0 (.var 16) [(0, 0, 392), (1, 0, 192)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
