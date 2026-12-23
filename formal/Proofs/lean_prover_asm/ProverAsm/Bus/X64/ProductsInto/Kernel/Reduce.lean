module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Cuts
public import Elf.X64.Sym.Lanes

/-!
# `vertical::products_into`'s closure: a coefficient's reduction

The closure reduces the 128-bit coefficients of a product four at a time: `vpunpcklqdq` and
`vpunpckhqdq` gather their low and high words, `vpsrlq $60` the high words' nibbles, `vpshufb` looks
the nibbles up in the table `.LCPI311_0` (`reduceNibbles`, in each 128-bit half), and
`lo ^ spill ^ z << 3 ^ z` with `z = 2 hi ^ hi` finishes (`red_asm`; the lookup's lane is `spill` of
the nibble, `shuf_spill4`, both in `ProverAsm.Field.Lanes`).

- `redS`: a reduced lane as the walks leave it, its three XORs in either order (`redS_eval`: its
  value is `red lo hi`);
- `redsOf`: the four lanes of one reduction of the unreduced vectors `X` (the even lanes' products)
  and `Y` (the odd lanes').
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

def xo (a b : Sym) : Sym := .bin .xor .W64 a b

/-- `x` or `y` first. -/
def xo' (s : Bool) (a b : Sym) : Sym := if s then xo b a else xo a b

def shr60 (x : Sym) : Sym := .bin .shr .W64 x (.lit 60)

/-- `z = 2 h ^ h`. -/
def zS (h : Sym) : Sym := .bin .xor .W64 (.bin .add .W64 h h) h

/-- A lane reduced: `((lo ^ spill) ^ z << 3) ^ z`, each XOR's operands in the order `s` says. -/
def redS (s : Bool × Bool × Bool) (lo : Sym) (his : List Sym) (j : Nat) : Sym :=
  xo' s.2.2 (xo' s.2.1 (xo' s.1 lo (shufLaneSym tabV4 (his.map shr60) j))
    (.bin .shl .W64 (zS (vlaneAt his j)) (.lit 3))) (zS (vlaneAt his j))

/-- The eight orders. -/
def orders : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)

/-- A reduction's four lanes, the result's ghosts or words from `g`: of the products in `X` (lanes
`0, 2`, ghosts `x` to `x + 3`) and `Y` (lanes `1, 3`, ghosts `y` to `y + 3`). -/
def redsOf (g x y : Nat) : List (Nat × Nat × List Sym × Nat) :=
  let lo := [x, y, x + 2, y + 2]
  let his : List Sym := [.var (x + 1), .var (y + 1), .var (x + 3), .var (y + 3)]
  (List.range 4).map fun j => (g + j, lo.getD j 0, his, j)

/-- The lookup's check: each reduction lane's term is `redS` in one of the orders. -/
def redOk (t : Nat → Option Sym) (l : List (Nat × Nat × List Sym × Nat)) : Bool :=
  l.all fun e => match t e.1 with
    | some v => orders.any fun s => v == redS s (.var e.2.1) e.2.2.1 e.2.2.2
    | none => false

end

public section

theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp [BinOp.apply, ext, low]

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, ext, low]

theorem shr64 (x : BitVec 64) {n : Nat} (hn : n < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 n) = x >>> n := by
  simp [BinOp.apply, low, ext, shiftCount_lit .W64 n hn]

theorem shl64 (x : BitVec 64) {n : Nat} (hn : n < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 n) = x <<< n := by
  simp [BinOp.apply, low, ext, shiftCount_lit .W64 n hn]

theorem nib_lt (x : BitVec 64) : (x >>> 60).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem vlaneAt_map (f : Sym → Sym) {l : List Sym} {j : Nat} (hj : j < l.length) :
    vlaneAt (l.map f) j = f (vlaneAt l j) := by
  simp [vlaneAt, List.getD_eq_getElem?_getD, hj]

/-- **A reduced lane's value** is the reduction of its two words. -/
theorem redS_eval [Kraken.Labels] {env : Env} (s : Bool × Bool × Bool) (lo : Sym) {his : List Sym}
    (hl : his.length = 4) {j : Nat} (hj : j < 4) :
    (redS s lo his j).eval env = red (lo.eval env) ((vlaneAt his j).eval env) := by
  let m : BitVec 256 := BitVec.ofLanes .W256 .W64
    (fun k => (vlaneAt (his.map shr60) k.val).eval env) (by decide)
  have hm : VecOk env (his.map shr60) m := fun k hk =>
    lane64_ofLanes .W256 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
  have hv : lane64 m j = (vlaneAt his j).eval env >>> 60 := by
    rw [hm j (by omega), vlaneAt_map _ (by omega)]
    exact shr64 _ (by decide)
  have hsp := shuf_spill4 hm hj hv (nib_lt _)
  rw [red_asm]
  obtain ⟨a, b, c⟩ := s
  cases a <;> cases b <;> cases c <;>
    simp only [redS, xo', xo, zS, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hsp,
      Bool.false_eq_true, ite_false, ite_true] <;>
    generalize (vlaneAt his j).eval env = h <;>
    rw [BitVec.xor_comm h (h + h)] <;> ac_rfl

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
