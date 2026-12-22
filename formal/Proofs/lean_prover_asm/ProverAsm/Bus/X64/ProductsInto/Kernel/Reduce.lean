module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Field
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Cuts
public import Elf.X64.Sym.Lanes

/-!
# `vertical::products_into`'s closure: a coefficient's reduction

The closure reduces the 128-bit coefficients of a product four at a time: `vpunpcklqdq` and
`vpunpckhqdq` gather their low and high words, `vpsrlq $60` the high words' nibbles, `vpshufb` looks
the nibbles up in the table `.LCPI311_0` (`reduceNibbles`, in each 128-bit half), and
`lo ^ spill ^ z << 3 ^ z` with `z = 2 hi ^ hi` finishes (`red_asm`).

- `shuf_spill4`: the executor's lane of the lookup is `spill` of the nibble;
- `redS`: a reduced lane as the walks leave it, its three XORs in either order (`redS_eval`: its
  value is `red lo hi`);
- `redsOf`: the four lanes of one reduction of the unreduced vectors `X` (the even lanes' products)
  and `Y` (the odd lanes').
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The table as the walks know it. -/
def tabV4 : List Sym := [.lit tab0, .lit tab1, .lit tab0, .lit tab1]

/-- The table as a vector. -/
def tabVec4 : BitVec 256 := BitVec.ofNat 256 (tab0 + tab1 * 2 ^ 64 + tab0 * 2 ^ 128 + tab1 * 2 ^ 192)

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

theorem tabV4_ok [Kraken.Labels] (env : Env) : VecOk env tabV4 tabVec4 := by
  intro j hj
  match j, hj with
  | 0, _ => show lane64 tabVec4 0 = BitVec.ofNat 64 tab0; decide
  | 1, _ => show lane64 tabVec4 1 = BitVec.ofNat 64 tab1; decide
  | 2, _ => show lane64 tabVec4 2 = BitVec.ofNat 64 tab0; decide
  | 3, _ => show lane64 tabVec4 3 = BitVec.ofNat 64 tab1; decide
  | n + 4, h => exact absurd h (by omega)

/-- The table's bytes: byte `a` of each half is `spill a`, below `2^8`. -/
theorem tab_bits : ∀ q : Fin 2, ∀ a : Fin 16, ∀ i : Fin 8,
    (spill (BitVec.ofNat 64 a.val)).getLsbD i.val = (tabVec4.lane 8 (16 * q.val + a.val)).getLsbD i.val := by
  decide +kernel

theorem spill_hi : ∀ a : Fin 16, ∀ i : Fin 64, 8 ≤ i.val → (spill (BitVec.ofNat 64 a.val)).getLsbD i.val = false := by
  decide +kernel

theorem tabVec4_lane0 : tabVec4.lane 8 0 = 0#8 := by decide
theorem tabVec4_lane16 : tabVec4.lane 8 16 = 0#8 := by decide

/-- Byte `q` of a vector's 64-bit lane `j`. -/
theorem lane8_bit {n : Nat} {m : BitVec n} {j q b : Nat} (hb : b < 8) :
    (m.lane 8 (8 * j + q)).getLsbD b = m.getLsbD (64 * j + (8 * q + b)) := by
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  congr 1; omega

/-- **The table looked up by a nibble** (`vpshufb` of 256 bits): the executor's lane is `spill` of
the nibble. -/
theorem shuf_spill4 [Kraken.Labels] {env : Env} {lm : List Sym} {m : BitVec 256} (hm : VecOk env lm m)
    {j : Nat} (hj : j < 4) {v : BitVec 64} (hv : lane64 m j = v) (h16 : v.toNat < 16) :
    (shufLaneSym tabV4 lm j).eval env = spill v := by
  have h := vecOk_shuffleBytesSym (w := .W256) (tabV4_ok env) hm j (by simp only [AvxWidth.bits]; omega)
  have hlj : vlaneAt (mkLanes (vlanes .W256) (shufLaneSym tabV4 lm)) j = shufLaneSym tabV4 lm j := by
    simp [vlaneAt, mkLanes, vlanes, hj]
  rw [hlj] at h
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane64, decide_eq_true hi, Bool.true_and]
  have hbyte : (tabVec4.shuffleBytes m).getLsbD (64 * j + i) =
      ((tabVec4.shuffleBytes m).lane 8 (8 * j + i / 8)).getLsbD (i % 8) := by
    rw [lane8_bit (by omega)]; congr 1; omega
  have hl : (tabVec4.shuffleBytes m).lane 8 (8 * j + i / 8) =
      if (m.lane 8 (8 * j + i / 8)).msb then 0#8
      else tabVec4.lane 8 (16 * ((8 * j + i / 8) / 16) + (m.lane 8 (8 * j + i / 8)).toNat % 16) := by
    rw [BitVec.shuffleBytes, lane_ofLanes .W256 .W8 _ _ _ (by simp only [LaneWidth.bits, AvxWidth.bits]; omega)]
  have hmb : m.lane 8 (8 * j + i / 8) = (v >>> (8 * (i / 8))).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [lane8_bit hb, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true hb,
      Bool.true_and, ← hv, getLsbD_lane64]
    by_cases h64 : 8 * (i / 8) + b < 64
    · simp [h64]
    · simp only [h64, decide_false, Bool.false_and]
      exact BitVec.getLsbD_of_ge m _ (by omega)
  have hv' : v = BitVec.ofNat 64 v.toNat := by simp
  have hq : (8 * j + i / 8) / 16 = j / 2 := by omega
  rw [hbyte, hl, hmb, hq]
  by_cases hq0 : i / 8 = 0
  · have hi8 : i < 8 := by omega
    have hmsb : ((v >>> (8 * (i / 8))).setWidth 8).msb = false := by
      have h7 : v.getLsbD 7 = false := by
        rw [← BitVec.testBit_toNat]; exact Nat.testBit_lt_two_pow (by omega)
      rw [hq0, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
      simpa using h7
    have htn : ((v >>> (8 * (i / 8))).setWidth 8).toNat % 16 = v.toNat := by
      rw [hq0, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_setWidth]; omega
    rw [hmsb, htn, Nat.mod_eq_of_lt hi8]
    simp only [Bool.false_eq_true, ite_false]
    have := tab_bits ⟨j / 2, by omega⟩ ⟨v.toNat, h16⟩ ⟨i, hi8⟩
    simp only at this
    rw [← hv'] at this
    exact this.symm
  · have hz : v >>> (8 * (i / 8)) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_zero]
      apply Nat.div_eq_of_lt
      calc v.toNat < 2 ^ 4 := h16
        _ ≤ 2 ^ (8 * (i / 8)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hs := spill_hi ⟨v.toNat, h16⟩ ⟨i, hi⟩ (by simp only; omega)
    simp only at hs
    rw [← hv'] at hs
    rw [hz, hs]
    have h0 : (0#64).setWidth 8 = 0#8 := rfl
    rw [h0]
    simp only [BitVec.msb_zero, Bool.false_eq_true, ite_false, BitVec.toNat_zero, Nat.zero_mod,
      Nat.add_zero]
    rcases (show j / 2 = 0 ∨ j / 2 = 1 by omega) with h | h <;> rw [h]
    · rw [Nat.mul_zero, tabVec4_lane0]; simp
    · rw [Nat.mul_one, tabVec4_lane16]; simp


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
