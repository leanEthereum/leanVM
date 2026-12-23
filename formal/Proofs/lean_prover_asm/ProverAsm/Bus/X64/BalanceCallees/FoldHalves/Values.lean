module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Walk
public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Kit
public import ProverAsm.Model.Bus.Balance.ShareEquiv

/-!
# `from_iter<F192>`: the values the walks compute

An output's limb from its words (`w01_eval`, `w2_eval`, by `red_asm` and the table lookup `shuf_spill`); the model's
outputs (`outOf_getElem`); scalars in memory one at a time (`esAt_get`, `esAt_snoc`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.ProductsInto.Kernel (xo xor64 add64 shl64 shr64 nib_lt shr60 zS)
open ProverAsm.Bus.X64.LayoutTables (E_toBytes_length esBytes_length)

set_option Elab.async false

public section

/-! ## An output's limbs -/

theorem mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x <<< 3 := by
  have e : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x * BitVec.ofNat 64 8 := by simp [BinOp.apply, low, ext]
  rw [e, BitVec.shiftLeft_eq_mul_twoPow]; rfl

/-- Bytes `24 i` on of the scalars' bytes are scalar `i`'s. -/
theorem flatMap_toBytes_getElem (xs : List E) {i : Nat} (hi : i < xs.length) {b : Nat} (hb : b < 24) :
    (xs.flatMap E.toBytes)[24 * i + b]'(by rw [esBytes_length]; omega) =
      xs[i].toBytes[b]'(by rw [E_toBytes_length]; omega) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem_append_left (by rw [E_toBytes_length]; omega)]
      simp
    | succ i =>
      rw [List.getElem_append_right (by rw [E_toBytes_length]; omega)]
      simp only [E_toBytes_length, List.getElem_cons_succ]
      rw [← ih (by simpa using hi)]
      congr 1
      omega

section
variable [Kraken.Labels] {env : Env}

theorem nib_eval {x : Sym} : (nibS x).eval env = x.eval env >>> 60 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [nibS, shr60, Sym.eval, UnOp.apply, BinOp.apply, low, ext, shiftCount_lit .W64 _
    (show 60 < 64 by decide), shiftCount_lit .W64 _ (show 32 < 64 by decide), Width.bits,
    BitVec.setWidth_eq, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi]
    congr 1
    omega


/-- **A low limb of an output**: `lo`'s and the coefficient's reduction. -/
theorem w01_eval {lo l h sh : Sym} (hsh : sh.eval env = spill (h.eval env >>> 60)) :
    (w01 lo l h sh).eval env = lo.eval env ^^^ red (l.eval env) (h.eval env) := by
  simp only [w01, xo, zS, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hsh]
  rw [red_asm]
  generalize h.eval env = x
  rw [BitVec.xor_comm x (x + x)]
  ac_rfl

/-- **The output's limb 2.** -/
theorem w2_eval {lo l h sh : Sym} (hsh : sh.eval env = spill (h.eval env >>> 60)) :
    (w2 lo l h sh).eval env = lo.eval env ^^^ red (l.eval env) (h.eval env) := by
  simp only [w2, xo, zS, Sym.eval, xor64, add64, mul8, hsh]
  rw [red_asm]
  generalize h.eval env = x
  rw [BitVec.xor_comm x (x + x)]
  ac_rfl

/-- **The table looked up by two lanes of nibbles**: lane `j` is `spill` of its nibble. -/
theorem shuf_of {lm : List Sym} {j : Nat} (hj : j < 2) {x : BitVec 64}
    (hx : (vlaneAt lm j).eval env = x >>> 60) : (shufLaneSym tabV lm j).eval env = spill (x >>> 60) := by
  let m : BitVec 128 := BitVec.ofLanes .W128 .W64 (fun k => (vlaneAt lm k.val).eval env) (by decide)
  have hm : VecOk env lm m := fun k hk =>
    lane64_ofLanes .W128 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
  exact shuf_spill hm hj ((hm j (by omega)).trans hx) (nib_lt x)

theorem mask01_0 : (shufLaneSym tabV mask01 0).eval env = spill (env.vars 61 >>> 60) :=
  shuf_of (by decide) (shr64 _ (by decide))

theorem mask01_1 : (shufLaneSym tabV mask01 1).eval env = spill (env.vars 63 >>> 60) :=
  shuf_of (by decide) (shr64 _ (by decide))

theorem mask2_0 : (shufLaneSym tabV mask2 0).eval env = spill (env.vars 65 >>> 60) :=
  shuf_of (by decide) nib_eval

end

/-! ## The model -/

/-- The model's output `i`: `lo + r·(lo + hi)` of pair `i`. -/
theorem outOf_getElem {v : List E} {r : E} {i : Nat} (hi : i < v.length / 2) :
    (outOf v r)[i]'(by simp [outOf, ProverAsm.Model.Bus.Balance.foldHalves]; omega) =
      v[2 * i]'(by omega) + r * (v[2 * i]'(by omega) + v[2 * i + 1]'(by omega)) := by
  simp only [outOf, ProverAsm.Model.Bus.Balance.foldHalves, ProverAsm.Model.Bus.Balance.interp,
    Array.toList_ofFn, List.getElem_ofFn, List.getElem_toArray]

theorem outOf_length (v : List E) (r : E) : (outOf v r).length = v.length / 2 := by
  simp [outOf, ProverAsm.Model.Bus.Balance.foldHalves]

/-! ## Scalars one at a time -/

/-- Scalar `i` of the scalars at `a`. -/
theorem esAt_get {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) {i : Nat} (hi : i < xs.length) :
    EsAt d (a + BitVec.ofNat 64 (24 * i)) [xs[i]] := by
  obtain ⟨hnw, hb⟩ := h
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; rw [BitVec.toNat_add_of_lt] <;> simp <;> omega, fun j hj => ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, E_toBytes_length] at hj
  have := hb (24 * i + j) (by rw [esBytes_length]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [flatMap_toBytes_getElem xs hi hj]

/-- Scalars and one more after them. -/
theorem esAt_snoc {d : DataMem} {a : BitVec 64} {xs : List E} {x : E} (h : EsAt d a xs)
    (hx : EsAt d (a + BitVec.ofNat 64 (24 * xs.length)) [x]) (hnw : NoWrap a (24 * (xs.length + 1))) :
    EsAt d a (xs ++ [x]) := by
  refine ⟨by simpa using hnw, fun j hj => ?_⟩
  simp only [List.flatMap_append, List.length_append, esBytes_length, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, E_toBytes_length] at hj ⊢
  by_cases hj1 : j < 24 * xs.length
  · rw [List.getElem_append_left (by rw [esBytes_length]; omega)]
    exact h.2 j (by rw [esBytes_length]; omega)
  · rw [List.getElem_append_right (by rw [esBytes_length]; omega)]
    have := hx.2 (j - 24 * xs.length) (by simp [E_toBytes_length]; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * xs.length + (j - 24 * xs.length) = j by omega] at this
    rw [this]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, esBytes_length]

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
