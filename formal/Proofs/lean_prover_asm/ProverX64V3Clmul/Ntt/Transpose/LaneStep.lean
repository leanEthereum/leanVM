module

public import ProverX64V3Clmul.Ntt.Transpose.LaneEnd
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a lane's start, its facts

`LaneOut`: a lane done, at the next lane or the copy out; the walks' conditions and values the lane
loop's steps read (`cond`, `addLit_eval`, `ofNat_sub_ofNat`, `words_ne`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **A lane done**: at the next lane `n` (`c192`) or at the copy out. -/
def LaneOut [Host] (k : Nat) (x : Ctx) (n : Nat) (st : MachineState) : Prop :=
  (∃ g', At2 k x.m0 176 x.Out (Hh x) c306 (P306 x) g' st (rtRel x.Rel)) ∨
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g' st (rtRel x.Rel) ∧ (g' 47).toNat = n

end

public section

section
variable [Kraken.Labels]

theorem not_eval {env : Env} {b : SBool} : (SBool.not b).eval env = !b.eval env := rfl

theorem and_eval {env : Env} {b c : SBool} : (SBool.and b c).eval env = (b.eval env && c.eval env) := rfl

/-- `a + n`, `n` the two's complement of `c ≤ a`. -/
theorem addLit_eval {env : Env} {a : Sym} {u n c : Nat} (ha : a.eval env = BitVec.ofNat 64 u)
    (hn : n + c = 2 ^ 64) (hc : c ≤ u) :
    (Sym.bin .add .W64 a (.lit n)).eval env = BitVec.ofNat 64 (u - c) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha]
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show u + n = (u - c) + 2 ^ 64 by omega, Nat.add_mod_right]

/-- A walk's condition, as it holds at a leaf. -/
theorem cond {env : Env} {c : SBool} {b : Bool} (h : (fun p : SBool × Bool ↦ p.1.eval env = p.2) (c, b)) :
    c.eval env = b := h

omit [Kraken.Labels] in
/-- A difference of numbers below `2^64`. -/
theorem ofNat_sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, toNat_ofNat_lt ha, toNat_ofNat_lt (by omega)]; exact hb),
    toNat_ofNat_lt ha, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]

omit [Kraken.Labels] in
/-- Two words of a block that does not wrap. -/
theorem words_ne {b : BitVec 64} {N i j : Nat} (hnw : b.toNat + 8 * N ≤ 2 ^ 64) (hi : i < N) (hj : j < N)
    (hij : i ≠ j) : b + BitVec.ofNat 64 (8 * i) ≠ b + BitVec.ofNat 64 (8 * j) := fun h ↦ by
  have := congrArg BitVec.toNat h
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

end

end

end ProverX64V3Clmul.Ntt.Transpose
