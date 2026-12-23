module

public import ProverAsm.Layout.FillJob.Lookups
public import Elf.X64.Sym.Basic

/-!
# The fills' block closures: `g_at`'s inlined reduction, as the walks compute it

`redS lo hi`: the reduction `g_at` inlines after `clmul`, as a walk's symbolic value (`s + s` for `s <<< 1`,
`s * 8` for `s <<< 3`); `redS_eval`: its value is `reduceTail`, so, of a product of words, `kmul`
(`reduceTail_clmul`).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Contract.Layout

@[expose] public section

/-- `hi ^ hi >> 60 ^ hi >> 61`. -/
def sR (hi : Sym) : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 hi (.lit 60)) (.bin .shr .W64 hi (.lit 61))) hi

/-- The reduction of `lo`, `hi` as the walks compute it. -/
def redS (lo hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (sR hi) (sR hi)) lo)
    (.bin .xor .W64 (.bin .shl .W64 (sR hi) (.lit 4)) (.bin .mul .W64 (sR hi) (.lit 8)))) (sR hi)

theorem add_self_shl (s : BitVec 64) : s + s = s <<< 1 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

theorem mul8_shl (s : BitVec 64) : s * BitVec.ofNat 64 8 = s <<< 3 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- **The walks' reduction is `reduceTail`.** -/
theorem redS_eval [Kraken.Labels] (env : Env) (lo hi : Sym) :
    (redS lo hi).eval env = reduceTail (lo.eval env) (hi.eval env) := by
  simp only [redS, sR, Sym.eval, BinOp.apply, low, ext, shiftCount, shiftMask, BitVec.setWidth_eq]
  generalize hiv : hi.eval env = h
  generalize lov : lo.eval env = l
  simp only [reduceTail]
  have c : ∀ n : Nat, n < 64 → (BitVec.setWidth Width.W8.bits (BitVec.ofNat 64 n)).toNat &&& 63 = n := by
    intro n hn
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]
  rw [c 60 (by decide), c 61 (by decide), c 4 (by decide)]
  generalize hs : h ^^^ h >>> 60 ^^^ h >>> 61 = s
  have e : h.ushiftRight 60 ^^^ h.ushiftRight 61 ^^^ h = s := by rw [← hs]; ac_rfl
  rw [e, add_self_shl, mul8_shl]
  ac_rfl

end

end ProverAsm.Layout.FillJob.Block
