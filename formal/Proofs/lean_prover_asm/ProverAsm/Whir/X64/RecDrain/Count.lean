module

public import ProverAsm.Whir.X64.RecDrain.Rows

/-!
# The trampoline: a chunk's bounds as the code computes them

At the chunks' loop head the code computes the chunk's end `min(n, 2048 (t + 1))` (`hiS`, `hi2S`),
its rows twice (`cntS`: `(24 hi - 49152 t) / 8 · 3⁻¹`, with `hi - 2048 t`; `r13S`: `mulhi(3⁻¹,
24 hi - 49152 t) / 16`, with the same), by the inverse of `3` modulo `2^64`. Here their values.
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Whir.X64.FoldRows (shl64 shr64 mul64 add64 sub64 ult64 eq64)

set_option Elab.async false

@[expose] public section

/-- `2048 (t + 1)`, as the code recomputes it. -/
def r15S : Sym := .bin .add .W64 (.bin .shl .W64 (.var 30) (.lit 11)) (.lit 2048)

/-- The chunk's start `2048 t`. -/
def loS : Sym := .bin .shl .W64 (.var 30) (.lit 11)

/-- The chunk's end, `min(n, 2048 (t + 1))`. -/
def hiS : Sym := .ite (.cmp .ult .W64 (.var 40) r15S) (.var 40) r15S

/-- The chunk's end, from R15. -/
def hi2S : Sym := .ite (.cmp .ult .W64 (.var 40) (.var 31)) (.var 40) (.var 31)

/-- `(24 hi - 49152 t) / 8 · 3⁻¹`. -/
def d24S : Sym :=
  .bin .mul .W64 (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 hiS (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 hiS (.lit 3)) (.lit 2))) (m49 (.var 30))) (.lit 3)) (.lit inv3)

/-- The chunk's rows, as `.LBB677_3`'s branches test them. -/
def cntS : Sym := .ite (.cmp .ult .W64 (.bin .sub .W64 hiS loS) d24S) (.bin .sub .W64 hiS loS) d24S

/-- `mulhi(3⁻¹, 24 hi - 49152 t) / 16`. -/
def q24S : Sym :=
  .bin .shr .W64 (.bin .mulhi .W64 (.lit inv3) (.bin .add .W64 (.var 33)
    (.bin .mul .W64 (.bin .add .W64 hi2S (.bin .mul .W64 hi2S (.lit 2))) (.lit 8)))) (.lit 4)

/-- Minus the chunk's rows, the inner loops' counter R13. -/
def r13S : Sym :=
  .un .neg .W64 (.ite (.cmp .ult .W64 q24S (.bin .add .W64 (.var 32) hi2S)) q24S
    (.bin .add .W64 (.var 32) hi2S))

theorem mulhi64 (x y : BitVec 64) :
    BinOp.apply .mulhi .W64 x y = BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) := by
  simp [BinOp.apply, low, ext]
  simp only [BitVec.unsigned, Int.shiftRight_eq_div_pow]; norm_cast

theorem neg64 (x : BitVec 64) : UnOp.apply .neg .W64 x = -x := by
  simp [UnOp.apply, low, ext]

/-- `24 L / 8 · 3⁻¹ = L` in `BitVec 64`. -/
theorem inv3_mul {L : Nat} (hL : L ≤ 2048) :
    BitVec.ofNat 64 (24 * L) >>> 3 * BitVec.ofNat 64 inv3 = BitVec.ofNat 64 L := by
  have h1 : BitVec.ofNat 64 (24 * L) >>> 3 = BitVec.ofNat 64 (3 * L) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show 24 * L < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 3 * L < 2 ^ 64 by omega)]
    omega
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 3 * L < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show inv3 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega), inv3,
    show 3 * L * 12297829382473034411 = L + 2 ^ 64 * (2 * L) by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega)]

/-- `mulhi(3⁻¹, 24 L) / 16 = L` in `BitVec 64`. -/
theorem mulhi_inv3 {L : Nat} (hL : L ≤ 2048) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 inv3).toNat * (BitVec.ofNat 64 (24 * L)).toNat / 2 ^ 64) >>> 4 =
      BitVec.ofNat 64 L := by
  have a : (BitVec.ofNat 64 inv3).toNat = inv3 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by decide)
  have b : (BitVec.ofNat 64 (24 * L)).toNat = 24 * L := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [a, b, inv3, show 12297829382473034411 * (24 * L) = 2 ^ 64 * (16 * L) + 8 * L by omega,
    Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (show 8 * L < 2 ^ 64 by omega),
    Nat.zero_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show 16 * L < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega)]
  omega

section
variable [Kraken.Labels] {env : Env} {t n : Nat} (h30 : env.vars 30 = BitVec.ofNat 64 t)
  (h31 : env.vars 31 = BitVec.ofNat 64 (2048 * (t + 1))) (h32 : env.vars 32 = -BitVec.ofNat 64 (2048 * t))
  (h33 : env.vars 33 = -BitVec.ofNat 64 (49152 * t)) (h40 : env.vars 40 = BitVec.ofNat 64 n)
  (hn : n < 2 ^ 60) (ht : 2048 * t < n)
include h30 h40 hn ht

omit h40 hn ht in
theorem loS_eval' : loS.eval env = BitVec.ofNat 64 (chunkLo t) := by
  simp only [loS, Sym.eval, shl64 _ (show 11 < 64 by decide), h30]
  unfold chunkLo roundChunk
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

omit [Kraken.Labels] h30 h40 hn in
/-- A chunk's rows: `1` to `2048`. -/
theorem rows_pos : ∃ L, chunkHi n t = chunkLo t + L ∧ 0 < L ∧ L ≤ 2048 := by
  unfold chunkHi chunkLo roundChunk
  exact ⟨min n (2048 * (t + 1)) - 2048 * t, by omega, by omega, by omega⟩

theorem hiS_eval : hiS.eval env = BitVec.ofNat 64 (chunkHi n t) := by
  simp only [hiS, r15S, Sym.eval, SBool.eval, ult64, add64, shl64 _ (show 11 < 64 by decide), h30, h40]
  unfold chunkHi roundChunk
  split <;> rename_i h <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h ⊢ <;> omega


omit [Kraken.Labels] h30 h40 hn in
theorem chunk_facts : chunkLo t < chunkHi n t ∧ chunkHi n t ≤ n := by
  unfold chunkLo chunkHi roundChunk; omega

theorem subS_eval : (Sym.bin .sub .W64 hiS loS).eval env = BitVec.ofNat 64 (chunkHi n t - chunkLo t) := by
  have hh := hiS_eval h30 h40 hn ht
  have hl := loS_eval' h30
  obtain ⟨hlo, hhi⟩ := chunk_facts (n := n) (t := t) ht
  simp only [Sym.eval, sub64, hh, hl]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

theorem d24S_eval : d24S.eval env = BitVec.ofNat 64 (chunkHi n t - chunkLo t) := by
  have hh := hiS_eval h30 h40 hn ht
  simp only [d24S, Sym.eval, mul64, add64, sub64, shl64 _ (show 3 < 64 by decide),
    shr64 _ (show 3 < 64 by decide), m49_eval, hh, h30]
  obtain ⟨L, hL, hL0, hL1⟩ := rows_pos ht
  rw [hL]
  unfold chunkLo roundChunk at hL ⊢
  have ht' : t < 2 ^ 49 := by omega
  have e1 : BitVec.ofNat 64 (2048 * t + L) <<< 3 + BitVec.ofNat 64 (2048 * t + L) <<< 3 * BitVec.ofNat 64 2 -
      BitVec.ofNat 64 (49152 * (BitVec.ofNat 64 t).toNat) = BitVec.ofNat 64 (24 * L) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub]
    omega
  rw [e1]
  exact (inv3_mul hL1).trans (congrArg _ (by omega))

theorem cntS_eval : cntS.eval env = BitVec.ofNat 64 (chunkHi n t - chunkLo t) := by
  have hsub := subS_eval h30 h40 hn ht
  have hd := d24S_eval h30 h40 hn ht
  unfold cntS
  rw [Sym.eval, hsub, hd]
  split <;> rfl

include h31 h32 h33 in
omit h30 in
theorem r13S_eval : r13S.eval env = -BitVec.ofNat 64 (chunkHi n t - chunkLo t) := by
  have hlo : chunkLo t < chunkHi n t := by unfold chunkLo chunkHi roundChunk; omega
  have hhi : chunkHi n t ≤ n := by unfold chunkHi; omega
  have hh : hi2S.eval env = BitVec.ofNat 64 (chunkHi n t) := by
    simp only [hi2S, Sym.eval, SBool.eval, ult64, h31, h40]
    unfold chunkHi roundChunk
    split <;> rename_i h <;> apply BitVec.eq_of_toNat_eq <;> simp at h ⊢ <;> omega
  have hq : q24S.eval env = BitVec.ofNat 64 (chunkHi n t - chunkLo t) := by
    simp only [q24S, Sym.eval, mulhi64, mul64, add64, shr64 _ (show 4 < 64 by decide), hh, h33]
    obtain ⟨L, hL, hL0, hL1⟩ := rows_pos ht
    rw [hL]
    unfold chunkLo roundChunk at hL ⊢
    have e1 : -BitVec.ofNat 64 (49152 * t) + (BitVec.ofNat 64 (2048 * t + L) +
        BitVec.ofNat 64 (2048 * t + L) * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (24 * L) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_neg]
      omega
    rw [e1]
    exact (mulhi_inv3 hL1).trans (congrArg _ (by omega))
  have hs : (Sym.bin .add .W64 (.var 32) hi2S).eval env = BitVec.ofNat 64 (chunkHi n t - chunkLo t) := by
    show BinOp.apply .add .W64 (env.vars 32) (hi2S.eval env) = _
    rw [add64, hh, h32]
    unfold chunkLo roundChunk at hlo ⊢
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_neg]
    omega
  show UnOp.apply .neg .W64 (if (SBool.cmp .ult .W64 q24S (.bin .add .W64 (.var 32) hi2S)).eval env
    then _ else _) = _
  simp only [SBool.eval, hq, hs, neg64]
  split <;> rfl

end

end

end ProverAsm.Whir.X64.RecDrain
