/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FCommon

  **Shared facts of the front half of `build_layout`'s parts** (`GE0` to `GCC`): the frame's numbers from `Fx`, the
  Model's `none` off the guards, the guards' checks as the code makes them, and the de Bruijn table of `log2_strict`
  read from the image's static data.

  ## Main results

  * `Ok.fr`, `bl_none`, `pow_none`, `pow_some`, `lm_iff`, `lb_iff`, `debruijn`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.Parts
import Rv64mcFaithful.ProofF.Layout.Frame.Alloc
import Rv64mc.TacticH.SymTH
import Rv64mc.Proof.Bytecode.IsValidEncoding

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The frame's numbers**: `sp + 0x240 = top`, `need` bytes of stack below `top`, the stack window. -/
theorem Ok.fr (hO : Ok V L need) : V.sp.toNat + 0x240 = V.top.toNat ∧
    V.env.stackLimit.toNat + need ≤ V.top.toNat ∧ 0x240 ≤ need ∧ V.top.toNat ≤ 0xc0000000 ∧
    0xa0000000 ≤ V.env.stackLimit.toNat :=
  hO.fx.ctx.fr

/-- **Off the guards the Model refuses.** -/
theorem bl_none {n : Nat} {lm : Word} {rows : List Word} (h : ¬ Guards n lm rows) :
    buildLayoutRust n lm rows = none := by
  unfold buildLayoutRust
  rcases hL : log2StrictRust (BitVec.ofNat 64 n) with _ | L
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · next hc => exact absurd ⟨L, hL, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩ h
    · rfl

/-! ## The guards' checks -/

/-- A word failing the code's power-of-two test (`n - 1 < n ^ (n - 1)`) has no `log2_strict`. -/
theorem pow_none {w : Word} (h : ¬ w + 18446744073709551615#64 < w ^^^ (w + 18446744073709551615#64)) :
    log2StrictRust w = none := by
  have hw : w = BitVec.ofNat 64 w.toNat := by simp
  rw [hw, Proof.Bytecode.IsValidEncoding.pow2_iff w.isLt] at h
  rw [log2StrictRust_eq, LeanVM.Protocol.Verifier.log2Strict, ite_eq_right_iff]
  intro hc
  exact absurd (Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.1 ⟨by omega, hc.2⟩) h

/-- A word passing it is `2^h`, its `log2_strict` `h`. -/
theorem pow_some {w : Word} (h : w + 18446744073709551615#64 < w ^^^ (w + 18446744073709551615#64)) :
    ∃ h, h < 64 ∧ w = BitVec.ofNat 64 (2 ^ h) ∧ log2StrictRust w = some h := by
  have hw : w = BitVec.ofNat 64 w.toNat := by simp
  rw [hw, Proof.Bytecode.IsValidEncoding.pow2_iff w.isLt] at h
  obtain ⟨k, hk⟩ := h
  have hlt : k < 64 := by
    have := w.isLt
    rw [hk] at this
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have e : w = BitVec.ofNat 64 (2 ^ k) := by rw [hw, hk]
  exact ⟨k, hlt, e, by rw [e]; exact log2StrictRust_two_pow hlt⟩

/-- `log_memory - 1 ≤ 29` is `1 ≤ log_memory ≤ 30`. -/
theorem lm_iff (x : Word) : x + 18446744073709551615#64 ≤ 29#64 ↔ 1#64 ≤ x ∧ x ≤ 30#64 := by
  have e : (x + 18446744073709551615#64).toNat = (x.toNat + 18446744073709551615) % 2 ^ 64 := by
    rw [BitVec.toNat_add]; rfl
  rw [BitVec.le_def, BitVec.le_def, BitVec.le_def, e, show (1#64 : Word).toNat = 1 from rfl,
    show (29#64 : Word).toNat = 29 from rfl, show (30#64 : Word).toNat = 30 from rfl]
  have := x.isLt
  rcases Nat.eq_zero_or_pos x.toNat with h | h
  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by norm_num)]; omega
  · rw [show x.toNat + 18446744073709551615 = (x.toNat - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- `log_bytecode = log - 4 < 31` is the guard's `4 ≤ log ≤ 34`. -/
theorem lb_iff {ll : Nat} (hl : ll < 64) :
    BitVec.ofNat 64 ll + 18446744073709551612#64 < 31#64 ↔ 4 ≤ ll ∧ ll ≤ 34 := by
  have e1 : (BitVec.ofNat 64 ll).toNat = ll := by rw [BitVec.toNat_ofNat]; omega
  have e : (BitVec.ofNat 64 ll + 18446744073709551612#64).toNat = (ll + 18446744073709551612) % 2 ^ 64 := by
    rw [BitVec.toNat_add, e1]; rfl
  rw [BitVec.lt_def, e, show (31#64 : Word).toNat = 31 from rfl]
  rcases Nat.lt_or_ge ll 4 with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show ll + 18446744073709551612 = (ll - 4) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- The de Bruijn table's entry for `2^h` is `h`, read at byte `3 + I` of `dtW` (the table starts three bytes into
`dtW`'s first word). -/
theorem debruijn_table (h : Nat) (hh : h < 64) :
    BitVec.zeroExtend 64 (extractByte (dtW.getD
      (((((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 0x0218a392cd3d5dbf#64) >>> 58).toNat + 3) / 8)
        0)
      (((((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 0x0218a392cd3d5dbf#64) >>> 58).toNat + 3) %
        8)) =
      BitVec.ofNat 64 h := by
  interval_cases h <;> decide +kernel

/-- **The log the code reads for `2^h`** from the de Bruijn table at `B`, whose aligned words `dtW` start at `B - 3`
in the static data. -/
theorem debruijn {env : EnvH} {M : MachineState} {B : Word} (hst : env.Static M)
    (hD : DataWords env (B - 3#64) dtW) (hB : (B - 3#64).toNat % 8 = 0) (hBn : (B - 3#64).toNat + 72 < 2 ^ 64)
    (h3 : 3 ≤ B.toNat) {c : Word} (hc : c = 0x0218a392cd3d5dbf#64) {h : Nat} (hh : h < 64) :
    BitVec.zeroExtend 64 (M.getByte (B + ((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * c) >>> 58)) =
      BitVec.ofNat 64 h := by
  subst hc
  generalize hI : ((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 0x0218a392cd3d5dbf#64) >>> 58 = I
  have hT := debruijn_table h hh
  simp only [hI] at hT
  have hI64 : I.toNat < 64 := by
    rw [← hI, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 0x0218a392cd3d5dbf#64)).isLt
    omega
  have hA : (B - 3#64).toNat = B.toNat - 3 := by
    rw [BitVec.toNat_sub]; have := B.isLt; simp only [show (3#64 : Word).toNat = 3 from rfl]; omega
  have e : B + I = ((B - 3#64) + BitVec.ofNat 64 (8 * ((I.toNat + 3) / 8))) + BitVec.ofNat 64 ((I.toNat + 3) % 8) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega),
        hA]
      omega)
  have hk : (I.toNat + 3) / 8 < dtW.length := by simp [dtW]; omega
  rw [e, getByte_aligned (by rw [toNat_add_ofNat (by omega)]; omega) (by omega),
    env.static_data M hst _ (hD _ hk), ← hT, List.getD_eq_getElem _ _ hk]

end Rv64mc.ProofF.Layout.BuildLayout
