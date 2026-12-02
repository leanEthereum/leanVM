/-
  Rv64mcFaithful.ProofF.Layout.FormEval.Mul

  **`Form::evaluate`'s inlined `E` product meets `MulBlock`** (labels 85 to 810): the value `v` times the column's
  element `e`, `Model.eMul`'s limbs.

  The block computes `E`'s Karatsuba product with three inlined `clmul`s, each two inlined `clmul_low`s (the second on
  bit-reversed operands) and a reversal of that low product, then `reduce`. The proof runs the executor in thirteen
  stretches (`rv_symTH … stop [pc]`) and, between them, names by fresh variables the values the next stretch would
  otherwise copy: the operands' reversals (`reverse_net`), the six `clmul_low`s (`Model.clmulLow`, by `ac_rfl`) and
  the three reversed products. At label 810 the value is `Model.eMul v e` by `eMul_eq_halves` over those names; three
  words the code computes from partial values are matched by the bit lemmas `shr1_shl1`, `and_fe_shr63`,
  `m5_shl1_shr63` and `clmulLow_shr63`.

  ## Main results

  * `getMem_set_slot`, `lo128_clmulB`, `hi128_clmulB`, `shr1_shl1`, `and_fe_shr63`, `m5_shl1_shr63`,
    `clmulLow_shr63`
  * `mulBlock`
-/

import Rv64mcFaithful.ProofF.Layout.FormEval.Cut
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.Proof.Field.Reverse
import Rv64mc.Proof.Field.ClmulLow
import Rv64mc.GenF.Tmpl.Verifier.Layout.Form.Evaluate
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Heap.Step

namespace Rv64mc.ProofF.Layout.FormEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared hiding lo128_join hi128_join bswap classMask_0 classMask_1 classMask_2 classMask_3 reverse_net
  swapBits
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Heap (toNat_neg)
open Rv64mc.Proof.Field.ClmulLow (classMask_0 classMask_1 classMask_2 classMask_3)
open Rv64mc.GenF.Verifier.Layout.Form.Evaluate (Link tmpl)

/-- A store to a frame slot `top + c` keeps the slot at offset `o` from `sp = top - 0x150`, `c` another slot. -/
theorem getMem_set_slot {M : MachineState} {top o v : Word} (c : Word) (h : 18446744073709551280#64 + o ≠ c) :
    (M.setMem (top + c) v).getMem (top + 18446744073709551280#64 + o) = M.getMem (top + 18446744073709551280#64 + o) :=
  MachineState.getMem_setMem_ne fun e => h (by rw [BitVec.add_assoc] at e; simpa using e)

/-- A carry-less product's low word, `Model.clmulLow`. -/
theorem lo128_clmulB (a b : BitVec 64) : lo128 (Model.clmul a b) = Model.clmulLow a b := by
  rw [Model.clmul]; exact lo128_join _ _

/-- A carry-less product's high word, the reversed operands' low product reversed and shifted. -/
theorem hi128_clmulB (a b : BitVec 64) :
    hi128 (Model.clmul a b) = (Model.clmulLow a.reverse b.reverse).reverse >>> 1 := by
  rw [Model.clmul]; exact hi128_join _ _

/-- A word's low bit cleared. -/
theorem shr1_shl1 (x : BitVec 64) : x >>> 1 <<< 1 = x &&& 0xfffffffffffffffe#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  interval_cases i <;> simp

/-- Bit 63 of a word with its low bit cleared. -/
theorem and_fe_shr63 (x : BitVec 64) : (x &&& 0xfffffffffffffffe#64) >>> 63 = x >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  interval_cases i <;> simp

/-- Bit 63 of a bit swap's last stage: only its shifted half reaches it. -/
theorem m5_shl1_shr63 (s : BitVec 64) : (s &&& 0x5555555555555555#64) <<< 1 >>> 63 =
    (s >>> 1 &&& 0x5555555555555555#64 ||| (s &&& 0x5555555555555555#64) <<< 1) >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_or]
  interval_cases i <;> simp

/-- **Bit 63 of `clmul_low`**: class 3's sum alone. -/
theorem clmulLow_shr63 (a b : BitVec 64) : Model.clmulLow a b >>> 63 =
    (((a &&& 0x1111111111111111#64) * (b &&& 0x8888888888888888#64) ^^^
      (a &&& 0x2222222222222222#64) * (b &&& 0x4444444444444444#64) ^^^
      (a &&& 0x4444444444444444#64) * (b &&& 0x2222222222222222#64) ^^^
      (a &&& 0x8888888888888888#64) * (b &&& 0x1111111111111111#64)) &&& 0x8888888888888888#64) >>> 63 := by
  simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_or]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 16384 in -- the simps over the register file after twenty updates
set_option maxHeartbeats 640000 in -- the product block: thirteen executor stretches and their namings
set_option rv_sym.heap true in
/-- **The product block meets `MulBlock`.** -/
theorem mulBlock {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) :
    MulBlock env p i := by
  intro Q ret top rest r M m0 regs ptrT nT v e h2 hW hFr hroom h16 hC hv he0 he1 hwin hal hrd0 hrd1 hk
  obtain ⟨hfr, hst, hcode⟩ := hFr
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23,
    c24, c25, c26⟩ := hC
  have hWM : WindowsH env top M := hW.after (by rw [hcode])
  have h15 : r .x15 = v.1 := by rw [← hv]
  have h16v : r .x16 = v.2 := by rw [← hv]
  have hR := And.intro h2 (And.intro h15 h16v)
  unfold At
  rv_introT hR
  -- the operands' reversals, the six low products and the three high products' reversals, as atoms
  obtain ⟨ra0, hra0⟩ : ∃ x, x = v.1.reverse := ⟨_, rfl⟩
  obtain ⟨rb0, hrb0⟩ : ∃ x, x = e.1.reverse := ⟨_, rfl⟩
  obtain ⟨lr0, hlr0⟩ : ∃ x, x = Model.clmulLow ra0 rb0 := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ x, x = Model.clmulLow v.1 e.1 := ⟨_, rfl⟩
  obtain ⟨h0, hh0⟩ : ∃ x, x = lr0.reverse := ⟨_, rfl⟩
  obtain ⟨ra1, hra1⟩ : ∃ x, x = v.2.reverse := ⟨_, rfl⟩
  obtain ⟨rb1, hrb1⟩ : ∃ x, x = e.2.reverse := ⟨_, rfl⟩
  obtain ⟨lr1, hlr1⟩ : ∃ x, x = Model.clmulLow ra1 rb1 := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ x, x = Model.clmulLow v.2 e.2 := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x, x = lr1.reverse := ⟨_, rfl⟩
  obtain ⟨ras, hras⟩ : ∃ x, x = (v.1 ^^^ v.2).reverse := ⟨_, rfl⟩
  obtain ⟨rbs, hrbs⟩ : ∃ x, x = (e.1 ^^^ e.2).reverse := ⟨_, rfl⟩
  obtain ⟨lrs, hlrs⟩ : ∃ x, x = Model.clmulLow ras rbs := ⟨_, rfl⟩
  obtain ⟨ls, hls⟩ : ∃ x, x = Model.clmulLow (v.1 ^^^ v.2) (e.1 ^^^ e.2) := ⟨_, rfl⟩
  obtain ⟨hs, hhs⟩ : ∃ x, x = lrs.reverse := ⟨_, rfl⟩
  have w16 := inWindow_iff.1 hwin
  rv_symTH hp stop [444]
  all_goals rw [c15]
  all_goals try (exact inWindow_iff.2 (by omega))
  all_goals try exact hal
  all_goals
    try (have e8 : (regs .x11 + r .x14 <<< 4 + 8#64).toNat = (regs .x11 + r .x14 <<< 4).toNat + 8 := by
            rw [BitVec.toNat_add]; have := (regs .x11 + r .x14 <<< 4).isLt; simp only [BitVec.toNat_ofNat]; omega
         first | exact inWindow_iff.2 (by rw [e8]; omega) | (rw [e8]; omega))
  have hE2 : ((M.setMem (top + 18446744073709551432#64) v.2).setMem (top + 18446744073709551424#64)
      (r .x12)).getMem (regs .x11 + r .x14 <<< 4 + 8#64) = e.2 := by
    have hs := hrd1.2.2
    have t1 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
    have t2 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t2]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t1]; omega)), he1]
  simp only [he0, hE2, c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x16 (v := ra0) ?_ ?_
  · rw [Tactic.rf_get_x16, hra0]; exact reverse_net v.1
  refine total_upd .x17 (v := rb0) ?_ ?_
  · rw [updReg_apply]; simp only [reduceCtorEq, ↓reduceIte, Tactic.rf_get_x17]
    rw [hrb0]; exact reverse_net e.1
  rv_symTH hp stop [548]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x10 (v := lr0) ?_ ?_
  · rv_mem
    rw [hlr0]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [624]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := l0) ?_ ?_
  · rv_mem
    rw [hl0]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [688]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x10 (v := h0) ?_ ?_
  · rv_mem; rw [hh0]; exact reverse_net _
  rv_symTH hp stop [882]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x16 (v := ra1) ?_ ?_
  · rv_mem; rw [hra1]; exact reverse_net _
  refine total_upd .x17 (v := rb1) ?_ ?_
  · rv_mem; rw [hrb1]; exact reverse_net _
  rv_symTH hp stop [986]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := lr1) ?_ ?_
  · rv_mem
    rw [hlr1]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1120]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x14 (v := l1) ?_ ?_
  · rv_mem
    rw [hl1]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1314]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x7 (v := ras) ?_ ?_
  · rv_mem; rw [hras]; exact reverse_net _
  refine total_upd .x12 (v := rbs) ?_ ?_
  · rv_mem; rw [hrbs, BitVec.xor_comm]; exact reverse_net _
  rv_symTH hp stop [1416]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x10 (v := lrs) ?_ ?_
  · rv_mem
    rw [hlrs]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1520]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x14 (v := h1) ?_ ?_
  · rv_mem; rw [hh1]; exact reverse_net _
  rv_symTH hp stop [1524]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := ls) ?_ ?_
  · rv_mem
    rw [hls]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1544]
  simp only [c18, c19, c20, c21, c22, c23, c24, c25, c26, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x10 (v := hs) ?_ ?_
  · rv_mem; rw [hhs]; exact reverse_net _
  rv_symTH hp stop [1620]
  apply hk
  · rv_mem; exact h2.symm ▸ rfl
  · rv_mem
    have hnet0 : swapBits 1 0x5555555555555555#64 (swapBits 2 0x3333333333333333#64
        (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap lr0))) = h0 := by rw [hh0]; exact reverse_net lr0
    have hnet1 : swapBits 1 0x5555555555555555#64 (swapBits 2 0x3333333333333333#64
        (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap lr1))) = h1 := by rw [hh1]; exact reverse_net lr1
    have hnets : swapBits 1 0x5555555555555555#64 (swapBits 2 0x3333333333333333#64
        (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap lrs))) = hs := by rw [hhs]; exact reverse_net lrs
    simp only [swapBits, bswap] at hnet0 hnet1 hnets
    refine Prod.ext ?_ ?_
    all_goals
      rw [show (858993459#64 + 858993459#64 <<< 32 : BitVec 64) = 0x3333333333333333#64 by decide]
      rw [show (1431655765#64 + 1431655765#64 <<< 32 : BitVec 64) = 0x5555555555555555#64 by decide]
      simp only [m5_shl1_shr63]
      try simp only [hnet0, hnet1, hnets]
      rw [Rv64mc.ProofF.Shared.eMul_eq_halves, lo128_clmulB, lo128_clmulB, lo128_clmulB, hi128_clmulB,
        hi128_clmulB, hi128_clmulB]
      rw [clmulLow_shr63 v.2 e.2]
      simp only [← hra0, ← hrb0, ← hlr0, ← hh0, ← hl0, ← hra1, ← hrb1, ← hlr1, ← hh1, ← hl1, ← hras,
        ← hrbs, ← hlrs, ← hhs, ← hls]
      simp only [Rv64mc.ProofF.Shared.reduce64, BitVec.ushiftRight_xor_distrib,
        BitVec.ushiftRight_or_distrib, BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_or_distrib, shr1_shl1,
        and_fe_shr63,
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 1 + 63 by decide),
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 63 + 63 by decide),
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 63 + 61 by decide),
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 63 + 60 by decide),
        BitVec.xor_zero, BitVec.zero_xor, BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.zero_or]
      ac_rfl
  · rv_mem; rfl
  · rv_mem; rfl
  · intro o hb1 hb2 hb3
    repeat rw [getMem_set_slot]
    all_goals
      intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  · refine ⟨?_, ?_, ?_⟩
    · rv_frameTH
    · rv_staticTH
    · simp only [MachineState.code_setMem]; exact hcode

end Rv64mc.ProofF.Layout.FormEval

/-- info: 'Rv64mc.ProofF.Layout.FormEval.mulBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FormEval.mulBlock
