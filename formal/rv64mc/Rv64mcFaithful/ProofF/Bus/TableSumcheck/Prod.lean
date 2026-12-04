/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Prod

  **`table_sumcheck`'s inlined weight product** (labels 326 to 1052, no call): the weight `w` at `a4 - 8`, `a4`
  times the factor `f` (its low limb in `a5`, its high limb `(-(v < h) & eqp[v].hi) ^ ch.hi` from `a0` and the frame),
  `Model.eMul w f` stored back; the inner loop's test at label 1052.

  The block computes `E`'s Karatsuba product with three inlined `clmul`s, each two inlined `clmul_low`s (the second on
  bit-reversed operands) and a reversal of that low product, then `reduce`, as `Form::evaluate`'s (`FormEval/Mul`),
  scheduled differently. The proof runs the executor in stretches and names by fresh variables the values the next
  stretch would otherwise copy.

  ## Main results

  * `prod_step`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Basic
import Rv64mcFaithful.ProofF.Layout.FormEval.Mul

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared hiding lo128_join hi128_join bswap classMask_0 classMask_1 classMask_2 classMask_3 reverse_net
  swapBits
open Rv64mc.ProofF.Bytecode.Evaluate (At Rd)
open Rv64mc.Proof.Field.ClmulLow (classMask_0 classMask_1 classMask_2 classMask_3)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)
open Rv64mc.ProofF.Layout.FormEval (lo128_clmulB hi128_clmulB shr1_shl1 and_fe_shr63 clmulLow_shr63 m5_shl1_shr63)

/-- A store to a frame slot `top + c` keeps the slot at offset `o` from `sp = top - 0x240`, `c` another slot. -/
theorem getMem_set_slot' {M : MachineState} {top o v : Word} (c : Word) (h : 18446744073709551040#64 + o ≠ c) :
    (M.setMem (top + c) v).getMem (top + 18446744073709551040#64 + o) = M.getMem (top + 18446744073709551040#64 + o) :=
  MachineState.getMem_setMem_ne fun e => h (by rw [BitVec.add_assoc] at e; simpa using e)

/-- A store to a word read through `Fr` keeps a frame slot below the saves. -/
theorem getMem_set_rd {env : EnvH} {M : MachineState} {top a o v : Word} (hr : Rd env top a)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (ho : o.toNat < 0x1d8) :
    (M.setMem a v).getMem (top + 18446744073709551040#64 + o) = M.getMem (top + 18446744073709551040#64 + o) := by
  refine MachineState.getMem_setMem_ne fun e => hr.2.2 ?_
  have t : (top + 18446744073709551040#64).toNat = top.toNat - 576 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have t2 : (top + 18446744073709551040#64 + o).toNat = top.toNat - 576 + o.toNat := by
    rw [BitVec.toNat_add, t]; have := top.isLt; omega
  rw [← e, t2]; omega

set_option linter.unusedSimpArgs false in -- one mask list for every stretch
set_option maxRecDepth 16384 in -- the simps over the register file after many updates
set_option maxHeartbeats 900000 in -- thirteen executor stretches over the inlined product
set_option rv_sym.heap true in
/-- **The product** (labels 326 to 1052): from the weight `w` at `wa - 8`, `wa` (`a4 = wa`), the factor's low limb in
`a5` and its high limb from `a0` (`v < h`) and the frame's `eqp[v].hi`, `ch.hi` (`0x0d8`, `0x0e0`), the run stores
`Model.eMul w f` at `wa - 8`, `wa`, sets `a1`, `a2`, `a3`, `a4` from the inner loop's frame words, keeps every frame
slot but the product's spills (`0x0f0` to `0x138`, `0x160`) and the memory outside the frame but the weight, and
branches at label 1052 to the coordinate's end (label 296) or the next table (label 1053). -/
theorem prod_step {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {M1 : MachineState}
    (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {r : Reg → Word} {M : MachineState} {w f : Model.Limbs} {wa : Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h14 : r .x14 = wa) (h15 : r .x15 = f.1)
    (hf2 : (0#64 - r .x10) &&& M.getMem (top + 18446744073709551256#64) ^^^
      M.getMem (top + 18446744073709551264#64) = f.2)
    (hw0 : M.getMem (wa + 18446744073709551608#64) = w.1) (hw1 : M.getMem wa = w.2)
    (hrd0 : Rd env top (wa + 18446744073709551608#64)) (hrd1 : Rd env top wa)
    (hs0 : (wa + 18446744073709551608#64).toNat < env.staticLo.toNat ∨
      env.staticHi.toNat ≤ (wa + 18446744073709551608#64).toNat)
    (hs1 : wa.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ wa.toNat)
    (hm : Masks top M) (hst : env.Static M) (hcode : M.code = M1.code)
    (hk : ∀ r' M', r' .x2 = r .x2 → r' .x11 = M.getMem (top + 18446744073709551368#64) →
      r' .x12 = M.getMem (top + 18446744073709551360#64) + 8#64 → r' .x13 = M.getMem (top + 18446744073709551272#64) →
      r' .x14 = wa + 16#64 →
      M'.getMem (wa + 18446744073709551608#64) = (Model.eMul w f).1 → M'.getMem wa = (Model.eMul w f).2 →
      (∀ o : Word, (o.toNat < 0xf0 ∨ 0x140 ≤ o.toNat) → o.toNat < 0x1d8 → o.toNat ≠ 0x160 →
        M'.getMem (top + 18446744073709551040#64 + o) = M.getMem (top + 18446744073709551040#64 + o)) →
      FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨
        a = wa + 18446744073709551608#64 ∨ a = wa) M M' → env.Static M' → M'.code = M.code →
      (r' .x12 = M.getMem (top + 18446744073709551240#64) → At p i Q ret top rest 592 r' M') ∧
      (¬ r' .x12 = M.getMem (top + 18446744073709551240#64) → At p i Q ret top rest 2106 r' M')) :
    At p i Q ret top rest 652 r M := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hm
  have hWM : WindowsH env top M := hW.after hcode
  obtain ⟨rw0, hrw0⟩ : ∃ x, x = w.1.reverse := ⟨_, rfl⟩
  obtain ⟨rf0, hrf0⟩ : ∃ x, x = f.1.reverse := ⟨_, rfl⟩
  obtain ⟨lr0, hlr0⟩ : ∃ x, x = Model.clmulLow rw0 rf0 := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ x, x = Model.clmulLow w.1 f.1 := ⟨_, rfl⟩
  obtain ⟨h0, hh0⟩ : ∃ x, x = lr0.reverse := ⟨_, rfl⟩
  obtain ⟨rw1, hrw1⟩ : ∃ x, x = w.2.reverse := ⟨_, rfl⟩
  obtain ⟨rf1, hrf1⟩ : ∃ x, x = f.2.reverse := ⟨_, rfl⟩
  obtain ⟨lr1, hlr1⟩ : ∃ x, x = Model.clmulLow rw1 rf1 := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ x, x = Model.clmulLow w.2 f.2 := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x, x = lr1.reverse := ⟨_, rfl⟩
  obtain ⟨rws, hrws⟩ : ∃ x, x = (w.2 ^^^ w.1).reverse := ⟨_, rfl⟩
  obtain ⟨rfs, hrfs⟩ : ∃ x, x = (f.2 ^^^ f.1).reverse := ⟨_, rfl⟩
  obtain ⟨lrs, hlrs⟩ : ∃ x, x = Model.clmulLow rws rfs := ⟨_, rfl⟩
  obtain ⟨ls, hls⟩ : ∃ x, x = Model.clmulLow (w.2 ^^^ w.1) (f.2 ^^^ f.1) := ⟨_, rfl⟩
  obtain ⟨hs, hhs⟩ : ∃ x, x = lrs.reverse := ⟨_, rfl⟩
  have hne : wa + 18446744073709551608#64 ≠ wa := by bv_omega
  have hnet1 : swapBits 1 0x5555555555555555#64 (swapBits 2 0x3333333333333333#64
      (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap lr1))) = h1 := by rw [hh1]; exact reverse_net lr1
  simp only [swapBits, bswap] at hnet1
  have hR := And.intro h2 (And.intro h14 h15)
  unfold At
  rv_introT hR
  rv_symTH hp stop [912]
  · exact hrd0.1
  · exact hrd1.1
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, hw0, hw1, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := rw0) ?_ ?_
  · rw [Tactic.rf_get_x11, hrw0]; exact reverse_net _
  refine total_upd .x13 (v := rf0) ?_ ?_
  · rw [updReg_apply]; simp only [reduceCtorEq, ↓reduceIte, Tactic.rf_get_x13]
    rw [hrf0]; exact reverse_net _
  rv_symTH hp stop [1018]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := lr0) ?_ ?_
  · rv_mem
    rw [hlr0]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  refine total_upd .x10 (v := f.2) ?_ ?_
  · rv_mem; exact hf2
  rv_symTH hp stop [1160]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x12 (v := l0) ?_ ?_
  · rv_mem
    rw [hl0]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1164]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := h0) ?_ ?_
  · rv_mem; rw [hh0]; exact reverse_net _
  rv_symTH hp stop [1358]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x13 (v := rw1) ?_ ?_
  · rv_mem; rw [hrw1]; exact reverse_net _
  refine total_upd .x15 (v := rf1) ?_ ?_
  · rv_mem; rw [hrf1]; exact reverse_net _
  rv_symTH hp stop [1460]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x13 (v := lr1) ?_ ?_
  · rv_mem
    rw [hlr1]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1528]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := l1) ?_ ?_
  · rv_mem
    rw [hl1]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1792]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := rws) ?_ ?_
  · rv_mem; rw [hrws]; exact reverse_net _
  refine total_upd .x13 (v := rfs) ?_ ?_
  · rv_mem; rw [hrfs]; exact reverse_net _
  rv_symTH hp stop [1902]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x10 (v := lrs) ?_ ?_
  · rv_mem
    rw [hlrs]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1962]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x16 (v := h1) ?_ ?_
  · rv_mem; rw [hh1]; exact reverse_net _
  rv_symTH hp stop [1998]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := ls) ?_ ?_
  · rv_mem
    rw [hls]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [2022]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x12 (v := hs) ?_ ?_
  · rv_mem; rw [hhs]; exact reverse_net _
  rv_symTH hp stop [592, 2106]
  · exact hrd0.1
  · exact (hWM.after (by simp only [MachineState.code_setMem])).noCodeAt hrd0.1 (by decide)
  · exact hrd1.1
  · exact (hWM.after (by simp only [MachineState.code_setMem])).noCodeAt hrd1.1 (by decide)
  all_goals
    first
    | refine (hk _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 hc
    | refine (hk _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 hc
    · rv_mem; rw [h2]
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_mem; rfl
    · rw [MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq]
      rw [Rv64mc.ProofF.Shared.eMul_eq_halves', lo128_clmulB, lo128_clmulB, lo128_clmulB, hi128_clmulB,
        hi128_clmulB, hi128_clmulB]
      rw [clmulLow_shr63 w.2 f.2]
      simp only [← hrw0, ← hrf0, ← hlr0, ← hh0, ← hl0, ← hrw1, ← hrf1, ← hlr1, ← hh1, ← hl1, ← hrws, ← hrfs,
        ← hlrs, ← hhs, ← hls]
      simp only [Rv64mc.ProofF.Shared.reduce64, BitVec.ushiftRight_xor_distrib,
        BitVec.ushiftRight_or_distrib, BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_or_distrib, shr1_shl1,
        and_fe_shr63,
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 1 + 63 by decide),
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 63 + 63 by decide),
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 63 + 61 by decide),
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 63 + 60 by decide),
        BitVec.xor_zero, BitVec.zero_xor, BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.zero_or]
      ac_rfl
    · rw [MachineState.getMem_setMem_eq]
      simp only [m5_shl1_shr63]
      simp only [hnet1]
      rw [Rv64mc.ProofF.Shared.eMul_eq_halves', lo128_clmulB, lo128_clmulB, lo128_clmulB, hi128_clmulB,
        hi128_clmulB, hi128_clmulB]
      rw [clmulLow_shr63 w.2 f.2]
      simp only [← hrw0, ← hrf0, ← hlr0, ← hh0, ← hl0, ← hrw1, ← hrf1, ← hlr1, ← hh1, ← hl1, ← hrws, ← hrfs,
        ← hlrs, ← hhs, ← hls]
      simp only [Rv64mc.ProofF.Shared.reduce64, BitVec.ushiftRight_xor_distrib,
        BitVec.ushiftRight_or_distrib, BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_or_distrib, shr1_shl1,
        and_fe_shr63,
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 1 + 63 by decide),
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 63 + 63 by decide),
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 63 + 61 by decide),
        Rv64mc.ProofF.Shared.shr_shr_zero _ (show 64 ≤ 63 + 60 by decide),
        BitVec.xor_zero, BitVec.zero_xor, BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.zero_or]
      ac_rfl
    · intro o hb1 hb2 hb3
      rw [getMem_set_rd hrd1 hroom hb2, getMem_set_rd hrd0 hroom hb2]
      repeat rw [getMem_set_slot']
      all_goals
        intro e; have := congrArg BitVec.toNat e
        rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
    · rv_frameTH
      all_goals first | (refine Or.inl ?_; rv_closeTH; done) | (right; simp only [or_true, true_or])
    · rv_staticTH
    · simp only [MachineState.code_setMem]

end Rv64mc.ProofF.Bus.TableSumcheck

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.prod_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.prod_step
