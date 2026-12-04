/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Prod

  **`Bytecode::evaluate`'s inlined `E * K`** (labels 185 to 648, no call): the member's positions' sum `x` times its
  word `w`, `Model.mulKE`'s limbs `(baseMul x.1 w, baseMul x.2 w)`, added to the block value in the frame.

  Each `base_mul` is inlined as `clmul_low` twice (the second on the bit-reversed operands, the reversed word shared
  by both limbs) and the reduction. The proof runs the executor in eight stretches (`rv_symTH … stop [pc]`) and names
  by fresh variables the values the next stretch would otherwise copy: the reversals (`reverse_net`), the four
  `clmul_low`s (`clmulLow_lit`, `ac_rfl`) and the reversed high products; at the end `baseMul_code` matches the
  reduction the code computes.

  ## Main results

  * `clmulLow_lit`, `baseMul_code`, `prod_step`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Basic
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Heap.Step

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)

/-- `clmul_low` on the class masks' literals. -/
theorem clmulLow_lit (a b : BitVec 64) : Model.clmulLow a b =
    (((a &&& 0x1111111111111111#64) * (b &&& 0x1111111111111111#64) ^^^
      (a &&& 0x2222222222222222#64) * (b &&& 0x8888888888888888#64) ^^^
      (a &&& 0x4444444444444444#64) * (b &&& 0x4444444444444444#64) ^^^
      (a &&& 0x8888888888888888#64) * (b &&& 0x2222222222222222#64)) &&& 0x1111111111111111#64) |||
    (((a &&& 0x1111111111111111#64) * (b &&& 0x2222222222222222#64) ^^^
      (a &&& 0x2222222222222222#64) * (b &&& 0x1111111111111111#64) ^^^
      (a &&& 0x4444444444444444#64) * (b &&& 0x8888888888888888#64) ^^^
      (a &&& 0x8888888888888888#64) * (b &&& 0x4444444444444444#64)) &&& 0x2222222222222222#64) |||
    (((a &&& 0x1111111111111111#64) * (b &&& 0x4444444444444444#64) ^^^
      (a &&& 0x2222222222222222#64) * (b &&& 0x2222222222222222#64) ^^^
      (a &&& 0x4444444444444444#64) * (b &&& 0x1111111111111111#64) ^^^
      (a &&& 0x8888888888888888#64) * (b &&& 0x8888888888888888#64)) &&& 0x4444444444444444#64) |||
    (((a &&& 0x1111111111111111#64) * (b &&& 0x8888888888888888#64) ^^^
      (a &&& 0x2222222222222222#64) * (b &&& 0x4444444444444444#64) ^^^
      (a &&& 0x4444444444444444#64) * (b &&& 0x2222222222222222#64) ^^^
      (a &&& 0x8888888888888888#64) * (b &&& 0x1111111111111111#64)) &&& 0x8888888888888888#64) := by
  simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]

/-- **`base_mul` as the inlined code computes it**: the low product, and the reduction of the high one (the reversed
operands' low product reversed and shifted), its top bit's term dropped. -/
theorem baseMul_code (a b : BitVec 64) : Model.baseMul a b =
    Model.clmulLow a b ^^^
      (((Model.clmulLow a.reverse b.reverse).reverse >>> 61 ^^^ (Model.clmulLow a.reverse b.reverse).reverse >>> 62 ^^^
          (Model.clmulLow a.reverse b.reverse).reverse >>> 1) <<< 1 ^^^
        (((Model.clmulLow a.reverse b.reverse).reverse >>> 61 ^^^
            (Model.clmulLow a.reverse b.reverse).reverse >>> 62 ^^^
            (Model.clmulLow a.reverse b.reverse).reverse >>> 1) <<< 3 ^^^
          ((Model.clmulLow a.reverse b.reverse).reverse >>> 61 ^^^
            (Model.clmulLow a.reverse b.reverse).reverse >>> 62 ^^^
            (Model.clmulLow a.reverse b.reverse).reverse >>> 1) <<< 4) ^^^
        ((Model.clmulLow a.reverse b.reverse).reverse >>> 61 ^^^ (Model.clmulLow a.reverse b.reverse).reverse >>> 62 ^^^
          (Model.clmulLow a.reverse b.reverse).reverse >>> 1)) := by
  generalize hh : (Model.clmulLow a.reverse b.reverse).reverse = h
  have e1 : Model.baseMul a b = reduce64 (Model.clmulLow a b) (h >>> 1) := by
    rw [Model.baseMul, reduce_eq_reduce64, Model.clmul, lo128_join, hi128_join, hh]
  have hz : h >>> 64 = 0#64 := BitVec.ushiftRight_eq_zero (by decide)
  rw [e1]
  simp only [reduce64, ← BitVec.shiftRight_add, Nat.reduceAdd, hz, BitVec.zero_xor]
  have e2 : h >>> 1 ^^^ (h >>> 62 ^^^ h >>> 61) = h >>> 61 ^^^ h >>> 62 ^^^ h >>> 1 := by ac_rfl
  simp only [e2]
  ac_rfl

set_option linter.unusedSimpArgs false in -- one mask list for every stretch
set_option maxHeartbeats 425000 in -- nine executor stretches over the inlined products
set_option maxRecDepth 16384 in -- the simps over the register file after many updates
set_option rv_sym.heap true in
/-- **The product** (labels 185 to 648): from the positions' sum `x` in `(a5, t0)` and the member's word `w` at
`a7`, the block value's limbs at `0x100`, `0x0f8` get `^= baseMul x.1 w`, `^= baseMul x.2 w`, `t1 + 1`; the loop
test against the members' count at `0x088` goes to label 96 (the block's last member) or back to 649. -/
theorem prod_step {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {M1 : MachineState}
    (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {r : Reg → Word} {M : MachineState} {x a : Model.Limbs} {w : Word}
    (h2 : r .x2 = top + 18446744073709551152#64) (h15 : r .x15 = x.1) (h5 : r .x5 = x.2)
    (hw : M.getMem (r .x17) = w) (hrd : Rd env top (r .x17))
    (hm : Masks top M) (ha1 : M.getMem (top + 18446744073709551408#64) = a.1)
    (ha2 : M.getMem (top + 18446744073709551400#64) = a.2) (hfr : Fr env top M1 M)
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551152#64 → r' .x6 = r .x6 + 1#64 →
      M'.getMem (top + 18446744073709551408#64) = a.1 ^^^ Model.baseMul x.1 w →
      M'.getMem (top + 18446744073709551400#64) = a.2 ^^^ Model.baseMul x.2 w → Keep top M M' → Fr env top M1 M' →
      (r' .x6 = M.getMem (top + 18446744073709551288#64) → At p i Q ret top rest 192 r' M') ∧
      (¬ r' .x6 = M.getMem (top + 18446744073709551288#64) → At p i Q ret top rest 1298 r' M')) :
    At p i Q ret top rest 370 r M := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hm
  have hWM : WindowsH env top M := hW.after hfr.2.2
  have hst := hfr.2.1
  obtain ⟨rx0, hrx0⟩ : ∃ y, y = x.1.reverse := ⟨_, rfl⟩
  obtain ⟨rw, hrw⟩ : ∃ y, y = w.reverse := ⟨_, rfl⟩
  obtain ⟨lr0, hlr0⟩ : ∃ y, y = Model.clmulLow rx0 rw := ⟨_, rfl⟩
  obtain ⟨h0r, hh0r⟩ : ∃ y, y = lr0.reverse := ⟨_, rfl⟩
  obtain ⟨lo0, hlo0⟩ : ∃ y, y = Model.clmulLow x.1 w := ⟨_, rfl⟩
  obtain ⟨rx1, hrx1⟩ : ∃ y, y = x.2.reverse := ⟨_, rfl⟩
  obtain ⟨lr1, hlr1⟩ : ∃ y, y = Model.clmulLow rx1 rw := ⟨_, rfl⟩
  obtain ⟨h1r, hh1r⟩ : ∃ y, y = lr1.reverse := ⟨_, rfl⟩
  obtain ⟨lo1, hlo1⟩ : ∃ y, y = Model.clmulLow x.2 w := ⟨_, rfl⟩
  have hR := And.intro h2 (And.intro h15 h5)
  unfold At
  rv_introT hR
  rv_symTH hp stop [646]
  · exact hrd.1
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, hw, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x12 (v := rx0) ?_ ?_
  · rw [Tactic.rf_get_x12, hrx0]; exact reverse_net _
  refine total_upd .x30 (v := rw) ?_ ?_
  · rw [updReg_apply]; simp only [reduceCtorEq, ↓reduceIte, Tactic.rf_get_x30]
    rw [hrw]; exact reverse_net _
  rv_symTH hp stop [756]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x10 (v := lr0) ?_ ?_
  · rv_mem
    rw [hlr0, clmulLow_lit]
    ac_rfl
  rv_symTH hp stop [886]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x10 (v := h0r) ?_ ?_
  · rv_mem; rw [hh0r]; exact reverse_net _
  rv_symTH hp stop [896]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := lo0) ?_ ?_
  · rv_mem
    rw [hlo0, clmulLow_lit]
    ac_rfl
  rv_symTH hp stop [1024]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x15 (v := rx1) ?_ ?_
  · rv_mem; rw [hrx1]; exact reverse_net _
  rv_symTH hp stop [1130]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x10 (v := lr1) ?_ ?_
  · rv_mem
    rw [hlr1, clmulLow_lit]
    ac_rfl
  rv_symTH hp stop [1238]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, BitVec.reduceShiftLeft, BitVec.reduceAdd]
  refine total_upd .x11 (v := lo1) ?_ ?_
  · rv_mem
    rw [hlo1, clmulLow_lit]
    ac_rfl
  refine total_upd .x10 (v := h1r) ?_ ?_
  · rv_mem; rw [hh1r]; exact reverse_net _
  have hb0 := baseMul_code x.1 w
  have hb1 := baseMul_code x.2 w
  rw [← hrx0, ← hrw, ← hlr0, ← hh0r, ← hlo0] at hb0
  rw [← hrx1, ← hrw, ← hlr1, ← hh1r, ← hlo1] at hb1
  rv_symTH hp stop [192, 1298]
  all_goals
    first
    | refine (hk _ _ ?_ ?_ ?_ ?_ ?_ ?_).1 hc
    | refine (hk _ _ ?_ ?_ ?_ ?_ ?_ ?_).2 hc
    · rv_mem; rfl
    · rv_mem; rfl
    · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      rw [ha1, hb0]; generalize (h0r >>> 61 ^^^ h0r >>> 62 ^^^ h0r >>> 1) = V; ac_rfl
    · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      rw [ha2, hb1]; generalize (h1r >>> 61 ^^^ h1r >>> 62 ^^^ h1r >>> 1) = V; ac_rfl
    · simp (disch := decide) only [Keep, keepOffs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, getMem_setMem_off, and_self]
    · refine Fr.trans hfr ⟨?_, ?_, ?_⟩
      · rv_frameTH
      · rv_staticTH
      · simp only [MachineState.code_setMem]

end Rv64mc.ProofF.Bytecode.Evaluate

/-- info: 'Rv64mc.ProofF.Bytecode.Evaluate.prod_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bytecode.Evaluate.prod_step
