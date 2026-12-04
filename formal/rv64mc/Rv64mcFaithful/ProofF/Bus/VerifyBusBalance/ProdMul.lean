/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ProdMul

  **Parts B14 to B19 of `verify_bus_balance`, the products' inlined `E` product** (wave B2), labels 1013 to 1777:
  the running product `a` (`x5`, `x28`) times the child's value `b` under the cursor (`x12 - 8`, `x12`),
  `Model.eMul a b`, the cursor advanced by 16, the masks reloaded, then back to label 1013 or on to label 988.

  The block is Karatsuba's three inlined `clmul`s, each two inlined `clmul_low`s (the second on bit-reversed operands)
  and a reversal of that low product, then `reduce`, as `table_sumcheck`'s weight product (`TableSumcheck/Prod`) and
  `Form::evaluate`'s (`Layout/FormEval/Mul`), scheduled differently. The proof runs the executor in fourteen stretches
  (`rv_symTH … stop [pc]`) and between them names by fresh variables the values the next stretch would otherwise copy:
  the operands' reversals (`reverse_net`), the six `clmul_low`s (`Model.clmulLow`, by `ac_rfl`), the three reversed
  high products, and the second product's partial reversal `s1`, whose top bit the code reads apart (`hm5`). The
  blocks B15 to B18 (entries 1141, 1269, 1397, 1525, 1653) are stretches inside this one proof, so they need no cut.
  Every store is a spill into `sp + 0x188` to `sp + 0x1c8` (`ProdSpill`).

  ## Main definitions

  * `ProdSpill`

  ## Main results

  * `prod_mul`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Products
import Rv64mcFaithful.ProofF.Layout.FormEval.Mul
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Basic

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared hiding lo128_join hi128_join bswap classMask_0 classMask_1 classMask_2 classMask_3 reverse_net
  swapBits
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.Proof.Field.ClmulLow (classMask_0 classMask_1 classMask_2 classMask_3)
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Layout.FormEval (lo128_clmulB hi128_clmulB shr1_shl1 and_fe_shr63 clmulLow_shr63 m5_shl1_shr63)

/-- **The product's spills**: the words `sp + 0x188` to `sp + 0x1c8` (`sp = top - 0x5d0`). -/
def ProdSpill (top a : Word) : Prop := top.toNat - 0x5d0 + 0x188 ≤ a.toNat ∧ a.toNat ≤ top.toNat - 0x5d0 + 0x1c8

set_option linter.unusedSimpArgs false in -- one constants list for every stretch
set_option maxRecDepth 16384 in -- the simps over the register file after many updates
set_option maxHeartbeats 500000 in -- fourteen executor stretches over the inlined product
set_option rv_sym.heap true in
/-- **The product** (labels 1013 to 1777): from the running product `a` in `x5`, `x28`, the value `b` at `x12 - 8`,
`x12` (off the spill slot `sp + 0x1c8`), the masks in their registers and frame words, the run sets `x5`, `x28` to
`Model.eMul a b`, advances `x12` by 16, loads the end `sp + 0x180` into `x10`, reloads the masks, writes only the
spills, and branches at label 1776 to label 1013 (not at the end) or 988 (at the end). -/
theorem prod_mul {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame}
    (hp : p[i]? = some (tmpl L))
    (hroom : env.stackLimit.toNat + 0x5d0 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {r : Reg → Word} {M : MachineState} {a b : Model.Limbs} (hW : WindowsH env top M)
    (h2 : r .x2 = top + 18446744073709550128#64) (h5 : r .x5 = a.1) (h28 : r .x28 = a.2)
    (hb0 : M.getMem (r .x12 + 18446744073709551608#64) = b.1) (hb1 : M.getMem (r .x12) = b.2)
    (hw0 : inWindow (r .x12 + 18446744073709551608#64) 8 = true) (hw1 : inWindow (r .x12) 8 = true)
    (ha0 : (r .x12 + 18446744073709551608#64).toNat % 8 = 0) (ha1 : (r .x12).toNat % 8 = 0)
    (hd0 : r .x12 + 18446744073709551608#64 ≠ top + 18446744073709550584#64)
    (hd1 : r .x12 ≠ top + 18446744073709550584#64)
    (h23 : r .x23 = 0x1111111111111111#64) (h22 : r .x22 = 0x2222222222222222#64)
    (h19 : r .x19 = 0x4444444444444444#64) (h8 : r .x8 = 0x8888888888888888#64)
    (h20 : r .x20 = 0xff000000#64) (h25 : r .x25 = 0xff00#64) (h21 : r .x21 = 0xff0000#64)
    (c168 : M.getMem (top + 18446744073709550488#64) = 0x55555555#64)
    (c170 : M.getMem (top + 18446744073709550496#64) = 0x33333333#64)
    (c178 : M.getMem (top + 18446744073709550504#64) = 0x0f0f0f0f#64)
    (c1d0 : M.getMem (top + 18446744073709550592#64) = 0xff000000#64)
    (c1d8 : M.getMem (top + 18446744073709550600#64) = 0xff00#64)
    (c1e0 : M.getMem (top + 18446744073709550608#64) = 0x1111111111111111#64)
    (c1e8 : M.getMem (top + 18446744073709550616#64) = 0x2222222222222222#64)
    (c1f0 : M.getMem (top + 18446744073709550624#64) = 0x8888888888888888#64)
    (c1f8 : M.getMem (top + 18446744073709550632#64) = 0x4444444444444444#64)
    (hk : ∀ (r' : Reg → Word) (M' : MachineState), r' .x2 = r .x2 → (r' .x5, r' .x28) = Model.eMul a b →
      r' .x12 = r .x12 + 16#64 → r' .x10 = M.getMem (top + 18446744073709550512#64) →
      r' .x23 = 0x1111111111111111#64 → r' .x22 = 0x2222222222222222#64 → r' .x19 = 0x4444444444444444#64 →
      r' .x8 = 0x8888888888888888#64 → r' .x20 = 0xff000000#64 → r' .x25 = 0xff00#64 → r' .x21 = 0xff0000#64 →
      FrameW (ProdSpill top) M M' → M'.code = M.code →
      (r .x12 + 16#64 ≠ M.getMem (top + 18446744073709550512#64) → At p i Q ret top rest 2026 r' M') ∧
      (r .x12 + 16#64 = M.getMem (top + 18446744073709550512#64) → At p i Q ret top rest 1976 r' M')) :
    At p i Q ret top rest 2026 r M := by
  obtain ⟨ra0, hra0⟩ : ∃ x, x = a.1.reverse := ⟨_, rfl⟩
  obtain ⟨rb0, hrb0⟩ : ∃ x, x = b.1.reverse := ⟨_, rfl⟩
  obtain ⟨lr0, hlr0⟩ : ∃ x, x = Model.clmulLow ra0 rb0 := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ x, x = Model.clmulLow a.1 b.1 := ⟨_, rfl⟩
  obtain ⟨h0, hh0⟩ : ∃ x, x = lr0.reverse := ⟨_, rfl⟩
  obtain ⟨ra1, hra1⟩ : ∃ x, x = a.2.reverse := ⟨_, rfl⟩
  obtain ⟨rb1, hrb1⟩ : ∃ x, x = b.2.reverse := ⟨_, rfl⟩
  obtain ⟨lr1, hlr1⟩ : ∃ x, x = Model.clmulLow ra1 rb1 := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ x, x = Model.clmulLow a.2 b.2 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ x, x = swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap lr1)) :=
    ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x, x = lr1.reverse := ⟨_, rfl⟩
  have hnet1 : s1 >>> 1 &&& 0x5555555555555555#64 ||| (s1 &&& 0x5555555555555555#64) <<< 1 = h1 := by
    rw [hs1, hh1]; exact reverse_net lr1
  have hm5 : (s1 &&& 0x5555555555555555#64) <<< 1 >>> 63 = h1 >>> 63 := by rw [m5_shl1_shr63, hnet1]
  obtain ⟨ras, hras⟩ : ∃ x, x = (a.1 ^^^ a.2).reverse := ⟨_, rfl⟩
  obtain ⟨rbs, hrbs⟩ : ∃ x, x = (b.1 ^^^ b.2).reverse := ⟨_, rfl⟩
  obtain ⟨lrs, hlrs⟩ : ∃ x, x = Model.clmulLow ras rbs := ⟨_, rfl⟩
  obtain ⟨ls, hls⟩ : ∃ x, x = Model.clmulLow (a.1 ^^^ a.2) (b.1 ^^^ b.2) := ⟨_, rfl⟩
  obtain ⟨hs, hhs⟩ : ∃ x, x = lrs.reverse := ⟨_, rfl⟩
  have hq : Model.clmulLow a.2 b.2 >>> 63 = (((b.2 &&& 0x8888888888888888#64) * (a.2 &&& 0x1111111111111111#64) ^^^
      (b.2 &&& 0x4444444444444444#64) * (a.2 &&& 0x2222222222222222#64) ^^^
      ((b.2 &&& 0x2222222222222222#64) * (a.2 &&& 0x4444444444444444#64) ^^^
        (b.2 &&& 0x1111111111111111#64) * (a.2 &&& 0x8888888888888888#64))) &&& 0x8888888888888888#64) >>> 63 := by
    rw [clmulLow_shr63]; ac_rfl
  have n0f : 252645135#64 + 252645135#64 <<< 32 = 0x0f0f0f0f0f0f0f0f#64 := by decide
  have n33 : 858993459#64 + 858993459#64 <<< 32 = 0x3333333333333333#64 := by decide
  have n55 : 1431655765#64 + 1431655765#64 <<< 32 = 0x5555555555555555#64 := by decide
  have hR := And.intro h2 (And.intro h5 (And.intro h28 (And.intro h23 (And.intro h22 (And.intro h19
    (And.intro h8 (And.intro h20 (And.intro h25 h21))))))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [2270]
  · simp only [hw0]
  · simp only [hw1]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x10 (v := ra0) ?_ ?_
  · rv_mem
    exact (reverse_net _).trans hra0.symm
  refine total_upd .x8 (v := rb0) ?_ ?_
  · rv_mem; exact (reverse_net _).trans hrb0.symm
  rv_symTH hp stop [2390]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x11 (v := lr0) ?_ ?_
  · rv_mem
    rw [hlr0]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [2554]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x12 (v := l0) ?_ ?_
  · rv_mem
    rw [hl0]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [2558]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x11 (v := h0) ?_ ?_
  · rv_mem; exact (reverse_net _).trans hh0.symm
  rv_symTH hp stop [2760]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x17 (v := ra1) ?_ ?_
  · rv_mem; exact (reverse_net _).trans hra1.symm
  refine total_upd .x6 (v := rb1) ?_ ?_
  · rv_mem; exact (reverse_net _).trans hrb1.symm
  rv_symTH hp stop [2880]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x11 (v := lr1) ?_ ?_
  · rv_mem
    rw [hlr1]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [3002]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x10 (v := l1) ?_ ?_
  · rv_mem
    rw [hl1]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [3036]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x10 (v := s1) ?_ ?_
  · rv_mem; rw [hs1]; simp only [swapBits, bswap]
  rv_symTH hp stop [3230]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x10 (v := ras) ?_ ?_
  · rv_mem; exact (reverse_net _).trans hras.symm
  refine total_upd .x5 (v := rbs) ?_ ?_
  · rv_mem; rw [hrbs, BitVec.xor_comm b.1 b.2]; exact reverse_net _
  rv_symTH hp stop [3354]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x10 (v := lrs) ?_ ?_
  · rv_mem
    rw [hlrs]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [3440]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x15 (v := h1) ?_ ?_
  · rv_mem; exact hnet1
  rv_symTH hp stop [3456]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x11 (v := ls) ?_ ?_
  · rv_mem
    rw [hls]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [3480]
  simp only [hb0, hb1, c168, c170, c178, c1d0, c1d8, c1e0, c1e8, c1f0, c1f8, n0f, n33, n55]
  refine total_upd .x10 (v := hs) ?_ ?_
  · rv_mem; exact (reverse_net _).trans hhs.symm
  rv_symTH hp stop [2026, 1976]
  all_goals
    first
    | refine (hk _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 hc
    | refine (hk _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 hc
    · rv_mem; exact h2.symm
    · refine Prod.ext ?_ ?_
      all_goals
        rv_mem
        try simp only [hm5]
        rw [Rv64mc.ProofF.Shared.eMul_eq_halves, lo128_clmulB, lo128_clmulB, lo128_clmulB, hi128_clmulB,
          hi128_clmulB, hi128_clmulB]
        rw [hq]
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
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_frameTH
    · simp only [MachineState.code_setMem]

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.prod_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prod_mul

end Rv64mc.ProofF.Bus.VerifyBusBalance
