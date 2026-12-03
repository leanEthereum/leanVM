/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalK

  **`verifier::multilinear::multilinear_eval::<K>` meets `MultilinearEvalKC`** over any program holding its template,
  given `clmul`'s class mask in `env.data`; and at the faithful image (`total_image`).

  The image's one straight line computes `k0 + (k0 + k1) r` with `E::mul` of `(k0 ^^^ k1, 0)` by `r` inlined: the
  bit reversals of `r1 ^^^ r0`, `r0` and `d = k1 ^^^ k0`, four inlined `clmul_low`s (`d r0` and `d (r0 ^^^ r1)`, and
  the same of the reversals), the reversals of the high products, the two reductions, and the result's three words
  at `sret`. The executor is stopped ten times and each value named by its Model form (`total_upd`): the reversals by
  `reverse_net`, the mask by `getMem_data`, the products by `ac_rfl` against `Model.clmulLow`. The slot lies in the
  heap or the caller's stack (`DstOk`), so apart from the frame (`hsep`), which the executor needs to read the saved
  registers back past the result's stores. The result closes by `mle_eq`, `mleK_eq`, `field_norm`, the shifts
  merged, and `ac_rfl`.

  ## Main results

  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalK.Blocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.GenF.Link.Verifier.Multilinear
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalK

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Field Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Multilinear.MultilinearEvalK (Link tmpl)

-- one executor run over 492 instructions in ten stretches, nine registers named at the stops
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **`multilinear_eval::<K>` meets `MultilinearEvalKC`**, with its 240 bytes of frame, from the class mask
`0x8888…` in `env.data`. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data) (hn : 240 ≤ need) :
    MultilinearEvalKC env p i need := by
  rw [← hL.d_c8_d07a1b83] at hd
  rv_autoTH hp stop [150]
  have hsep : top.toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ env.stackLimit.toNat := by
    have hf := hpre_9.winFacts
    unfold WinFacts at hf
    rw [hpre_2] at hpre_6
    simp only [GenF.Layouts.ResultE.byteSize] at hpre_6
    omega
  have hx24 : (regs .x10).toNat + 24 ≤ 0xc0000000 := by
    have := inWindow_iff.1 hpre_7
    simp only [GenF.Layouts.ResultE.byteSize] at this
    omega
  refine total_upd .x11 (v := (regs .x14 ^^^ regs .x13).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [258]
  refine total_upd .x23 (v := (regs .x13).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [318]
  all_goals try (with_reducible exact (hpre_9.data_ok _ hd).1)
  all_goals try (with_reducible exact (hpre_9.data_ok _ hd).2)
  refine total_upd .x6 (v := 0x8888888888888888#64) ?_ ?_
  · rv_mem
    rw [getMem_data hd]
    rv_staticTH
  rv_symTH hp stop [362]
  refine total_upd .x19 (v := (regs .x12 ^^^ regs .x11).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [532]
  refine total_upd .x10 (v := Model.clmulLow (regs .x13).reverse (regs .x12 ^^^ regs .x11).reverse) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [610]
  refine total_upd .x13 (v := Model.clmulLow (regs .x13) (regs .x12 ^^^ regs .x11)) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [672]
  refine total_upd .x10
    (v := (Model.clmulLow (regs .x13).reverse (regs .x12 ^^^ regs .x11).reverse).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net (Model.clmulLow _ _)]
    simp only [swapBits, bswap]
  rv_symTH hp stop [792]
  refine total_upd .x15
    (v := Model.clmulLow (regs .x14 ^^^ regs .x13).reverse (regs .x12 ^^^ regs .x11).reverse) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [894]
  refine total_upd .x11 (v := Model.clmulLow (regs .x14 ^^^ regs .x13) (regs .x12 ^^^ regs .x11)) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  refine total_upd .x12
    (v := (Model.clmulLow (regs .x14 ^^^ regs .x13).reverse (regs .x12 ^^^ regs .x11).reverse).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net (Model.clmulLow _ _)]
    simp only [swapBits, bswap]
  rv_symTH hp
  · show FrameW _ _ _
    rv_frameTH
  · rw [mle_eq]
    simp only [limbs_mle, mleK_eq, GenF.Layouts.ResultE.Ok.tag, Nat.reduceAdd]
    rv_mem
    refine ⟨trivial, ?_, ?_⟩
    all_goals
      simp only [BitVec.xor_comm (regs .x12) (regs .x11), BitVec.xor_comm (regs .x14) (regs .x13)]
      field_norm
      simp only [← BitVec.shiftRight_add, Nat.reduceAdd, shr64, BitVec.xor_zero, BitVec.zero_xor,
        BitVec.zero_shiftLeft]
      ac_rfl
open MachineChecked.RiscV.Lift in
/-- **`multilinear_eval::<K>` of the faithful image meets `MultilinearEvalKC`**, for every `need` at least its own
(`GenF.Needs`' 240), given `clmul`'s class mask `0x8888…` at `0xa0000348` in `env.data`. -/
theorem total_image (env : EnvH) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hn : 240 ≤ need) :
    MultilinearEvalKC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.MultilinearEvalK need :=
  total GenF.Verifier.Multilinear.MultilinearEvalK.tmpl_eq GenF.Verifier.Multilinear.MultilinearEvalK.wf hd hn

end Rv64mc.ProofF.Multilinear.MultilinearEvalK

/--
info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalK.total_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalK.total_image

/-- info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalK.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalK.total
