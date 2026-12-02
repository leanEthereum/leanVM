/-
  Rv64mcFaithful.ProofF.Field.Clmul

  **`verifier::field::clmul` meets `ClmulC`** over any program holding its template, given its one constant (the
  class mask `0x8888…`) in `env.data`; and at the faithful image (`total_image`).

  At O3 `clmul_low` is inlined twice and the two bit reversals of the operands are interleaved with the first
  product's sixteen multiplications. The proof runs the executor in four stretches (`rv_autoTH … stop`, `rv_symTH`)
  and, between them, names three registers by their Model values (`total_upd`): the loaded mask, the operands'
  reversals (`reverse_net`, closed by `simp only [swapBits, bswap]`) and the reversed operands' product
  (`Model.clmulLow`, by `ac_rfl`). The results then close as the legacy proof's did: the low word by `ac_rfl` against
  `Model.clmulLow`, the high word by `reverse_net`.

  ## Main results

  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel
import Rv64mc.GenF.Link.Verifier.Field
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Field.Clmul

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.GenF.Verifier.Field.Clmul (Link tmpl)

/-- **`clmul` meets `ClmulC`**, with its 160 bytes of frame, from the class mask `0x8888…` in `env.data`. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data) (hn : 160 ≤ need) :
    ClmulC env p i need := by
  rw [← hL.d_c8_d07a1b83] at hd
  rv_autoTH hp stop [50]
  · exact (hpre_6.data_ok _ hd).1
  · exact (hpre_6.data_ok _ hd).2
  refine total_upd .x12 (v := 0x8888888888888888#64) ?_ ?_
  · rv_mem
    rw [getMem_data hd]
    rv_staticTH
  rv_symTH hp stop [314]
  refine total_upd .x19 (v := (regs .x10).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  refine total_upd .x11 (v := (regs .x11).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [418]
  refine total_upd .x10 (v := Model.clmulLow (regs .x10).reverse (regs .x11).reverse) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp
  · show FrameW _ _ _
    rv_frameTH
  · rw [Model.clmul, lo128_join]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  · rw [Model.clmul, hi128_join, ← reverse_net (Model.clmulLow _ _)]
    simp only [swapBits, bswap]

open MachineChecked.RiscV.Lift in
/-- **`clmul` of the faithful image meets `ClmulC`**, for every `need` at least its own (`GenF.Needs`' 160), given
the class mask `0x8888…` at `0xa0000348` in `env.data`. -/
theorem total_image (env : EnvH) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hn : 160 ≤ need) :
    ClmulC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.Clmul need :=
  total GenF.Verifier.Field.Clmul.tmpl_eq GenF.Verifier.Field.Clmul.wf hd hn

end Rv64mc.ProofF.Field.Clmul

/-- info: 'Rv64mc.ProofF.Field.Clmul.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.Clmul.total_image

/-- info: 'Rv64mc.ProofF.Field.Clmul.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.Clmul.total
