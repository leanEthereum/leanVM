/-
  Rv64mcFaithful.ProofF.Main.P5V

  **P5's end** (labels 577, 578, then the epilogue 100 to 114): from `M5V`, the verdict `a0 = (s3 <u 1)`, `0`
  exactly where `verify_execution` returned `Ok`, then the return (`ret_ok`) with `MainPostC`.

  ## Main results

  * `verdict_acc`: the verdict word is `0` exactly where `main` accepts
  * `k577`: `K577`
-/

import Rv64mcFaithful.ProofF.Main.Ret

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.MainDecode
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The verdict is `main`'s acceptance**: on the decoded input whose bytecode `Bytecode::new` prepared,
`verify_execution` returning `Ok` (the verdict word nonzero) is `MainAcc`. -/
theorem verdict_acc {words : List Word} {bc : List K} {pi : Digest} {pf : Proof} {b : Model.BytecodeRust}
    (hd : decodeInput words = some (bc, pi, pf)) (hb : newOf bc = some b) {s : Word}
    (hv : Model.verifyExecutionRust b (Model.digestBits pi) pf = none ↔ s = 0#64) :
    (s ≠ 0#64 ↔ MainAcc words) := by
  constructor
  · intro hs
    refine ⟨bc, pi, pf, hd, ?_⟩
    unfold Model.mainVerdictRust
    rw [show Model.newRust (bc.map BF64.toBitVec) = some b from hb]
    show (Model.verifyExecutionRust b (Model.digestBits pi) pf).isSome = true
    cases e : Model.verifyExecutionRust b (Model.digestBits pi) pf with
    | none => exact absurd (hv.1 e) hs
    | some _ => rfl
  · rintro ⟨bc', pi', pf', hd', hacc⟩ hs
    rw [hd] at hd'
    simp only [Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨rfl, rfl, rfl⟩ := hd'
    unfold Model.mainVerdictRust at hacc
    rw [show Model.newRust (bc.map BF64.toBitVec) = some b from hb] at hacc
    change (Model.verifyExecutionRust b (Model.digestBits pi) pf).isSome = true at hacc
    rw [hv.2 hs] at hacc
    exact absurd hacc (by decide)

theorem ult_one (x : Word) : BitVec.ult x 1#64 = decide (x = 0#64) := by
  by_cases h : x = 0#64
  · subst h; rfl
  · have h' : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    simp only [h, decide_false, BitVec.ult, BitVec.toNat_ofNat]
    simp; omega

set_option rv_sym.heap true in
/-- **`M5V` (label 577) is total**: the verdict, then the epilogue. -/
theorem k577 (hO : Ok V L need) : K577 V := by
  intro bc pi pf b lv r M hS
  have hp := hO.fx.hp
  have hF := hS.fr
  have hacc := verdict_acc hS.dec.1 hS.dec.2 hS.verdict
  unfold At
  have h2 := hF.sp
  rv_introT h2
  rv_symTH hp stop [200] with []
  refine ret_ok hO ⟨hF.pre, hF.len, hF.image, Tactic.rf_get_x2 .., hF.frame, hF.static, hF.code,
    hF.saved, hF.input, (Tactic.rf_get_x20 ..).trans hF.alloc⟩ ?_ ?_
  all_goals rw [Tactic.rf_get_x10]; simp only [BinOp.eval, ult_one]
  · by_cases hx : r .x19 = 0#64 <;> simp [hx]
  · rw [← hacc]; by_cases hx : r .x19 = 0#64 <;> simp [hx]

/-- info: 'Rv64mc.ProofF.Main.k577' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k577

/-- info: 'Rv64mc.ProofF.Main.verdict_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms verdict_acc

end Rv64mc.ProofF.Main
