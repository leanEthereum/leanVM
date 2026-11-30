/-
  Rv64mc.Proof.WalkC.S6

  The `Layout`'s Keccak shape for `walk`'s combined part `S6E` (`shape_words`: its words at `sp + 0x2b0`,
  `sp + 0x2b8`).

  ## Main results

  * `shape_words`
-/

import Rv64mc.Proof.WalkC.S6Call

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr VkPre VkPost B6 row5 row5_w)
open Rv64mc.Proof.WalkW (slot lay)
open Rv64mc.Proof.WalkB (VkPreX VkPostX VkPreB VkPostB fin541B logSteps_word depth_word wB k5 cS6 cS7 cS8 cS9 cP66)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **The `Layout`'s Keccak shape** from its words `log_steps` (`sp + 0x2b0`) and depth (`sp + 0x2b8`). -/
theorem shape_words {top : Word} {M : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M (lay top) l bc) (hls : l.keccak.logSteps < 2 ^ 64) (hd : l.keccak.depth < 2 ^ 64) :
    (⟨(M.getMem (top + 18446744073709551040#64)).toNat, (M.getMem (top + 18446744073709551048#64)).toNat⟩ :
      Model.KeccakShape) = l.keccak := by
  have h1 := hB.keccakLogSteps
  have h2 := hB.keccakDepth
  rw [show lay top + BitVec.ofNat 64 (Layouts.Layout.keccak + Layouts.KeccakShape.log_steps) =
    top + 18446744073709551040#64 by simp only [lay, BitVec.add_assoc]; rfl] at h1
  rw [show lay top + BitVec.ofNat 64 (Layouts.Layout.keccak + Layouts.KeccakShape.depth) =
    top + 18446744073709551048#64 by simp only [lay, BitVec.add_assoc]; rfl] at h2
  rw [h1, h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hls, Nat.mod_eq_of_lt hd]

end Rv64mc.Proof.WalkC
