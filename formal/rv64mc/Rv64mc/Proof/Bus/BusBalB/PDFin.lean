/-
  Rv64mc.Proof.Bus.BusBalB.PDFin

  Part D of `verify_bus_balance`'s no-abort proof, the epilogue (instruction 69): `finB`, `BusBalT.fin_ok`'s run from
  `FInvB` to the return with `PostB`, `PostX` read from `FInvB` (the epilogue stores nothing).

  ## Main results

  * `finB`
-/

import Rv64mc.Proof.Bus.BusBalB.Defs

namespace Rv64mc.Proof.Bus.BusBalB.PD

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option rv_sym.heap true in
/-- **The epilogue and the return with no abort**: from `FInvB` to `PostB`. -/
theorem finB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 1152 ≤ need) : FinStmt env p i need := by
  intro Q ret top rest regs m hk hstk hal hW h2 R M hI
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨⟨hR, ⟨hM, hT, hO, hP⟩, hRes, -⟩, hPX⟩ := hI
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF, hst, ⟨hT, h2 ▸ hO, hP, hRes⟩, hPX⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

end Rv64mc.Proof.Bus.BusBalB.PD
