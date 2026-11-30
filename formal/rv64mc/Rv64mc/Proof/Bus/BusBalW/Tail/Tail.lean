/-
  Rv64mc.Proof.Bus.BusBalW.Tail.Tail

  `verify_bus_balance`'s (index 48) result's stores with values (instructions 843 to 885): `BusBalT.ok_ok` re-run
  from `OInvF`, ending in `FInvF`, whose `Post` at the mirror's `some (r, tc)` is `Res.post_ok`.

  ## Main results

  * `tail_okF`: `TailF`
-/

import Rv64mc.Proof.Bus.BusBalW.Tail.Res

namespace Rv64mc.Proof.Bus.BusBalW.Tail

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx OInv ok_fin ok_cf)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option rv_sym.heap true in
/-- **The result's stores with values**: from `OInvF` (instruction 843) to `FInvF` at the epilogue (69). -/
theorem tail_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need) : TailF env p i need := by
  rintro a Q ret top rest regs m ⟨-, hstk, h16, hW, hC, hA, hx2, hfin, -⟩ R M
    ⟨⟨h2, h8, hB, hCl, hV, hPt, hF, hBF, hT, hCs⟩, r, tc, hG, hTr, hRV⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCl (And.intro hV (And.intro hPt (And.intro hF (And.intro hBF
    (And.intro hT (And.intro hCs (And.intro hA (And.intro hG (And.intro hTr hRV)))))))))))
  clear hB hCl hV hPt hF hBF hT hCs hA hG hTr hRV
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8
  rv_introT hR
  rv_symT hp stop [138] with [hlim]
  obtain ⟨hB, hCl, hV, hPt, hF, hBF, hT, hCs, hA, hG, hTr, hRV⟩ := hX.down
  obtain ⟨b, r'⟩ := ok_fin hC hlim hB hCl hV hPt hF hBF hT
  exact hfin _ _ ⟨⟨rfl, b, r', ok_cf hC hlim hB.1.1.2.1 hBF hCs⟩, post_ok hC hlim hA hx2 hB hPt hG hTr hRV⟩

end Rv64mc.Proof.Bus.BusBalW.Tail

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Tail.tail_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Tail.tail_okF
