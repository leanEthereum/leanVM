/-
  Rv64mc.Proof.MainWR.SPs

  `main`'s combined part `SPsWR` (labels 154 to 167): path `i`'s header stored, `MainT.sPs`'s run, each end cut
  closing the `MainW` half by `MainW.ipsW_next` and the `MainB` half by `MainB.ipsB_next`.

  ## Main results

  * `sPsWR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.SPs
import Rv64mc.Proof.MainB.SPs

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (addr56)
open Rv64mc.Proof.MainB (ipsB_next)
open Rv64mc.Proof.MainW (ipsW_next)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **`SPsWR`**: path `i`'s header stored, then `IPaWR k (i + 1)` or `IPeWR k`. -/
theorem sPsWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) (words : List Word) : SPsWR env words p i need := by
  intro k i' Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gA : Goes env p i Q ret top rest regs m 336 (IPaWR words k (i' + 1)) :=
    houts (336, IPaWR words k (i' + 1)) (by simp)
  have gE : Goes env p i Q ret top rest regs m 234 (IPeWR words k) := houts (234, IPeWR words k) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hCW := hC.mctxW
  have hC' := hC.mctx
  obtain ⟨hIW, hIB⟩ := hI
  obtain ⟨M0, Mh, Mp, ⟨hF, ⟨-, -, -, hi, hin, -, -, hN0h, -, -, hGp, hQ⟩, -, -⟩, -⟩ := id hIW
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hcode : M.code = m.code := hF.2.1.2.1
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1.1.2.1
  have hN0 := hF.2.2.2.2.2.2
  have hheap : env.heapEnd.toNat = 0x78000000 := by rw [hC.2.2.2]; rfl
  obtain ⟨hq1, hq2, hq3⟩ := hQ.resolve_left (by omega)
  have hGpn := hGp.1
  have ea : (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)).toNat = (R .x8).toNat + 56 * i' := addr56 hi (by omega)
  have hq1' : 0x10000000 ≤ (R .x8).toNat := by omega
  have hq2' : (R .x8).toNat + 56 * i' + 56 ≤ 0x78000000 := by omega
  clear hF hGp hGpn hN0 hN0h hnM hheap hq1 hq2 hi hin
  rv_introT hR
  rv_symT hp stop [336, 234] with [hlim]
  all_goals
    obtain ⟨hE, hA⟩ := ipsW_next (R' := Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9 + 1#64) (R .x9 + 1#64) (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)) (R .x12)
      (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24)
      (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) hIW hlim hW hal hCW
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x20 ..)
    obtain ⟨hEB, hAB⟩ := ipsB_next (R' := Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9 + 1#64) (R .x9 + 1#64) (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)) (R .x12)
      (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24)
      (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) hIB hlim hW hC'
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x20 ..)
  · exact gE _ _ ⟨hE hc, hEB hc⟩
  · exact gA _ _ ⟨hA hc, hAB hc⟩

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.sPsWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sPsWR
