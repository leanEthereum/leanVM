/-
  Rv64mc.Proof.MainWR.SPe

  `main`'s combined part `SPeWR` (labels 117 to 131 and 237): phase `k`'s header stored, `MainT.sPe`'s run, each end
  cut closing the `MainW` half by `MainW.SPeW.iphW`/`i237W` and the `MainB` half by `MainB.SPe.iphB`/`i237B`.

  ## Main results

  * `sPeWR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.SPe
import Rv64mc.Proof.MainB.SPe

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **`SPeWR`**: phase `k`'s header stored, then `IPhWR (k + 1)` or, the last phase built, `I237WR`. -/
theorem sPeWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 416 ≤ need) (words : List Word) : SPeWR env words p i need := by
  intro k Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 262 (IPhWR words (k + 1)) :=
    houts (262, IPhWR words (k + 1)) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 474 (I237WR words) := houts (474, I237WR words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, hnx⟩, -⟩ := hC
  have hnm : (env.next m).toNat ≤ 0x20000000 := by rw [hnx]; decide
  obtain ⟨hIW, hIB⟩ := hI
  obtain ⟨M0, Mh, Mp, ⟨hFr, hPL, hk, hkph, hD, hGh, h0h, hPh, -⟩, -⟩ := id hIW
  have hR : R .x2 = top + 18446744073709551200#64 := hFr.1
  clear houts hD
  have hlay := env.layout
  have htop := hW.top_le
  have hM := hFr.2.1
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain hP | ⟨hP1, hP2, hP3⟩ := hPL.2
  · omega
  have hG0 := hFr.2.2.2.2.1
  have h0 := hFr.2.2.2.2.2.2
  have hK : (M.getMem (top + 18446744073709551264#64) <<< 4 + M.getMem (top + 18446744073709551264#64) <<< 3).toNat
      = 24 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hk]
    omega
  have hAn : (M.getMem (top + 18446744073709551248#64) +
      (M.getMem (top + 18446744073709551264#64) <<< 4 + M.getMem (top + 18446744073709551264#64) <<< 3)).toNat =
      (M.getMem (top + 18446744073709551248#64)).toNat + 24 * k := by
    rw [BitVec.toNat_add, hK]; omega
  clear hK hFr hPL hGh
  rv_introT hR
  rv_symT hp stop [262, 474] with [hlim]
  all_goals generalize hAg : M.getMem (top + 18446744073709551248#64) +
      (M.getMem (top + 18446744073709551264#64) <<< 4 + M.getMem (top + 18446744073709551264#64) <<< 3) = A
    at hc hAn ⊢
  · refine g2 _ _ ⟨?_, ?_⟩
    · refine MainW.SPeW.i237W (A := A) hIW ?_ hlim hal hnm hAn ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [Tactic.rf_get_x2]
      · exact hc
      · rw [Tactic.rf_get_x8]
      · rw [Tactic.rf_get_x9]
      · rw [Tactic.rf_get_x11]
      · rw [Tactic.rf_get_x18]
      · rw [Tactic.rf_get_x19]
      · rw [Tactic.rf_get_x20]
    · refine MainB.SPe.i237B (A := A) (c := M.getMem (top + 18446744073709551256#64)) hIB ?_ hlim hnm hAn ?_ ?_
        ?_ ?_ ?_
      · rw [Tactic.rf_get_x2]
      · exact hc
      · rw [Tactic.rf_get_x8]
      · rw [Tactic.rf_get_x9]
      · rw [Tactic.rf_get_x18]
      · rw [Tactic.rf_get_x20]
  · refine g1 _ _ ⟨MainW.SPeW.iphW (A := A) hIW ?_ hlim hal hnm hAn ?_ hc,
      MainB.SPe.iphB (A := A) (c := M.getMem (top + 18446744073709551256#64)) hIB ?_ hlim hnm hAn ?_ hc⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.sPeWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sPeWR
