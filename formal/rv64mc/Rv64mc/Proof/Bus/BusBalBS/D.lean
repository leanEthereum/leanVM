/-
  Rv64mc.Proof.Bus.BusBalBS.D

  Part D of `verify_bus_balance`'s fifth no-abort proof, the result's stores and the epilogue with the claims apart
  from their buffer.

  * The result's stores (`okBS`, `BusBalBC.okBC`'s run): the result's claims' header is the frame's copied, its
    capacity too (`ok_clCap`), and the claims' buffer lies below `NEXT`, which the stores keep: `SP` of the four
    claims gives `PostS` at the result.
  * The epilogue (`finBS`, `BusBalBC.finBC`'s run): `PostS` read from `FInvBS`, the epilogue storing nothing.

  ## Main results

  * `ok_clCap`, `okBS`, `finBS`
-/

import Rv64mc.Proof.Bus.BusBalBS.Defs
import Rv64mc.Proof.Bus.BusBalBC.DOk

namespace Rv64mc.Proof.Bus.BusBalBS

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB (Cont CtxB)
open Rv64mc.Proof.Bus.BusBalBX (OInvBX FInvBX)
open Rv64mc.Proof.Bus.BusBalT (Ctx Out OkMem)
open Rv64mc.Proof.Bus.BusBalBC
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

section
variable {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState}

set_option hygiene false in
/-- Reads in the result through the stores into the frame and the result. -/
local macro "rdr" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off, BusBalT.rd_r0,
    BusBalT.rd_0r, BusBalT.rd_rf hS hl ht, BusBalT.rd_rf0 hS ht]))

/-- **The result's claims' capacity** after the result's stores: the frame's header's (`sp + 0x1f8`). -/
theorem ok_clCap (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    vecCap (OkMem top (regs .x10) M) (regs .x10) = vecCap M (top + 18446744073709550968#64) := by
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; unfold OkMem; rdr

end

set_option rv_sym.heap true in
/-- **The result's stores with no abort, the claims apart from their buffer**: from `OInvBX`, `JCl` and `SP`
    (instruction 843) to `FInvBS` at the epilogue (69). -/
theorem okBS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 1152 ≤ need) : OkStmtS env p i need := by
  intro Q ret top rest regs m hstk h16 hW hC _ hfin R M
    ⟨⟨⟨⟨h2, h8, hB, hCl, hV, hPt, hF, hBF, hT, hCs⟩, hX0, hFo⟩, hPT⟩, hJ⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCl (And.intro hV (And.intro hPt (And.intro hF (And.intro hBF
    (And.intro hT (And.intro hCs (And.intro hX0.1 (And.intro hFo hPT))))))))))
  have hJX := PLift.up hJ
  clear hB hCl hV hPt hF hBF hT hCs hX0 hFo hPT hJ
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8
  rv_introT hR
  rv_symT hp stop [138] with [hlim]
  obtain ⟨hB, hCl, hV, hPt, hF, hBF, hT, hCs, hG, hFo, hPT⟩ := hX.down
  obtain ⟨b, r⟩ := BusBalT.ok_fin hC hlim hB hCl hV hPt hF hBF hT
  obtain ⟨hJ, hSP⟩ := hJX.down
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  have h4 : (vecLen M (clH top)).toNat = 4 := by rw [hJ.1]; rfl
  have hlo : (vecPtr M (clH top)).toNat + 192 ≤ (env.next M).toNat := by
    rcases clLow_of_claimsT hCl with h0 | h0 <;> omega
  have hCV : ClaimsV m (OkMem top (regs .x10) M) (regs .x10) (regs .x11) :=
    claimsV_copy hJ (ok_clLen hC hlim) (ok_clPtr hC hlim) fun b _ h => BusBalT.ok_lo hC hlim b (by omega)
  refine hfin _ _ ⟨⟨⟨⟨⟨rfl, b, r, BusBalT.ok_cf hC hlim hB.1.1.2.1 hBF hCs⟩,
    fun _ => ⟨(BusBalB.PD.ok_x12 hC hlim).trans hG, BusBalB.PD.ok_forms hC hlim hB.1.1.2.1 hBF hFo⟩⟩,
    fun _ => ⟨fun l bc hL => ?_, ?_⟩⟩, fun _ => ⟨hCV, claimsOk_of hCV⟩⟩, fun _ => ?_⟩
  · rw [ok_ptC hC hlim]; exact hPT.1 l bc hL
  · rw [ok_totC hC hlim]; exact hPT.2
  · obtain ⟨-, hb, hc⟩ := hSP
    have hq := (vecPtr M (clH top)).isLt
    unfold SepAt
    rw [ok_clLen hC hlim, ok_clPtr hC hlim, ok_clCap hC hlim]
    intro j hj
    have hj4 : j < 4 := by simp only [clH] at h4; omega
    have h := hc j hj4
    simp only [clH] at h h4 hlo hb
    unfold PtA at h ⊢
    have e : ∀ c, c < 48 → (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j) +
        BitVec.ofNat 64 c).toNat = (vecPtr M (top + 18446744073709550968#64)).toNat + 48 * j + c := fun c hc => by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have k8 : vecPtr (OkMem top (regs .x10) M) (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)) =
        vecPtr M (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)) := by
      exact BusBalT.ok_lo hC hlim
        (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j) + 8#64) (by rw [e 8 (by omega)]; omega)
    have k16 : vecLen (OkMem top (regs .x10) M) (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)) =
        vecLen M (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)) := by
      exact BusBalT.ok_lo hC hlim
        (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j) + 16#64) (by rw [e 16 (by omega)]; omega)
    rw [k8, k16]; exact h

set_option rv_sym.heap true in
/-- **The epilogue and the return with no abort, the claims apart from their buffer**: from `FInvBS` to
    `PostBS`. -/
theorem finBS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 1152 ≤ need) : FinStmtS env p i need := by
  intro Q ret top rest regs m hk hstk hal hW h2 R M hI
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨⟨hR, ⟨hM, hT, hO, hP⟩, hRes, -⟩, hPX⟩, hXX⟩, hCl⟩, hS⟩ := hI
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF, hst, ⟨⟨⟨⟨hT, h2 ▸ hO, hP, hRes⟩, hPX⟩, hXX⟩, hCl⟩, hS⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

end Rv64mc.Proof.Bus.BusBalBS

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.okBS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.okBS

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.finBS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.finBS
