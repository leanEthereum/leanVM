/-
  Rv64mc.Proof.Bus.BusBalBC.DOk

  Part D of `verify_bus_balance`'s fourth no-abort proof, the result's stores and the epilogue with the claims.

  * The result's stores (`okBC`, `BusBalBX.okBX`'s run): the result's claims' header (`+ 0`) is the frame's
    (`sp + 0x1f8`) copied (`ok_clLen`, `ok_clPtr`), and the claims' buffer lies below `NEXT` (`clLow_of_claimsT`),
    below the stack, which the stores keep (`BusBalT.ok_lo`): `JCl` gives `ClaimsV` at the result (`claimsV_copy`),
    and so `PostCl`, `ClaimOk` by `claimsOk_of`.
  * The epilogue (`finBC`, `BusBalBX.finBX`'s run): `PostCl` read from `FInvBC`, the epilogue storing nothing.

  The result's point and totals' lengths (`ok_ptC`, `ok_totC`) are `BusBalBX.ok_pt`'s and `ok_tot`'s statements,
  restated here so that this module does not import `BusBalBX.Total`.

  ## Main results

  * `ok_ptC`, `ok_totC`, `ok_clLen`, `ok_clPtr`, `claimsV_copy`, `okBC`, `finBC`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs
import Rv64mc.Proof.Bus.BusBalB.PDOk

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB (Cont CtxB)
open Rv64mc.Proof.Bus.BusBalBX (OInvBX FInvBX)
open Rv64mc.Proof.Bus.BusBalT (Ctx Out OkMem)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

section
variable {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState}

set_option hygiene false in
/-- Reads in the result through the stores into the frame and the result. -/
local macro "rdr" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off, BusBalT.rd_r0,
    BusBalT.rd_0r, BusBalT.rd_rf hS hl ht, BusBalT.rd_rf0 hS ht]))

/-- **The result's point length** after the result's stores: the frame's word `sp + 0xe8`. -/
theorem ok_ptC (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    vecLen (OkMem top (regs .x10) M) (regs .x10 + 48#64) = M.getMem (top + 18446744073709550696#64) := by
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  rw [Runtime.VecHdrT.vecLen_eq]; unfold OkMem; rdr

/-- **The result's totals' length** after the result's stores: the frame's header's (`sp + 0x280`). -/
theorem ok_totC (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    vecLen (OkMem top (regs .x10) M) (regs .x10 + 96#64) = vecLen M (top + 18446744073709551104#64) := by
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; unfold OkMem; rdr

/-- **The result's claims' length** after the result's stores: the frame's header's (`sp + 0x1f8`). -/
theorem ok_clLen (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    vecLen (OkMem top (regs .x10) M) (regs .x10) = vecLen M (top + 18446744073709550968#64) := by
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; unfold OkMem; rdr

/-- **The result's claims' pointer** after the result's stores: the frame's header's (`sp + 0x1f8`). -/
theorem ok_clPtr (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    vecPtr (OkMem top (regs .x10) M) (regs .x10) = vecPtr M (top + 18446744073709550968#64) := by
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; unfold OkMem; rdr

end

/-- **`ClaimsV` copied** from the header `S` at `M` to the header `D` at `Y`: the same pointer and length, the
    buffer's `192` bytes kept. -/
theorem claimsV_copy {m M Y : MachineState} {S D la : Word} (h : ClaimsV m M S la)
    (hl : vecLen Y D = vecLen M S) (hp : vecPtr Y D = vecPtr M S)
    (hk : ∀ b : Word, (vecPtr M S).toNat ≤ b.toNat → b.toNat < (vecPtr M S).toNat + 192 → Y.getMem b = M.getMem b) :
    ClaimsV m Y D la := by
  obtain ⟨h4, hb, hc⟩ := h
  refine ⟨hl.trans h4, by rw [hp]; exact hb, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hc j hj
  have hb' : ∀ d, d < 48 → (vecPtr M S + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d).toNat =
      (vecPtr M S).toNat + 48 * j + d := fun d hd => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ d, d < 48 → Y.getMem (vecPtr M S + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d) =
      M.getMem (vecPtr M S + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d) := fun d hd =>
    hk _ (by rw [hb' d hd]; omega) (by rw [hb' d hd]; omega)
  unfold ClaimV
  rw [hp]
  exact ⟨(hw 24 (by omega)).trans h1, (hw 16 (by omega)).trans h2⟩

set_option rv_sym.heap true in
/-- **The result's stores with no abort, the claims**: from `OInvBX` and `JCl` (instruction 843) to `FInvBC` at the
    epilogue (69). -/
theorem okBC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 1152 ≤ need) : OkStmtC env p i need := by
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
  have hJ := hJX.down
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  have h4 : (vecLen M (clH top)).toNat = 4 := by rw [hJ.1]; rfl
  have hlo : (vecPtr M (clH top)).toNat + 192 ≤ (env.next M).toNat := by
    rcases clLow_of_claimsT hCl with h0 | h0 <;> omega
  have hCV : ClaimsV m (OkMem top (regs .x10) M) (regs .x10) (regs .x11) :=
    claimsV_copy hJ (ok_clLen hC hlim) (ok_clPtr hC hlim) fun b _ h => BusBalT.ok_lo hC hlim b (by omega)
  refine hfin _ _ ⟨⟨⟨⟨rfl, b, r, BusBalT.ok_cf hC hlim hB.1.1.2.1 hBF hCs⟩,
    fun _ => ⟨(BusBalB.PD.ok_x12 hC hlim).trans hG, BusBalB.PD.ok_forms hC hlim hB.1.1.2.1 hBF hFo⟩⟩,
    fun _ => ⟨fun l bc hL => ?_, ?_⟩⟩, fun _ => ⟨hCV, claimsOk_of hCV⟩⟩
  · rw [ok_ptC hC hlim]; exact hPT.1 l bc hL
  · rw [ok_totC hC hlim]; exact hPT.2

set_option rv_sym.heap true in
/-- **The epilogue and the return with no abort, the claims**: from `FInvBC` to `PostBC`. -/
theorem finBC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 1152 ≤ need) : FinStmtC env p i need := by
  intro Q ret top rest regs m hk hstk hal hW h2 R M hI
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, ⟨hM, hT, hO, hP⟩, hRes, -⟩, hPX⟩, hXX⟩, hCl⟩ := hI
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF, hst, ⟨⟨⟨hT, h2 ▸ hO, hP, hRes⟩, hPX⟩, hXX⟩, hCl⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.okBC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.okBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.finBC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.finBC
