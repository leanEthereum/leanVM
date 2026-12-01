/-
  Rv64mc.Proof.Bus.BusBalT.Cl2c

  The fourth claim (instructions 218 to 234) of `verify_bus_balance`: the claim closure (`claim(BYTECODE_FINAL_COUNTERS,
  bytecode_low, bytecode_final)`, into `sp + 0x2c8`), then `grow_one` if the claims' buffer is full; either way the
  claims have length `3`, room for a fourth, the buffer's pointer in `x13` (`PCInv`). What the claim closure keeps
  is `cc_keep`'s, shared with `Cl2a`'s shape.

  ## Main definitions

  * `PCInv`

  ## Main results

  * `cc_keep`, `pc_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Cl2b

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {top : Word} {m M m1 : MachineState}

/-- **What the claim closure at `sp + 0x2c8` keeps**: the frame below its slot, `CMem`, the claims and their
    header's words. -/
theorem cc_keep {a : Word} (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (keep : ∀ x : Word, x.toNat < (env.next M).toNat ∨ (top + 18446744073709550464#64).toNat ≤ x.toNat →
      ¬ InRange (top + 18446744073709551176#64) Layouts.ColumnClaim.byteSize x → m1.getMem x = M.getMem x)
    (nM : (env.next M).toNat ≤ (env.next m1).toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hCm : CMem env top m M a) (hCl : ClaimsT env M (top + 18446744073709550968#64)) :
    (∀ a b, top.toNat - 1152 ≤ a → b ≤ top.toNat - 440 → FR a b M m1) ∧ CMem env top m m1 a ∧
      ClaimsT env m1 (top + 18446744073709550968#64) ∧
      ∀ c : Nat, c < 24 → m1.getMem (top + 18446744073709550968#64 + BitVec.ofNat 64 c) =
        M.getMem (top + 18446744073709550968#64 + BitVec.ofNat 64 c) := by
  have hlay := env.layout
  have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
  have kF : ∀ a b, top.toNat - 1152 ≤ a → b ≤ top.toNat - 440 → FR a b M m1 := fun a b ha hb =>
    fr_kp keep (by tn) fun x h1 h2 h => by unfold InRange at h; rw [es] at h; omega
  have kH := hp_kp keep fun x hx h => by unfold InRange at h; rw [es] at h; omega
  have kC := kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega)
  have hlt := Layout.FormReprT.vecT_lt hCl.1
  have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
  refine ⟨kF, cmem_keep hCm hlim (kF _ _ (by omega) (by omega)) (kF _ _ (by omega) (by omega))
    (kF _ _ (by omega) (by omega)) nM, claimsT_keep hCl nM (fun b h3 h4 => kC b (by omega) (by omega)) kH,
    fun c hc => kC _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)⟩

/-- Before the fourth claim's stores (instruction 234): `PSInv`'s registers, the buffer's pointer in `x13`; `BaseM`,
    `CMem`, the claims `ClaimsT` of length `3` with room for a fourth, their buffer allocated since the entry, the
    fourth claim at `sp + 0x2c8` (its point a vector). -/
def PCInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x23 = regs .x11 ∧
    R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) ∧
    R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    R .x9 = 2#64 ∧ R .x13 = vecPtr M (top + 18446744073709550968#64) ∧
    BaseM env ret top regs m M ∧ CMem env top m M (regs .x11) ∧ ClaimsT env M (top + 18446744073709550968#64) ∧
    vecLen M (top + 18446744073709550968#64) = 3#64 ∧ 4 ≤ (vecCap M (top + 18446744073709550968#64)).toNat ∧
    (env.next m).toNat ≤ (vecPtr M (top + 18446744073709550968#64)).toNat ∧
    VecT env M (top + 18446744073709551176#64) 16

set_option rv_sym.heap true in
/-- **The fourth claim and the room for it**: the claim closure, `grow_one` if full, `PCInv`. -/
theorem pc_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needG : Nat} (hnC : 1152 + needC ≤ need) (hnG : 1152 + needG ≤ need)
    (hcc : ColumnClaimT.ClaimSpecT env p L.closure0.idx needC)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p
      L.rawVecColumnClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, PCInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 468, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PSInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 436, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, hB, hCm, hCl, hCll, hCc, hClf, hb0, ha8⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hcc' := cc_sealed (ret := ret) hcc hC.tO hlim hW.top_le
  have hgo' := go_sealed (ret := ret) hgo hC.tO hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) ∧
      R .x9 = 2#64 := ⟨h2, h8, h22, h23, h19, h18, h9⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hCll (And.intro hCc
    (And.intro hClf (And.intro hb0 ha8)))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  clear hB h2 h8 h22 h23 hC h19 h18 h24 h26 h27 h20 h21 h25 hCm hCl hCll hCc hClf h9 hb0 ha8
  rv_introT hR
  rv_symT hp stop [468] with [hL, hlim] using [hcc', hgo']
  · unfold CcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13, reduceCtorEq,
      ite_false]
    obtain ⟨hB, ⟨-, -, -, ⟨⟨hb, hl, -⟩, -, h18'⟩, -⟩, -⟩ := hX.down
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, Runtime.DropSliceT.BufT.of_le hb (by omega), hB⟩
  · unfold CcPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨hB1, -, -, hS1⟩ := hret1_16
    obtain ⟨-, hCm, hCl, hCll, hCc, hClf, hb0, ha8⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
    obtain ⟨kF, hCm1, hCl1, eK⟩ := cc_keep hlim hW.top_le keep1_2 hret1_14.1 hnM hCm hCl
    have e0 : m1.getMem (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550968#64) := by
      simpa using eK 0 (by omega)
    have e8 : vecPtr m1 (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := eK 8 (by omega)
    have e16 : vecLen m1 (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64) := eK 16 (by omega)
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, rfl, ?_, hB1, hCm1, hCl1,
      by rw [e16]; exact hCll, ?_, by rw [e8]; exact hClf, hS1⟩
    · rw [e8]; exact ha8
    · rw [Runtime.VecHdrT.vecCap_eq, e0]
      rw [Runtime.VecHdrT.vecCap_eq] at hCc hb0
      have : (M.getMem (top + 18446744073709550968#64)).toNat ≠ 3 := fun h =>
        hc (by rw [hb0]; exact (BitVec.eq_of_toNat_eq (by rw [h]; rfl)).symm)
      omega
  · unfold CcPost at hret1_16
    unfold GoPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16 ⊢
    obtain ⟨-, hCm, hCl, -⟩ := hX.down
    obtain ⟨kF, -, -, -⟩ := cc_keep hlim hW.top_le keep1_2 hret1_14.1 hnM hCm hCl
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩,
      (kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega)).vecT hCl.1 hret1_14.1 (by tn) (by tn),
      hret1_16.1⟩
  · unfold CcPost at hret1_16
    unfold GoPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16 hret2_16
    obtain ⟨-, -, -, hS1⟩ := hret1_16
    obtain ⟨hB2, -, -, hG2, hR2⟩ := hret2_16
    obtain ⟨-, hCm, hCl, hCll, hCc, hClf, hb0, ha8⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
    obtain ⟨kF, hCm1, hCl1, eK⟩ := cc_keep hlim hW.top_le keep1_2 hret1_14.1 hnM hCm hCl
    have hlay := env.layout
    have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
    have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have nM := hret1_14.1
    have nM2 := hret2_14.1
    have nH2 := hret2_14.2.1
    have e0 : m1.getMem (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550968#64) := by
      simpa using eK 0 (by omega)
    have e16 : vecLen m1 (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64) := eK 16 (by omega)
    have kG : ∀ x : Word, (x.toNat < (env.next m1).toNat ∨ top.toNat - 1152 ≤ x.toNat) →
        x.toNat ≠ top.toNat - 648 → x.toNat ≠ top.toNat - 640 → m2.getMem x = m1.getMem x :=
      fun x h1 h2 h3 => keep2_2 x (by rcases h1 with h1 | h1; exact .inl h1; exact .inr (by tn)) fun h => by
        unfold GrowOut at h
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Runtime.GrowAmortized.rvCapAt_eq,
          Runtime.GrowAmortized.rvPtrAt_eq] at h
        rcases h with rfl | rfl
        · exact h2 eC
        · exact h3 (by tn)
    have kF2 : ∀ a b, top.toNat - 1152 ≤ a → (b ≤ top.toNat - 648 ∨ top.toNat - 632 ≤ a) → FR a b m1 m2 :=
      fun a b ha hb x h1 h2 => kG x (.inr (by omega)) (by omega) (by omega)
    have hlen : vecLen m2 (top + 18446744073709550968#64) = vecLen m1 (top + 18446744073709550968#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
      exact kG _ (.inr (by tn)) (by tn) (by tn)
    have hfull : vecLen m1 (top + 18446744073709550968#64) = vecCap m1 (top + 18446744073709550968#64) := by
      rw [e16, hCll, Runtime.VecHdrT.vecCap_eq, e0, ← Runtime.VecHdrT.vecCap_eq, ← hb0, ← hc]
    have cg := claims_grown hCl1 hG2 hR2 hlen hfull nH2
    have hc3 : (vecCap m1 (top + 18446744073709550968#64)).toNat = 3 := by
      rw [← hfull, e16, hCll]; rfl
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, rfl, ?_, hB2,
      cmem_keep hCm1 hlim (kF2 _ _ (by omega) (.inl (by omega))) (kF2 _ _ (by omega) (.inl (by omega)))
        (kF2 _ _ (by omega) (.inl (by omega))) nM2, cg.1, by rw [hlen, e16]; exact hCll, by omega, by omega,
      (kF2 (top.toNat - 440) (top.toNat - 416) (by omega) (.inr (by omega))).vecT hS1 nM2 (by omega)
        (by omega)⟩
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl

end Rv64mc.Proof.Bus.BusBalT
