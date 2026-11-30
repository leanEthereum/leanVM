/-
  Rv64mc.Proof.Bus.BusBalB.PB1

  The bytecode's share's first part (instructions 266 to 298) of `verify_bus_balance` with no abort: `BusBalT.bs1_ok`
  re-run with `next_scalar` and `sumcheck` at their no-abort contracts (`nsB_sealed`, `scB_sealed`), to `BS1InvB`
  or an error's start (548, 704). The ground tag and the stream `Placed` hold at both calls, `sumcheck`'s
  `kSc` within the heap (`CtxB.fit`); the extras `XB` and `MemLen` kept through the calls and stores.

  ## Main definitions

  * `BS1InvB`

  ## Main results

  * `bs1B_ok`
-/

import Rv64mc.Proof.Bus.BusBalB.PBSeal

namespace Rv64mc.Proof.Bus.BusBalB.PB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- After the bytecode's sumcheck with no abort (instruction 298): `BS1Inv`, `XB` within `cA + kSc`, `MemLen`. -/
def BS1InvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BS1Inv env ret top regs m R M ∧ XB env top regs m (cA + kSc) M ∧ MemLen top M

/-- The heap's room for a charge `k` at a memory within `c` of the entry's `NEXT`. -/
theorem room {env : Env} {m M : MachineState} {top : Word} {regs : Reg → Word} {c k : Nat}
    (hCB : CtxB env top regs m) (hN : (env.next M).toNat ≤ (env.next m).toNat + c) (hk : c + k ≤ bbB) :
    (env.next M).toNat + k ≤ env.heapEnd.toNat := by
  have := hCB.fit; omega

set_option rv_sym.heap true in
/-- **The share and the sumcheck with no abort**: `BS1InvB`, or an error's start (548, 704). -/
theorem bs1B_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needS : Nat} (hnN : 1152 + needN ≤ need) (hnS : 1152 + needS ≤ need)
    (hns : NsW env p L.nextScalar.idx needN) (hsc : ScW env p L.sumcheck.idx needS)
    (hst : inWindow L.d_c96_2ea9ab91.addr (24 * 4) = true ∧ L.d_c96_2ea9ab91.addr.toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (herr : ∀ pc R M, (pc = 548 ∨ pc = 704) → XInv env ret top regs m pc R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, BS1InvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 596, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, C2InvB env ret top regs m R M ∧ MemLen top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl⟩,
    hTX, hVL, hDp, hPL, hLM, _⟩, hML⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hns' := nsB_sealed (ret := ret) hns hC.tO hlim hW.top_le
  have hsc' := scB_sealed (ret := ret) hsc hC.tO hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x18 = m.getMem (regs .x11 + 160#64) := ⟨h2, h8, h22, h23, h18⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro (show CMem env top m M (regs .x11) from
    ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩) hCl))
  have hZ := PLift.up (And.intro (show XB env top regs m cA M from ⟨hTX, hVL, hDp, hPL, hLM⟩) hML)
  have hCX := PLift.up hC
  have hCBX := PLift.up hCB
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  clear hB h2 h8 h22 h23 hC hCB h19 h18 h24 h26 h27 h20 h21 h25 hL3 hWv hWl hPt hVa hMe hCl hTX hVL hDp hPL hLM
    hML
  rv_introT hR
  rv_symT hp stop [596, 548, 704] with [hL, hlim] using [hns', hsc']
  · unfold NsPreB SlPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, hX.down.1⟩, hZ.down.1.1.1,
      sp_at hCBX.down hCX.down hX.down.1 hlim⟩
  · unfold NsPostB SlPost at hret1_16
    obtain ⟨⟨hB1, -, -⟩, hG1, hN1⟩ := hret1_16
    have hO := hCX.down.tO
    unfold ScPreB ScbPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x14,
      Tactic.rf_get_x15, Tactic.rf_get_x16, reduceCtorEq, ite_false]
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, .inr ⟨?_, ?_⟩, ?_⟩, trivial, trivial,
      gr_set hCX.down hlim (by decide) (gr_set hCX.down hlim (by decide) hG1), ?_,
      room hCBX.down (c := cA) (by nxf; have := hZ.down.1.1.2; omega) (by unfold cA kSc bbB cB cS; omega)⟩
    · rw [hL.d_c96_2ea9ab91]; exact hst.1
    · rw [hL.d_c96_2ea9ab91]; exact hst.2
    · exact bs_slot hO hlim (c := 18446744073709551032#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551024#64) (by decide) (by decide) hB1)
    · exact sp_at hCBX.down hCX.down (bs_slot hO hlim (c := 18446744073709551032#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551024#64) (by decide) (by decide) hB1)) hlim
  · unfold ScPostB ScbPost at hret2_16
    refine herr 704 _ _ (.inr rfl) ?_
    exact ⟨rfl, rfl, hret2_16.1.1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl,
      fun h => absurd h (by decide)⟩
  · unfold NsPostB SlPost at hret1_16
    obtain ⟨-, hG1, hN1⟩ := hret1_16
    unfold ScPostB ScbPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x16, reduceCtorEq, ite_false] at hret2_16
    obtain ⟨⟨hB2, -, -, hV2⟩, hG2, hN2⟩ := hret2_16
    obtain ⟨hV, hL2⟩ := hV2 hc
    obtain ⟨-, hCm, hCl⟩ := hX.down
    obtain ⟨hXB, hML⟩ := hZ.down
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
    have hlay := env.layout
    have hO := hCX.down.tO
    have es : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have e1 : (top + 18446744073709551024#64).toNat = top.toNat - 592 := by tn
    have e2 : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    have e3 : (top + 18446744073709550640#64).toNat = top.toNat - 976 := by tn
    have e4 : (top + 18446744073709550632#64).toNat = top.toNat - 984 := by tn
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n2 hN2
    have hr10 : ∀ r : Reg → Word, ∀ v : Word, updReg r Reg.x1 v Reg.x10 = r Reg.x10 := fun r v => by
      simp only [updReg, reduceCtorEq, ite_false]
    have hr11 : ∀ r : Reg → Word, ∀ v : Word, updReg r Reg.x1 v Reg.x11 = r Reg.x11 := fun r v => by
      simp only [updReg, reduceCtorEq, ite_false]
    have K : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ (top.toNat - 1152 ≤ x.toNat ∧ x.toNat < top.toNat - 984) ∨
        (top.toNat - 968 ≤ x.toNat ∧ x.toNat < top.toNat - 592) ∨
        (top.toNat - 576 ≤ x.toNat ∧ x.toNat < top.toNat - 440)) →
        (((MachineState.setMem m2 (top + 18446744073709550640#64)
          (MachineState.getMem m2 (top + 18446744073709551200#64))).setMem
            (top + 18446744073709550632#64) (MachineState.getMem m2 (top + 18446744073709551208#64)))).getMem x =
          M.getMem x := fun x hx => by
      have hx1 : x.toNat < top.toNat - 440 := by omega
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e4]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e3]; omega)),
        keep2_2 x (by rw [es]; simp (disch := decide) only [next_slot hlim]; omega)
          (ns_not_out hCX.down (S := top + 18446744073709551176#64) (by rw [hr10]; rfl)
            (by rw [hr11]; rfl) (by omega) (by rw [eS]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e2]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1]; omega)),
        keep1_2 x (by rw [es]; omega)
          (ns_not_out hCX.down (S := top + 18446744073709551176#64) (by rw [hr10]; rfl)
            (by rw [hr11]; rfl) (by omega) (by rw [eS]; omega))]
    have nF : (env.next M).toNat ≤ (env.next (((MachineState.setMem m2 (top + 18446744073709550640#64)
        (MachineState.getMem m2 (top + 18446744073709551200#64))).setMem
          (top + 18446744073709550632#64) (MachineState.getMem m2 (top + 18446744073709551208#64))))).toNat := by
      simp (disch := decide) only [next_slot hlim]; omega
    have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
    have kF : ∀ a b, top.toNat - 1152 ≤ a → (b ≤ top.toNat - 984 ∨ (top.toNat - 968 ≤ a ∧ b ≤ top.toNat - 592) ∨
        (top.toNat - 576 ≤ a ∧ b ≤ top.toNat - 440)) → FR a b M _ := fun a b ha hb x h1 h2 => K x (.inr (by omega))
    have hv := GkrT.vecOk_of hV
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hL2
    simp only [BitVec.reduceAdd] at hL2
    rw [hL2] at hv
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, hL2,
      bs_slot hO hlim (c := 18446744073709550632#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550640#64) (by decide) (by decide) hB2),
      cmem_keep hCm hlim (kF _ _ (by omega) (.inl (by omega))) (kF _ _ (by omega) (.inr (.inl ⟨by omega, by omega⟩)))
        (kF _ _ (by omega) (.inr (.inl ⟨by omega, by omega⟩))) nF,
      claimsC_keep hCl nF (fun b h3 h4 => kF (top.toNat - 648) (top.toNat - 624) (by omega)
        (.inr (.inl ⟨by omega, by omega⟩)) b (by omega) (by omega)) fun b hb => K b (.inl hb),
      _, hv.mono (by simp (disch := decide) only [next_slot hlim]; exact le_rfl)⟩,
      xb_keep hXB hCm.1 hlim (kF _ _ (by omega) (.inl (by omega)))
        (kF _ _ (by omega) (.inr (.inl ⟨by omega, by omega⟩))) (fun b hb => K b (.inl hb))
        (gr_set hCX.down hlim (by decide) (gr_set hCX.down hlim (by decide) (hG2 hc)))
        (by simp (disch := decide) only [next_slot hlim]; have := hXB.1.2; omega),
      memLen_keep hML hlim (kF _ _ (by omega) (.inr (.inl ⟨by omega, by omega⟩)))⟩
  · unfold NsPostB SlPost at hret1_16
    refine herr 548 _ _ (.inl rfl) ?_
    exact ⟨rfl, rfl, hret1_16.1.1, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

end Rv64mc.Proof.Bus.BusBalB.PB

