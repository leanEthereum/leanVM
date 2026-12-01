/-
  Rv64mc.Proof.Bus.BusBalBC.B2b

  The bytecode's share's second part's second half (instructions 318 to 364) of `verify_bus_balance` with no abort,
  over a join parameter `J` reading only the claims' words (`KeepJ`): `BusBalB.PB.bs2bB_ok`'s run with `J` carried.
  The claims are `ClaimsC` at the entry, so their buffer ends below `NEXT` (`clLow_of_claimsT`); the four calls keep
  what is below `NEXT` and the frame from the claims' header up (`FR` over `[top - 992, top - 552)`), so `J` holds
  after them (`keepJ_low`).

  ## Main results

  * `bs2bG_ok`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs
import Rv64mc.Proof.Bus.BusBalB.PB2b

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PB
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- What `bs2bG_ok`'s paths share after `E::mul`: the three calls' posts. -/
local macro "bs2b_chain" : tactic => `(tactic| (
  unfold EkPostB EkPost at hret1_16
  unfold DtPostB DtPost at hret2_16
  unfold MuPost at hret3_16
  simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret1_16
  obtain ⟨⟨hB1, hK1, hH1, -, -⟩, hT1, hN1⟩ := hret1_16
  obtain ⟨⟨hB2, hK2, hH2⟩, hT2, hN2⟩ := hret2_16
  obtain ⟨hB3, hk3⟩ := base_none hCX.down.tO hB2 hlim hret3_14 hret3_17 hret3_15 keep3_1))

set_option rv_sym.heap true in
/-- **The bytecode's check with no abort, `J` carried**: `BInvB ∧ J`, or an error's start (132, 1796, 1800). -/
theorem bs2bG_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needD needM needE : Nat} (hnK : 1152 + needK ≤ need) (hnD : 1152 + needD ≤ need)
    (hnM : 1152 + needM ≤ need) (hnE : 1152 + needE ≤ need)
    (hek : EkW env p L.eqKernel.idx needK) (hdt : DtW env p L.dot.idx needD) (hem : MuW env p L.mul.idx needM)
    (hev : EvW env p L.bytecode_Evaluate.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {J : MachineState → Prop} (hKJ : KeepJ top J)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (herr : ∀ pc R M, (pc = 132 ∨ pc = 1796 ∨ pc = 1800) → XInv env ret top regs m pc R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, BInvB env ret top regs m R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 728, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BS2InvB env ret top regs m R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 636, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h8, h22, h23, h18, h24, h26, h27, h20, h21, h25, h9, hB, hCm, hCl, hSl⟩, hV⟩, hXB, hML, hPl⟩, hJ0⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hek' := ekB_sealed (ret := ret) hek hC hlim hW.top_le
  have hdt' := dtB_sealed (ret := ret) hdt hC hlim
  have hem' := muB_sealed hem
  have hev' := evB_sealed (ret := ret) hev hC hCB hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x9 = 4#64 := ⟨h2, h8, h22, h23, h9⟩
  have hwT : InWin env (regs .x12) 360 := hB.2.1.2.1
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hSl hV))))
  have hZ := PLift.up (And.intro hXB (And.intro hML hPl))
  have hJX := PLift.up (And.intro hJ0 (clLow_of_claimsT (top := top) hCl.1))
  have hCX := PLift.up hC
  have hCBX := PLift.up hCB
  have hY := PLift.up (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20
    (And.intro h21 h25))))))
  clear hJ0 hB h2 h8 h22 h23 hC hCB h18 h24 h26 h27 h20 h21 h25 h9 hCm hCl hSl hV hXB hML hPl
  rv_introT hR
  rv_symT hp stop [728, 132, 1796, 1800] with [hL, hlim, hwT, hwL, haL, hwS, haS] using [hek', hdt', hem', hev']
  · obtain ⟨hB, ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩, hCl, -, hV⟩ := hX.down
    obtain ⟨hXB, hML, -⟩ := hZ.down
    obtain ⟨y18, y24, y26, y27, y20, y21, y25⟩ := hY.down
    exact hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, y18, y24, y26, y27, y20, y21, y25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl,
      hV⟩, hXB.mono (by unfold kBs; omega), hML⟩, hJX.down.1⟩
  · unfold EkPreB EkPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false]
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, hX.down.2.2.2.1, hX.down.1⟩, trivial,
      room hCBX.down (c := cA + kSc + kCat) hZ.down.1.1.2 (by unfold cA kSc kCat kEk bbB cB cS; omega)⟩
  · unfold EkPostB EkPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨⟨hB1, hK1, -, hV1, hl1⟩, -, -⟩ := hret1_16
    obtain ⟨-, ⟨-, hWv, hWl, -⟩, -⟩ := hX.down
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    rw [eS] at hK1
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl1 hWl
    simp only [BitVec.reduceAdd] at hl1 hWl
    have hv1 := GkrT.vecOk_of hV1
    have hw1 := (GkrT.vecOk_of hWv).mono hret1_14.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hw1
    unfold DtPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
      Tactic.rf_get_x13, reduceCtorEq, ite_false]
    refine ⟨trivial, by rw [hl1]; rfl, hWl, ⟨_, hv1⟩, ⟨_, hw1⟩, hB1⟩
  · bs2b_chain
    exact herr 132 _ _ (.inl rfl) ⟨rfl, rfl, hB3, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · bs2b_chain
    exact herr 132 _ _ (.inl rfl) ⟨rfl, rfl, hB3, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · bs2b_chain
    have hv := GkrT.vecOk_of hX.down.2.2.2.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have n3 := hret3_14.1
    have hPl := hZ.down.2.2
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hPl
    simp only [BitVec.reduceAdd] at hPl
    unfold EvPreB EvPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      reduceCtorEq, ite_false]
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, keep_lay hCX.down (by omega) hB3 (k := 144) (by decide),
      ⟨_, hv.mono (by omega)⟩, hB3⟩, hPl,
      room hCBX.down (c := cA + kSc + kCat + kEk) (by have := hZ.down.1.1.2; omega)
        (by unfold cA kSc kCat kEk kEv bbB cB cS; omega)⟩
  · bs2b_chain
    unfold EvPostB EvPost at hret4_16
    exact herr 1796 _ _ (.inr (.inl rfl)) ⟨rfl, rfl, hret4_16.1.1, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · bs2b_chain
    unfold EvPostB EvPost at hret4_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret4_16
    obtain ⟨⟨hB4, hK4, hH4⟩, hT4, hN4⟩ := hret4_16
    obtain ⟨hB, hCm, hCl, -, hV⟩ := hX.down
    obtain ⟨hXB, hML, -⟩ := hZ.down
    obtain ⟨y18, y24, y26, y27, y20, y21, y25⟩ := hY.down
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    rw [eS] at hK1 hK4
    have ht : 1152 ≤ top.toNat := by omega
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hF : FR (top.toNat - 992) (top.toNat - 552) M m4 := by
      intro x h1 h2
      obtain ⟨c1, c2, c3⟩ := ar_b2 ht h1 h2
      rw [hK4 x c1 c2 (.inl c3), keep3_1 x (BitVec.le_def.2 (by rw [hsp]; exact c1)),
        hK2 x c1 c2 (.inr (Nat.zero_le _)), hK1 x c1 c2 (.inl c3)]
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    have hlo : ∀ b : Word, b.toNat < (env.next M).toNat → m4.getMem b = M.getMem b := fun b hb => by
      rw [heap_keep hCX.down (by omega) hB3 hB4 hH4 b (by omega), hk3 b (.inl (by omega)),
        heap_keep hCX.down (by omega) hB1 hB2 hH2 b (by omega), heap_keep hCX.down (by omega) hB hB1 hH1 b hb]
    have hT3 : m3.getMem (regs .x12) = m2.getMem (regs .x12) := tag_of hCX.down hlim hret3_14 id
    have hG4 : Ground m4 (regs .x12) false := by
      have := hXB.1.1
      unfold Ground at this ⊢
      rw [hT4, hT3, hT2, hT1]; exact this
    obtain ⟨⟨hL3, hWv, hWl, hPt, hVa, hMe⟩, hCl', hV'⟩ := binv_mem hlim hCm hCl hV hF hlo (by omega)
    obtain ⟨f1, f2, f3⟩ := fr3 hF
    exact hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, y18, y24, y26, y27, y20, y21, y25, hB4, hL3, hWv, hWl, hPt, hVa, hMe,
      hCl', hV'⟩, xb_keep hXB hCm.1 hlim f1 f2 hlo hG4 (nx4 hXB.1.2 hN1 hN2 hret3_16 hN4),
      memLen_keep hML hlim f3⟩,
      keepJ_low hKJ hJX.down.1 ht hJX.down.2 hlo (frSub hF (Nat.sub_le_sub_left (by decide) _)
        (Nat.sub_le_sub_left (by decide) _))⟩
  · bs2b_chain
    unfold EvPostB EvPost at hret4_16
    exact herr 1800 _ _ (.inr (.inr rfl)) ⟨rfl, rfl, bres hCX.down hlim (k := 8) (by decide) hret4_16.1.1,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => .inr rfl⟩

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.bs2bG_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.bs2bG_ok
