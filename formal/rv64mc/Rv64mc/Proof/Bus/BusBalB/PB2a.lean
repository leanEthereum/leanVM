/-
  Rv64mc.Proof.Bus.BusBalB.PB2a

  The bytecode's share's second part's first half (instructions 298 to 318) of `verify_bus_balance` with no abort:
  `BusBalT.bs2a_ok` re-run with `next_scalar` and `concat` at their no-abort contracts (`nsB_sealed`,
  `catB_sealed`), to `BS2InvB` or `next_scalar`'s error (298). `concat` joins the point's first `log_bytecode`
  elements (at most `30`, `LayoutBounds`) and the four challenges, so the bytecode point has at most `34` elements
  and `concat` charges at most `kCat`.

  ## Main definitions

  * `BS2InvB`

  ## Main results

  * `lb_le`, `bs2aB_ok`
-/

import Rv64mc.Proof.Bus.BusBalB.PB1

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

/-- After `concat` with no abort (instruction 318): `BS2Inv`, `XB` within `cA + kSc + kCat`, `MemLen`, the bytecode
    point of at most `34` elements. -/
def BS2InvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BS2Inv env ret top regs m R M ∧ XB env top regs m (cA + kSc + kCat) M ∧ MemLen top M ∧
    (vecLen M (top + 18446744073709551040#64)).toNat ≤ 34

/-- **`log_bytecode` at most `30`**, from the Model layout's `LayoutBounds`. -/
theorem lb_le {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} (h : LayM env top regs m M) :
    (m.getMem (regs .x11 + 160#64)).toNat ≤ 30 := by
  obtain ⟨l, bc, hA, hI, -⟩ := h
  have e := hA.logBytecode
  have b := hI.ok.bounds.logBytecode
  rw [show regs .x11 + BitVec.ofNat 64 Layouts.Layout.log_bytecode = regs .x11 + 160#64 from rfl] at e
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact b

set_option rv_sym.heap true in
/-- **The share's value and the bytecode point with no abort**: `BS2InvB`, or `next_scalar`'s error (298). -/
theorem bs2aB_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needC : Nat} (hnN : 1152 + needN ≤ need) (hnC : 1152 + needC ≤ need)
    (hns : NsW env p L.nextScalar.idx needN) (hcat : CsW env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (herr : ∀ R M, XInv env ret top regs m 298 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 298, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, BS2InvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 636, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BS1InvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 596, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h22, h23, h18, h24, h26, h27, h20, h21, h25, h9, hB, hCm, hCl, hSl⟩, hXB, hML⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hns' := nsB_sealed (ret := ret) hns hC.tO hlim hW.top_le
  have hcat' := catB_sealed (ret := ret) hcat hC hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x9 = 4#64 := ⟨h2, h8, h22, h23, h9⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlb := lb_le hXB.2.2.2.2
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl hSl)))
  have hZ := PLift.up (And.intro hXB hML)
  have hCX := PLift.up hC
  have hCBX := PLift.up hCB
  have hY := PLift.up (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20
    (And.intro h21 h25))))))
  clear hB h2 h8 h22 h23 hC hCB h18 h24 h26 h27 h20 h21 h25 h9 hCm hCl hSl hXB hML
  rv_introT hR
  rv_symT hp stop [636, 298] with [hL, hlim] using [hns', hcat']
  · unfold NsPreB SlPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, hX.down.1⟩, hZ.down.1.1.1,
      sp_at hCBX.down hCX.down hX.down.1 hlim⟩
  · unfold NsPostB SlPost at hret1_16
    refine herr _ _ ?_
    exact ⟨rfl, rfl, hret1_16.1.1, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · unfold NsPostB SlPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨⟨hB1, hK1, -⟩, -, hN1⟩ := hret1_16
    have hO := hCX.down.tO
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    rw [eS] at hK1
    obtain ⟨-, ⟨-, -, -, ⟨hv, -, hb⟩, -, -⟩, -, hSl⟩ := hX.down
    have e1 : m1.getMem (top + 18446744073709550704#64) = M.getMem (top + 18446744073709550704#64) :=
      hK1 _ (by tn) (by tn) (.inl (by tn))
    have n1 := hret1_14.1
    unfold CatPreB CatPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false]
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial,
      ?_, ?_, ?_⟩, ?_, ?_⟩
    · rdf
      rw [e1, hY.down.1]
      exact (SlOk.le ⟨_, hv⟩ hb).mono (by nxf; exact n1)
    · rdf
      exact hSl.mono (by nxf; exact n1)
    · exact bs_slot hO hlim (c := 18446744073709551200#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551192#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551184#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551176#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550616#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550608#64) (by decide) (by decide) hB1)))))
    · rdf
      rw [hY.down.1]
      simp only [show (4#64).toNat = 4 from rfl]
      omega
    · exact room hCBX.down (c := cA + kSc) (by nxf; have := hZ.down.1.1.2; omega)
        (by unfold cA kSc kCat bbB cB cS; omega)
  · unfold NsPostB SlPost at hret1_16
    unfold CatPostB CatPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false] at hret1_16 hret2_16
    obtain ⟨⟨hB1, hK1, hH1⟩, hG1, hN1⟩ := hret1_16
    obtain ⟨⟨hB2, hK2, hH2, hV2⟩, hl2, hT2, hN2⟩ := hret2_16
    obtain ⟨hB, hCm, hCl, hSl⟩ := hX.down
    obtain ⟨hXB, hML⟩ := hZ.down
    obtain ⟨y18, y24, y26, y27, y20, y21, y25⟩ := hY.down
    have hO := hCX.down.tO
    have hlay := env.layout
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have eT : (top + 18446744073709551040#64).toNat = top.toNat - 576 := by tn
    have f0 : (top + 18446744073709550608#64).toNat = top.toNat - 1008 := by tn
    have f1 : (top + 18446744073709550616#64).toNat = top.toNat - 1000 := by tn
    have f3 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := by tn
    have f4 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
    have f5 : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    rw [eS] at hK1
    rw [eT] at hK2
    have hB1' : BaseM env ret top regs m ((((((m1.setMem (top + 18446744073709550608#64)
        (m1.getMem (top + 18446744073709551184#64))).setMem (top + 18446744073709550616#64)
        (m1.getMem (top + 18446744073709551192#64))).setMem (top + 18446744073709551176#64)
        (m1.getMem (top + 18446744073709550704#64))).setMem (top + 18446744073709551184#64) (R Reg.x18)).setMem
        (top + 18446744073709551192#64) (R Reg.x19)).setMem (top + 18446744073709551200#64) 4#64) :=
      bs_slot hO hlim (c := 18446744073709551200#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551192#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551184#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551176#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550616#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550608#64) (by decide) (by decide) hB1)))))
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n2 hN2
    have nF : (env.next M).toNat ≤ (env.next m2).toNat := by omega
    have kF : ∀ a b, top.toNat - 992 ≤ a → b ≤ top.toNat - 576 → FR a b M m2 := by
      intro a b ha hb x h1 h2
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := fr_ar (by omega) (Nat.le_trans ha h1) (Nat.lt_of_lt_of_le h2 hb)
      rw [hK2 x c1 c2 (.inl (Nat.lt_of_lt_of_le h2 hb)), GkrT.rd_set (by rw [f5]; exact c8),
        GkrT.rd_set (by rw [f4]; exact c7), GkrT.rd_set (by rw [f3]; exact c6), GkrT.rd_set (by rw [eS]; exact c3.ne),
        GkrT.rd_set (by rw [f1]; exact c5), GkrT.rd_set (by rw [f0]; exact c4), hK1 x c1 c2 (.inl c3)]
    have hlo : ∀ b : Word, b.toNat < (env.next M).toNat → m2.getMem b = M.getMem b := fun b hb => by
      have := hB.1.1.2.1
      rw [heap_keep hCX.down (by omega) hB1' hB2 hH2 b (by nxf; omega), GkrT.rd_set (by rw [f5]; omega),
        GkrT.rd_set (by rw [f4]; omega), GkrT.rd_set (by rw [f3]; omega), GkrT.rd_set (by rw [eS]; omega),
        GkrT.rd_set (by rw [f1]; omega), GkrT.rd_set (by rw [f0]; omega), heap_keep hCX.down (by omega) hB hB1 hH1 b hb]
    have hG2 : Ground m2 (regs .x12) false := by
      unfold Ground
      rw [hT2]
      change Ground _ (regs .x12) false
      exact gr_set hCX.down hlim (by decide) (gr_set hCX.down hlim (by decide) (gr_set hCX.down hlim (by decide)
        (gr_set hCX.down hlim (by decide) (gr_set hCX.down hlim (by decide) (gr_set hCX.down hlim (by decide)
          hG1)))))
    refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, y18, y24, y26, y27, y20, y21, y25, rfl, hB2,
      cmem_keep hCm hlim (kF _ _ (by omega) (by omega)) (kF _ _ (by omega) (by omega))
        (kF _ _ (by omega) (by omega)) nF,
      claimsC_keep hCl nF (fun b h3 h4 => kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega) b
        (by revert h3; tn) (by revert h4; tn)) hlo, hSl.mono nF⟩, hV2⟩,
      xb_keep hXB hCm.1 hlim (kF _ _ (by omega) (by omega)) (kF _ _ (by omega) (by omega)) hlo hG2
        (by have := hXB.1.2; omega),
      memLen_keep hML hlim (kF _ _ (by omega) (by omega)), ?_⟩
    rw [hl2]
    rdf
    rw [y18]
    simp only [show (4#64).toNat = 4 from rfl]
    omega

end Rv64mc.Proof.Bus.BusBalB.PB
