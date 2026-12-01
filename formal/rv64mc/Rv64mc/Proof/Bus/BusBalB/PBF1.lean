/-
  Rv64mc.Proof.Bus.BusBalB.PBF1

  The framework and forms part's first half (instructions 364 to 409) of `verify_bus_balance` with no abort:
  `BusBalT.fw1_ok` re-run with `gpow` and `closure#2` at their no-abort contracts (`gpB_sealed`, `fcB_sealed`), to
  `F1InvB`. `closure#2`'s `LenOk` asks the weights' sixteen elements (`CMem`'s) and `memory`'s two (`MemLen`).

  ## Main definitions

  * `kFw`, `FL`, `F1InvB`

  ## Main results

  * `fw1B_ok`
-/

import Rv64mc.Proof.Bus.BusBalB.PB2b
import Rv64mc.Proof.Bus.BusBalB.PBSealF

namespace Rv64mc.Proof.Bus.BusBalB.PB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- `KR` through a chain of stores into the frame outside it. -/
local macro "krs" : tactic => `(tactic|
  repeat (first | exact KR.refl | refine KR.setT ?_ ht (by decide) (by decide) (by decide)))

set_option hygiene false in
/-- `HK` through a chain of stores into the frame. -/
local macro "hks" : tactic => `(tactic|
  repeat (first | exact fun _ _ => rfl | refine HK.setT ?_ hlim hnM (by decide)))

/-- The bytecode's share's and the two `closure#2`s' charges. -/
def kFw : Nat := kBs + 110

/-- Sides 0 and 1's framework fingerprints (at `sp + 0x2d8`, `sp + 0x328`) three elements each. -/
def FL (top : Word) (M : MachineState) : Prop :=
  vecLen M (top + 18446744073709551192#64) = 3#64 ∧ vecLen M (top + 18446744073709551272#64) = 3#64

/-- At `closure#2`'s second return with no abort (instruction 409): `F1Inv`, `XB` within `cA + kFw`, `FL`. -/
def F1InvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  F1Inv env ret top regs m R M ∧ XB env top regs m (cA + kFw) M ∧ FL top M

/-- `KR` gives `xb_keep`'s and `memLen_keep`'s ranges. -/
theorem kr3 {top : Word} {M X : MachineState} (h : KR top M X) :
    FR (top.toNat - 992) (top.toNat - 984) M X ∧ FR (top.toNat - 936) (top.toNat - 696) M X ∧
      FR (top.toNat - 672) (top.toNat - 648) M X :=
  ⟨h.1, frSub h.2 (Nat.le_refl _) (Nat.sub_le_sub_left (by decide) _),
    frSub h.2 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le_sub_left (by decide) _)⟩

set_option hygiene false in
/-- What `fw1B_ok`'s goals after the second `gpow` share: `KR` and `HK` from `M` to its memory `m2`, the ground tag
    at `m2`. -/
local macro "fw1_chain" : tactic => `(tactic| (
  unfold DtPostB DtPost at hret1_16 hret2_16
  obtain ⟨⟨hB1, hK1, hH1⟩, hT1, hN1⟩ := hret1_16
  obtain ⟨⟨hB2, hK2, hH2⟩, hT2, hN2⟩ := hret2_16
  obtain ⟨hB, hCm, hCl, hV⟩ := hX.down
  obtain ⟨hXB, hML⟩ := hZ.down
  have hCx := hCX.down
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have k2 : ∀ c : Word, 18446744073709550464 ≤ c.toNat → m2.getMem (top + c) = m1.getMem (top + c) := fun c hc =>
    keep2_1 _ (Tactic.le_of_toNat (by rw [hsp]; have := c.isLt; rw [BitVec.toNat_add]; omega))
  have k1 := fun (c : Word) (hc : 18446744073709550464 ≤ c.toNat) =>
    keep1_1 (top + c) (Tactic.le_of_toNat (by rw [hsp]; have := c.isLt; rw [BitVec.toNat_add]; omega))
  have hB5 : BaseM env ret top regs m (S5 top M) := bs_slot hCx.tO hlim (c := 18446744073709551096#64)
    (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551088#64) (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551080#64) (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551072#64) (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551064#64) (by decide) (by decide) hB))))
  have hS5 : KR top M (S5 top M) := by unfold S5; krs
  have hH5 : HK env M (S5 top M) := by unfold S5; hks
  have hG5 : Ground (S5 top M) (regs .x12) false := by
    unfold S5
    exact gr_set hCx hlim (by decide) (gr_set hCx hlim (by decide) (gr_set hCx hlim (by decide)
      (gr_set hCx hlim (by decide) (gr_set hCx hlim (by decide) hXB.1.1))))
  have hG2 : Ground m2 (regs .x12) false := by unfold Ground at hG5 ⊢; rw [hT2, hT1]; exact hG5
  simp (disch := decide) only [next_slot hlim] at n1 hN1
  have hK : KR top M m2 := (hS5.fk hK1 ht (.inr (Nat.zero_le _))).fk hK2 ht (.inr (Nat.zero_le _))
  have hH : HK env M m2 := (hH5.trans (heap_keep hCx (by omega) hB5 hB1 hH1) (by nxf; omega)).trans
    (heap_keep hCx (by omega) hB1 hB2 hH2) (by omega)))

set_option hygiene false in
/-- After the first `closure#2`: its post. -/
local macro "fw1_c3" : tactic => `(tactic| (
  unfold FcPostB FcPost at hret3_16
  simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret3_16
  obtain ⟨⟨hB3, hK3, hH3, hV3⟩, hL3', hT3, hN3⟩ := hret3_16
  have eS3 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
  rw [eS3] at hK3
  have n3 := hret3_14.1))

set_option rv_sym.heap true in
/-- **The framework closures with no abort**: from `BInvB` (instruction 364) to `F1InvB` (409). -/
theorem fw1B_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needF : Nat} (hnG : 1152 + needG ≤ need) (hnF : 1152 + needF ≤ need)
    (hgp : GpW env p L.gpow.idx needG) (hfc : FcW env p L.closure2.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (hnext : ∀ R M, F1InvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 818, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 728, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h22, h23, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl, hV⟩,
    hXB, hML⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hgp' := gpB_sealed (ret := ret) hgp hC hlim
  have hfc' := fcB_sealed (ret := ret) hfc hC hlim hW.top_le h16
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = regs .x11 := ⟨h2, h8, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro (And.intro hL3 (And.intro hWv (And.intro hWl (And.intro hPt
    (And.intro hVa hMe))))) (And.intro hCl hV)))
  have hZ := PLift.up (And.intro hXB hML)
  have hCX := PLift.up hC
  have hCBX := PLift.up hCB
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  clear hB h2 h8 h22 h23 hC hCB hL3 h24 h26 h27 h20 h21 h25 hWv hWl hPt hVa hMe hCl hV hXB hML
  rv_introT hR
  rv_symT hp stop [818] with [hL, hlim] using [hgp', hfc']
  · unfold GpPre
    simp only [updReg, Tactic.rf_get_x2, reduceCtorEq, ite_false]
    obtain ⟨hB, -⟩ := hX.down
    have hO := hCX.down.tO
    exact ⟨trivial, bs_slot hO hlim (c := 18446744073709551096#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551088#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551080#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551072#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551064#64) (by decide) (by decide) hB))))⟩
  · unfold DtPostB DtPost at hret1_16
    unfold GpPre
    simp only [updReg, Tactic.rf_get_x2, reduceCtorEq, ite_false]
    exact ⟨trivial, hret1_16.1.1⟩
  · fw1_chain
    obtain ⟨⟨-, hW2, hWl2, -, -, hM2⟩, -, -⟩ := kr_mem hlim hK hH (by omega) hCm hCl hV
    unfold FcPreB FcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, ?_, ?_, ?_, ?_, ?_, hW2, hM2, hB2⟩, hWl2,
      memLen_keep hML hlim (kr3 hK).2.2, room hCBX.down (c := cA + kBs) (by have := hXB.1.2; omega)
        (by unfold cA kBs kSc kCat kEk kEv bbB cB cS; omega)⟩ <;>
    · rw [k2 _ (by decide), k1 _ (by decide)]; rdf
  · fw1_chain
    fw1_c3
    have hK' : KR top M (S2 top M m3) := by
      exact KR.setT (KR.setT (hK.fk hK3 ht (.inl (Nat.sub_le_sub_left (by decide) _))) ht (by decide) (by decide)
        (by decide)) ht (by decide) (by decide) (by decide)
    have hH' : HK env M (S2 top M m3) :=
      HK.setT (HK.setT (hH.trans (heap_keep hCx (by omega) hB2 hB3 hH3) (by omega)) hlim hnM (by decide)) hlim hnM
        (by decide)
    have n3' : (env.next M).toNat ≤ (env.next (S2 top M m3)).toNat := by nxf; omega
    obtain ⟨⟨-, hW2, hWl2, -, -, hM2⟩, -, -⟩ := kr_mem hlim hK' hH' n3' hCm hCl hV
    have k3 : ∀ c : Word, 18446744073709550464 ≤ c.toNat → c.toNat + 432 ≤ 2 ^ 64 →
        m3.getMem (top + c) = m2.getMem (top + c) := fun c h1 h2 => by
      have := c.isLt
      have e : (top + c).toNat = top.toNat + c.toNat - 2 ^ 64 := by rw [BitVec.toNat_add]; omega
      exact hK3 _ (by rw [e]; omega) (by rw [e]; omega) (.inl (by rw [e]; omega))
    unfold FcPreB FcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, ?_, ?_, ?_, ?_, ?_, hW2, hM2, ?_⟩, hWl2,
      memLen_keep hML hlim (kr3 hK').2.2, ?_⟩
    rotate_left 5
    · exact bs_slot hCx.tO hlim (c := 18446744073709550632#64) (by decide) (by decide)
        (bs_slot hCx.tO hlim (c := 18446744073709550640#64) (by decide) (by decide) hB3)
    · exact room hCBX.down (c := cA + kBs + 55) (by nxf; have := hXB.1.2; omega)
        (by unfold cA kBs kSc kCat kEk kEv bbB cB cS; omega)
    all_goals
      rdf
      rw [k3 _ (by decide) (by decide), k2 _ (by decide), k1 _ (by decide)]
      rdf
  · fw1_chain
    fw1_c3
    unfold FcPostB FcPost at hret4_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret4_16
    obtain ⟨⟨hB4, hK4, hH4, hV4⟩, hL4', hT4, hN4⟩ := hret4_16
    have eS4 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
    rw [eS4] at hK4
    have n4 := hret4_14.1
    simp (disch := decide) only [next_slot hlim] at n4 hN4
    have hB3' : BaseM env ret top regs m (S2 top M m3) := bs_slot hCx.tO hlim (c := 18446744073709550632#64)
      (by decide) (by decide)
      (bs_slot hCx.tO hlim (c := 18446744073709550640#64) (by decide) (by decide) hB3)
    have hK' : KR top M m4 := by
      exact (KR.setT (KR.setT (hK.fk hK3 ht (.inl (Nat.sub_le_sub_left (by decide) _))) ht (by decide)
        (by decide) (by decide)) ht (by decide) (by decide) (by decide)).fk hK4 ht
        (.inl (Nat.sub_le_sub_left (by decide) _))
    have hH' : HK env M m4 :=
      (HK.setT (HK.setT (hH.trans (heap_keep hCx (by omega) hB2 hB3 hH3) (by omega)) hlim hnM (by decide)) hlim hnM
        (by decide)).trans (heap_keep hCx (by omega) hB3' hB4 hH4) (by nxf; omega)
    obtain ⟨hCm', hCl', hV'⟩ := kr_mem hlim hK' hH' (by omega) hCm hCl hV
    have hF : FR (top.toNat - 424) (top.toNat - 400) m3 m4 := by
      refine (FR.setT (FR.setT FR.refl ht (by decide) (by decide)) ht (by decide) (by decide)).fk hK4
        (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inl (Nat.sub_le_sub_left (by decide) _))
    have eV : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
    have hG4 : Ground m4 (regs .x12) false := by
      unfold Ground
      rw [hT4]
      change Ground _ (regs .x12) false
      refine gr_set hCx hlim (by decide) (gr_set hCx hlim (by decide) ?_)
      unfold Ground at hG2 ⊢; rw [hT3]; exact hG2
    obtain ⟨y24, y26, y27, y20, y21, y25⟩ := hY.down
    obtain ⟨f1, f2, -⟩ := kr3 hK'
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y24, y26, y27, y20, y21, y25, hB4, hCm', hCl', hV',
      hF.vecT hV3 (by omega) (by rw [eV]) (by rw [eV]; omega), hV4, ?_, ?_⟩,
      xb_keep hXB hCm.1 hlim f1 f2 hH' hG4 (by have := hXB.1.2; unfold kFw; omega),
      by rw [hF.len (by omega) (by rw [eV]) (by rw [eV]; omega)]; exact hL3', hL4'⟩
    · rw [hK4 _ (by tn) (by tn) (.inl (by tn)), (hK'.2 _ (by tn) (by tn))]; rdf
    · rw [hK4 _ (by tn) (by tn) (.inl (by tn)), (hK'.2 _ (by tn) (by tn))]; rdf

end Rv64mc.Proof.Bus.BusBalB.PB
