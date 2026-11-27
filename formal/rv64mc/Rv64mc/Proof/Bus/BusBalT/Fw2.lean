/-
  Rv64mc.Proof.Bus.BusBalT.Fw2

  The framework and forms part's second half's calls (instructions 409 to 428) of `verify_bus_balance`: the weights'
  pointer and length into `x18`, `x19`, the totals `(0, 8, 0)` at `sp + 0x280` and the empty `Form` `(0, 8, 0)` at
  `sp + 0x3d0`, `from_elem::<Form>` of it into `sp + 0x2b0` (three empty `Form`s, fresh), the tables' length into
  `sp + 0xc0`, `from_elem::<Vec<Form>>` of that vector into `sp + 0x298` (the forms, one per table); then `F2Inv`.
  The snapshot `M0` `LInv` names is the memory at `from_elem::<Form>`'s call: the forms' buffer, each element's buffer
  (a clone's, allocated by `from_elem::<Vec<Form>>`, or `from_elem::<Form>`'s result, moved) lie at or above `NEXT`
  there (`FormsOk`), by `from_elem::<Vec<Form>>`'s second contract.

  ## Main definitions

  * `S6`, `F2Inv`

  ## Main results

  * `vecFormT_set`, `fw2_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Fw1

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT ElemsT EmptyFormsT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- **A `Vec<Form>` kept across a store into the frame** outside its header. -/
theorem vecFormT_set {a c v : Word} (h : VecFormT env X a) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hc : 18446744073709550464 ≤ c.toNat)
    (ha : (top + c).toNat + 8 ≤ a.toNat ∨ a.toNat + 24 ≤ (top + c).toNat) :
    VecFormT env (X.setMem (top + c) v) a := by
  have hl := env.layout
  have hn : env.next (X.setMem (top + c) v) = env.next X := next_slot hlim hc
  have hlo : top.toNat - 1152 ≤ (top + c).toNat := by have := c.isLt; rw [BitVec.toNat_add]; omega
  have hlt := Layout.FormReprT.vecT_lt h.1
  have ep : vecPtr (X.setMem (top + c) v) a = vecPtr X a := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, GkrT.rd_set (by rw [toNat_add_ofNat (by omega)]; omega)]
  have el : vecLen (X.setMem (top + c) v) a = vecLen X a := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq, GkrT.rd_set (by rw [toNat_add_ofNat (by omega)]; omega)]
  refine ⟨Layout.FormReprT.vecT_keep h.1 (by rw [hn]) fun b h1 h2 => GkrT.rd_set (by omega), ?_⟩
  rw [ep, el]
  refine Layout.FormReprT.FormsT.keep_below h.2 ?_ (by rw [hn]) fun b hb => GkrT.rd_set (by omega)
  rcases (Layout.FormReprT.vecT_buf h.1).1 with h0 | ⟨-, h2, -⟩
  · exact .inl h0
  · unfold Env.Live at h2; exact .inr (by omega)

/-- The memory after the totals' and the empty `Form`'s six stores (instructions 412 to 417). -/
abbrev S6 (top : Word) (M : MachineState) : MachineState :=
  (((((M.setMem (top + 18446744073709551104#64) 0#64).setMem (top + 18446744073709551112#64) 8#64).setMem
    (top + 18446744073709551120#64) 0#64).setMem (top + 18446744073709551440#64) 0#64).setMem
    (top + 18446744073709551448#64) 8#64).setMem (top + 18446744073709551456#64) 0#64

/-- At `from_elem::<Vec<Form>>`'s return (instruction 428): `F1Inv`'s registers, the weights' pointer and length
    in `x18`, `x19`, `8` in `x22`; `BaseM`, `CMem`, the bytecode point, sides 0 and 1's fingerprints, the weights'
    copies at `sp + 0xb0`, `sp + 0xa8`; the totals `(0, 8, 0)` at `sp + 0x280`; the tables' length at `sp + 0xc0`;
    the forms at `sp + 0x298` a vector of `Vec<Form>`s, as many as the tables, `FormsOk` at or above `NEXT` at a
    snapshot `M0` at which the claims are `ClaimsT`, the heap allocated before it and the claims' header kept since. -/
def F2Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = regs .x11 ∧ R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    R .x18 = M.getMem (top + 18446744073709550928#64) ∧ R .x19 = M.getMem (top + 18446744073709550936#64) ∧
    R .x22 = 8#64 ∧
    BaseM env ret top regs m M ∧ CMem env top m M (regs .x11) ∧ VecT env M (top + 18446744073709551040#64) 16 ∧
    VecT env M (top + 18446744073709551192#64) 16 ∧ VecT env M (top + 18446744073709551272#64) 16 ∧
    M.getMem (top + 18446744073709550640#64) = M.getMem (top + 18446744073709550928#64) ∧
    M.getMem (top + 18446744073709550632#64) = M.getMem (top + 18446744073709550936#64) ∧
    M.getMem (top + 18446744073709551104#64) = 0#64 ∧ M.getMem (top + 18446744073709551112#64) = 8#64 ∧
    M.getMem (top + 18446744073709551120#64) = 0#64 ∧
    M.getMem (top + 18446744073709550656#64) = m.getMem (regs .x11 + 16#64) ∧
    VecT env M (top + 18446744073709551128#64) 24 ∧
    vecLen M (top + 18446744073709551128#64) = m.getMem (regs .x11 + 16#64) ∧
    ∃ M0, Since env m M0 M ∧ ClaimsT env M0 (top + 18446744073709550968#64) ∧
      FR (top.toNat - 648) (top.toNat - 624) M0 M ∧
      FormsOk env (env.next M0) M (vecPtr M (top + 18446744073709551128#64))
        (vecLen M (top + 18446744073709551128#64)).toNat

set_option hygiene false in
/-- `KR` through a chain of stores into the frame outside it. -/
local macro "krs" : tactic => `(tactic|
  repeat (first | exact KR.refl | refine KR.setT ?_ ht (by decide) (by decide) (by decide)))

set_option hygiene false in
/-- `HK` through a chain of stores into the frame. -/
local macro "hks" : tactic => `(tactic|
  repeat (first | exact fun _ _ => rfl | refine HK.setT ?_ hlim hnM (by decide)))

set_option hygiene false in
/-- `FR` over `[top - a, top - b)` through a chain of stores into the frame outside it. -/
local macro "frs" : tactic => `(tactic|
  repeat (first | exact FR.refl | refine FR.setT ?_ ht (by decide) (by decide)))

set_option hygiene false in
/-- What `fw2_ok`'s goals after `from_elem::<Form>` share: its post, the frame and heap facts. -/
local macro "fw2_c1" : tactic => `(tactic| (
  unfold FePost Layout.FromElemFormT.PostT at hret1_16
  simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false] at hret1_16
  obtain ⟨hB1, hK1, hH1, hV1, hl1, hF1, hFs1, hc0', hc24, hc48⟩ := hret1_16
  obtain ⟨hB, hCm, hCl, hV, hV0, hV1', hb0, ha8⟩ := hX.down
  have hCx := hCX.down
  have hO := hCx.tO
  have eS1 : (top + 18446744073709551152#64).toNat = top.toNat - 464 := by tn
  rw [eS1] at hK1
  have n1 := hret1_14.1
  simp (disch := decide) only [next_slot hlim] at n1
  have hB6 : BaseM env ret top regs m (S6 top M) := bs_slot hO hlim (c := 18446744073709551456#64) (by decide)
    (by decide) (bs_slot hO hlim (c := 18446744073709551448#64) (by decide) (by decide)
    (bs_slot hO hlim (c := 18446744073709551440#64) (by decide) (by decide)
    (bs_slot hO hlim (c := 18446744073709551120#64) (by decide) (by decide)
    (bs_slot hO hlim (c := 18446744073709551112#64) (by decide) (by decide)
    (bs_slot hO hlim (c := 18446744073709551104#64) (by decide) (by decide) hB)))))
  have hnm1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
  have e16 : m1.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) :=
    keep_lay hCx (by omega) hB1 (k := 16) (by decide)))

set_option rv_sym.heap true in
/-- **The forms**: from `F1Inv` (instruction 409) to `F2Inv` (428). -/
theorem fw2_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE needV : Nat} (hnE : 1152 + needE ≤ need) (hnV : 1152 + needV ≤ need)
    (hfe : Layout.FromElemFormT.SpecT env p L.form_AsSpecFromElem_FromElemGlobal.idx needE)
    (hfv : Layout.FromElemVecFormFreshT.SpecT env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, F2Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F1Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 818, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, hB, hCm, hCl, hV, hV0, hV1, hb0, ha8⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hfe' := fe_sealed (ret := ret) hfe hC.tO hlim hW.top_le
  have hfv' := fv_sealed (ret := ret) hfv hC.tO hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = regs .x11 := ⟨h2, h8, h9, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hV (And.intro hV0 (And.intro hV1
    (And.intro hb0 ha8)))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  clear hB h2 h8 h9 h23 hC h24 h26 h27 h20 h21 h25 hCm hCl hV hV0 hV1 hb0 ha8
  rv_introT hR
  rv_symT hp stop [856] with [hL, hlim, hwL, haL] using [hfe', hfv']
  · obtain ⟨hB, -⟩ := hX.down
    have hO := hCX.down.tO
    unfold FePre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩, by rdf,
      by rdf, ?_⟩
    exact bs_slot hO hlim (c := 18446744073709551456#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551448#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551440#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551120#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551112#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551104#64) (by decide) (by decide) hB)))))
  · fw2_c1
    have hV0' := hCx.lay.2.2.2.1.1
    have hb := Layout.FormReprT.vecT_buf hV0'
    rw [Runtime.VecHdrT.vecLen_eq] at hb
    unfold FvPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false]
    refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩,
      vecFormT_set ⟨hV1, by rw [hl1]; exact hFs1⟩ hlim hnm1 (by decide) (.inl (by tn)), by rw [e16]; omega,
      bs_slot hO hlim (c := 18446744073709550656#64) (by decide) (by decide) hB1⟩
  · fw2_c1
    unfold FvPost Layout.FromElemVecFormFreshT.PostT Layout.FromElemVecFormT.PostT at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret2_16
    obtain ⟨hB2, hK2, hH2, ⟨hV2, hl2, hfr2, hE2⟩, hLo2⟩ := hret2_16
    have eS2 : (top + 18446744073709551128#64).toNat = top.toNat - 488 := by tn
    rw [eS2] at hK2
    have nS1 : env.next (m1.setMem (top + 18446744073709550656#64) (m1.getMem (regs .x11 + 16#64))) =
      env.next m1 := next_slot hlim (by decide)
    have n2 := hret2_14.1
    rw [nS1] at n2
    have hn6 : env.next (S6 top M) = env.next M := by unfold S6; nxf
    have hB1' := bs_slot hO hlim (c := 18446744073709550656#64) (v := m1.getMem (regs .x11 + 16#64)) (by decide)
      (by decide) hB1
    have hK6 : KR top M (S6 top M) := by unfold S6; krs
    have hH6 : HK env M (S6 top M) := by unfold S6; hks
    have hK' : KR top M m2 := ((hK6.fk hK1 ht (.inl (Nat.sub_le_sub_left (by decide) _))).setT ht (by decide)
      (by decide) (by decide)).fk hK2 ht (.inl (Nat.sub_le_sub_left (by decide) _))
    have hH' : HK env M m2 := (((hH6.trans (heap_keep hCx (by omega) hB6 hB1 hH1) (by rw [hn6])).setT hlim hnM
      (by decide)).trans (heap_keep hCx (by omega) hB1' hB2 hH2) (by rw [nS1]; omega))
    obtain ⟨hCm', -, hV'⟩ := kr_mem hlim hK' hH' (by omega) hCm hCl hV
    have hCl6 := (kr_mem hlim hK6 hH6 (by rw [hn6]) hCm hCl hV).2.1
    have hG1 : FR (top.toNat - 424) (top.toNat - 320) M m2 := by
      have h0 : FR (top.toNat - 424) (top.toNat - 320) M (S6 top M) := by unfold S6; frs
      exact ((h0.fk hK1 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inr (by omega))).setT ht
        (by decide) (by decide)).fk hK2 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inr (by omega))
    have hG2 : FR (top.toNat - 984) (top.toNat - 968) M m2 := by
      have h0 : FR (top.toNat - 984) (top.toNat - 968) M (S6 top M) := by unfold S6; frs
      exact ((h0.fk hK1 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _)
        (.inl (Nat.sub_le_sub_left (by decide) _))).setT ht (by decide) (by decide)).fk hK2
        (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inl (Nat.sub_le_sub_left (by decide) _))
    have hG3 : FR (top.toNat - 648) (top.toNat - 624) (S6 top M) m2 :=
      ((FR.refl.fk hK1 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _)
        (.inl (Nat.sub_le_sub_left (by decide) _))).setT ht (by decide) (by decide)).fk hK2
        (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inl (Nat.sub_le_sub_left (by decide) _))
    have hHs : HKeep env m m1 (m1.setMem (top + 18446744073709550656#64) (m1.getMem (regs .x11 + 16#64))) :=
      fun a _ h2 => by
        have hl := env.layout
        exact GkrT.rd_set (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
    -- `from_elem::<Form>`'s result: kept through the store, its `Form`s empty
    have hlt := Layout.FormReprT.vecT_lt hV1
    have eP : vecPtr (m1.setMem (top + 18446744073709550656#64) (m1.getMem (regs .x11 + 16#64)))
        (top + 18446744073709551152#64) = vecPtr m1 (top + 18446744073709551152#64) := by
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; rdf
    have eL : vecLen (m1.setMem (top + 18446744073709550656#64) (m1.getMem (regs .x11 + 16#64)))
        (top + 18446744073709551152#64) = vecLen m1 (top + 18446744073709551152#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; rdf
    have hEmp : EmptyFormsT (m1.setMem (top + 18446744073709550656#64) (m1.getMem (regs .x11 + 16#64)))
        (top + 18446744073709551152#64) := by
      intro k hk
      rw [eL, hl1] at hk
      rw [eP]
      have hk3 : k < 3 := hk
      obtain ⟨f1, f2⟩ := hF1
      have hw : (vecPtr m1 (top + 18446744073709551152#64) + BitVec.ofNat 64 (24 * k)).toNat =
          (vecPtr m1 (top + 18446744073709551152#64)).toNat + 24 * k := toNat_add_ofNat (by omega)
      have hl := env.layout
      have hne : (vecPtr m1 (top + 18446744073709551152#64) + BitVec.ofNat 64 (24 * k)).toNat ≠
          (top + 18446744073709550656#64).toNat := by
        rw [hw, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      rw [Runtime.VecHdrT.vecCap_eq, GkrT.rd_set hne, ← Runtime.VecHdrT.vecCap_eq]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simpa using hc0'
      · exact hc24
      · rw [show BitVec.ofNat 64 (24 * 2) = 48#64 from rfl, hc48, Runtime.VecHdrT.vecCap_eq]
        rdf
    obtain ⟨y24, y26, y27, y20, y21, y25⟩ := hY.down
    have eV0 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
    have eV1 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, y24, y26, y27, y20, y21, y25, (hK'.2 _ (by tn) (by tn)).symm,
      (hK'.2 _ (by tn) (by tn)).symm, rfl, hB2, hCm', hV',
      hG1.vecT hV0 (by omega) (by rw [eV0]) (by rw [eV0]; omega),
      hG1.vecT hV1' (by omega) (by rw [eV1]; omega) (by rw [eV1]; omega), ?_, ?_, ?_, ?_, ?_, ?_, hV2, hl2.trans e16,
      S6 top M, ⟨by rw [hn6]; omega, hkeep_trans (hkeep_trans hH1 hHs (by rw [hn6]; omega)) hH2
        (by rw [hn6, nS1]; omega)⟩,
      hCl6, hG3, ?_⟩
    · rw [hG2 _ (by tn) (by tn), hK'.2 _ (by tn) (by tn)]; exact hb0
    · rw [hG2 _ (by tn) (by tn), hK'.2 _ (by tn) (by tn)]; exact ha8
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; rw [hK1 _ (by tn) (by tn) (.inl (by tn))]; rdf
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; rw [hK1 _ (by tn) (by tn) (.inl (by tn))]; rdf
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; rw [hK1 _ (by tn) (by tn) (.inl (by tn))]; rdf
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; exact e16
    · rw [hl2]
      refine ⟨⟨hE2.1, hE2.2.1, fun _ => hE2.2.2 hEmp⟩, hfr2.imp id fun h => ?_, fun i hi => ?_⟩
      · have := h.1; rw [nS1] at this; rw [hn6]; omega
      · rcases hLo2 i hi with h0 | h0 | h0
        · exact .inl h0
        · rw [nS1] at h0; exact .inr (by rw [hn6]; omega)
        · rw [h0, eP]; exact .inr hF1.1


end Rv64mc.Proof.Bus.BusBalT
