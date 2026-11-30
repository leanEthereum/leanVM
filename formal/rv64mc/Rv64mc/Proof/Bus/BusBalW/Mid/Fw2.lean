/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Fw2

  The forms (instructions 409 to 428) of `verify_bus_balance` with values: `BusBalT.fw2_ok`'s run with
  `from_elem::<Vec<Form>>` at `FvL` (each copy three long, the buffer live), from `F1InvF` to `F2InvF`. The values
  fixed at instruction 409 stay at that memory `Mw` (`WV`), with what the rest of the middle keeps of it (`Kp`: the
  heap below `NEXT`, the words at or above `top`, five frame ranges); the forms hold `forms0`'s value and are
  `FormsOk` at or above `NEXT` at `Mw`.

  ## Main definitions

  * `Kp`, `WV`, `F2InvF`

  ## Main results

  * `Kp.refl`, `Kp.trans`, `fw2_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.Fw1
import Rv64mc.Proof.Bus.BusBalW.Mid.Forms

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT ElemsT EmptyFormsT)
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM F1Inv F2Inv KR HK FR FSlot FePre FePost FvPre FvPost S6 FormsOk kr_mem
  bs_slot heap_keep next_slot slot_al keep_lay vecFormT_set)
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

set_option hygiene false in
/-- `FR` over `[top - a, top - b)` through a chain of stores into the frame outside it. -/
local macro "frs" : tactic => `(tactic|
  repeat (first | exact FR.refl | refine BusBalT.FR.setT ?_ ht (by decide) (by decide)))

set_option hygiene false in
/-- `AT` through a chain of stores into the frame. -/
local macro "ats" : tactic => `(tactic|
  repeat (first | exact fun _ _ => rfl | refine AT.trans ?_ (at_set ht (by decide))))

variable {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **What the middle keeps from `X` to `Y`**: the heap below `NEXT` at `X`, the words at or above `top`, `NEXT` no
    lower, the frame's ranges `SVals` and the records' stores read (the values' length, the point's and the values'
    words and `beta`, the bus layouts to the bytecode point, sides 0 and 1's fingerprints). -/
def Kp (env : Env) (top : Word) (X Y : MachineState) : Prop :=
  HK env X Y ∧ AT top X Y ∧ (env.next X).toNat ≤ (env.next Y).toNat ∧
    FR (top.toNat - 992) (top.toNat - 984) X Y ∧ FR (top.toNat - 936) (top.toNat - 888) X Y ∧
    FR (top.toNat - 864) (top.toNat - 512) X Y ∧ FR (top.toNat - 424) (top.toNat - 400) X Y ∧
    FR (top.toNat - 344) (top.toNat - 320) X Y

theorem Kp.refl {X : MachineState} : Kp env top X X :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl _, FR.refl, FR.refl, FR.refl, FR.refl, FR.refl⟩

theorem Kp.trans {X Y Z : MachineState} (h1 : Kp env top X Y) (h2 : Kp env top Y Z) : Kp env top X Z :=
  ⟨h1.1.trans h2.1 h1.2.2.1, h1.2.1.trans h2.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2⟩

/-- **The values fixed at instruction 409**, at `Mw`: `BaseM`, the transcript at `tc`, `MidV`, the bytecode point,
    the two fingerprints. -/
def WV (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (v : V1)
    (bcp pushF pullF : List E) (tc : Model.TState) (Mw : MachineState) : Prop :=
  BaseM env ret top regs m Mw ∧ TrF env a regs Mw tc ∧ MidV env a top Mw v ∧
    Spec.Bus.EVecAt env Mw (top + 18446744073709551040#64) bcp ∧
    Spec.Bus.EVecAt env Mw (top + 18446744073709551192#64) pushF ∧
    Spec.Bus.EVecAt env Mw (top + 18446744073709551272#64) pullF

/-- **At `from_elem::<Vec<Form>>`'s return** (instruction 428): `F2Inv`; the run from there `afterFw`; the values
    at `Mw` (`WV`), kept (`Kp`); the forms `FormsOk` at or above `NEXT` at `Mw`, holding `forms0`. -/
def F2InvF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  F2Inv env ret top regs m R M ∧ ∃ v bcp pushF pullF tc Mw,
    a.G = (afterFw a.l v bcp pushF pullF).map (·, tc) ∧ WV env a ret top regs m v bcp pushF pullF tc Mw ∧
    Kp env top Mw M ∧
    FormsOk env (env.next Mw) M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat ∧
    LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (Spec.Bus.FormsAt env)) M
      (top + 18446744073709551128#64) (forms0 a.l)

set_option hygiene false in
/-- What `fw2_okF`'s goals after `from_elem::<Form>` share: its post, the frame and heap facts. -/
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
/-- **The forms with values**: from `F1InvF` (instruction 409) to `F2InvF` (428). -/
theorem fw2_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE needV : Nat} (hnE : 1152 + needE ≤ need) (hnV : 1152 + needV ≤ need)
    (hfe : Layout.FromElemFormT.SpecT env p L.form_AsSpecFromElem_FromElemGlobal.idx needE)
    (hfv : FvL env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, F2InvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F1InvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 818, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, -, -, -⟩ := hcm
  intro R M ⟨⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, hB, hCm, hCl, hV, hV0, hV1, hb0, ha8⟩,
    v, bcp, pushF, pullF, tc, hG, hT, hMV, hbcp, hp0, hp1⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hfe' := BusBalT.fe_sealed (ret := ret) hfe hC.tO hlim hW.top_le
  have hfv' := fvL_sealed (ret := ret) hfv hC.tO hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = regs .x11 := ⟨h2, h8, h9, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hWV : WV env a ret top regs m v bcp pushF pullF tc M := ⟨hB, hT, hMV, hbcp, hp0, hp1⟩
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hV (And.intro hV0 (And.intro hV1
    (And.intro hb0 ha8)))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  have hVX := PLift.up (And.intro hG (And.intro hWV hA))
  clear hB h2 h8 h9 h23 hC h24 h26 h27 h20 h21 h25 hCm hCl hV hV0 hV1 hb0 ha8 hG hT hMV hbcp hp0 hp1 hWV hA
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
    unfold FvPostL FvPost Layout.FromElemVecFormFreshT.PostT Layout.FromElemVecFormT.PostT
      Layout.FromElemVecFormBL.CopyLen at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret2_16
    obtain ⟨⟨hB2, hK2, hH2, ⟨hV2, hl2, hfr2, hE2⟩, hLo2⟩, hCL, hLv⟩ := hret2_16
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
    have hG4 : FR (top.toNat - 864) (top.toNat - 512) M m2 := by
      have h0 : FR (top.toNat - 864) (top.toNat - 512) M (S6 top M) := by unfold S6; frs
      exact ((h0.fk hK1 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _)
        (.inl (Nat.sub_le_sub_left (by decide) _))).setT ht (by decide) (by decide)).fk hK2
        (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inl (Nat.sub_le_sub_left (by decide) _))
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hA6 : AT top M (S6 top M) := by unfold S6; ats
    have hAT : AT top M m2 := by
      refine ((hA6.trans (at_call hret1_14 (by rw [hsp]; omega) (by rw [hsp]; omega) fun b h => ?_)).trans
        (at_set ht (by decide))).trans (at_call hret2_14 (by rw [hsp]; omega) (by rw [hsp]; omega) fun b h => ?_)
      all_goals
        simp only [SretVecOut, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h
        exact slot_lt ht (by decide) (by decide) h (by decide)
    have hKp : Kp env top M m2 := ⟨hH', hAT, by omega, hK'.1, FR.sub hK'.2 (by omega) (by omega), hG4,
      FR.sub hG1 (by omega) (by omega), FR.sub hG1 (by omega) (by omega)⟩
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
    have hFo : FormsOk env (env.next M) m2 (vecPtr m2 (top + 18446744073709551128#64))
        (vecLen m2 (top + 18446744073709551128#64)).toNat := by
      rw [hl2]
      refine ⟨⟨hE2.1, hE2.2.1, fun _ => hE2.2.2 hEmp⟩, hfr2.imp id fun h => ?_, fun i hi => ?_⟩
      · have := h.1; rw [nS1] at this; omega
      · rcases hLo2 i hi with h0 | h0 | h0
        · exact .inl h0
        · rw [nS1] at h0; exact .inr (by omega)
        · rw [h0, eP]; exact .inr (by rw [← hn6]; exact hF1.1)
    obtain ⟨hG, hWV, hA⟩ := hVX.down
    have hTl := hA.1.1.2.1.tables
    obtain ⟨tp, tc', hTv, -⟩ := hTl
    have hTn : m.getMem (regs .x11 + 16#64) = BitVec.ofNat 64 a.l.tables.length := by
      have h := hTv.len_eq
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at h
      exact h
    have hTlt : a.l.tables.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hTv.len_le hTv.cap_lt) (by decide)
    have hn12 : (m1.getMem (regs .x11 + 16#64)).toNat = a.l.tables.length := by
      rw [e16, hTn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTlt]
    have hFA : LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (Spec.Bus.FormsAt env)) m2
        (top + 18446744073709551128#64) (forms0 a.l) := by
      refine forms0_at hV2 (by rw [hl2, e16, hTn]) hTlt (by rw [← hn12]; exact hLv) ?_ fun i hi => ?_
      · rw [← hn12]; exact ⟨hE2.1, hE2.2.1, fun _ => hE2.2.2 hEmp⟩
      · rw [hCL i (by rw [hn12]; exact hi), eL, hl1]
    obtain ⟨y24, y26, y27, y20, y21, y25⟩ := hY.down
    have eV0 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
    have eV1 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y24, y26, y27, y20, y21, y25, (hK'.2 _ (by tn) (by tn)).symm,
      (hK'.2 _ (by tn) (by tn)).symm, rfl, hB2, hCm', hV',
      hG1.vecT hV0 (by omega) (by rw [eV0]) (by rw [eV0]; omega),
      hG1.vecT hV1' (by omega) (by rw [eV1]; omega) (by rw [eV1]; omega), ?_, ?_, ?_, ?_, ?_, ?_, hV2, hl2.trans e16,
      S6 top M, by rw [hn6]; exact hn0, ⟨by rw [hn6]; omega, fun a ha => by
        rw [hn6] at ha; exact (hH' a ha).trans (hH6 a ha).symm⟩,
      hCl6, hG3, by rw [hn6]; exact hFo⟩, v, bcp, pushF, pullF, tc, M, hG, hWV, hKp, hFo, hFA⟩
    · rw [hG2 _ (by tn) (by tn), hK'.2 _ (by tn) (by tn)]; exact hb0
    · rw [hG2 _ (by tn) (by tn), hK'.2 _ (by tn) (by tn)]; exact ha8
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; rw [hK1 _ (by tn) (by tn) (.inl (by tn))]; rdf
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; rw [hK1 _ (by tn) (by tn) (.inl (by tn))]; rdf
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; rw [hK1 _ (by tn) (by tn) (.inl (by tn))]; rdf
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; exact e16

end Rv64mc.Proof.Bus.BusBalW.Mid

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Mid.fw2_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Mid.fw2_okF
