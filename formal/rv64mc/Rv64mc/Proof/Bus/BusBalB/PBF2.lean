/-
  Rv64mc.Proof.Bus.BusBalB.PBF2

  The framework and forms part's second half's calls (instructions 409 to 428) of `verify_bus_balance` with no
  abort: `BusBalT.fw2_ok` re-run with `from_elem::<Form>` and `from_elem::<Vec<Form>>` at their no-abort contracts
  (`feB_sealed`, `fvB_sealed`), to `F2InvB`: besides `F2Inv` and `XB`, the forms `FormsInit` (six tables, `tables_six`;
  each copy of the three empty `Form`s three long, `CopyLen`; each `Form` empty) with their headers below `NEXT`
  (`FI`), so that the side loop's head keeps them (`fi_keep`).

  ## Main definitions

  * `FI`, `kF2`, `F2InvB`

  ## Main results

  * `tables_six`, `len0`, `fi_keep`, `fw2B_ok`
-/

import Rv64mc.Proof.Bus.BusBalB.PBF1

namespace Rv64mc.Proof.Bus.BusBalB.PB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT ElemsT EmptyFormsT)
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

set_option hygiene false in
/-- `FR` over `[top - a, top - b)` through a chain of stores into the frame outside it. -/
local macro "frs" : tactic => `(tactic|
  repeat (first | exact FR.refl | refine FR.setT ?_ ht (by decide) (by decide)))

/-- **`FormsInit` with its headers below `NEXT`**: the forms' buffer (six headers) and each element's (three). -/
def FI (env : Env) (top : Word) (M : MachineState) : Prop :=
  FormsInit top M ∧ (vecPtr M (top + 18446744073709551128#64)).toNat + 144 ≤ (env.next M).toNat ∧
    ∀ o, o < 6 → (vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat + 72 ≤
      (env.next M).toNat

/-- The forms' and `from_elem`s' charges. -/
def kF2 : Nat := kFw + 512 + kFev

/-- At `from_elem::<Vec<Form>>`'s return with no abort (instruction 428): `F2Inv`, `XB` within `cA + kF2`, `FI`,
    `FL`, and some `W` below which the bus layouts' placements end (`LayMW`), at or above which the forms lie
    (`FormsOk`). -/
def F2InvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  F2Inv env ret top regs m R M ∧ XB env top regs m (cA + kF2) M ∧ FI env top M ∧ FL top M ∧
    ∃ W : Word, LayMW env top regs m W.toNat M ∧
      FormsOk env W M (vecPtr M (top + 18446744073709551128#64)) (vecLen M (top + 18446744073709551128#64)).toNat

/-- **Six tables**: the `Layout`'s tables' length word, the Model's `tablesRust`. -/
theorem tables_six {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} (h : LayM env top regs m M) :
    m.getMem (regs .x11 + 16#64) = 6#64 := by
  obtain ⟨l, bc, hA, hI, -⟩ := h
  obtain ⟨ptr, cap, hv, -⟩ := hA.tables
  have e := hv.len_eq
  rw [hI.ok.tables, Runtime.VecHdrT.vecLen_eq,
    show regs .x11 + BitVec.ofNat 64 Layouts.Layout.tables + 16#64 = regs .x11 + 16#64 by
      simp only [Layouts.Layout.tables, BitVec.add_zero]] at e
  rw [e]; rfl

/-- `NEXT` within two charges. -/
theorem le_add2 {a b c x y : Nat} (h1 : a ≤ b + y) (h2 : b ≤ c + x) : a ≤ c + (x + y) := by omega

/-- `NEXT` through the two `from_elem`s. -/
theorem nxF2 {N0 NM N1 N2 : Nat} (h2 : N2 ≤ N1 + kFev) (h1 : N1 ≤ NM + 512) (h0 : NM ≤ N0 + (cA + kFw)) :
    N2 ≤ N0 + (cA + kF2) := by
  unfold kF2
  generalize kFev = a at *
  generalize kFw = b at *
  generalize cA = c at *
  omega

/-- A vector of capacity `0` is empty. -/
theorem len0 {env : Env} {M : MachineState} {a : Word} {s : Nat} (h : VecT env M a s) (hc : vecCap M a = 0#64) :
    (vecLen M a).toNat = 0 := by
  have := (Layout.FormReprT.vecT_buf h).2.1
  rw [hc] at this
  exact Nat.eq_zero_of_le_zero this

/-- The `k`-th of `n` headers of `24` bytes from `P`, below `NEXT`, as a number. -/
theorem hdr_nat {P : Word} {N k n : Nat} (h : P.toNat + 24 * n ≤ N) (hN : N < 2 ^ 64) (hk : k < n) (c : Nat)
    (hc : c < 24) : (P + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 c).toNat = P.toNat + 24 * k + c := by
  rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

/-- **`FI` kept** by a memory agreeing on the forms' header and below `NEXT`, `NEXT` no lower. -/
theorem fi_keep {env : Env} {top : Word} {M X : MachineState} (h : FI env top M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hS : FR (top.toNat - 488) (top.toNat - 464) M X)
    (hH : HK env M X) (hn : (env.next M).toNat ≤ (env.next X).toNat) : FI env top X := by
  obtain ⟨⟨h6, h3⟩, hb, he⟩ := h
  have hNl := (env.next M).isLt
  have eS : (top + 18446744073709551128#64).toNat = top.toNat - 488 := by tn
  obtain ⟨eP, eL⟩ := Layout.FromElemVecFormT.hdr_keep (M := M) (M' := X) (a := top + 18446744073709551128#64)
    (by omega) fun b h1 h2 => hS b (by omega) (by omega)
  have eE : ∀ o, o < 6 → vecPtr X (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o)) =
      vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o)) ∧
      vecLen X (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o)) =
      vecLen M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o)) := fun o ho => by
    have e := hdr_nat (P := vecPtr M (top + 18446744073709551128#64)) (n := 6) (by omega) hNl ho 0 (by omega)
    simp only [BitVec.add_zero, Nat.add_zero] at e
    exact Layout.FromElemVecFormT.hdr_keep (by omega) fun b h1 h2 => hH b (by omega)
  refine ⟨⟨by rw [eL]; exact h6, fun o ho => ?_⟩, by rw [eP]; omega, fun o ho => ?_⟩
  · rw [eP, (eE o ho).1, (eE o ho).2]
    refine ⟨(h3 o ho).1, fun s hs => ?_⟩
    have e := hdr_nat (P := vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o)))
      (n := 3) (by have := he o ho; omega) hNl hs 16 (by omega)
    rw [Runtime.VecHdrT.vecLen_eq, hH _ (by have := he o ho; omega), ← Runtime.VecHdrT.vecLen_eq]
    exact (h3 o ho).2 s hs
  · rw [eP, (eE o ho).1]; have := he o ho; omega

set_option hygiene false in
/-- What `fw2B_ok`'s goals after `from_elem::<Form>` share: its post, the frame and heap facts. -/
local macro "fw2_c1" : tactic => `(tactic| (
  unfold FePostB FePost Layout.FromElemFormT.PostT at hret1_16
  simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false] at hret1_16
  obtain ⟨⟨hB1, hK1, hH1, hV1, hl1, hF1, hFs1, hc0', hc24, hc48⟩, hT1, hN1⟩ := hret1_16
  obtain ⟨hB, hCm, hCl, hV, hV0, hV1', hb0, ha8⟩ := hX.down
  obtain ⟨hXB, hFL⟩ := hZ.down
  have hCx := hCX.down
  have hO := hCx.tO
  have eS1 : (top + 18446744073709551152#64).toNat = top.toNat - 464 := by tn
  rw [eS1] at hK1
  have n1 := hret1_14.1
  simp (disch := decide) only [next_slot hlim] at n1 hN1
  have hB6 : BaseM env ret top regs m (S6 top M) := bs_slot hO hlim (c := 18446744073709551456#64) (by decide)
    (by decide) (bs_slot hO hlim (c := 18446744073709551448#64) (by decide) (by decide)
    (bs_slot hO hlim (c := 18446744073709551440#64) (by decide) (by decide)
    (bs_slot hO hlim (c := 18446744073709551120#64) (by decide) (by decide)
    (bs_slot hO hlim (c := 18446744073709551112#64) (by decide) (by decide)
    (bs_slot hO hlim (c := 18446744073709551104#64) (by decide) (by decide) hB)))))
  have hnm1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
  have e16 : m1.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) :=
    keep_lay hCx (by omega) hB1 (k := 16) (by decide)
  have hG6 : Ground (S6 top M) (regs .x12) false := by
    unfold S6
    exact gr_set hCx hlim (by decide) (gr_set hCx hlim (by decide) (gr_set hCx hlim (by decide)
      (gr_set hCx hlim (by decide) (gr_set hCx hlim (by decide) (gr_set hCx hlim (by decide) hXB.1.1)))))
  have hGr1 : Ground m1 (regs .x12) false := by unfold Ground at hG6 ⊢; rw [hT1]; exact hG6
  have hlt := Layout.FormReprT.vecT_lt hV1
  have eP : vecPtr (m1.setMem (top + 18446744073709550656#64) (m1.getMem (regs .x11 + 16#64)))
      (top + 18446744073709551152#64) = vecPtr m1 (top + 18446744073709551152#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; rdf
  have eL : vecLen (m1.setMem (top + 18446744073709550656#64) (m1.getMem (regs .x11 + 16#64)))
      (top + 18446744073709551152#64) = vecLen m1 (top + 18446744073709551152#64) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; rdf))

set_option rv_sym.heap true in
/-- **The forms with no abort**: from `F1InvB` (instruction 409) to `F2InvB` (428). -/
theorem fw2B_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE needV : Nat} (hnE : 1152 + needE ≤ need) (hnV : 1152 + needV ≤ need)
    (hfe : FeW env p L.form_AsSpecFromElem_FromElemGlobal.idx needE)
    (hfv : FvWL env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (hnext : ∀ R M, F2InvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F1InvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 818, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, hB, hCm, hCl, hV, hV0, hV1, hb0, ha8⟩, hXB, hFL⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hfe' := feB_sealed (ret := ret) hfe hC hlim hW.top_le
  have hfv' := fvB_sealed (ret := ret) hfv hC hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = regs .x11 := ⟨h2, h8, h9, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hsix := tables_six hXB.2.2.2.2
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hV (And.intro hV0 (And.intro hV1
    (And.intro hb0 ha8)))))))
  have hZ := PLift.up (And.intro hXB hFL)
  have hCX := PLift.up hC
  have hCBX := PLift.up hCB
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  clear hB h2 h8 h9 h23 hC hCB h24 h26 h27 h20 h21 h25 hCm hCl hV hV0 hV1 hb0 ha8 hXB hFL
  rv_introT hR
  rv_symT hp stop [856] with [hL, hlim, hwL, haL] using [hfe', hfv']
  · obtain ⟨hB, -⟩ := hX.down
    have hO := hCX.down.tO
    unfold FePreB FePre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩, by rdf,
      by rdf, ?_⟩, room hCBX.down (c := cA + kFw) (by nxf; exact hZ.down.1.1.2)
        (by unfold cA kFw kBs kSc kCat kEk kEv bbB cB cS; omega)⟩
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
    unfold FvPreB FvPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false]
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩,
      vecFormT_set ⟨hV1, by rw [hl1]; exact hFs1⟩ hlim hnm1 (by decide) (.inl (by tn)), by rw [e16]; omega,
      bs_slot hO hlim (c := 18446744073709550656#64) (by decide) (by decide) hB1⟩, by rw [e16, hsix]; decide,
      by rw [eL, hl1], fun k hk => ?_,
      room hCBX.down (c := cA + kFw + 512) (by rw [next_slot hlim (by decide)]; exact le_add2 hN1 hXB.1.2)
        (by unfold cA kFw kBs kSc kCat kEk kEv kFev bbB cB cS; omega)⟩
    rw [eP]
    have hw : (vecPtr m1 (top + 18446744073709551152#64) + BitVec.ofNat 64 (24 * k)).toNat =
        (vecPtr m1 (top + 18446744073709551152#64)).toNat + 24 * k := toNat_add_ofNat (by have := hF1.2; omega)
    have hl := env.layout
    have hne : ∀ c : Nat, c < 24 →
        (vecPtr m1 (top + 18446744073709551152#64) + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 c).toNat ≠
          (top + 18446744073709550656#64).toNat := fun c hc => by
      have es : (top + 18446744073709550656#64).toNat = top.toNat - 960 := by tn
      rw [toNat_add_ofNat (by have := hF1.2; omega), hw, es]
      have := hF1.2; have := hnm1; omega
    rw [Runtime.VecHdrT.vecLen_eq, GkrT.rd_set (hne 16 (by omega)), ← Runtime.VecHdrT.vecLen_eq]
    have hcap : vecCap m1 (vecPtr m1 (top + 18446744073709551152#64) + BitVec.ofNat 64 (24 * k)) = 0#64 := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simpa using hc0'
      · exact hc24
      · rw [show BitVec.ofNat 64 (24 * 2) = 48#64 from rfl, hc48, Runtime.VecHdrT.vecCap_eq]
        rdf
    have := len0 (hFs1 k hk).1 hcap
    exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
  · fw2_c1
    unfold FvPostB FvPost CopyLen Layout.FromElemVecFormFreshT.PostT Layout.FromElemVecFormT.PostT at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret2_16
    obtain ⟨⟨hB2, hK2, hH2, ⟨hV2, hl2, hfr2, hE2⟩, hLo2⟩, hCL2, hT2, hN2⟩ := hret2_16
    have eS2 : (top + 18446744073709551128#64).toNat = top.toNat - 488 := by tn
    rw [eS2] at hK2
    have nS1 : env.next (m1.setMem (top + 18446744073709550656#64) (m1.getMem (regs .x11 + 16#64))) =
      env.next m1 := next_slot hlim (by decide)
    have n2 := hret2_14.1
    rw [nS1] at n2 hN2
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
    have hGr : Ground m2 (regs .x12) false := by
      unfold Ground
      rw [hT2]
      change Ground _ (regs .x12) false
      exact gr_set hCx hlim (by decide) hGr1
    have hn6e : (vecLen m2 (top + 18446744073709551128#64)).toNat = 6 := by
      rw [hl2, e16, hsix]; rfl
    have hFI : FI env top m2 := by
      have hNl := (env.next m2).isLt
      have hbuf : (vecPtr m2 (top + 18446744073709551128#64)).toNat + 144 ≤ (env.next m2).toNat := by
        rcases (Layout.FormReprT.vecT_buf hV2).1 with h0 | ⟨-, h2, -⟩
        · omega
        · unfold Env.Live at h2; omega
      refine ⟨⟨hn6e, fun o ho => ⟨?_, fun s hs => ?_⟩⟩, hbuf, fun o ho => ?_⟩
      · rw [hCL2 o (by rw [e16, hsix]; exact ho), eL, hl1]; rfl
      · have hV := (hE2.1 o (by rw [e16, hsix]; exact ho)).1
        have hcap := hE2.2.2 hEmp o (by rw [e16, hsix]; exact ho)
        have hlo := hCL2 o (by rw [e16, hsix]; exact ho)
        rw [eL, hl1] at hlo
        exact len0 (hV.2 s (by rw [hlo]; exact hs)).1 (hcap s (by rw [hlo]; exact hs))
      · have hV := (hE2.1 o (by rw [e16, hsix]; exact ho)).1.1
        have hlo := hCL2 o (by rw [e16, hsix]; exact ho)
        rw [eL, hl1] at hlo
        rcases (Layout.FormReprT.vecT_buf hV).1 with h0 | ⟨-, h2, -⟩
        · rw [hlo] at h0; exact absurd h0 (by decide)
        · unfold Env.Live at h2; rw [hlo] at h2; simp only [show (3#64 : Word).toNat = 3 from rfl] at h2; omega
    have hFo : FormsOk env (env.next (S6 top M)) m2 (vecPtr m2 (top + 18446744073709551128#64))
        (vecLen m2 (top + 18446744073709551128#64)).toNat := by
      rw [hl2]
      refine ⟨⟨hE2.1, hE2.2.1, fun _ => hE2.2.2 hEmp⟩, hfr2.imp id fun h => ?_, fun i hi => ?_⟩
      · have := h.1; rw [nS1] at this; rw [hn6]; omega
      · rcases hLo2 i hi with h0 | h0 | h0
        · exact .inl h0
        · rw [nS1] at h0; exact .inr (by rw [hn6]; omega)
        · rw [h0, eP]; exact .inr hF1.1
    have hLW : LayMW env top regs m (env.next (S6 top M)).toNat m2 := by
      rw [hn6]
      exact layMW_keep (layMW_of hXB.2.2.2.2 hCm.1) hCm.1 hlim (kr3 hK').2.1 hH'
    obtain ⟨y24, y26, y27, y20, y21, y25⟩ := hY.down
    have eV0 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
    have eV1 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
    obtain ⟨f1, f2, -⟩ := kr3 hK'
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y24, y26, y27, y20, y21, y25, (hK'.2 _ (by tn) (by tn)).symm,
      (hK'.2 _ (by tn) (by tn)).symm, rfl, hB2, hCm', hV',
      hG1.vecT hV0 (by omega) (by rw [eV0]) (by rw [eV0]; omega),
      hG1.vecT hV1' (by omega) (by rw [eV1]; omega) (by rw [eV1]; omega), ?_, ?_, ?_, ?_, ?_, ?_, hV2, hl2.trans e16,
      S6 top M, by rw [hn6]; exact hn0, ⟨by rw [hn6]; omega, fun a ha => by
        rw [hn6] at ha; exact (hH' a ha).trans (hH6 a ha).symm⟩,
      hCl6, hG3, hFo⟩, xb_keep hXB hCm.1 hlim f1 f2 hH' hGr (nxF2 hN2 hN1 hXB.1.2), hFI,
      ⟨by rw [hG1.len (by omega) (by rw [eV0]) (by rw [eV0]; omega)]; exact hFL.1,
        by rw [hG1.len (by omega) (by rw [eV1]; omega) (by rw [eV1]; omega)]; exact hFL.2⟩,
      _, hLW, hFo⟩
    · rw [hG2 _ (by tn) (by tn), hK'.2 _ (by tn) (by tn)]; exact hb0
    · rw [hG2 _ (by tn) (by tn), hK'.2 _ (by tn) (by tn)]; exact ha8
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; rw [hK1 _ (by tn) (by tn) (.inl (by tn))]; rdf
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; rw [hK1 _ (by tn) (by tn) (.inl (by tn))]; rdf
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; rw [hK1 _ (by tn) (by tn) (.inl (by tn))]; rdf
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; exact e16

end Rv64mc.Proof.Bus.BusBalB.PB
