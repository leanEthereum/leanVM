/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Fw3

  The sides' records (instructions 428 to 477) of `verify_bus_balance` with values: `BusBalT.fw3_ok`'s run (no call),
  from `F2InvF` to `LInvH 0`: `LInv 0` by `BusBalT.fw3_inv`; `LVals` at `forms0` and no totals; `VLowP` at `NEXT` of
  the memory at instruction 409 (`vlow_of`, the records' stores `RecV`); `FormsSep` (every form empty); `PWLow`
  (the point and sides 0 and 1's weights allocated before instruction 409, side 2's static).

  ## Main results

  * `fw3_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.VLow

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM F2Inv KR HK FR RW FwMem W23 FormsOk fsep_of fw3_inv lay_set next_slot
  BKeep)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- `KR` through a chain of stores into the frame outside it. -/
local macro "krs" : tactic => `(tactic|
  ((repeat (refine KR.setT ?_ ht (by decide) (by decide) (by decide))); exact KR.refl))

set_option hygiene false in
/-- `HK` through a chain of stores into the frame. -/
local macro "hks" : tactic => `(tactic|
  ((repeat (refine HK.setT ?_ hlim hnM (by decide))); exact fun _ _ => rfl))

set_option hygiene false in
/-- `FR` over `[top - a, top - b)` through a chain of stores into the frame outside it. -/
local macro "frs" : tactic => `(tactic|
  ((repeat (refine BusBalT.FR.setT ?_ ht (by decide) (by decide))); exact FR.refl))

set_option hygiene false in
/-- `AT` through a chain of stores into the frame. -/
local macro "ats" : tactic => `(tactic|
  ((repeat (refine AT.trans ?_ (at_set ht (by decide)))); exact fun _ _ => rfl))

set_option hygiene false in
/-- `NEXT` through a chain of stores into the frame. -/
local macro "nxs" : tactic => `(tactic|
  repeat (first | rfl | (rw [next_slot hlim (by decide)])))

set_option hygiene false in
/-- Reads through the part's stores. -/
local macro "rdw" : tactic => `(tactic| (unfold FwMem W23; rdf))

set_option hygiene false in
/-- A record word, normalized to `top + c`, read through the part's stores. -/
local macro "rdr" : tactic => `(tactic| (
  simp only [RW, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; rdw))

variable {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m : MachineState}

set_option rv_sym.heap true in
/-- **The sides' records with values**: from `F2InvF` (instruction 428) to `LInvH 0` (477). -/
theorem fw3_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hst : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0)
    (hWS : WStatic env L) {need : Nat} (hn : 1152 ≤ need) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState} (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, LInvH env a ret top regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F2InvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, -⟩ := hcm
  intro R M ⟨⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, h18, h19, h22, hRest⟩, v, bcp, pushF, pullF, tc, Mw,
    hG, hWV, hKp, hFo, hFA⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hc0 := hRest.1.1.2.1
  have hX := PLift.up hRest
  have hCX := PLift.up hC
  have hVX := PLift.up (And.intro hG (And.intro hWV (And.intro hKp (And.intro hFo (And.intro hFA hA)))))
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = regs .x11 ∧ R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    R .x18 = M.getMem (top + 18446744073709550928#64) ∧ R .x19 = M.getMem (top + 18446744073709550936#64) ∧
    R .x22 = 8#64 := ⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, h18, h19, h22⟩
  clear hRest hC h2 h8 h9 h23 h24 h26 h27 h20 h21 h25 h18 h19 h22 hG hWV hKp hFo hFA hA
  rv_introT hR
  rv_symT hp stop [954] with [hL, hlim, hwL, haL]
  obtain ⟨hB, hCm, hV, hV0, hV1, hb0, ha8, t0, t8, t16, hc0', hF, hFl, M0, hm0, ⟨hS1, hS2⟩, hCl0, hFR0, hFo0⟩ :=
    hX.down
  obtain ⟨hG, hWV, hKp, hFo, hFA, hA⟩ := hVX.down
  have hCx := hCX.down
  have hnM := hB.1.1.2.1
  have hn0 := hB.1.1.1
  refine hnext _ (FwMem top M m (regs .x11) (L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo)) ⟨fw3_inv hCx hlim h16 hW
    (by rw [hL.d_c16_4cbbd8ca]; exact hst) rfl rfl rfl rfl rfl hB hCm hV hV0 hV1 hb0 ha8 t0 t8 t16 hc0' hF hFl hm0
    ⟨hS1, hS2⟩ hCl0 hFR0 hFo0, ?_⟩
  generalize hd : L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo = d
  have hO := hCx.tO
  -- what the stores keep
  have hK : KR top M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; krs
  have hH : HK env M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; hks
  have hN : env.next (FwMem top M m (regs .x11) d) = env.next M := by unfold FwMem W23; nxf
  have hBW : BaseM env ret top regs m (FwMem top M m (regs .x11) d) := by
    unfold FwMem W23; (repeat (refine BusBalT.bs_slot hO hlim (by decide) (by decide) ?_)); exact hB
  have hKp3 : Kp env top M (FwMem top M m (regs .x11) d) := by
    refine ⟨hH, by unfold FwMem W23; ats, by rw [hN], ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold FwMem W23; frs)
  have hKpw := hKp.trans hKp3
  obtain ⟨-, -, -, -, kF2, kF3, -, -⟩ := hKp
  have hWV' := hWV
  obtain ⟨hBw, -, ⟨⟨⟨wl, wE⟩, hb1, hb2, ⟨⟨pl, pE⟩, pL, -⟩, -⟩, -, -, -, -, -, -, lw, -⟩, -⟩ := hWV'
  -- the records
  have hRec : RecV top Mw (FwMem top M m (regs .x11) d) v d := by
    have g3 : ∀ c : Word, 18446744073709550752 ≤ c.toNat → c.toNat < 18446744073709551104 →
        M.getMem (top + c) = Mw.getMem (top + c) := fun c h1 h2 => rget kF3 ht (by decide) (by omega) (by omega)
    have g2 : ∀ c : Word, 18446744073709550680 ≤ c.toNat → c.toNat < 18446744073709550728 →
        M.getMem (top + c) = Mw.getMem (top + c) := fun c h1 h2 => rget kF2 ht (by decide) (by omega) (by omega)
    refine ⟨fun j hj => ?_, by rdr, by rdr, by rdr, by rdr, ?_⟩
    · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rdr; rw [hb0]; exact g3 _ (by decide) (by decide)
        · rdr; rw [ha8]; exact g3 _ (by decide) (by decide)
        · rdr; rw [g2 _ (by decide) (by decide)]; exact hb1
        · rdr; rw [g2 _ (by decide) (by decide)]; exact hb2
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rdr; exact g3 _ (by decide) (by decide)
        · rdr; exact g3 _ (by decide) (by decide)
        · rdr; rw [g2 _ (by decide) (by decide)]; exact hb1
        · rdr; rw [g2 _ (by decide) (by decide)]; exact hb2
    · rw [Runtime.VecHdrT.vecLen_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rdw
  have hVL := vlow_of hWS hA hx2 hCx hlim hWV hKpw (hd ▸ hRec)
  obtain ⟨hTr, hSV⟩ := hVL _ (Nat.le_refl _) (fun _ _ => rfl) BKeep.refl (fun _ _ => rfl) hBW.1.2.2.1
  -- the forms
  have eF : (top + 18446744073709551128#64).toNat = top.toNat - 488 := by tn
  have hGf : FR (top.toNat - 488) (top.toNat - 464) M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; frs
  have hFW := hGf.vecT hF (by rw [hN]) (by rw [eF]) (by rw [eF]; omega)
  have hlt := Layout.FormReprT.vecT_lt hF
  obtain ⟨eP, eL⟩ := Layout.FromElemVecFormT.hdr_keep (M := M) (M' := FwMem top M m (regs .x11) d)
    (a := top + 18446744073709551128#64) hlt fun b h1 h2 => hGf b (by rw [eF] at h1; omega) (by rw [eF] at h2; omega)
  have hPb : (vecLen M (top + 18446744073709551128#64)).toNat = 0 ∨
      (vecPtr M (top + 18446744073709551128#64)).toNat + 24 * (vecLen M (top + 18446744073709551128#64)).toNat
        ≤ (env.next M).toNat := by
    rcases (Layout.FormReprT.vecT_buf hF).1 with h0 | ⟨-, h2, -⟩
    · exact .inl h0
    · unfold Env.Live at h2; exact .inr (by omega)
  have hFo' : FormsOk env (env.next Mw) (FwMem top M m (regs .x11) d)
      (vecPtr (FwMem top M m (regs .x11) d) (top + 18446744073709551128#64))
      (vecLen (FwMem top M m (regs .x11) d) (top + 18446744073709551128#64)).toNat := by
    rw [eP, eL]; exact hFo.keep hPb (by rw [hN]) hH
  have hFS := (fsep_of hFW hFo' (by rw [hN]; exact hnM)).1
  have hHK : HeapKept env M (FwMem top M m (regs .x11) d) := ⟨by rw [hN], hH⟩
  have hFA' := Tail.lvec_mv hHK hFA (hGf _ (by tn) (by tn)) (hGf _ (by tn) (by tn)) (hGf _ (by tn) (by tn))
    fun _ hlp hA' k hk' => Tail.formsAt_keep hHK hN (hA' k hk') (ArrayAt.live_elem hlp hk')
  -- the totals
  have hge : 268435456 ≤ (env.next (FwMem top M m (regs .x11) d)).toNat := by
    have := hW.next_ge; rw [hN]; omega
  have hTc : vecCap (FwMem top M m (regs .x11) d) (top + 18446744073709551104#64) = 0#64 := by
    rw [Runtime.VecHdrT.vecCap_eq]; rdw; exact t0
  have hTot : Spec.Bus.EVecAt env (FwMem top M m (regs .x11) d) (top + 18446744073709551104#64) [] := by
    refine ⟨8#64, 0, ⟨?_, by rw [hTc], ?_, Nat.le_refl _, by decide, ⟨by decide, fun k hk => absurd hk
      (by simp)⟩⟩, by
        unfold Env.Live; simp only [List.map_nil, List.length_nil, Nat.mul_zero, BitVec.toNat_ofNat]; omega⟩
    · rw [Runtime.VecHdrT.vecPtr_eq]; rdw; exact t8
    · rw [Runtime.VecHdrT.vecLen_eq]; rdw; exact t16
  -- the point and the weights below `W`
  have ePp : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709550704#64) =
      Mw.getMem (top + 18446744073709550704#64) := (hKpw.2.2.2.2.1 _ (by tn) (by tn))
  have ePl : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709550696#64) =
      Mw.getMem (top + 18446744073709550696#64) := (hKpw.2.2.2.2.1 _ (by tn) (by tn))
  obtain ⟨r0, d48, d56, -, -, -⟩ := hRec
  have eWl : vecLen Mw (top + 18446744073709550920#64) = 16#64 := by
    rw [← hCm.2.2.1, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact (rget kF3 ht (by decide) (by decide) (by decide)).symm
  have hw16 : v.weights.length = 16 := by
    have h := wl.symm.trans eWl
    have h2 := congrArg BitVec.toNat h
    have e : v.weights.length % 2 ^ 64 = v.weights.length := Nat.mod_eq_of_lt (len_lt wE)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, List.length_map, e] at h2
    exact h2
  have hwb : ∀ j, j < 2 → (RW top j 48 (FwMem top M m (regs .x11) d)).toNat +
      16 * (RW top j 56 (FwMem top M m (regs .x11) d)).toNat ≤ (env.next Mw).toNat := fun j hj => by
    obtain ⟨r48, r56, -, -⟩ := r0 j hj
    rw [r48, r56, eWl]
    rcases lw with h0 | h0
    · rw [hw16] at h0; exact absurd h0 (by decide)
    · unfold Env.Live at h0; rw [hw16] at h0; exact h0
  have hst2 := hd ▸ hWS.1
  have nW := hKpw.2.2.1
  have hpw : PWLow env top (env.next Mw) (FwMem top M m (regs .x11) d) := by
    refine ⟨?_, fun j hj => ?_⟩
    · rw [ePp, ePl, pl]
      have e : v.point.length % 2 ^ 64 = v.point.length := Nat.mod_eq_of_lt (len_lt pE)
      unfold Env.Live at pL
      simp only [Layouts.E.byteSize] at pL
      exact .inr (.inl (by rw [BitVec.toNat_ofNat, List.length_map, e]; exact pL))
    · rcases (by omega : j < 2 ∨ j = 2) with h | rfl
      · exact .inr (.inl (hwb j h))
      · rw [d48]; exact .inr (.inr hst2.1)
  have hext : LExt env a top (env.next Mw) 0 (FwMem top M m (regs .x11) d) v pushF pullF (forms0 a.l) := by
    refine ⟨trivial, fun j hj => ?_⟩
    rcases (by omega : j < 2 ∨ j = 2) with h | rfl
    · exact .inl (Nat.le_trans (hwb j h) nW)
    · rw [d48, d56]; exact .inr ⟨hst2.1, hst2.2⟩
  refine ⟨v, bcp, pushF, pullF, forms0 a.l, [], tc, env.next Mw, ⟨?_, hTr, rfl, hSV, hFA', hTot⟩,
    ⟨hVL, hKpw.2.2.1, fun b hb => (hFS.1 b hb).1, .inl (by rw [hTc]; rfl)⟩, ?_, hpw, hext⟩
  · rw [hG, afterFw, Option.map_map, List.drop_zero]; rfl
  · intro i hi s hs t ht'
    simp only [forms0, List.getElem_replicate] at ht'
    exact absurd ht' (Nat.not_lt_zero _)

end Rv64mc.Proof.Bus.BusBalW.Mid

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Mid.fw3_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Mid.fw3_okF
