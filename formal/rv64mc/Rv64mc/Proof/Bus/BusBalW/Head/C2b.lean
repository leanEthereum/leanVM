/-
  Rv64mc.Proof.Bus.BusBalW.Head.C2b

  The third claim's stores with values (instructions 197 to 218) of `verify_bus_balance`: `BusBalT.pb_ok`'s stores,
  the claim at `sp + 0x2c8` moved word by word to its place `ptr + 96` and the claims pushed (`CV.push`), the head's
  values kept outside the 48 bytes written (`HO`, `VF.keepO`, `b3_keepO`), the transcript rebuilt from the entry's
  proof (`tr_base`); from `PAF` to `PSF`.

  ## Main results

  * `pb_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.C2a

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx FR PAInv PSInv BQ bq_slot bq_fresh next_slot cmem_keep vecT_len)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Two addresses apart, through their values as numbers (`eA`). -/
local macro "nd" : tactic => `(tactic| (apply Tactic.ne_of_toNat <;>
  (try simp only [eA1, eA2, eA3, eA4, eA5, e96, e104, e112, e120, e128, e136]) <;> omega))

set_option hygiene false in
/-- A read through the stores, each store apart (`nd`) or at the address read. -/
local macro "rd2" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := nd) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]))

/-- The memory after the third claim's stores. -/
def m3 (M : MachineState) (top : Word) : MachineState :=
  (((((((((M.setMem (top + 18446744073709550640#64)
    (M.getMem (top + 18446744073709550968#64))).setMem (top + 18446744073709550632#64)
    (M.getMem (top + 18446744073709550976#64))).setMem (M.getMem (top + 18446744073709550976#64) + 96#64)
    (M.getMem (top + 18446744073709551176#64))).setMem (M.getMem (top + 18446744073709550976#64) + 104#64)
    (M.getMem (top + 18446744073709551184#64))).setMem (M.getMem (top + 18446744073709550976#64) + 112#64)
    (M.getMem (top + 18446744073709551192#64))).setMem (M.getMem (top + 18446744073709550976#64) + 120#64)
    (M.getMem (top + 18446744073709551200#64))).setMem (M.getMem (top + 18446744073709550976#64) + 128#64)
    (M.getMem (top + 18446744073709551208#64))).setMem (M.getMem (top + 18446744073709550976#64) + 136#64)
    (M.getMem (top + 18446744073709551216#64))).setMem (top + 18446744073709550984#64) 3#64)

/-- A word read apart from a store, by the addresses' values. -/
theorem getMem_setMem_of_ne {s : MachineState} {a b v : Word} (h : b.toNat ≠ a.toNat) :
    (s.setMem a v).getMem b = s.getMem b :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h)

set_option rv_sym.heap true in
/-- **The third claim's stores with values**, from `PAF` to `PSF`. -/
theorem pb_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hcm : Common env a p i need Q ret top rest regs m) (hn : 1152 ≤ need)
    (hnext : ∀ R M, PSF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 436, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PAF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 394, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, -⟩ := hcm
  intro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, h10, hB, hCm, hCl, hCll, hCc, hClf, hS⟩,
    v, tc, hXV, hSC⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have h1152 : 1152 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlt := Layout.FormReprT.vecT_lt hCl.1
  have hbuf := Layout.FormReprT.vecT_buf hCl.1
  have hP : 0x10000000 ≤ (M.getMem (top + 18446744073709550976#64)).toNat ∧
      (M.getMem (top + 18446744073709550976#64)).toNat + 144 ≤ (env.next M).toNat ∧
      (M.getMem (top + 18446744073709550976#64)).toNat % 8 = 0 := by
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hCl.1
    rw [Runtime.GrowAmortized.rvCapAt_eq, Runtime.GrowAmortized.rvPtrAt_eq] at hb
    rw [Runtime.VecHdrT.vecCap_eq] at hCc
    have e : top + 18446744073709550976#64 = top + 18446744073709550968#64 + 8#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e]
    rcases hb with h | ⟨h1, h2, h3⟩
    · omega
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  obtain ⟨hP1, hP2, hP3⟩ := hP
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x9 = 2#64 ∧
      R .x10 = M.getMem (top + 18446744073709550968#64) := ⟨h2, h8, h22, h23, h19, h9, h10⟩
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hCll (And.intro hCc
    (And.intro hClf hS))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25))))))
  have hV := PLift.up (And.intro hXV hSC)
  have hAX := PLift.up hA
  clear hB h2 h8 h22 h23 hC h19 h18 h24 h26 h27 h20 h21 h25 h9 h10 hCm hCl hCll hCc hClf hS hXV hSC hA
  rv_introT hR
  rv_symT hp stop [436] with [hlim]
  obtain ⟨hB, hCm, hCl, hCll, hCc, hClf, hS⟩ := hX.down
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := hY.down
  obtain ⟨hXV, hSC⟩ := hV.down
  have hlay := env.layout
  have hhe := env.heapEnd.isLt
  have ePC : vecPtr M (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550976#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
  have eA : ((top + 18446744073709550640#64).toNat = top.toNat - 976) ∧
      ((top + 18446744073709550632#64).toNat = top.toNat - 984) ∧
      ((top + 18446744073709550984#64).toNat = top.toNat - 632) ∧
      ((top + 18446744073709550968#64).toNat = top.toNat - 648) ∧
      ((top + 18446744073709550976#64).toNat = top.toNat - 640) ∧
      (∀ k, k ≤ 136 → (M.getMem (top + 18446744073709550976#64) + BitVec.ofNat 64 k).toNat =
        (M.getMem (top + 18446744073709550976#64)).toNat + k) := by
    refine ⟨by tn, by tn, by tn, by tn, by tn, fun k hk => toNat_add_ofNat (by omega)⟩
  obtain ⟨eA1, eA2, eA3, eA4, eA5, eA6⟩ := eA
  have e96 := eA6 96 (by omega)
  have e104 := eA6 104 (by omega)
  have e112 := eA6 112 (by omega)
  have e120 := eA6 120 (by omega)
  have e128 := eA6 128 (by omega)
  have e136 := eA6 136 (by omega)
  have hQ : (M.getMem (top + 18446744073709550976#64)).toNat + 144 ≤ env.heapEnd.toNat := by omega
  have hO := hCX.down.tO
  have e96' : (M.getMem (top + 18446744073709550976#64) + BitVec.ofNat 64 (48 * 2)).toNat =
      (M.getMem (top + 18446744073709550976#64)).toNat + 96 := eA6 96 (by omega)
  have hn2 : (env.next M).toNat ≤ (env.next ((((((((((M.setMem (top + 18446744073709550640#64)
      (M.getMem (top + 18446744073709550968#64))).setMem (top + 18446744073709550632#64)
      (M.getMem (top + 18446744073709550976#64))).setMem (M.getMem (top + 18446744073709550976#64) + 96#64)
      (M.getMem (top + 18446744073709551176#64))).setMem (M.getMem (top + 18446744073709550976#64) + 104#64)
      (M.getMem (top + 18446744073709551184#64))).setMem (M.getMem (top + 18446744073709550976#64) + 112#64)
      (M.getMem (top + 18446744073709551192#64))).setMem (M.getMem (top + 18446744073709550976#64) + 120#64)
      (M.getMem (top + 18446744073709551200#64))).setMem (M.getMem (top + 18446744073709550976#64) + 128#64)
      (M.getMem (top + 18446744073709551208#64))).setMem (M.getMem (top + 18446744073709550976#64) + 136#64)
      (M.getMem (top + 18446744073709551216#64))).setMem (top + 18446744073709550984#64) 3#64))).toNat := by
    simp (disch := decide) only [next_slot hlim, GkrT.next_q hQ]; exact Nat.le_refl _
  have hBX : BaseM env ret top regs m (m3 M top) := by
    unfold m3
    refine (?_ : BQ env ret top regs m (M.getMem (top + 18446744073709550976#64)) 144 _).1
    refine bq_slot hO hlim (c := 18446744073709550984#64) (by decide) (by decide) ?_
    refine bq_fresh hO hlim 136 (by decide) ?_
    refine bq_fresh hO hlim 128 (by decide) ?_
    refine bq_fresh hO hlim 120 (by decide) ?_
    refine bq_fresh hO hlim 112 (by decide) ?_
    refine bq_fresh hO hlim 104 (by decide) ?_
    refine bq_fresh hO hlim 96 (by decide) ?_
    refine bq_slot hO hlim (c := 18446744073709550632#64) (by decide) (by decide) ?_
    refine bq_slot hO hlim (c := 18446744073709550640#64) (by decide) (by decide) ?_
    exact ⟨hB, by rw [← ePC]; exact hClf, hP2⟩
  -- the values
  obtain ⟨hG, hTr, hVF, hB3, hCV, hVAp, hPL⟩ := hXV
  have hcvl := hCV.1
  have hbufM := hCV.2.2.2.1
  have hcapM := hCV.2.1
  have eL2 : (cs2 a v).length = 2 := rfl
  rw [ePC] at hbufM
  rw [Runtime.VecHdrT.vecCap_eq] at hCc
  have hcap3 : 3 ≤ (vecCap M (top + 18446744073709550968#64)).toNat := by rw [Runtime.VecHdrT.vecCap_eq]; exact hCc
  have hKX : ∀ b : Word, (b.toNat < (M.getMem (top + 18446744073709550976#64)).toNat + 96 ∨
      (M.getMem (top + 18446744073709550976#64)).toNat + 144 ≤ b.toNat) → b.toNat ≠ top.toNat - 976 →
      b.toNat ≠ top.toNat - 984 → b.toNat ≠ top.toNat - 632 →
      (m3 M top).getMem b = M.getMem b :=
    fun b hb n1 n2 n3 => by
      unfold m3
      rw [getMem_setMem_of_ne, getMem_setMem_of_ne, getMem_setMem_of_ne, getMem_setMem_of_ne, getMem_setMem_of_ne,
        getMem_setMem_of_ne, getMem_setMem_of_ne, getMem_setMem_of_ne, getMem_setMem_of_ne]
      · exact fun h => n1 (h.trans eA1)
      · exact fun h => n2 (h.trans eA2)
      · simp only [e96]; omega
      · simp only [e104]; omega
      · simp only [e112]; omega
      · simp only [e120]; omega
      · simp only [e128]; omega
      · simp only [e136]; omega
      · exact fun h => n3 (h.trans eA3)
  have hfr : ∀ b : Word, top.toNat - 1152 ≤ b.toNat → b.toNat ≠ top.toNat - 976 → b.toNat ≠ top.toNat - 984 →
      b.toNat ≠ top.toNat - 632 → (m3 M top).getMem b = M.getMem b := fun b h1 h2 h3 h4 =>
    hKX b (.inr (by omega)) h2 h3 h4
  have ePn : (vecPtr M (top + 18446744073709550968#64)).toNat = (M.getMem (top + 18446744073709550976#64)).toNat := by
    rw [ePC]
  have hn3 : (env.next M).toNat ≤ (env.next (m3 M top)).toNat := by unfold m3; exact hn2
  have hHO : HO env ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (cs2 a v).length)
      ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (cs2 a v).length + 48) M (m3 M top) :=
    ⟨hn3, fun b hb hlo => hKX b (by rw [ePn, eL2] at hlo; omega) (by omega) (by omega) (by omega)⟩
  have kR : ∀ lo hi : Nat, top.toNat - 1152 + 184 ≤ lo → hi ≤ top.toNat - 1152 + 520 → FR lo hi M (m3 M top) :=
    fun lo hi h1 h2 x h3 h4 => hfr x (by omega) (by omega) (by omega) (by omega)
  have eP : vecPtr (m3 M top) (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hfr _ (by tn) (by tn) (by tn) (by tn)
  have eC : vecCap (m3 M top) (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64) := by
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; exact hfr _ (by tn) (by tn) (by tn) (by tn)
  have hSa : ClAp M (top + 18446744073709551176#64) (cl2 a v)
      ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (cs2 a v).length)
      ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (cs2 a v).length + 48) := by
    have h := hSC.2
    unfold cE cP at h
    exact h.sub (by omega) (by rw [eL2]; omega)
  have hVAp' : VAp a top M v ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (cs2 a v).length)
      ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (cs2 a v).length + 48) :=
    hVAp.sub (by unfold cP; omega) (by unfold cE cP; rw [eL2]; omega)
  have hw : ∀ o, o + 8 ≤ 48 → o % 8 = 0 →
      (m3 M top).getMem (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * (cs2 a v).length) +
        BitVec.ofNat 64 o) = M.getMem (top + 18446744073709551176#64 + BitVec.ofNat 64 o) := fun o ho ho8 => by
    rw [ePC, eL2]
    obtain ⟨k, rfl⟩ : ∃ k, o = 8 * k := ⟨o / 8, by omega⟩
    have hk : k < 6 := by omega
    unfold m3
    interval_cases k <;> simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] <;> rd2
  have hc : Spec.Bus.ColumnClaimAt env (m3 M top)
      (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * (cs2 a v).length)) (cl2 a v) :=
    claim_move hSC.1 hw (fun b hb => hHO.get hSa (cc_pt hSC.1) hb) hn3
  have hca : ClAp (m3 M top) (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * (cs2 a v).length))
      (cl2 a v) (vecPtr M (top + 18446744073709550968#64)).toNat
      ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (vecCap M (top + 18446744073709550968#64)).toNat) := by
    unfold ClAp
    have e8 : vecPtr (m3 M top) (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * (cs2 a v).length))
        = vecPtr M (top + 18446744073709551176#64) := by
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hw 8 (by omega) (by omega)
    have h := hSC.2
    unfold ClAp cE cP at h
    rw [e8]; exact h
  have eL3 : (vecLen (m3 M top) (top + 18446744073709550968#64)).toNat = (cs2 a v).length + 1 := by
    rw [Runtime.VecHdrT.vecLen_eq, eL2]; unfold m3; rd2; rfl
  have hk12 : Keeps M (m3 M top) (regs .x12) Layouts.Transcript.byteSize := fun b hb => by
    have := hCX.down.hT
    unfold InRange at hb
    exact hfr b (by omega) (by omega) (by omega) (by omega)
  refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, rfl, hBX, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, v, tc,
    hG, tr_base hAX.down hx2 hCX.down (by omega) hB hBX hTr hk12,
    hVF.keepO hVAp' h1152 (hfr _ (by tn) (by tn) (by tn) (by tn)) (kR _ _ (by omega) (by omega))
      (kR _ _ (by omega) (by omega)) hHO,
    b3_keepO hB3 hVAp' h1152 (kR _ _ (by omega) (by omega)) hHO, hCV.push eP eC eL3 (by rw [eL2]; omega) hHO hc hca,
    ?_, ?_⟩
  · exact cmem_keep hCm hlim (fun x h1 h2 => by rd2) (fun x h1 h2 => by rd2) (fun x h1 h2 => by rd2) hn2
  · refine ⟨vecT_len hCl.1 (by rd2) (by rd2) (by rd2; exact hCc) hn2, fun j hj => ?_⟩
    rw [Runtime.VecHdrT.vecLen_eq] at hj
    rw [Runtime.VecHdrT.vecPtr_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj ⊢
    simp (disch := nd) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne] at hj ⊢
    have h3 : j < 2 ∨ j = 2 := by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hj; omega
    rcases h3 with h3 | rfl
    · have hV := hCl.2 j (by rw [hCll]; exact h3)
      rw [ePC] at hV
      have ej := eA6 (48 * j) (by omega)
      refine Layout.FormReprT.vecT_keep hV hn2.ge fun b h4 h5 => ?_
      rw [ej] at h4 h5
      simp (disch := (apply Tactic.ne_of_toNat <;> (try simp only [eA1, eA2, eA3, eA4, eA5, e96, e104, e112, e120,
        e128, e136]) <;> omega)) only [MachineState.getMem_setMem_ne]
    · have hv := GkrT.vecOk_of hS
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
      simp only [Nat.reduceMul] at e96' ⊢
      refine GkrT.vecT_of (.inl ⟨by rw [e96']; omega, by rw [e96']; omega⟩) (by rw [e96']; omega) (by rd2)
        (by rd2) (by rd2) (hv.mono hn2.ge)
  · rw [Runtime.VecHdrT.vecLen_eq]; rd2
  · rw [Runtime.VecHdrT.vecCap_eq]; rd2; exact hCc
  · rw [Runtime.VecHdrT.vecPtr_eq]; rd2; rw [← ePC]; exact hClf
  · rw [Runtime.VecHdrT.vecCap_eq]; rd2
  · rw [Runtime.VecHdrT.vecPtr_eq]; rd2
  · show VAp a top (m3 M top) v (cP top (m3 M top)) (cE top (m3 M top))
    unfold cE cP
    rw [eP, eC]
    exact hVAp.keep h1152 (kR _ _ (by omega) (by omega)) (kR _ _ (by omega) (by omega)) (kR _ _ (by omega) (by omega))
  · show env.Live (m3 M top) ((m3 M top).getMem (top + 18446744073709550704#64)) (16 * v.point.length)
    rw [hfr _ (by tn) (by tn) (by tn) (by tn)]; unfold Env.Live at hPL ⊢; omega

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.pb_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.pb_okF
