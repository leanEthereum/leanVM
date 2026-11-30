/-
  Rv64mc.Proof.Bus.BusBalW.Side.V8

  **Side `k`'s body to its block loop with values** (`Joins.SHeadH`, template labels 477 to 674, or to 794 with no
  block): `BusBalT.side_d`'s chain re-run with values, `t1eV`, `t1rV`, `t1aV`, `t1l_loopV`, `t2aV`, `t2l_loopV`,
  `t3aV`, `t3l_loopV`, `sdV`, from `LInvH k`; at the end `vbt_of` gives `BLInvH … cnt 0` (the block count the pairs',
  `blocks_len`: the code's count word is the blocks' length in the `Layout`) or `TlInvH`.

  ## Main results

  * `blocks_len`, `shead_okH`
-/

import Rv64mc.Proof.Bus.BusBalW.Side.V1
import Rv64mc.Proof.Bus.BusBalW.Side.V2
import Rv64mc.Proof.Bus.BusBalW.Side.V3
import Rv64mc.Proof.Bus.BusBalW.Side.V4
import Rv64mc.Proof.Bus.BusBalW.Side.V5
import Rv64mc.Proof.Bus.BusBalW.Side.V7
import Rv64mc.Proof.Bus.BusBalW.Side.H0

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
  LeanVM.Protocol.Verifier
open Rv64mc.Proof.Bus.BusBalT (LInv BLInv TlInv DMem RW BLA FH T1Inv T2Inv T3Inv linv_lframe add_cc8)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **Side `k`'s count word is its blocks' length**: `SideOk`'s copy of the `Layout`'s vector length. -/
theorem blocks_len {a : Arg} {k : Nat} {R1 : Reg → Word} {M1 : MachineState} {w : List E} {b : E}
    {pf qf : List E} (hI : LInv env ret top regs m k R1 M1) (hL : LayoutAt env m (regs .x11) a.l a.bc) :
    (RW top k 32 M1).toNat = ((sidePs a.l w b pf qf).getD k default).blocks.length := by
  have hk3 : k < 3 := hI.2.2.2.2.2.1
  have hS := ((linv_lframe hI).2.2.2.2.1 k hk3).2.2.1
  have hlen : ∀ {q : Word} {bs : List BusBlock}, BlocksAt env m q bs →
      (m.getMem (q + 16#64)).toNat = bs.length := by
    intro q bs hb
    obtain ⟨ptr, cap, hv, -⟩ := hb
    rw [← Runtime.VecHdrT.vecLen_eq, hv.len_eq, BitVec.toNat_ofNat]
    have := hv.len_le; have := hv.cap_lt; omega
  have e : ∀ c : Nat, regs .x11 + BitVec.ofNat 64 c + 16#64 = regs .x11 + BitVec.ofNat 64 (c + 16) := fun c => by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  clear hI
  unfold RW
  rw [hS]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · have := hlen hL.push; rw [e] at this; exact this
  · have := hlen hL.pull; rw [e] at this; exact this
  · have := hlen hL.count; rw [e] at this; exact this

theorem elist_nil (M : MachineState) (t : Word) : EListAt M t [] :=
  ⟨by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact t.isLt, fun _ h => absurd h (by simp)⟩

/-- **Side `k`'s body to its block loop with values**: from `LInvH k` (label 477) to `BLInvH … cnt 0` (label 674) or,
    with no block, `TlInvH` (label 794), or the guest's abort. -/
theorem shead_okH (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nA nH nR nE nD : Nat} (hnA : 1152 + nA ≤ need) (hnH : 1152 + nH ≤ need)
    (hnR : 1152 + nR ≤ need) (hnE : 1152 + nE ≤ need) (hnD : 1152 + nD ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx nA) (hhe : Runtime.Aborts env p L.handleError.idx nH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx nR)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx nE)
    (hdot : Multilinear.DotLenT.specT env p L.dot.idx nD) : SHeadH env p i need := by
  intro a Q ret top rest regs m hc k hloop htail R M hI
  obtain ⟨hstop, hstk, h16, hW, hC, hPre, -, -, -⟩ := hc
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hLay : LayoutAt env m (regs .x11) a.l a.bc := hPre.1.1.2.1
  obtain ⟨hL0, v, bcp, pushF, pullF, forms, totals, tc, W, hLV, hVP, hFS, hPW, -, hWL⟩ := hI
  have hk3 : k < 3 := hL0.2.2.2.2.2.1
  have hge : 0x10000000 ≤ (env.next M).toNat := by
    have := hW.next_ge; have := hL0.2.2.2.2.2.2.1.1.1.1; omega
  have hkl : k < (sidePs a.l v.weights v.beta pushF pullF).length := by rw [sidePs_length]; exact hk3
  have eg : (sidePs a.l v.weights v.beta pushF pullF).getD k default = (sidePs a.l v.weights v.beta pushF pullF)[k] :=
    List.getD_eq_getElem ..
  have hSV := hLV.2.2.2.1
  obtain ⟨sf, -, sb0, sb1, pf, ptb, lf, lt⟩ := hSV.2.1 k hkl
  have hpt : PtAt env top M v.point := ⟨hSV.1.1, hSV.1.2.1⟩
  rw [Runtime.VecHdrT.vecPtr_eq, add_cc8] at ptb
  have e8 : vecPtr M (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k)) = RW top k 8 M := by
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc (top + _), ← BitVec.ofNat_add]
  have e16 : vecLen M (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k)) = RW top k 16 M := by
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc (top + _), ← BitVec.ofNat_add]
  have hfl3 := slice_len sf
  rw [e8, e16] at sf
  rw [e16, List.length_map] at hfl3
  rw [← eg] at sf sb0 sb1 pf ptb lf lt hfl3
  have hvc1 : ∀ x ∈ ((sidePs a.l v.weights v.beta pushF pullF).getD k default).layout.framework,
      x.variableCount < 2 ^ 64 := fun x hx => sidePs_vc hLay _ _ _ _ k hk3 (.inl hx)
  have hvc2 : ∀ x ∈ ((sidePs a.l v.weights v.beta pushF pullF).getD k default).layout.tables,
      x.variableCount < 2 ^ 64 := fun x hx => sidePs_vc hLay _ _ _ _ k hk3 (.inr hx)
  have hbl := blocks_len (a := a) (w := v.weights) (b := v.beta) (pf := pushF) (qf := pullF) hL0 hLay
  generalize hs : (sidePs a.l v.weights v.beta pushF pullF).getD k default = s at *
  -- the side's start through `dot`, `M` the side's start
  have K3 : ∀ t1 t2 R' M', T3InvV env ret top regs m k M t1 t2
      ((s.layout.framework.map (selE v.point)).map Model.limbs) ((s.layout.tables.map (selE v.point)).map Model.limbs)
      s.beta s.fps R' M' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R', M'⟩ := by
    intro t1 t2 R' M' ⟨hT, hV3, hV1, hV2, hH⟩
    refine sdV env p i L hp hL hnD hdot hstop hstk h16 hW hC k M t1 t2 (s.layout.framework.map (selE v.point))
      (s.fps.map (s.beta + ·)) _ (by rw [lf, List.length_map]) (by rw [hfl3, List.length_map]) ?_ ?_ R' M'
      ⟨hT, by simpa [xorL] using hV3, hV1, hV2, hH⟩
    · intro t3 cnt R2 M2 ⟨hBL, hX, hlen, ⟨kn, hkn, hk0, hk1⟩, h19, h18, hcnt⟩
      obtain ⟨x, hx⟩ : ∃ x, x = fixOf a k v bcp pushF pullF forms totals tc kn := ⟨_, rfl⟩
      obtain ⟨hFix, d1, d2, dP, dW, hFM, hFSM, hVPM, hTM, hSB⟩ := vbt_of hx hlim htop hLV hVP hFS hPW hWL
        hBL.2.2.2.2.2.2.2.2.2.1 (by rw [hx]; subst hs; exact hX) (by rw [hx]; subst hs; exact hkn)
      have ea : x.acc a k 0 = (x.forms, 0) := rfl
      refine hloop M t1 t2 t3 cnt R2 M2 ⟨hBL, x, W, hFix, ?_, ⟨d1, d2, dP, dW, ?_, ?_, hFM, hFSM⟩, ?_, ?_, hVPM, hTM,
        hPW, trivial, hSB, hWL⟩
      · rw [hcnt, hx]
        simp only [fixOf, Block.Fix.prs, Block.Fix.s, List.length_zip, List.length_map, hs, ← hbl, lt]
      · rw [hx]; exact hk0
      · rw [hx]; exact hk1
      · rw [ea, h19, Model.limbs_zero]; rfl
      · rw [ea, h18, Model.limbs_zero]; rfl
    · intro t3 R2 M2 ⟨hTl, hX, hlen, ⟨kn, hkn, hk0, hk1⟩, h0⟩
      obtain ⟨x, hx⟩ : ∃ x, x = fixOf a k v bcp pushF pullF forms totals tc kn := ⟨_, rfl⟩
      obtain ⟨hFix, d1, d2, dP, dW, hFM, hFSM, hVPM, hTM, -⟩ := vbt_of hx hlim htop hLV hVP hFS hPW hWL
        hTl.2.2.2.2.2.2.2.2.1 (by rw [hx]; subst hs; exact hX) (by rw [hx]; subst hs; exact hkn)
      have hp0 : (x.prs a k).length = 0 := by
        rw [hx]
        simp only [fixOf, Block.Fix.prs, Block.Fix.s, List.length_zip, List.length_map, hs, ← hbl]
        rw [lt] at h0
        omega
      have ea : x.acc a k (x.prs a k).length = (x.forms, 0) := by rw [hp0]; rfl
      refine htail M t1 t2 t3 R2 M2 ⟨hTl, x, W, hFix, ?_, ?_, ?_, hVPM, hTM, hPW, trivial, hWL⟩
      · rw [ea]; exact ⟨d1, d2, dP, dW, hFM, hFSM⟩
      · rw [ea, add_zero, hx]; exact hk0
      · rw [ea, add_zero, hx]; exact hk1
  have K2 : ∀ t1 t (R' : Reg → Word) M', T2InvV env ret top regs m k M v.point s.layout.tables t1
      ((s.layout.framework.map (selE v.point)).map Model.limbs) t R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R', M'⟩ := by
    intro t1 t2 R' M' ⟨hT2, hV2, hV1, hH⟩
    refine t3aV env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC k M t1 t2 _
      ((s.layout.tables.map (selE v.point)).map Model.limbs) ?_ ?_ R' M' ⟨hT2, hV1, by simpa [selL] using hV2, hH⟩
    · intro t R3 M3 ⟨hT, hU1, hU2, hd1, hd2, hH⟩
      exact t3l_loopV env p i L hp hstk (by omega) h16 hW hC k M t1 t2 _ _ t s.beta s.fps sf.2 hfl3 sb0 sb1
        (K3 t1 t2) (RW top k 16 M).toNat R3 M3 ⟨0, by omega, hT, by simpa [xorL] using elist_nil M3 t, hU1, hU2, hd1,
        hd2, hH⟩
    · intro R3 M3 ⟨hT, hU1, hU2, hn0, hx12, hH⟩
      have hf0 : s.fps = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact K3 t1 t2 R3 M3 ⟨hT, by simpa [xorL, hf0] using TabV.nil (env := env) hx12, hU1, hU2, hH⟩
  have K1 : ∀ t (R' : Reg → Word) M', T1InvV env ret top regs m k M v.point s.layout.framework t R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R', M'⟩ := by
    intro t1 R' M' ⟨hT1, hE, hH, hb⟩
    have hl : selL v.point s.layout.framework s.layout.framework.length =
        (s.layout.framework.map (selE v.point)).map Model.limbs := by
      rw [selL, List.take_of_length_le (le_refl _)]
    rw [hl] at hE
    refine t2aV env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC k M t1
      ((s.layout.framework.map (selE v.point)).map Model.limbs) ?_ ?_ R' M'
      ⟨hT1, ⟨hE, by simpa using hb⟩, hH⟩
    · intro t R3 M3 ⟨hT, hV1, hd, hH⟩
      exact t2l_loopV env p i L hp hL hnE heq hstop hstk h16 hW hC k M t1 _ t v.point s.layout.tables hpt ptb lt
        hvc2 (K2 t1 t) (M.getMem (BLA top k + 40#64)).toNat R3 M3 ⟨0, by omega, hT,
        by simpa [selL] using elist_nil M3 t, hV1, hd, hH⟩
    · intro t R3 M3 ⟨hT, hV1, hn0, ht8, hH⟩
      have ht0 : s.layout.tables = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hge3 : 0x10000000 ≤ (env.next M3).toNat := by have := hT.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2; omega
      have h8 : t.toNat ≤ (env.next M3).toNat := by rw [ht8]; simp only [BitVec.toNat_ofNat]; omega
      have hn := TabV.nil (env := env) h8
      exact K2 t1 t R3 M3 ⟨hT, by simpa [selL, ht0] using hn, hV1, hH⟩
  refine t1eV env p i L hp hstk (by omega) h16 hW hC k R M ?_ hL0
  intro R1 M1 hE1
  refine t1rV env p i L hp hL hnH hhe hstop hstk h16 hW hC k M ?_ R1 M1 hE1
  intro R2 M2 hR2
  refine t1aV env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC k M ?_ ?_ R2 M2 hR2
  · intro t R3 M3 ⟨hT, hH⟩
    exact t1l_loopV env p i L hp hL hnE heq hstop hstk h16 hW hC k M t v.point s.layout.framework hpt pf lf hvc1
      K1 (vecLen M (BLA top k)).toNat R3 M3 ⟨0, by omega, hT, by simpa [selL] using elist_nil M3 t, hH⟩
  · intro t R3 M3 ⟨hT, hn0, ht8, hH⟩
    have hf0 : s.layout.framework = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hge3 : 0x10000000 ≤ (env.next M3).toNat := by have := hT.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2; omega
    exact K1 t R3 M3 ⟨hT, by simpa [selL, hf0] using elist_nil M3 t, hH,
      by rw [ht8, hf0]; simp only [BitVec.toNat_ofNat, List.length_nil]; omega⟩

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.shead_okH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.shead_okH
