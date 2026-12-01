/-
  Rv64mc.Proof.Bus.BusBalB.PAGk

  Part A of `verify_bus_balance`'s no-abort proof, from the depth's check (instruction 52) to the batched GKR's
  return (instruction 100): `BusBalT.gk_ok` with the transcript's no-abort contracts (`PAWrT`). The ground state:
  none at `grind_check` (the entry's, kept by the bus layouts and `bus_grinding_bits`), none again after
  `samples(16)` and `Sponge::sample`, so at the GKR. The GKR's depth is the push layout's, below `64` (`depth_word`),
  so the heap holds `gk depth`. To `GInvB`: `GInv`, `NEXT` within `cGk`, `BLK`, and unless `Err` no ground challenge
  waiting, the point's length the depth word, the values' length `3`.

  ## Main definitions

  * `GInvB`

  ## Main results

  * `depth_word`, `depthW_of`, `gk_okB`
-/

import Rv64mc.Proof.Bus.BusBalB.PABl
import Rv64mc.Proof.Bus.BusBalB.PAWrT

namespace Rv64mc.Proof.Bus.BusBalB.PA

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep)
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {l : Model.LayoutRust}

/-- After the batched GKR with no abort (instruction 100): `GInv`, `NEXT` within `cGk`, `BLK`, and unless the result
    (`sp + 0x2c8`) holds `Err`, no ground challenge waiting, the point's length (`sp + 0x2d8`) the depth word
    (`sp + 0x150`) and the values' length (`sp + 0x300`) `3`. -/
def GInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (l : Model.LayoutRust)
    (R : Reg → Word) (M : MachineState) : Prop :=
  GInv env ret top regs m R M ∧ (env.next M).toNat ≤ (env.next m).toNat + cGk ∧ BLK env top l M ∧
    (M.getMem (top + 18446744073709551176#64) ≠ 18446744073709551615#64 → Ground M (regs .x12) false ∧
      M.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709550800#64) ∧
      (M.getMem (top + 18446744073709551232#64)).toNat = 3)

/-- **The push layout's depth word** (`sp + 0x150`) is its Model depth. -/
theorem depth_word (h : BLK env top l M) :
    M.getMem (top + 18446744073709550800#64) =
      BitVec.ofNat 64 (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth := by
  have := h.1.1.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
  exact this

/-- The push layout's depth below `64`. -/
theorem depth_lt (hok : Layout.LayoutOkB.LayoutOkI l) :
    (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth < 64 :=
  (Layout.LayoutOkModel.LayoutBounds.busLayoutOk hok.ok.bounds).push.depth

/-- **`DepthW`** from the bus layouts. -/
theorem depthW_of (h : BLK env top l M) (hok : Layout.LayoutOkB.LayoutOkI l) : DepthW top M := by
  unfold DepthW
  rw [depth_word h, BitVec.toNat_ofNat]
  have := depth_lt hok
  omega

/-- The room for `samples(16)`. -/
theorem fit_sa {a b c : Nat} (h1 : a ≤ b + cBl) (h2 : b + bbB ≤ c) : a + (64 * 16 + 160) ≤ c := by
  have := c_valsA.2.1
  have := c_vals.2.2.2
  omega

/-- The room for the GKR at a depth below `64`. -/
theorem fit_gk {a b c d : Nat} (h1 : a ≤ b + cBl + 1184) (hd : d < 64) (h2 : b + bbB ≤ c) :
    a + GkrB.gk d ≤ c := by
  have g1 := gk_le hd
  have g2 := c_valsA.2.1
  have g3 := c_vals.2.2.2
  rw [gk63] at g1
  omega

/-- `NEXT` before the GKR. -/
theorem nx4 {a0 a1 a2 a3 a4 b : Nat} (h0 : a0 ≤ b + cBl) (h1 : a1 ≤ a0) (h2 : a2 ≤ a1)
    (h3 : a3 ≤ a2 + (64 * 16 + 160)) (h4 : a4 ≤ a3) : a4 ≤ b + cBl + 1184 := by omega

/-- `NEXT` after the GKR. -/
theorem next_gk {a0 a1 a2 a3 a4 a5 b d : Nat} (h0 : a0 ≤ b + cBl) (h1 : a1 ≤ a0) (h2 : a2 ≤ a1)
    (h3 : a3 ≤ a2 + (64 * 16 + 160)) (h4 : a4 ≤ a3) (h5 : a5 ≤ a4 + GkrB.gk d) (hd : d < 64) :
    a5 ≤ b + cGk := by
  have hg := gk_le hd
  have e : cGk = cBl + 1184 + GkrB.gk 63 := rfl
  rw [e]
  generalize GkrB.gk 63 = G at *
  generalize GkrB.gk d = g at *
  generalize cBl = c at *
  omega

/-- A frame offset below `top`. -/
theorem sub_add_le {t k : Nat} (h : 1152 ≤ t) (hk : k ≤ 1152) : t - 1152 + k ≤ t := by omega

/-- The frame's words in `[sp + 0x120, sp + 0x1c8)` kept by `gk_ok`'s first four calls. -/
theorem fr_gk4 {M m1 m2 m3 m4 : MachineState} {lo hi : Nat}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hF1 : FKeep top 0 0 M m1) (hF2 : FKeep top 0 0 m1 m2) (hF3 : FKeep top lo hi m2 m3)
    (hF4 : FKeep top 0 0 m3 m4) (hlo : lo = top.toNat - 1152 + 456) :
    FR (top.toNat - 1152 + 288) (top.toNat - 1152 + 456) M m4 := by
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have ha : top.toNat - 1152 ≤ top.toNat - 1152 + 288 := Nat.le_add_right _ _
  have hb := sub_add_le ht (show 456 ≤ 1152 by decide)
  exact (((FR.refl.fk hF1 ha hb (.inr (Nat.zero_le _))).fk hF2 ha hb (.inr (Nat.zero_le _))).fk hF3 ha hb
    (.inl hlo.ge)).fk hF4 ha hb (.inr (Nat.zero_le _))

/-- The frame's words in `[sp + 0x120, sp + 0x1c8)` kept by `gk_ok`'s first four calls and two stores. -/
theorem fr_gk {M m1 m2 m3 m4 : MachineState} {lo hi : Nat} {v1 v2 : Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hF1 : FKeep top 0 0 M m1) (hF2 : FKeep top 0 0 m1 m2) (hF3 : FKeep top lo hi m2 m3)
    (hF4 : FKeep top 0 0 m3 m4) (hlo : lo = top.toNat - 1152 + 456) :
    FR (top.toNat - 1152 + 288) (top.toNat - 1152 + 456) M
      ((m4.setMem (top + 18446744073709550720#64) v1).setMem (top + 18446744073709550712#64) v2) := by
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have ha : top.toNat - 1152 ≤ top.toNat - 1152 + 288 := Nat.le_add_right _ _
  have hb := sub_add_le ht (show 456 ≤ 1152 by decide)
  have e1 : (top + 18446744073709550720#64).toNat = top.toNat - 1152 + 256 := by tn
  have e2 : (top + 18446744073709550712#64).toNat = top.toNat - 1152 + 248 := by tn
  refine ((((FR.refl.fk hF1 ha hb (.inr (Nat.zero_le _))).fk hF2 ha hb (.inr (Nat.zero_le _))).fk hF3 ha hb
    (.inl hlo.ge)).fk hF4 ha hb (.inr (Nat.zero_le _))).set ?_ |>.set ?_
  · rw [e1]; exact .inl (by generalize top.toNat - 1152 = x; omega)
  · rw [e2]; exact .inl (by generalize top.toNat - 1152 = x; omega)

set_option rv_sym.heap true in
/-- **From the depth's check to the GKR's return with no abort**: `GInvB`, or `grind_check`'s error. -/
theorem gk_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needM needK : Nat} (hnB : 1152 + needB ≤ need)
    (hnG : 1152 + needG ≤ need) (hnS : 1152 + needS ≤ need) (hnM : 1152 + needM ≤ need)
    (hnK : 1152 + needK ≤ need)
    (hgb : GbW env p L.busGrindingBits.idx needB) (hgc : GcW env p L.grindCheck.idx needG)
    (hsa : SaW env p L.samples.idx needS) (hsm : SmW env p L.sample.idx needM)
    (hgk : GkW env p L.verifyGkrGrandProducts.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {l : Model.LayoutRust}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hok : Layout.LayoutOkB.LayoutOkI l)
    (herr : ErrCont env p i Q ret top rest regs m)
    (hnext : ∀ R M, GInvB env ret top regs m l R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, AInvB env ret top regs m l R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h10, hB, hL3⟩, hTX, hBK⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hgb' := gb_sealedB (ret := ret) hgb hC hlim
  have hgc' := gc_sealedB (ret := ret) hgc hC hCB hlim
  have hsa' := sa_sealedB (ret := ret) hsa hC hlim hW.top_le
  have hsm' := smp_sealedB (ret := ret) hsm hC hlim
  have hgk' := gk_sealedB (ret := ret) hgk hC hCB hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 := ⟨h2, h8, h22, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB hL3)
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h19 (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25)))))))
  have hZ := PLift.up (And.intro hTX (And.intro hBK (And.intro hCB hok)))
  clear hB h2 h8 h22 h23 hC hL3 h19 h18 h24 h26 h27 h20 h21 h25 hTX hBK hCB hok
  rv_introT hR
  rv_symT hp stop [122, 200] with [hL, hlim, h10] using [hgb', hgc', hsa', hsm', hgk']
  · unfold GbPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    exact ⟨trivial, h10, hX.down.1⟩
  · unfold GbPostB TrPost at hret1_16
    unfold GcPreB GcPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    refine ⟨⟨trivial, trivial, hret1_16.1.1⟩, ?_⟩
    show m1.getMem (regs .x12) = 0#64
    rw [hret1_16.2.2.2]; exact hZ.down.1.1
  · unfold GbPostB TrPost at hret1_16
    unfold GcPostB TrPost at hret2_16
    unfold SaPreB SlPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, hret2_16.1.1⟩, ?_⟩
    show _ + (64 * 16 + 160) ≤ _
    exact fit_sa (by have := hret2_16.2.2; have := hret1_16.2.2.1; have := hZ.down.1.2; omega)
      hZ.down.2.2.1.fit
  · unfold SaPostB SaPost at hret3_16
    unfold GcPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    exact ⟨trivial, trivial, hret3_16.1.1⟩
  · unfold GbPostB TrPost at hret1_16
    unfold GcPostB TrPost at hret2_16
    unfold SaPostB SaPost at hret3_16
    unfold SmPostB TrPost at hret4_16
    unfold GkPreB GkPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false]
    unfold Transcript.SamplesB.samplesBudget at hret3_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret3_16
    have k4 := fr_gk4 hlim hret1_16.1.2.1 hret2_16.1.2.1 hret3_16.1.2.1 hret4_16.1.2.1 (by tn)
    have hk4 : HK env M m4 := hret1_16.2.1.trans (hret2_16.2.1.trans (hret3_16.2.1.trans hret4_16.2.1))
    have hb4 := hZ.down.2.1.keep hlim hW.top_le k4 hk4
    have hd := depthW_of hb4 hZ.down.2.2.2
    have n4 := nx4 hZ.down.1.2 hret1_16.2.2.1 hret2_16.2.2 hret3_16.2.2.1 hret4_16.2.2.1
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, bs_slot hCX.down.tO hlim (by decide)
      (by decide) (bs_slot hCX.down.tO hlim (by decide) (by decide) hret4_16.1.1)⟩, ?_, ?_⟩
    · show _ = 0#64
      rw [tag_set hCX.down hlim (by decide), tag_set hCX.down hlim (by decide)]
      exact hret4_16.2.2.2
    · nxf
      exact fit_gk n4 hd hZ.down.2.2.1.fit
  · unfold GbPostB TrPost at hret1_16
    unfold GcPostB TrPost at hret2_16
    unfold SaPostB SaPost at hret3_16
    unfold SmPostB TrPost at hret4_16
    unfold GkPostB GkPost at hret5_16
    unfold Transcript.SamplesB.samplesBudget at hret3_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq, ite_false]
      at hret3_16 hret5_16
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hret5_16
    obtain ⟨⟨-, hF1, -⟩, hK1, hN1, -⟩ := hret1_16
    obtain ⟨⟨-, hF2, -⟩, hK2, hN2⟩ := hret2_16
    obtain ⟨⟨-, hF3, -, hW3, hl3⟩, hK3, hN3, -⟩ := hret3_16
    obtain ⟨⟨-, hF4, -⟩, hK4, hN4, -⟩ := hret4_16
    obtain ⟨⟨hB5, hF5, -, hR5⟩, hK5, hN5, hX5⟩ := hret5_16
    have hnx4 := hret4_14.2.1
    have ns : env.next ((MachineState.setMem m4 (top + 18446744073709550720#64) (r4 .x10)).setMem
        (top + 18446744073709550712#64) (r4 .x11)) = env.next m4 := by nxf
    rw [ns] at hN5
    have hk4 : HK env M m4 := hK1.trans (hK2.trans (hK3.trans hK4))
    have hb4 := hZ.down.2.1.keep hlim hW.top_le (fr_gk4 hlim hF1 hF2 hF3 hF4 (by tn)) hk4
    have hd := depthW_of hb4 hZ.down.2.2.2
    have hk4' : HK env M ((MachineState.setMem m4 (top + 18446744073709550720#64) (r4 .x10)).setMem
        (top + 18446744073709550712#64) (r4 .x11)) :=
      (hk4.set hnx4 (by tn)).set (by nxf; exact hnx4) (by tn)
    have hb4' := hZ.down.2.1.keep hlim hW.top_le (fr_gk hlim hF1 hF2 hF3 hF4 (by tn)) hk4'
    have e712 : (top + 18446744073709551176#64).toNat = top.toNat - 1152 + 712 := by tn
    rw [e712] at hF5
    have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
    have hb5 := hb4'.keep hlim hW.top_le (FR.refl.fk hF5 (Nat.le_add_right _ _) (sub_add_le ht (by decide))
      (.inl (Nat.add_le_add_left (by decide) _))) hK5
    have dw : m5.getMem (top + 18446744073709550800#64) = m4.getMem (top + 18446744073709550800#64) := by
      rw [hF5 _ (by tn) (by tn) (.inl (by tn))]
      simp (disch := decide) only [Transcript.getMem_setMem_off]
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    have n5 := hret5_14.1
    rw [ns] at n5
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hY.down
    have k3 : FR (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) m3 m5 :=
      ((((FR.refl.fk hF4 (by omega) (by omega) (.inr (Nat.zero_le _))).set (by tn)).set (by tn)).fk hF5 (by omega)
        (by omega) (.inl (by omega)))
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, y8, rfl, hB5, ?_,
      k3.vecT hW3 (by omega) (by tn) (by tn), ?_, hR5⟩, next_gk hZ.down.1.2 hN1 hN2 hN3 hN4 hN5 hd, hb5,
      fun h => ⟨(hX5 h).1, BitVec.eq_of_toNat_eq (by rw [(hX5 h).2.1, dw]), (hX5 h).2.2⟩⟩
    · refine bl3_keep hX.down.2 ?_ (by omega) hlim
      exact (((((FR.refl.fk hF1 (by omega) (by omega) (.inr (Nat.zero_le _))).fk hF2 (by omega) (by omega)
        (.inr (Nat.zero_le _))).fk hF3 (by omega) (by omega) (.inl (by tn))).fk hF4 (by omega) (by omega)
        (.inr (Nat.zero_le _))).set (by tn) |>.set (by tn)).fk hF5 (by omega) (by omega) (.inl (by omega))
    · rw [k3.len (Layout.FormReprT.vecT_lt hW3) (by tn) (by tn)]; exact hl3
  · unfold GcPostB TrPost at hret2_16
    exact herr 122 (by unfold ErrPc; decide) _ _
      ⟨rfl, rfl, hret2_16.1.1, fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩

end Rv64mc.Proof.Bus.BusBalB.PA
