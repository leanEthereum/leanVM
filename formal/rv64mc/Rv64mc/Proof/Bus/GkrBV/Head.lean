/-
  Rv64mc.Proof.Bus.GkrBV.Head

  The layer loop's first calls in `verify_gkr_grand_products` (`GkrB.hd_okB`, instructions 81 to 123) with the
  epilogue's `ValLen` (`GkrBV.FInvB`): `GkrB.hd_okB`'s proof, its error paths through `GkrBV.err_okB`.

  ## Main results

  * `hd_okB`
-/

import Rv64mc.Proof.Bus.GkrB.Head
import Rv64mc.Proof.Bus.GkrBV.Fin

namespace Rv64mc.Proof.Bus.GkrBV

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM HInv SInv SlOk VecOk FKeep GcPre TrPost FiPre FiPost ScPre ScPost frs tr_out
  tr_low base_post base_slot base_none fkeep_of sret_out sponge_keep ns_out vecOk_of srcT_of)
open Rv64mc.Proof.Bus.GkrB
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

set_option rv_sym.heap true in
/-- **The combiner, the claim and `sumcheck` with no abort**: from the loop's head (instruction 81) to `sumcheck`'s
    `Ok` (instruction 123), or an error's stores (instructions 420, 430). -/
theorem hd_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needS needP needF needC : Nat} (hnG : 416 + needG ≤ need)
    (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need) (hnC : 416 + needC ≤ need)
    (hgc : GcW env p L.grindCheck.idx needG) (hsa : SaW env p L.sample.idx needS)
    (hpe : PeW env p L.polyEval.idx needP) (hfi : FoW env p L.fromIter.idx needF)
    (hsc : ScW env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word)
    (hk : ∀ N0 R M, SInvB env ret top regs m N0 layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HInvB env ret top regs m layer R M → Runtime.WinB.Placed env M (R .x25) (16 * (R .x20).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, h18, h19, h22, hl0, hB, h30, hV, hP⟩, h11, htag, hs38, hlen, hfit⟩ hpl
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hgc' := gc_sealedB (ret := ret) hgc hC hCB hlim
  have hsa' := smp_sealedB (ret := ret) hsa hC.tO hlim
  have hfi' := fi_sealedB (ret := ret) (R .x20).toNat hfi hC.tO hlim hW.top_le h16
  have hsc' := sc_sealedB (ret := ret) (R .x20).toNat hsc hC hCB hlim hW.top_le h16
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x22 = 2#64 ∧ R .x11 = 0#64 := ⟨h2, h8, h9, h18, h19, h22, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hl1 : 1 ≤ layer.toNat := by
    have : layer.toNat ≠ 0 := fun h' => hl0 (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
    omega
  have hroom : (env.next M).toNat + pL (dN regs) ≤ env.heapEnd.toNat := head_fit hfit hl1
  have hnd : (R .x20).toNat ≤ dN regs := by omega
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro hV (And.intro hP (And.intro htag
    (And.intro hs38 (And.intro hpl (And.intro hfit (And.intro hroom hnd)))))))))
  clear hB h2 h8 h9 h18 h19 h22 h30 hV hP h11 htag hs38 hpl hfit hroom hnd
  rv_introT hR
  rv_symT hp stop [246, 840, 860] with [hL, hlim] using [hgc', hsa', hpe, hfi', hsc']
  all_goals have e68 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := by tn
  all_goals have e50 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  · obtain ⟨hB, -, -, -, htag, -⟩ := hX.down
    unfold GcPreB GcPre
    exact ⟨⟨rfl, rfl, (base_slot hC.tO hB hlim (by omega) (by omega)).1⟩,
      (tag_slot (c := 18446744073709551304#64) hC.tO hB hlim (by decide) (by decide)).trans htag, rfl⟩
  · unfold TrPostB TrPost at hret1_16
    exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 840 (by omega) _ _ ⟨rfl, rfl, hret1_16.1.1⟩
  · unfold TrPostB TrPost at hret1_16; unfold GcPre; exact ⟨rfl, rfl, hret1_16.1.1⟩
  · obtain ⟨-, -, ⟨c, hb, hl, -⟩, -⟩ := hX.down
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    have n2 := Tactic.next_setMem (env := env) (N := m2) (a := top + 18446744073709551280#64) (v := r2 .x10)
      (Tactic.next_ne_of_stack (by rw [e50]; omega))
    have g1 := hret1_14.1
    have g2 := hret2_14.1
    have gx := hret2_14.2.1
    rw [n1] at g1
    refine Multilinear.OwnSliceT.OwnSlice.of_bufT (hb.mono ?_) hl ?_ <;> rw [n2] <;> omega
  · obtain ⟨-, -, -, ⟨c, hP⟩, -, -, hpl, -, hroom, hnd⟩ := hX.down
    unfold TrPostB TrPost at hret2_16 hret1_16
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    have n2 := Tactic.next_setMem (env := env) (N := m2) (a := top + 18446744073709551280#64) (v := r2 .x10)
      (Tactic.next_ne_of_stack (by rw [e50]; omega))
    have g1 := hret1_14.1
    have g2 := hret2_14.1
    have g3 := hret3_14.1
    rw [n1] at g1
    rw [n2] at g3
    obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551280#64) (v := r2 .x10) hC.tO hret2_16.1.1 hlim
      (by omega) (by omega)
    obtain ⟨b3, -⟩ := base_none b2 hlim hret3_14 hret3_17 hret3_15 keep3_1
    have hnx3 : (env.next M).toNat ≤ (env.next m3).toNat := by omega
    have hN3 : (env.next m3).toNat ≤ (env.next M).toNat := by
      have q1 := hret1_16.2.2; have := hret2_16.2.2; rw [n1] at q1; omega
    have hS : SlOk env m3 (R .x25) (R .x20) := ⟨c, hP.mono hnx3⟩
    unfold FiPreB FiPre
    exact ⟨⟨rfl, rfl, srcT_of hS hret3_14.2.1, b3⟩, src_len hS hret3_14.2.1, fit_fi hN3 hroom hnd,
      placed_mono hpl hnx3⟩
  · obtain ⟨-, -, -, -, -, -, -, -, hroom, hnd⟩ := hX.down
    unfold TrPostB TrPost at hret2_16 hret1_16
    unfold FiPostB FiPost at hret4_16
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551280#64) (v := r2 .x10) hC.tO hret2_16.1.1 hlim
      (by omega) (by omega)
    obtain ⟨-, k3⟩ := base_none b2 hlim hret3_14 hret3_17 hret3_15 keep3_1
    have rd1 : MachineState.getMem m1 (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64) :=
      (hret1_16.1.2.hi (by rw [e68]; omega) (Nat.zero_le _) (by rw [e68]; omega)).trans
        MachineState.getMem_setMem_eq
    have hN4 : (env.next m4).toNat ≤ (env.next M).toNat + (96 * (R .x20).toNat + 224) := by
      have q1 := hret1_16.2.2; have := hret2_16.2.2; have := hret4_16.2.2.1; rw [n1] at q1; omega
    unfold ScPreB ScPre
    refine ⟨⟨rfl, rfl, rfl, hret4_16.1.2.2, hret4_16.1.1⟩, ?_, ?_, hret4_16.2.2.2, fit_sc hN4 hroom hnd⟩
    · exact hret4_16.2.1.trans ((tag_noneH hC.tO b2 k3).trans ((tag_slot (c := 18446744073709551280#64) hC.tO
        hret2_16.1.1 hlim (by decide) (by decide)).trans hret2_16.2.1))
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [rd1]
      exact cnt_mem layer
  · unfold ScPostB ScPost at hret5_16
    exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 860 (by omega) _ _ ⟨rfl, rfl, hret5_16.1.1⟩
  · obtain ⟨-, h30, -, -, -, hs38, -, hfit, -, hnd⟩ := hX.down
    unfold ScPostB ScPost at hret5_16; unfold FiPostB FiPost at hret4_16; unfold TrPostB TrPost at hret1_16 hret2_16
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have rd : ∀ a : Word, top.toNat - 416 ≤ a.toNat → a.toNat + 8 ≤ top.toNat - 304 →
        a.toNat ≠ top.toNat - 336 → MachineState.getMem m5 a = (M.setMem (top + 18446744073709551304#64)
          (2#64 - (layer &&& 1#64))).getMem a := fun a h1 h2 h3 => by
      have i1 : a.toNat + 8 ≤ top.toNat - 280 :=
        Nat.le_trans h2 (Nat.sub_le_sub_left (show 280 ≤ 304 by decide) _)
      have i4 : a.toNat < top.toNat := by have := Nat.sub_le top.toNat 304; omega
      have i5 : (top + 18446744073709551200#64).toNat ≤ a.toNat := by rw [hsp]; exact h1
      rw [hret5_16.1.2.1.lo h1 i1 (Nat.sub_le _ _), hret4_16.1.2.1.lo h1 h2 (Nat.sub_le _ _),
        keep3_1 a (Tactic.le_of_toNat i5),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e50]; clear * - h3; omega)),
        hret2_16.1.2.hi h1 (Nat.zero_le _) i4, hret1_16.1.2.hi h1 (Nat.zero_le _) i4]
    obtain ⟨htg, hl5⟩ := hret5_16.2.1 hc
    have hN5 : (env.next m5).toNat ≤ (env.next M).toNat + (96 * (R .x20).toNat + 224) + bSc (R .x20).toNat := by
      have q1 := hret1_16.2.2; have := hret2_16.2.2; have := hret4_16.2.2.1; have := hret5_16.2.2
      rw [n1] at q1; omega
    refine hk (env.next M).toNat _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, hret5_16.1.1, ?_, ?_, hret5_16.1.2.2 hc⟩,
      ⟨fit_c2 hN5 hnd, htg, ?_, hfit⟩, ?_⟩
    · rw [rd _ (by tn) (by tn) (by tn), Transcript.getMem_setMem_off (by decide)]; exact h30
    · rw [rd _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]
    · rw [rd _ (by tn) (by tn) (by tn), Transcript.getMem_setMem_off (by decide)]; exact hs38
    · show (MachineState.getMem m5 (top + 18446744073709551352#64)).toNat + layer.toNat = dN regs
      omega

end Rv64mc.Proof.Bus.GkrBV

/-- info: 'Rv64mc.Proof.Bus.GkrBV.hd_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrBV.hd_okB
