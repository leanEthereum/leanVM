/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.MidLoop

  `verify_keccak`'s functional proof, the weights' loop (labels 140 to 162, `VerifyKeccakT.wl_loop` with values):
  weight `j` is `base_mul` of the lanes' kernel element `j >> 6`'s two limbs by `1 << (j & 63)` (`lane_rd`,
  `shamt`), stored at `block + 16 j` (`wts_step`), so the block holds `weightsOf lanes` at the exit (`W162W`).

  ## Main results

  * `rd_eq`, `shamt`, `lane_rd`, `wts_step`, `wlW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.MidBase

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Proof.Keccak.VerifyKeccakW (weightsOf)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- A read at the address of a store, the addresses equal as numbers. -/
theorem rd_eq {X : MachineState} {a b v : Word} (h : a.toNat = b.toNat) : (X.setMem b v).getMem a = v := by
  rw [BitVec.eq_of_toNat_eq h]; exact MachineState.getMem_setMem_eq

/-- The weight's shift amount: `j & 63` is `j % 64`. -/
theorem shamt {j : Nat} (hj : j < 2 ^ 64) : (BitVec.ofNat 64 j &&& 63#64).toNat = j % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj,
    show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- **The lanes' element `j >> 6`**: its two limbs at `p + ((j >> 6) << 4)`. -/
theorem lane_rd {p : Word} {lanes : List E} (h : EListAt M p (lanes.map Model.limbs)) {j : Nat}
    (hj : j / 64 < lanes.length) (hj2 : j < 2 ^ 64) :
    M.getMem (p + BitVec.ofNat 64 j >>> 6 <<< 4) = (Model.limbs (lanes.getD (j / 64) 0)).1 ∧
      M.getMem (p + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64) = (Model.limbs (lanes.getD (j / 64) 0)).2 := by
  have hb := h.1
  simp only [List.length_map, Layouts.E.byteSize] at hb
  have e : BitVec.ofNat 64 j >>> 6 <<< 4 = BitVec.ofNat 64 (16 * (j / 64)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hj2]
    omega
  have hk : j / 64 < (lanes.map Model.limbs).length := by rw [List.length_map]; exact hj
  rw [e, List.getD_eq_getElem _ _ hj]
  have r := elist_rd h hk
  rw [List.getElem_map] at r
  exact r

/-- **Weight `j` stored**: its two limbs at `q + 16 j` and `q + 16 j + 8`. -/
theorem wts_step {Y : MachineState} {q : Word} {lanes : List E} {j : Nat} (h : WtsAt Y q lanes j) (hj : j < 1600)
    (hq : q.toNat + 25600 < 2 ^ 64) {v1 v2 : Word} (e1 : v1 = (Model.limbs ((weightsOf lanes).getD j 0)).1)
    (e2 : v2 = (Model.limbs ((weightsOf lanes).getD j 0)).2) :
    WtsAt ((Y.setMem (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) v1).setMem
      (q + BitVec.ofNat 64 (16 * j + 8)) v2) q lanes (j + 1) := by
  have eq1 : (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64).toNat = q.toNat + 16 * j := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
    simp only [BitVec.reduceAdd, BitVec.add_zero]
    rw [toNat_add_ofNat (by omega)]
  have eq2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  intro k hk
  have ek : (q + BitVec.ofNat 64 (16 * k)).toNat = q.toNat + 16 * k := toNat_add_ofNat (by omega)
  have ek0 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 Layouts.E.c0).toNat = q.toNat + 16 * k := by
    simp only [Layouts.E.c0, BitVec.add_zero]; exact ek
  have ek8 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 Layouts.E.c1).toNat = q.toNat + 16 * k + 8 := by
    simp only [Layouts.E.c1]; rw [toNat_add_ofNat (by omega), ek]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
  · obtain ⟨g0, g8⟩ := h k hk
    exact ⟨by rw [rd_set (by omega), rd_set (by omega)]; exact g0,
      by rw [rd_set (by omega), rd_set (by omega)]; exact g8⟩
  · subst hk
    exact ⟨by rw [rd_set (by omega), rd_eq (by omega)]; exact e1, by rw [rd_eq (by omega)]; exact e2⟩

set_option rv_sym.heap true in
/-- **The weights' loop with values** (label 140), `j` of `0x640` stored: weight `j` from the lanes' element `j >> 6`
    (bounds-checked), two `base_mul`s, stored at `q + 16 j`; back to the head with `j + 1` or to label 162 with all
    the weights. The measure is `0x640 - j`. -/
theorem wlW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needP : Nat} (hnB : 2544 + needB ≤ need) (hnP : 2544 + needP ≤ need)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (q : Word)
    (hex : ∀ R M, W162W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = 1600 ∧ LInvW env ret top regs m t inst output q j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI, M0, segment, lanePt, tk, ⟨hVL, hB0, hA⟩, hq0, hwt⟩ ih => ?_
  obtain ⟨h2, h8, h9, h11, h21, h22, h23, h24, h19, h20, h4, hj, hP, h18, h560, hq1, hq2, hq8⟩ := hI
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = 1600#64 ∧ R .x9 = q + BitVec.ofNat 64 (16 * j + 8) ∧
    R .x11 = BitVec.ofNat 64 j ∧ R .x21 = BitVec.ofNat 64 j ∧ R .x24 = 1#64 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 := ⟨h2, h8, h9, h11, h21, h24, h19, h20⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs00 := hP.1.1.2.2.1
  have hhe := hW.heapEnd_le
  have hge := hW.next_ge
  obtain ⟨hb, hlc, -⟩ := vecOk_of hP.2.2.2.2.2.2.2
  have hlanes : (M.getMem (top + 18446744073709549216#64)).toNat = 0 ∨
      (0x10000000 ≤ (M.getMem (top + 18446744073709549208#64)).toNat ∧
        (M.getMem (top + 18446744073709549208#64)).toNat + 16 * (M.getMem (top + 18446744073709549216#64)).toNat ≤
          env.heapEnd.toNat ∧ (M.getMem (top + 18446744073709549208#64)).toNat % 8 = 0) := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb hlc
    rcases hb with hb | ⟨b1, b2, b3⟩
    · left; omega
    · right; unfold Env.Live at b2; exact ⟨b1, by omega, b3⟩
  rw [← h22, ← h23] at hlanes
  -- the lanes' kernel's elements at `s6`, their limbs as weight `j` takes them
  have hVM := (vl_keep hVL hB0 hlim hT hA).2.2.2.2.2
  obtain ⟨lp, lc, hva, -⟩ := hVM
  have hlen : (Model.eqKernelRust lanePt).length = 32 := by
    rw [VerifyLayerW.eqk_length _ (by rw [hVL.2.2.1]; decide), hVL.2.2.1]; rfl
  have hEL : EListAt M (R .x22) ((Model.eqKernelRust lanePt).map Model.limbs) := by
    have := hva.elems
    rw [← hva.ptr_eq, Runtime.VecHdrT.vecPtr_eq] at this
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
    rw [h22]; exact this
  have hj64 : j / 64 < (Model.eqKernelRust lanePt).length := by rw [hlen]; omega
  obtain ⟨g1, g2⟩ := lane_rd hEL hj64 (by omega)
  have lw := limbs_weight (Model.eqKernelRust lanePt) hj
  have hsa := shamt (j := j) (by omega)
  have hsh : (BitVec.ofNat 64 j >>> 6).toNat = j / 64 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hsh4 : ((BitVec.ofNat 64 j >>> 6) <<< 4).toNat = 16 * (j / 64) := by
    rw [BitVec.toNat_shiftLeft, hsh, Nat.shiftLeft_eq]; omega
  have eq1 : (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64).toNat = q.toNat + 16 * j := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
    simp only [BitVec.reduceAdd, BitVec.add_zero]
    rw [toNat_add_ofNat (by omega)]
  have eq2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hP (And.intro h18 h560))
  have hV := PLift.up (And.intro hVL (And.intro hB0 (And.intro hA (And.intro hwt (And.intro g1 (And.intro g2
    (And.intro lw hsa)))))))
  clear hP h2 h8 h9 h11 h21 h24 h19 h20 h18 h560 hb hlc hVL hB0 hA hwt hEL hva g1 g2 lw hsa
  rv_introT hR
  rv_symT hp stop [280, 324] with [hL, hlim] using [hbm, hpb]
  all_goals try (first
    | (refine hW.heapObj ?_ ?_ <;> omega)
    | (have hlt := BitVec.lt_def.1 hc
       rw [hsh] at hlt
       rcases hlanes with h0 | ⟨b1, b2, b3⟩
       · omega
       have ea : (R .x22 + BitVec.ofNat 64 j >>> 6 <<< 4).toNat = (R .x22).toNat + 16 * (j / 64) := by
         rw [BitVec.toNat_add, hsh4]; omega
       have ea8 : (R .x22 + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64).toNat =
           (R .x22).toNat + 16 * (j / 64) + 8 := by
         rw [toNat_add_ofNat (by omega), ea]
       first
         | (refine hW.heapObj ?_ ?_ <;> omega)
         | omega))
  all_goals
    obtain ⟨w2, k2⟩ := wmem_none hlim hX.down.1 hret2_14 hret2_17 hret2_15 keep2_1
    obtain ⟨w3, k3⟩ := wmem_none hlim w2 hret3_14 hret3_17 hret3_15 keep3_1
    have n3 : (env.next M).toNat ≤ (env.next m3).toNat := le_trans hret2_14.1 hret3_14.1
    obtain ⟨s1, n1⟩ := wmem_st (v := Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4))
      (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat)) hC.tO hlim w3 (by rw [eq1]; omega) (by rw [eq1]; omega)
    obtain ⟨s2, n2⟩ := wmem_st (v := Model.baseMul (MachineState.getMem M
      (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64)) (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat))
      hC.tO hlim s1 (by rw [eq2]; omega) (by rw [eq2, n1]; omega)
    have rdF : ∀ (c v1 v2 : Word), 18446744073709549072 ≤ c.toNat →
        ((m3.setMem (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) v1).setMem
          (q + BitVec.ofNat 64 (16 * j + 8)) v2).getMem (top + c) = M.getMem (top + c) := by
      intro c v1 v2 hc'
      rw [rd_hi (a := q + BitVec.ofNat 64 (16 * j + 8)) (fr_hi hlim hc') (by rw [eq2]; omega),
        rd_hi (a := q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) (fr_hi hlim hc') (by rw [eq1]; omega),
        k3 c hc',
        k2 c hc']
    have ej : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
    obtain ⟨hVL, hB0, hA, hwt, g1, g2, lw, hsa⟩ := hV.down
    have hlay := env.layout
    have kk : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat - 2544 ≤ b.toNat →
        MachineState.getMem m3 b = M.getMem b := fun b hb => by
      rw [keep3_2 b (by have := hret2_14.1; rw [hsp]; omega), keep2_2 b (by rw [hsp]; omega)]
    have hA3 : Agree env top M0 m3 := hA.trans n3 fun b hb => kk b (by have := hA.1; omega)
    have hA5 : Agree env top M0 ((m3.setMem (q + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
        (Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4))
          (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat))).setMem (q + BitVec.ofNat 64 (16 * j + 8))
        (Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64))
          (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat))) := by
      refine Agree.store (Agree.store hA3 (by rw [eq1]; omega) (by rw [eq1]; omega)
        (le_of_eq (congrArg BitVec.toNat n1.symm)))
        (by rw [eq2]; omega) (by rw [eq2]; omega) (le_of_eq (congrArg BitVec.toNat n2.symm))
    have hwt3 : WtsAt m3 q (Model.eqKernelRust lanePt) j := fun k hk => by
      have ek : (q + BitVec.ofNat 64 (16 * k)).toNat = q.toNat + 16 * k := toNat_add_ofNat (by omega)
      have e8 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 Layouts.E.c1).toNat = q.toNat + 16 * k + 8 := by
        simp only [Layouts.E.c1]; rw [toNat_add_ofNat (by omega), ek]
      have e0 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 Layouts.E.c0) = q + BitVec.ofNat 64 (16 * k) := by
        simp only [Layouts.E.c0, BitVec.add_zero]
      obtain ⟨w0, w8⟩ := hwt k hk
      exact ⟨by rw [kk _ (.inl (by rw [e0, ek]; omega))]; exact w0, by rw [kk _ (.inl (by rw [e8]; omega))]; exact w8⟩
    have hwt5 := wts_step hwt3 hj (by omega)
      (v1 := Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4))
        (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat))
      (v2 := Model.baseMul (MachineState.getMem M (R Reg.x22 + BitVec.ofNat 64 j >>> 6 <<< 4 + 8#64))
        (1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat)) (by rw [g1, hsa, lw]) (by rw [g2, hsa, lw])
  · have hj1 : j + 1 < 1600 := by
      by_contra h
      exact hc (by rw [ej, show j + 1 = 1600 by omega])
    refine ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, ?_, ej, ej, by rw [rdF _ _ _ (by decide)]; exact h22,
      by rw [rdF _ _ _ (by decide)]; exact h23, rfl, rfl, rfl, h4, hj1, s2, ?_, ?_, hq1, by rw [n2, n1]; omega,
      hq8⟩, M0, segment, lanePt, tk, ⟨hVL, hB0, hA5⟩, hq0, hwt5⟩
    · show q + BitVec.ofNat 64 (16 * j + 8) + 16#64 = q + BitVec.ofNat 64 (16 * (j + 1) + 8)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * j + 8 + 16 = 16 * (j + 1) + 8 by omega]
    · rw [rdF _ _ _ (by decide)]; exact hX.down.2.1
    · rw [rdF _ _ _ (by decide)]; exact hX.down.2.2
  · have hj1 : j + 1 = 1600 := by
      have := congrArg BitVec.toNat (ej.symm.trans hc)
      simp only [BitVec.toNat_ofNat] at this; omega
    rw [hj1] at hwt5
    refine hex _ _ ⟨⟨rfl, rfl, rfl, h4, s2, by rw [rdF _ _ _ (by decide)]; exact h22,
      by rw [rdF _ _ _ (by decide)]; exact h23, ?_⟩, by simp only [Tactic.rf]; rw [ej, hj1],
      by rw [rdF _ _ _ (by decide)]; exact hX.down.2.2,
      M0, segment, lanePt, tk, ⟨hVL, hB0, hA5⟩, ?_, ?_⟩
    · rw [rdF _ _ _ (by decide), rdF _ _ _ (by decide), hX.down.2.1, hX.down.2.2]
      show VecOk env _ 1600#64 q (BitVec.ofNat 64 j + 1#64)
      rw [ej, hj1]
      refine ⟨.inr ⟨by omega, ?_, hq8⟩, by decide, by decide⟩
      unfold Env.Live
      rw [n2, n1]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [rdF _ _ _ (by decide), hX.down.2.1]; exact wts_full hwt5 (by omega)
    · rw [rdF _ _ _ (by decide), hX.down.2.1]
      unfold Env.Live; rw [n2, n1]; omega

end Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.rd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.rd_eq

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.shamt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.shamt

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.lane_rd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.lane_rd

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.wts_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.wts_step

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.wlW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.wlW
