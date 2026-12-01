/-
  Rv64mc.Proof.Keccak.LinearTransposeO

  `linear_transpose::<E>` keeps its contract (`Spec.Keccak.LinearTranspose.spec`) from `memset`'s corrected contract
  `MemsetSpecO` (`Spec/Runtime/MemsetOwned.lean`) in place of the false `MemsetSpec`: `LinearTranspose.lean`'s
  `loop1` and `ok`, with one more side goal at each of its two `memset`s (`g`'s fill and the column sums'), whose
  destinations lie in its frame, at or above the callee's stack pointer, so owned. Every other part is
  `LinearTranspose.lean`'s.

  ## Main results

  * `loop1O`, `ok`
-/

import Rv64mc.Proof.Keccak.LinearTranspose
import Rv64mc.Spec.Runtime.MemsetOwned

namespace Rv64mc.Proof.Keccak.LinearTransposeO

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Keccak.LinearTranspose
open Rv64mc.Gen.Verifier.Keccak.LinearTransposeE (Link tmpl)
open Rv64mc.Proof.Multilinear (step_ptr)
open Rv64mc.Proof.Keccak.LinearTranspose

set_option hygiene false in
/-- One bit of `g`'s fill from the inner head: the read from `w`, the two stores, and the inner head again, the
    outer head and on to the inner one, or the column sums' head after `memset`. -/
macro "lt_iter1O" : tactic => `(tactic| (
  have hlane : lane < 25 := by omega
  have hkn : 64 * lane + z < 1600 := by omega
  rv_intro hinv
  obtain ⟨f1, f2, f3, f4, f5⟩ := loop1_mem htop hkn hst hinv_13 hinv_14 hinv_24
  have := top.isLt
  have hg := load_g hinv_13 hnx hx hl hlen hlane hz
  rv_sym hp stop [154] with [hL] using [hms, hpb]
  all_goals (try rw [idx_eq (pi_lt lane hlane)] at *)
  all_goals (try rw [hg.1, hg.2] at *)
  all_goals first
    | with_reducible exact f4
    | with_reducible exact f5
    | (rw [colsBase_toNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
    | (refine .inr ?_
       unfold Env.Owned
       rw [colsBase_toNat (by omega), toNat_top (c := 18446744073709520800) (by decide) (by omega)]
       simp only [BitVec.toNat_ofNat]
       omega)
    | (have hz1 : z + 1 < 64 := by rw [dec_ofNat hz, ofNat_inj (by omega) (by omega)] at hc; omega
       first
       | (exfalso; omega)
       | (apply ih lane (z + 1) _ _ (by omega) hz1
          rv_close
          all_goals
            first
            | with_reducible exact f1
            | with_reducible exact f2
            | (rw [← Nat.add_assoc]; exact f3)
            | rw [succ_ofNat2]
            | rw [dec_ofNat hz]
            | rw [step_ptr2]))
    | (have hl1 : lane + 1 < 25 := by rw [ofNat_inj (by omega) (by omega)] at hc; omega
       have hz63 : z = 63 := by rw [dec_ofNat hz, ofNat_inj (by omega) (by omega)] at hc_2; omega
       first
       | (exfalso; omega)
       | (rv_sym hp stop [78] with [hL] using [hms, hpb]
          rw [pi_load hpi f4 hl1, rho_load hrho f4 hl1]
          apply ih (lane + 1) 0 _ _ (by omega) (by omega)
          rv_close
          all_goals
            first
            | with_reducible exact f2
            | rw [succ_ofNat]
            | (rw [lane_ptr]; done)
            | (rw [lane_ptr']; done)
            | rfl
            | (rw [show 64 * (lane + 1) + 0 = 64 * lane + z + 1 by omega]; exact f3)))
    | (have hl24 : lane = 24 := by rw [ofNat_inj (by omega) (by omega)] at hc; omega
       have hz63 : z = 63 := by rw [dec_ofNat hz, ofNat_inj (by omega) (by omega)] at hc_2; omega
       first
       | (exfalso; omega)
       | (obtain ⟨g1, g2, g3, g4⟩ := memset_cols (ws := ws) htop htal f1 f2
            (by rw [show (1600 : Nat) = 64 * lane + z + 1 by omega]; exact f3) hret2_14
            (fun b hb => by
              simp only [Spec.Runtime.CopyOut, Spec.Runtime.DwordsOf, Lprog.updReg_apply, Tactic.rf,
                reduceCtorEq, ite_false] at hb
              rw [alignToDword_self hcal, hcal] at hb
              exact hb)
            (fun k hk => (hret2_17 k (by simpa using hk)).trans (by decide))
          apply hl2
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g1, g2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g3, g4⟩
          all_goals rv_close
          · exact start_ofs top 18446744073709546424
          · exact start_ofs8 top 18446744073709546424
          · exact start_ofs8 top 18446744073709520824))))

theorem loop1O (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (ws : List E)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need nMs nPb : Nat} (hnMs : 30816 + nMs ≤ need)
    (hnPb : 30816 + nPb ≤ need)
    (hms : Spec.Runtime.MemsetSpecO env p L.memset.idx nMs)
    (hpb : Spec.Runtime.NoReturn env p L.panicBoundsCheck.idx nPb)
    (hpi : DataRef.Words env L.d_c200_f4afdee4 Gen.Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)
    (hrho : RhoAt env L.d_c100_179d68cc)
    {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hsp16 : top.toNat % 16 = 0)
    (htal : top.toNat % 8 = 0)
    (hx : EListAt m (regs .x11) (ws.map Model.limbs)) (hl : env.Live m (regs .x11) (Layouts.E.byteSize * ws.length))
    (hlen : ws.length = 1600)
    (hl2 : ∀ R M, Inv2 env ws ret top regs m 0 R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ k lane z R M, 64 * lane + z + k + 1 = 1600 → z < 64 → Inv1 env ws L ret top regs m lane z R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  have htop : env.stackLimit.toNat + 30816 ≤ top.toNat := by omega
  have hcal : (top + 18446744073709546424#64).toNat % 8 = 0 := by
    rw [colsBase_toNat (by omega)]; omega
  intro k
  induction k with
  | zero =>
    intro lane z R M hk hz hinv
    lt_iter1O
  | succ k ih =>
    intro lane z R M hk hz hinv
    lt_iter1O


/-- **`linear_transpose::<E>` keeps its contract.** -/
theorem ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need nMs nAl nRes nPb nAf nHe : Nat} (hnMs : 30816 + nMs ≤ need) (hnAl : 30816 + nAl ≤ need)
    (hnRes : 30816 + nRes ≤ need) (hnPb : 30816 + nPb ≤ need) (hnAf : 30816 + nAf ≤ need)
    (hnHe : 30816 + nHe ≤ need)
    (hms : Spec.Runtime.MemsetSpecO env p L.memset.idx nMs) (hal : Spec.Runtime.AllocSpec env p L.alloc.idx nAl)
    (hres : Spec.Runtime.ReserveSpec env 8 16 p L.reserve.idx nRes)
    (hpb : Spec.Runtime.NoReturn env p L.panicBoundsCheck.idx nPb)
    (haf : Spec.Runtime.NoReturn env p L.assertFailedUsizeUsize.idx nAf)
    (hhe : Spec.Runtime.NoReturn env p L.handleError.idx nHe)
    (hpi : DataRef.Words env L.d_c200_f4afdee4 Gen.Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)
    (hrho : RhoAt env L.d_c100_179d68cc)
    (hmagic : DataRef.Words env L.d_c8_e5d50e4a Gen.Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words) :
    spec env p i need := by
  intro ws
  rv_auto hp with [hL] using [hms, hal, hres, hpb, haf, hhe]
  all_goals have htop : env.stackLimit.toNat + 30816 ≤ top.toNat := by omega
  all_goals have := top.isLt
  · rw [toNat_top (by decide) (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  -- `g`'s fill: its destination in the frame, owned (`MemsetSpecO`)
  all_goals try
    refine .inr ?_
    unfold Env.Owned
    rw [gBase_toNat (by omega), toNat_top (c := 18446744073709520800) (by decide) (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have hlen : ws.length = 1600 := by
    have h7 := hpre_7.1
    simp only [List.length_map, Layouts.E.byteSize] at h7 hc
    exact (ofNat_inj (by omega) (by decide)).1 hc
  have hlay := env.layout
  rw [hpre_2] at hpre_9 hpre_11
  -- the prologue's stores, then `g`'s `memset`
  have f0 : env.Frame top Tactic.F m ((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
      (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
      (top + 18446744073709551568#64) (regs .x20)) := by
    refine Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_store (Tactic.frame_refl hpre_5) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
      rw [toNat_top (by decide) (by omega)] <;> omega
  obtain ⟨f1, s1, -⟩ := memset_frame (ret := ret) (regs := regs) htop f0 (fun a _ => rfl) hret2_14
    (a := top + 18446744073709520824#64) (len := 25600)
    (fun b hb => by
      simp only [Spec.Runtime.CopyOut, Spec.Runtime.DwordsOf, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ite_false] at hb
      have hal8 : (top + 18446744073709520824#64).toNat % 8 = 0 := by rw [gBase_toNat (by omega)]; omega
      rw [alignToDword_self hal8, hal8] at hb
      exact hb)
    (by rw [toNat_top (by decide) (by omega), gBase_toNat (by omega)]; omega)
    (by rw [gBase_toNat (by omega)]; omega)
  rv_sym hp stop [78] with [hL] using [hms, hpb]
  rw [rho_load0 hrho hret2_15]
  have h3 := fun P => loop3 env p i L ws hp P 1600 htop
    (fin env p i L ws hp P 1600 htop hpre_4 hpre_5 ⟨hpre_9, hpre_10⟩ hlen hk)
  have h2 := mid env p i L ws hp hL hnAl hnRes hnHe hal hres hhe hmagic hpre_3 hpre_4 hpre_5 (by assumption) h3
  have h1 := loop2 env p i L ws hp htop h2
  refine loop1O env p i L ws hp hL hnMs hnPb hms hpb hpi hrho hpre_3 hpre_4 hpre_5 (by assumption) hpre_11 hpre_7
    hpre_8 hlen
    (fun R M h => h1 1599 0 R M (by omega) h) 1599 0 0 _ _ (by omega) (by omega) ?_
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, f1, s1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  all_goals rv_close
  · exact start_ofs8 top 18446744073709520824
  · decide +kernel
  · rfl
  · exact start_ofs8 top 18446744073709520824

end Rv64mc.Proof.Keccak.LinearTransposeO

/-- info: 'Rv64mc.Proof.Keccak.LinearTransposeO.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.LinearTransposeO.ok
