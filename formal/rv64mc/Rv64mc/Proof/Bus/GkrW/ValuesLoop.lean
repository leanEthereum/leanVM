/-
  Rv64mc.Proof.Bus.GkrW.ValuesLoop

  The values' loop of `verify_gkr_grand_products` with values (`GkrT.vl_loop`, instructions 351 to 378): each pass
  the shunt's `next` on child `n + 1` and the samples (`Va.seF`); `Some` of `multilinear_eval`'s value pushed into the
  block (`Va.elist_push`), the mirror's `mapM` one child further (`Va.take_mapM_succ`); at the end, the residual
  `Ok`'s niche, the values collected (`TInvF`); before it, `None` leaves the residual not the niche and the mirror
  fails (`Va.mapM_none_of_take`, `XInvF`); the capacity's niche and `reserve`'s branch are refuted.

  ## Main results

  * `Va.below_keep`, `Va.elist_keepB`, `vl_loopF`
-/

import Rv64mc.Proof.Bus.GkrW.ValuesOk

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM VInv TInv Blk ChOk VecOk BQ SePre SePost fk_se kp_above rd_lo rd_set
  bq_base bq_slot bq_fresh next_slot rd_qf rd_qf0 rd_fq rd_fq0 rd_q0 rd_0q next_q next_q0)
open Rv64mc.Proof.Bus.GkrW.Va
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- Reads in the frame through stores into the frame and into the values' block `x21` (`hQ`), offsets by `omega`. -/
local macro "rdv" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := first | decide | omega) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off,
    rd_qf hQ hlim, rd_qf0 hQ hlim]))

/-- `Below` across a memory keeping the header's pointer word. -/
theorem Va.below_keep {M X : MachineState} {h B : Word} {xs : List E} (hb : Va.Below M h xs B)
    (h8 : X.getMem (h + 8#64) = M.getMem (h + 8#64)) : Va.Below X h xs B := by
  unfold Va.Below at hb ⊢
  rw [h8]
  exact hb

/-- An `E` slice below `B` (or empty) kept by a memory keeping every word below `B`. -/
theorem Va.elist_keepB {M X : MachineState} {a B : Word} {xs : List E} (h : EListAt M a (xs.map Model.limbs))
    (hb : xs = [] ∨ a.toNat + 16 * xs.length ≤ B.toNat) (hk : ∀ b : Word, b.toNat < B.toNat → X.getMem b = M.getMem b) :
    EListAt X a (xs.map Model.limbs) := by
  rcases hb with rfl | hb
  · exact ⟨h.1, fun k hk => absurd hk (by simp)⟩
  · refine h.keep fun b hb' => hk b ?_
    unfold InRange at hb'
    simp only [List.length_map, Layouts.E.byteSize] at hb'
    omega

-- One executor run over the shunt's sealed contract with values; measured, about 1.5 times its use.
set_option maxHeartbeats 320000 in
set_option rv_sym.heap true in
/-- **The values' loop with values** (instruction 351), `n + 1` values collected: the shunt's `next` on the next
    child, then at the end the values collected (`TInvF`), or the value pushed into the block and back with
    `n + 1`, or where `multilinear_eval` fails an error's stores (`XInvF`). The measure is `3 - (n + 1)`. -/
theorem vl_loopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 416 + needE ≤ need)
    (hse : Multilinear.ShuntEvalW.FnT env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hXe : ∀ pc R M, (pc = 840 ∨ pc = 870 ∨ pc = 872) → XInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩) (layer q : Word)
    (hT : ∀ R M, TInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ n, n + 1 + d = 3 ∧ VInvF env ret top regs m t layer q n R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 702, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hEnt : Ent env t top regs m := ⟨hS, h2⟩
  refine Total.loop (I := rvIsa) _ fun d R M ⟨n, hnd, hI, h38, h48, cs, x, y, t2, vs, hG, hTr, hcl, hcE, hEy, hyB,
    hy0, hsx, hxB, hmap, hEv⟩ ih => ?_
  obtain ⟨c0, c1, c2, rfl⟩ : ∃ a b c, cs = [a, b, c] := by
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hcl
    exact ⟨c0, c1, c2, rfl⟩
  obtain ⟨h2r, h8, h9, hl0, h18, h19, h20, h23, htk, hk3, hB, h30, h68, hVc, hVy, hs0, hs1, hs2, hs3, hBq, hCh,
    hv0, hv1, hv2, hBv, hqv⟩ := hI
  have hse' := seF (ret := ret) hse hC.tO hlim hW.top_le h16 hW.next_ge (S := top + 18446744073709551488#64)
    (H := top + 18446744073709551336#64) 288 136 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) q 3 (n + 1) ([c0, c1, c2].getD (n + 1) []) y
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = BitVec.ofNat 64 (16 * n) ∧ R .x23 = BitVec.ofNat 64 (n + 1) :=
    ⟨h2r, h8, h9, h18, h19, h20, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hb0 : 268435456 ≤ (R .x21).toNat := by have := hW.next_ge; have := hBv.1; omega
  have hhe := hW.heapEnd_le
  have e16 : (R .x21 + BitVec.ofNat 64 (16 * n) + 16#64).toNat = (R .x21).toNat + 16 * n + 16 := by
    have := hBv.2.1; rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e24 : (R .x21 + BitVec.ofNat 64 (16 * n) + 24#64).toNat = (R .x21).toNat + 16 * n + 24 := by
    have := hBv.2.1; rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hVc (And.intro hVy (And.intro hs0
    (And.intro hs1 (And.intro hs2 (And.intro hs3 (And.intro hBq (And.intro hCh (And.intro hv0 (And.intro hv1
    (And.intro hv2 (And.intro hBv hqv)))))))))))))))
  have hY := PLift.up (And.intro h38 (And.intro h48 (And.intro hG (And.intro hTr (And.intro hcE (And.intro hEy
    (And.intro hyB (And.intro hsx (And.intro hxB (And.intro hmap hEv))))))))))
  clear hB h2r h8 h9 h18 h19 h20 h23 h30 h68 hVc hVy hs0 hs1 hs2 hs3 hBq hCh hv0 hv1 hv2 hBv hqv h38 h48 hG hTr hcE
    hEy hyB hsx hxB hmap hEv
  rv_introT hR
  rv_symT hp stop [702, 756, 870, 872, 722] with [hL, hlim] using [hse']
  -- the shunt's arguments: the next child, the samples
  · obtain ⟨hB, -, -, -, hVy, hs0, hs1, hs2, hs3, hBq, hCh, -⟩ := hX.down
    obtain ⟨-, -, -, -, hcE, hEy, -⟩ := hY.down
    unfold SePreF SePre
    refine ⟨⟨rfl, rfl, rfl, hs0, ?_, ?_, ?_, hVy, .inr hBq, hCh, htk, hk3, hB⟩, fun hne => ?_, hEy⟩
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hs1
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hs2
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hs3
    · have hlt : n + 1 < [c0, c1, c2].length := by simp; omega
      rw [List.getD_eq_getElem _ _ hlt]
      exact (hcE (n + 1) hlt).1
  all_goals
    unfold SePostF SePost at hret1_16
    obtain ⟨⟨b1, f1, kh1, hnone, hsome⟩, hst1, hend1, hk1, hab1⟩ := hret1_16
    obtain ⟨-, h30, h68, hVc, hVy, hs0, hs1, hs2, hs3, hBq, hCh, hv0, hv1, hv2, hBv, hqv⟩ := hX.down
    obtain ⟨h38, h48, hG, hTr, hcE, hEy, hyB, hsx, hxB, hmap, hEv⟩ := hY.down
    have hn1 := hret1_14.1
    have r4 : MachineState.getMem m1 (top + 18446744073709551464#64) = 4#64 := by
      rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hv0
  -- `None`, the residual not `Ok`'s niche: before the end the mirror fails, at it refuted
  · by_cases hj : n + 1 = 3
    · exact absurd (by rw [hend1 hj]; exact h48) hc
    have hlt : n + 1 < [c0, c1, c2].length := by simp; omega
    have hs := hst1 hj
    unfold SeStep at hs
    rw [List.getD_eq_getElem _ _ hlt] at hs
    rcases hv : Model.multilinearEvalRust [c0, c1, c2][n + 1] y with _ | v <;> rw [hv] at hs
    · refine hXe 870 _ _ (by simp) ⟨⟨rfl, rfl, b1⟩, ?_⟩
      have hn : [c0, c1, c2].mapM (fun c ↦ Model.multilinearEvalRust c y) = none :=
        mapM_none_of_take _ _ (n := n + 1 + 1) (by rw [take_mapM_succ _ _ hlt, hmap, hv]; rfl)
      rw [hG]
      simp only [VRest, hn, finR]
      rfl
    · exact absurd (optE_some hs.1).1 (by rw [hc_1]; decide)
  -- the niche of the values' capacity: refuted
  · exact absurd (hc.symm.trans r4) (by decide)
  -- the end, the residual `Ok`'s niche: the values collected
  · by_cases hj : n + 1 = 3
    · have hvs := hmap
      rw [show n + 1 = 3 from hj, List.take_of_length_le (by simp)] at hvs
      have hl : vs.length = 3 := by rw [mapM_length hvs]; rfl
      have hlB : (R .x21).toNat + 64 ≤ (env.next M).toNat := hBv.2.1
      refine hT _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, b1, ?_, ?_, ?_, ?_, ?_⟩, ?_, vs, y, x, t2, ?_,
        ⟨trK (ret := ret) hEnt (by omega) b1 hTr.1 hTr.2 hab1, hTr.2⟩, ?_, hy0, ?_, ?_⟩
      · rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact h30
      · rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact h68
      · simp (disch := decide) only [fk_se f1 hlim]; exact hVc.mono hn1
      · simp (disch := decide) only [fk_se f1 hlim]; exact hVy.mono hn1
      · show VecOk env m1 (MachineState.getMem m1 _) (MachineState.getMem m1 _) _
        rw [r4, fk_se f1 hlim (by decide) (by decide) (by decide) (by decide), hv1]
        refine ⟨.inr ⟨by have := hW.next_ge; have := hBv.1; omega, ?_, hBv.2.2⟩,
          show (BitVec.ofNat 64 (n + 1)).toNat ≤ (4#64 : Word).toNat by simp only [BitVec.toNat_ofNat]; omega,
          by decide⟩
        unfold Env.Live; have := hBv.2.1; simp only [BitVec.toNat_ofNat]; omega
      · rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact h38
      · rw [hG]
        simp only [VRest, hvs]
        rfl
      · show VecW env m m1 (MachineState.getMem m1 _) (MachineState.getMem m1 _) _ vs
        rw [r4, fk_se f1 hlim (by decide) (by decide) (by decide) (by decide), hv1]
        refine ⟨⟨show BitVec.ofNat 64 (n + 1) = _ by rw [List.length_map, hl, hj],
          EListAt.keepL hEv (.inr ?_) hk1⟩, .inr ⟨hBv.1, ?_⟩⟩
        · unfold Env.Live; simp only [List.length_map, hl, Layouts.E.byteSize]; omega
        · simp only [Layouts.E.byteSize, BitVec.toNat_ofNat]; omega
      · have hE := hEy.1
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hE
        rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide),
          fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]
        exact ⟨hE.1, EListAt.keepL hE.2 (.inr (by have := hEy.2; simpa [BitVec.add_assoc] using this)) hk1⟩
      · rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]
        exact ⟨hsx.1, EListAt.keepL hsx.2 (slice_live ⟨_, hVc⟩ hsx) hk1⟩
    · have hlt : n + 1 < [c0, c1, c2].length := by simp; omega
      have hs := hst1 hj
      unfold SeStep at hs
      rw [List.getD_eq_getElem _ _ hlt] at hs
      rcases hv : Model.multilinearEvalRust [c0, c1, c2][n + 1] y with _ | v <;> rw [hv] at hs
      · exact absurd hc_2 hs.2
      · exact absurd (optE_some hs.1).1 (by rw [hc_1]; decide)
  -- `Some`: the value pushed, back to the loop's head
  · have hj : n + 1 ≠ 3 := fun h => hc_1 (hnone h)
    have hlt : n + 1 < [c0, c1, c2].length := by simp; omega
    have hs := hst1 hj
    unfold SeStep at hs
    rw [List.getD_eq_getElem _ _ hlt] at hs
    rcases hv : Model.multilinearEvalRust [c0, c1, c2][n + 1] y with _ | v <;> rw [hv] at hs
    · exact absurd (optE_none hs.1) hc_1
    obtain ⟨-, hw8, hw16⟩ := optE_some hs.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw8 hw16
    have hcur := hsome hj
    rv_symT hp stop [702] with [hlim]
    have ht1 : n ≤ 1 := by omega
    have hQ : (R .x21).toNat + 64 ≤ env.heapEnd.toNat := by have := hBv.2.1; omega
    have hQw : (R .x21).toNat + 64 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
    have a16 : R .x21 + BitVec.ofNat 64 (16 * n) + 16#64 = R .x21 + BitVec.ofNat 64 (16 * n + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have a24 : R .x21 + BitVec.ofNat 64 (16 * n) + 24#64 = R .x21 + BitVec.ofNat 64 (16 * n + 24) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have x20 : BitVec.ofNat 64 (16 * n) + 16#64 = BitVec.ofNat 64 (16 * (n + 1)) := by
      rw [← BitVec.ofNat_add, show 16 * n + 16 = 16 * (n + 1) by omega]
    have x23 : BitVec.ofNat 64 (n + 1) + 1#64 = BitVec.ofNat 64 (n + 1 + 1) := by rw [← BitVec.ofNat_add]
    rw [a16, a24]
    have hq : BQ env ret top regs m (R .x21) 64 m1 := ⟨b1, hBv.1, by have := hBv.2.1; omega⟩
    have hnX : env.next (((m1.setMem (R .x21 + BitVec.ofNat 64 (16 * n + 16)) (m1.getMem (top +
        18446744073709551496#64))).setMem (R .x21 + BitVec.ofNat 64 (16 * n + 24)) (m1.getMem (top +
        18446744073709551504#64))).setMem (top + 18446744073709551480#64) (BitVec.ofNat 64 (n + 1) + 1#64)) =
        env.next m1 := by
      rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega)]
    have b16 : (R .x21 + BitVec.ofNat 64 (16 * n + 16)).toNat = (R .x21).toNat + (16 * n + 16) :=
      toNat_add_ofNat (by omega)
    have b24 : (R .x21 + BitVec.ofNat 64 (16 * n + 24)).toNat = (R .x21).toNat + (16 * n + 24) :=
      toNat_add_ofNat (by omega)
    have hlay := env.layout
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have hxM : (R .x21).toNat + 64 ≤ (env.next M).toNat := hBv.2.1
    have lowB : ∀ b : Word, b.toNat < (R .x21).toNat → (((m1.setMem (R .x21 + BitVec.ofNat 64 (16 * n + 16))
        (m1.getMem (top + 18446744073709551496#64))).setMem (R .x21 + BitVec.ofNat 64 (16 * n + 24))
        (m1.getMem (top + 18446744073709551504#64))).setMem (top + 18446744073709551480#64)
        (BitVec.ofNat 64 (n + 1) + 1#64)).getMem b = M.getMem b := fun b hb => by
      rw [frame_any (by decide) (by omega) (.inl (by omega)), rd_set (by rw [b24]; omega),
        rd_set (by rw [b16]; omega), hk1 b (by omega)]
    have hbq : BQ env ret top regs m (R .x21) 64 (((m1.setMem (R .x21 + BitVec.ofNat 64 (16 * n + 16))
        (m1.getMem (top + 18446744073709551496#64))).setMem (R .x21 + BitVec.ofNat 64 (16 * n + 24))
        (m1.getMem (top + 18446744073709551504#64))).setMem (top + 18446744073709551480#64)
        (BitVec.ofNat 64 (n + 1) + 1#64)) := by
      refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim (16 * n + 24) (by omega) ?_
      refine bq_fresh hC.tO hlim (16 * n + 16) (by omega) ?_
      exact hq
    have hEv1 : EListAt m1 (R .x21) (vs.map Model.limbs) :=
      EListAt.keepL hEv (.inr (by
        unfold Env.Live; have := mapM_length hmap; simp only [List.length_map, List.length_take] at this ⊢
        simp only [Layouts.E.byteSize]; omega)) hk1
    have hlv : vs.length = n + 1 := by
      rw [mapM_length hmap]; simp only [List.length_take, List.length_cons, List.length_nil]; omega
    refine ih (d - 1) _ _ (by omega) ⟨n + 1, by omega, ⟨rfl, rfl, rfl, hl0, rfl, rfl, x20, x23, by omega, hk3,
      bq_base hbq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hBq.1, by rw [hnX]; have := hBq.2.1; omega, hBq.2.2⟩, ?_, ?_,
      ?_, ?_, ⟨hBv.1, show (R .x21).toNat + 64 ≤ _ by rw [hnX]; have := hBv.2.1; omega, hBv.2.2⟩, hqv⟩,
      ?_, ?_, [c0, c1, c2], x, y, t2, vs ++ [v], hG, ⟨trK (ret := ret) hEnt (by omega) (bq_base hbq) hTr.1 hTr.2
      fun b hb => ?_, hTr.2⟩, rfl, fun j hj => ?_, ?_, ?_, hy0, ?_, ?_, ?_, ?_⟩
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact h30
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact h68
    · rdv; simp (disch := decide) only [fk_se f1 hlim]; exact hVc.mono (by rw [hnX]; exact hn1)
    · rdv; simp (disch := decide) only [fk_se f1 hlim]; exact hVy.mono (by rw [hnX]; exact hn1)
    · rdv; exact hcur
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hs1
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hs2
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hs3
    · refine (hCh.keep (fun j hj o ho _ => ?_) (by rw [hnX]; exact hn1))
      have hqj : (q + BitVec.ofNat 64 (24 * j + o)).toNat = q.toNat + (24 * j + o) := by
        have := hBq.2.1; rw [toNat_add_ofNat (by omega)]
      have ha : (q + BitVec.ofNat 64 (24 * j + o)).toNat < env.heapEnd.toNat := by have := hBq.2.1; omega
      rw [rd_lo ha hlim (by decide), rd_set (by rw [hqj, b24]; omega), rd_set (by rw [hqj, b16]; omega),
        kh1 _ (by have := hBq.1; omega) (by have := hBq.2.1; omega)]
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hv0
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact hv1
    · rdv; rfl
    -- the grind slot, the residual's first word
    · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]; exact h38
    · rdv; rw [hs.2]; exact h48
    -- the transcript
    · rw [frame_any (by decide) (by omega) (.inr hb), rd_set (by rw [b24]; omega), rd_set (by rw [b16]; omega),
        hab1 b hb]
    -- the children
    · simp only [List.length_cons, List.length_nil] at hj
      obtain ⟨hE, hEB⟩ := hcE j (by simpa using hj)
      have e8 : (q + BitVec.ofNat 64 (24 * j) + 8#64).toNat = q.toNat + 24 * j + 8 := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by have := hBq.2.1; omega)]; have := hBq.2.1; omega),
          toNat_add_ofNat (by have := hBq.2.1; omega)]
      have e16' : (q + BitVec.ofNat 64 (24 * j) + 16#64).toNat = q.toNat + 24 * j + 16 := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by have := hBq.2.1; omega)]; have := hBq.2.1; omega),
          toNat_add_ofNat (by have := hBq.2.1; omega)]
      have h8' := lowB _ (by rw [e8]; omega)
      exact ⟨esl_keepB hE hEB h8' (lowB _ (by rw [e16']; omega)) (by rw [hnX]; omega) lowB,
        below_keep hEB h8'⟩
    -- the samples
    · refine esl_keepB hEy hyB ?_ ?_ (by rw [hnX]; omega) lowB
      · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]
      · rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]
    · refine below_keep hyB ?_
      rdv; rw [fk_se f1 hlim (by decide) (by decide) (by decide) (by decide)]
    -- the challenges
    · refine ⟨hsx.1, ?_⟩
      rdv; rw [fk_se (c := 18446744073709551288#64) f1 hlim (by decide) (by decide) (by decide) (by decide)]
      exact elist_keepB hsx.2 hxB lowB
    · rdv; rw [fk_se (c := 18446744073709551288#64) f1 hlim (by decide) (by decide) (by decide) (by decide)]
      exact hxB
    -- the values
    · rw [take_mapM_succ _ _ hlt, hmap, hv]; rfl
    · have h1 := elist_push (a1 := R .x21 + BitVec.ofNat 64 (16 * n + 16))
        (a2 := R .x21 + BitVec.ofNat 64 (16 * n + 24)) (l0 := MachineState.getMem m1 (top + 18446744073709551496#64))
        (l1 := MachineState.getMem m1 (top + 18446744073709551504#64)) hEv1
        (by simp only [List.length_map, hlv]; omega) (by rw [b16]; simp only [List.length_map, hlv]; omega)
        (by rw [b24]; simp only [List.length_map, hlv]; omega)
      have e : vs.map Model.limbs ++ [(MachineState.getMem m1 (top + 18446744073709551496#64),
          MachineState.getMem m1 (top + 18446744073709551504#64))] = (vs ++ [v]).map Model.limbs := by
        rw [hw8, hw16, List.map_append]; rfl
      rw [e] at h1
      refine h1.keep fun b hb => ?_
      unfold InRange at hb
      simp only [List.length_map, List.length_append, List.length_singleton, hlv, Layouts.E.byteSize] at hb
      rw [frame_any (by decide) (by omega) (.inl (by omega))]
  · exfalso
    rw [r4] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega

end Rv64mc.Proof.Bus.GkrW

/-- info: 'Rv64mc.Proof.Bus.GkrW.vl_loopF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.vl_loopF
