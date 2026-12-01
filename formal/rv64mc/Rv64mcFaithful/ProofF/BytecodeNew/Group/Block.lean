/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group.Block

  **`group_by_word` in `Bytecode::new`, one block** (labels 327 to 576, package P-B of `scratchpad/runP1/C-map.md`):
  from a block's entry (`Cut.BlkIn`, label 327) the run reaches `Cut.GrpOut` (label 577: the groups in `members`,
  the pairs freed) when the block has a nonzero word, or `Cut.ZeroOut` (label 594) when it has none, or stops
  (`a0 = 2`) exactly where the block's trace up to the drop of the pairs,
  `opsC cs.sum ++ opsS cs.sum ++ groupOps 0 0 cs ++ opsF` (`cs = counts b`), fails from the block's entry list.

  The parts: the collect (`Group.Collect.collectX_ok`), the pilot's eight passes (`sort_ok`) or the idle passes
  (`Group.Idle.idle_ok`, `zout_ok`), the grouping loop's entry (`gentry_ok`), its steps (`gdisp_ok`, `gnewA_ok`,
  `gnewB_ok`, `gpush_ok`, `grow16_ok`, `grep_ok`) composed by `gloop_ok`, and the drop of the pairs (`gfree_ok`).

  ## Main results

  * `gOps_prefix`, `gloop_ok`, `group_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Group.Collect
import Rv64mcFaithful.ProofF.BytecodeNew.Group.Idle
import Rv64mcFaithful.ProofF.BytecodeNew.Group.GDisp
import Rv64mcFaithful.ProofF.BytecodeNew.Group.GGrow
import Rv64mcFaithful.ProofF.BytecodeNew.Group.GPush
import Rv64mcFaithful.ProofF.BytecodeNew.Group.GEnds

namespace Rv64mc.ProofF.BytecodeNew.Grp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Heap.BlockMembers
open Rv64mc.Model (groupStep groupByWordRust wordPairs chunksW)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)
open Rv64mc.ProofF.Alloc.Hyps (GrowOneSpecT RustAllocSpecT DoReserveSpecT)

/-- **The grouping trace after `a` pairs is a prefix of the one after `m ≥ a`.** -/
theorem gOps_prefix (b : List Word) {a m : Nat} (h : a ≤ m) : ∃ r, gOps b m = gOps b a ++ r := by
  obtain ⟨r, hr⟩ := groupOpsP_take ((sortedPairs b).take m) a
  rw [List.take_take, Nat.min_eq_left h] at hr
  exact ⟨r, by simp only [gOps, hr, List.append_assoc]⟩

/-- **The grouping loop** from pair `t < m` (label 518) to the drop of the pairs (label 562) with every pair grouped;
it stops exactly where the grouping trace of all the pairs fails. By induction on the pairs left: the dispatch, then
a new group (its vector, `members` grown where full, the push) or a repeated word (its vector grown where full, the
push). -/
theorem gloop_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needM needP : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    (hgM : GrowOneSpecT env 8 32 p L.rawVecFoldRound_GrowOne.idx needM)
    (hstkM : env.stackLimit.toNat + needM ≤ sp.toNat)
    (hgP : GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needP) (hstkP : env.stackLimit.toNat + needP ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {N : Word}
    (hstop : ∀ fr st r' m', r' .x10 = 2 →
      run (gOps (blk ws ib) (sortedPairs (blk ws ib)).length) h₀.list (fun _ => none) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ R M, GSt env sp res base bp ws ib E h₀ M0 N (sortedPairs (blk ws ib)).length R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1124, ret, top⟩ :: rest, R, M⟩) :
    ∀ k t R M, t + k = (sortedPairs (blk ws ib)).length → 0 < k →
      GSt env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, M⟩
  | 0, _, _, _, _, hk, _ => absurd hk (by omega)
  | k + 1, t, R, M, htk, _, hI => by
    have hstop' : ∀ fr st r' m', r' .x10 = 2 → run (gOps (blk ws ib) (t + 1)) h₀.list (fun _ => none) = none →
        rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ := fun fr st r' m' h2 hn ha => by
      obtain ⟨r, hr⟩ := gOps_prefix (blk ws ib) (a := t + 1) (m := (sortedPairs (blk ws ib)).length) (by omega)
      exact hstop fr st r' m' h2 (by rw [hr]; exact run_append_none r hn) ha
    have hnext : ∀ R M, GSt env sp res base bp ws ib E h₀ M0 N (t + 1) R M →
        t + 1 < (sortedPairs (blk ws ib)).length →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, M⟩ := fun R' M' hI' hlt =>
      gloop_ok F hgM hstkM hgP hstkP hw hstop hx k (t + 1) R' M' (by omega) (by omega) hI'
    have hlp := fun hlt R' M' hI' => hnext R' M' hI' hlt
    have hex : t + 1 = (sortedPairs (blk ws ib)).length → ∀ R M,
        GSt env sp res base bp ws ib E h₀ M0 N (t + 1) R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1124, ret, top⟩ :: rest, R, M⟩ := fun he R' M' hI' => by
      rw [he] at hI'; exact hx R' M' hI'
    refine gdisp_ok F hw (fun R1 M1 h1 => ?_) (fun R1 M1 h1 => ?_) (grep_ok F hw hlp hex) R M hI (by omega)
    · exact gnewA_ok F hw hstop' (gnewB_ok F hgM hstkM hw hstop' (gpush_ok F hw hlp hex)) R1 M1 h1
    · exact grow16_ok F hgP hstkP hw hstop' (grep_ok F hw hlp hex) R1 M1 h1

/-- The pilot's write set misses the slots below `sp + 0x80`. -/
theorem wr_low {env : EnvH} {sp : Word} {E : List Hole} {top : Word} {m : MachineState} (hw : WindowsH env top m)
    (hsl : env.stackLimit.toNat ≤ sp.toNat) {a : Word} (h : Wr env sp E a) :
    ¬ (sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x80) := by
  have := env.stat_le_stack
  have := hw.heapEnd_le
  have := hw.stackLimit_ge
  rcases h with h | h | h | h <;> omega

/-- **The block's trace up to the drop of the pairs fails where a prefix fails.** -/
theorem full_none {b : List Word} {A : List Op} {l : HoleList} (hA : ∃ r, opsC (counts b).sum ++ opsS (counts b).sum ++
    groupOps 0 0 (counts b) ++ opsF = A ++ r) (h : run A l (fun _ => none) = none) :
    run (opsC (counts b).sum ++ opsS (counts b).sum ++ groupOps 0 0 (counts b) ++ opsF) l (fun _ => none) = none := by
  obtain ⟨r, hr⟩ := hA
  rw [hr]; exact run_append_none r h

/-- **`group_by_word` on block `ib`** (labels 327 to 576): from the block's entry the run reaches `GrpOut` (a block
with a nonzero word) or `ZeroOut` (none), or stops (`a0 = 2`) only where the block's trace up to the drop of the
pairs fails from the block's entry list. -/
theorem group_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}
    {needS needC needD needA needR needM needP : Nat} {sp : Word} (F : Fx env p i L needS needC needD sp)
    (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hres : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hgM : GrowOneSpecT env 8 32 p L.rawVecFoldRound_GrowOne.idx needM)
    (hgP : GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needP)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat) (hstkR : env.stackLimit.toNat + needR ≤ sp.toNat)
    (hstkM : env.stackLimit.toNat + needM ≤ sp.toNat) (hstkP : env.stackLimit.toNat + needP ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap}
    (hstop : ∀ fr st r' m', r' .x10 = 2 →
      run (opsC (counts (blk ws ib)).sum ++ opsS (counts (blk ws ib)).sum ++ groupOps 0 0 (counts (blk ws ib)) ++
        opsF) h₀.list (fun _ => none) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hgo : ∀ R M, GrpOut env sp res base bp ws ib E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1154, ret, top⟩ :: rest, R, M⟩)
    (hzo : ∀ R M, ZeroOut env sp res base bp ws ib E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1188, ret, top⟩ :: rest, R, M⟩) :
    ∀ R, BlkIn env sp res base bp ws ib E h₀ R M0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 654, ret, top⟩ :: rest, R, M0⟩ := by
  intro R hI
  have hstk := F.stk
  have hsl : env.stackLimit.toNat ≤ sp.toNat := by omega
  have hsum : (counts (blk ws ib)).sum = (wordPairs (blk ws ib)).length := by
    rw [counts_sum, sortedPairs_length]
  have hm16 : (sortedPairs (blk ws ib)).length ≤ 16384 :=
    (sorted_le _).trans (blk_pos hI.1).2.1
  refine collectX_ok F hra hres hstkA hstkR hw (fun fr st r' m' h2 hn ha => hstop fr st r' m' h2
    (full_none ⟨opsS (wordPairs (blk ws ib)).length ++ groupOps 0 0 (counts (blk ws ib)) ++ opsF,
      by rw [hsum]; simp only [List.append_assoc]⟩ hn) ha) ?_ ?_ R hI
  · -- a nonzero word: the eight passes, the grouping loop, the drop of the pairs
    intro c h R1 M1 hC
    obtain ⟨hHd, ⟨hc, e, pk, hr1, ek, eo⟩, hSl, hIn, hF1, hcode1⟩ := hC
    have hps : (pairsOf (blk ws ib) (blk ws ib).length).length = (sortedPairs (blk ws ib)).length := by
      rw [pairsOf_wordPairs, sortedPairs_length]
    refine sort_ok F (hw.after hcode1) 8 0 _ c h (R1 .x22) rfl (by norm_num)
      (fun fr st r' m' h2 hn ha => hstop fr st r' m' h2 ?_ ha) ?_ R1 M1 hHd rfl
    · refine full_none (A := opsC (counts (blk ws ib)).sum ++ opsS (counts (blk ws ib)).sum)
        ⟨groupOps 0 0 (counts (blk ws ib)) ++ opsF, by simp only [List.append_assoc]⟩ ?_
      rw [hsum, ← pairsOf_wordPairs] at *
      refine run_app_none hr1 ?_
      simp only [opsS, run, ek, Option.bind_eq_bind]
      rw [hn]; rfl
    · intro N l' pk' u R2 M2 hsl' hEx
      rw [passes_sorted] at hEx
      have hm0 : 0 < (sortedPairs (blk ws ib)).length := by
        have := hHd.2.2.2.2.2.2.2.2.2.2.1; rw [hps] at this; exact this
      have hFr := hEx.2.2.2.2.2.2.2.2.2.2.1
      have hcode2 := hEx.2.2.2.2.2.2.2.2.2.2.2.2
      have hal8 : sp.toNat % 8 = 0 := by have := F.al; omega
      refine gentry_ok F hw (fun N' R3 M3 hG => gloop_ok F hgM hstkM hgP hstkP hw
        (fun fr st r' m' h2 hn ha => hstop fr st r' m' h2 (by rw [← gOps_full]; exact run_append_none _ hn) ha)
        (gfree_ok F hw hgo) _ 0 R3 M3 (by omega) hm0 hG) M1 N l' u R2 M2 hEx hm16
        (slots_keep hSl hal8 (by have := F.top; omega) (keep_low hFr (by have := F.top; omega)
          fun a h => wr_low hw hsl h))
        (hIn.keep (fun _ h => h) (hFr.mono fun a h => wr_wrN hsl h))
        (hF1.trans hFr fun a h => wr_wrN hsl h) (hcode2.trans hcode1) ?_
      have hS : run (opsS (sortedPairs (blk ws ib)).length) h.list e = some (l',
          Function.update e kPairs (some ⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩), max pk' l'.hi) := by
        rw [← hps]
        simp only [opsS, run, ek, Option.bind_eq_bind, hc] at hsl' ⊢
        rw [hsl']; rfl
      rw [hps] at hr1
      obtain ⟨pk2, hr2⟩ := run_app_some hr1 hS
      refine ⟨Function.update e kPairs (some ⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩), pk2,
        by simpa [gOps, groupOpsP, groupOpsPAux] using hr2, by simp [Function.update_self],
        fun k hk => by rw [Function.update_of_ne hk]; exact eo k hk⟩
  · -- no nonzero word: the idle passes
    intro R1 M1 hZ
    have hz0 := hZ.1
    have hcs := counts_nil hz0
    refine idle_ok F hw (fun fr st r' m' h2 hn ha => hstop fr st r' m' h2 ?_ ha) (zout_ok F hw hzo) R1 M1 hZ
    rw [hcs]
    simp only [List.sum_nil, opsC, pushOps, opsS, groupOps, opsF, List.nil_append, List.append_nil,
      Nat.mul_zero, List.cons_append, run, Option.bind_eq_bind, hn, Option.bind_none]

end Rv64mc.ProofF.BytecodeNew.Grp

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.gloop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.gloop_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.group_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.group_ok
