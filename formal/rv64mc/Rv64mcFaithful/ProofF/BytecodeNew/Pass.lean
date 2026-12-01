/-
  Rv64mcFaithful.ProofF.BytecodeNew.Pass

  **One pass of `group_by_word`'s sort loop** in `Bytecode::new` (labels 398 to 497, then 394): `counting_sort` on
  byte `j` inlined, then the caller's drop of the old copy, composed from its parts (`head_ok`, `cnt_ok`, `pre_ok`,
  `copy_ok`, `plc_ok`, `free_ok`, `free2_ok`). From `Hd` (the old copy `x` at `s6` holding the pairs `ps`), the run
  reaches the loop's head (label 394) with the heap's exact transition: `Heap.countingSortT h.list 2056 (16 m) 8` gives
  `(l₃, N, pk)`, then `l₃.deallocate x.addr x.size` gives `l₄` (`Heap.countingSortT_sortLoop`'s step), the new copy
  `N` holding `Model.countingSortRust ps 256 (Model.byteKey j)` and the allocator in memory with `N :: E` in use
  (`Bk`). The run stops (`a0 = 2`) only where `countingSortT` is `none`.

  ## Main results

  * `pass_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Free

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **One pass** (labels 398 to 497), from `Hd` to the loop's head (label 394), the heap's step exact. -/
theorem pass_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {ps : List (Word × BitVec 16)} {j c : Nat} {h : LHeap} {P : Word}
    (hstop : ∀ fr st r' m', r' .x10 = 2 → countingSortT h.list 2056 (16 * ps.length) 8 = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ (N : Word) l₃ pk l₄ R M,
      countingSortT h.list 2056 (16 * ps.length) 8 = some (l₃, ⟨N.toNat, 16 * ps.length⟩, pk) →
      l₃.deallocate P.toNat (alignSize (16 * c)) = some l₄ →
      Bk env sp M0 E ps j c N ⟨h.list, h.used + 2056⟩ l₄ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 788, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Hd env sp M0 E ps j c h R M → R .x22 = P →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hPx
  have hu62 : h.used < 2 ^ 62 := GhostOk.used_lt hI.2.2.2.2.2.2.2.2.1.1 hw.heapEnd_le
  refine head_ok F hw (fun fr st r' m' h2 hn ha => hstop fr st r' m' h2 (by simp [countingSortT, hn]) ha) ?_ R M hI
    hPx
  intro R1 M1 hO
  obtain ⟨rP, r2, r9, r8, r18, r19, r21, r26, r27, r25, r10, r20, l₁, hal1, hA1, hst1, hArr1, hm, hmc, hc32, hj,
    hF1, hSt1, hcode1⟩ := hO
  rw [rP] at hA1 hArr1 r10 r20
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have hcan1 := hA1.1.2.2.1
  have hb1 := hA1.1.1
  have ht1 := hA1.1.2.1
  have hbS := hcan1.block _ (List.mem_cons_self ..)
  have hbx := hcan1.block _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Hole.stop] at hbS hbx
  dsimp only at hb1 ht1 hbS hbx
  have hxa : 16 * c ≤ alignSize (16 * c) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hdSP : Disj ⟨(R1 .x24).toNat, 2056⟩ ⟨P.toNat, alignSize (16 * c)⟩ :=
    (List.pairwise_cons.1 (List.pairwise_append.1 hcan1.disj).2.1).1 _ (List.mem_cons_self ..)
  simp only [Disj, Hole.stop] at hdSP
  have hSin : InHeap env (R1 .x24).toNat 2056 :=
    ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hbS.2.1⟩
  have hPin : InHeap env P.toNat (16 * ps.length) :=
    ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hbx.2.1⟩
  have hw1 : WindowsH env sp M1 := hw.after hcode1
  refine cnt_ok F.hp F.hL (P := P) (S := R1 .x24) (R0 := R1) (Me := M1) hArr1 hPin hSin (by omega) hw1 ?_
    (ps.length - 1) R1 M1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rP, rfl, rfl, r25, rfl, rfl, r20, 0, by omega,
      by rw [r10]; omega, hst1, FrameW.refl _ _, hSt1, rfl⟩
  intro R2 M2 hC
  refine pre_ok F.hp F.hL hSin hw1 ?_ R2 M2 hC
  intro R3 M3 hPr
  refine copy_ok F hw (h1 := ⟨l₁, h.used + 2056⟩) ⟨r2, r9, r8, r18, r19, r21, r26, r27⟩
    ⟨hA1, hArr1, hm, hmc, hc32, by show h.used + 2056 < 2 ^ 63; omega, hF1, hSt1, hcode1⟩
    (fun fr st r' m' h2 hn ha => hstop fr st r' m' h2 (by simp [countingSortT, hal1, hn]) ha) ?_ R3 M3 hPr
  intro N R4 M4 hCO hPI
  obtain ⟨l₂, hal2, hA4, hArr4, -, -, hcode4⟩ := id hCO
  have hcan4 := hA4.1.2.2.1
  have hbN := hcan4.block _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hbN
  have hb4 := hA4.1.1
  have ht4 := hA4.1.2.1
  dsimp only at hb4 ht4 hbN
  have hdN1 := (List.pairwise_cons.1 (List.pairwise_append.1 hcan4.disj).2.1).1 _ (List.mem_cons_self ..)
  have hdN2 := (List.pairwise_cons.1 (List.pairwise_append.1 hcan4.disj).2.1).1 _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Disj, Hole.stop] at hdN1 hdN2
  have hNin : InHeap env N.toNat (16 * ps.length) := ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hbN.2.1⟩
  refine plc_ok F.hp F.hL (Me := M4) hArr4 hPin hSin hNin (by omega) (by omega) (by omega)
    (hw.after hcode4) r21 ?_ (ps.length - 1) R4 M4 hPI
  intro R5 M5 hPO
  refine free_ok F hw ⟨r2, r9, r8, r18, r19, r21, r26, r27⟩ hCO hm hmc hc32 ?_ R5 M5 hPO
  intro l₂' l₃ R6 M6 hal2' hd3 hFr
  refine free2_ok F hw hm hmc hc32 ?_ R6 M6 hFr
  intro l₄ R7 M7 hd4 hBk
  exact hx N l₃ (max l₁.hi l₂'.hi) l₄ R7 M7 (by simp [countingSortT, hal1, hal2', hd3]) hd4 hBk

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.pass_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.pass_ok
