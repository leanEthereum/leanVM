/-
  Rv64mcFaithful.ProofF.Keccak.NextWeights.Loop

  **The loop of `verify_layer`'s `from_iter`** (labels 64 to 141), by `Total.loop` on the products left (`LI`): each
  pass reads `lane_weights[j / 64]` and `eq_z[j % 64]` (read as at the entry through the write set, `stable_rd`),
  multiplies them by three `clmul` calls and the inlined reduction (named by `total_upd`, closed by
  `eMul_eq_halves`, `field_norm`, `ac_rfl`), and stores the product (`step_core`). The two bounds checks cannot fail
  under the contract's `Pre` (`e ≤ 1600`, `eq_z` at least 64 long). Past the last product, the exit (label 148).

  ## Main results

  * `loop`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights.Step

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Keccak.Callees (ClmulC)
open Rv64mc.ProofF.Keccak.LaneWeights (eMul_eq_halves total_upd keepAbove)
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter (Link tmpl)

-- one executor run over the loop body: three `clmul` calls and the inlined reduction
set_option maxHeartbeats 380000 in
-- the reduction's values are trees in the register file until `total_upd` names them
set_option maxRecDepth 20000 in
-- one rewrite list for every goal a run leaves, each goal using part of it
set_option linter.unusedSimpArgs false in
set_option rv_sym.heap true in
/-- **The loop**, from its head with `k + 1` products left, to the exit with all `n` stored. -/
theorem loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {h1 : LHeap} {B : Hole}
    {A V Zp q w18 w28 : Word} {ws zs : List E} {s n e : Nat}
    (hroom : env.stackLimit.toNat + 176 + needC ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hlive : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top)
    (hAst : StableAt live top A 400) (hws : ws.length = 25) (hwsA : EListAt m A (ws.map Model.limbs))
    (hVst : StableAt live top V 24) (hV8 : m.getMem (V + 8#64) = Zp)
    (hV16 : m.getMem (V + 16#64) = BitVec.ofNat 64 zs.length)
    (hZst : StableAt live top Zp (16 * zs.length)) (hzs : EListAt m Zp (zs.map Model.limbs))
    (hz64 : 64 ≤ zs.length) (hse : s + n = e) (he : e ≤ 1600)
    (h28 : w28 = BitVec.ofNat 64 s - 1600#64) (h18 : w18 = BitVec.ofNat 64 s - BitVec.ofNat 64 e)
    (hqb : env.alloc.bottom ≤ q.toNat ∧ q.toNat + 16 * n ≤ env.alloc.top ∧ q.toNat % 8 = 0)
    (hB : B = ⟨q.toNat, 16 * n⟩)
    (hexit : ∀ R M, R .x2 = top + 0xffffffffffffff50#64 → R .x27 = BitVec.ofNat 64 n →
      Sl top ret regs q (BitVec.ofNat 64 n) M → FrameW (Wr env top live) m M →
      AllocAt env.alloc M h1 (B :: live) → env.Static M → M.code = m.code →
      (∀ j < n, EAtH M (q + BitVec.ofNat 64 (16 * j)) (Model.limbs (prod ws zs (s + j)))) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 296, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LI env top ret regs m live h1 B A V q w18 w28 ws zs s n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, M⟩ := by
  have hC' := keepAbove hC
  refine Total.loop (I := rvIsa) _ fun k R M hI ih => ?_
  obtain ⟨hk, h2, h20, h27, h25, h26, hSl, hSA, hS28, hS18, hF, hAt, hS, hcode, hel⟩ := hI
  have htop : env.stackLimit.toNat ≤ top.toNat := by omega
  have hsl := hW.stackLimit_ge
  have hhg := hW.heap_ge
  have hhe := hW.heapEnd_le
  have htl := hW.top_le
  have hly := env.layout
  have hAw := stable_win hAst hW htop hlive
  have hVw := stable_win hVst hW htop hlive
  have hZw := stable_win hZst hW htop hlive
  have hA8 := hAst.1
  have hV8' := hVst.1
  have hZ8 := hZst.1
  have hj : s + (n - (k + 1)) < 1600 := by omega
  have hl : (s + (n - (k + 1))) / 64 < 25 := by omega
  have hm : (s + (n - (k + 1))) % 64 < zs.length := by omega
  have hMV8 : M.getMem (V + 8#64) = Zp :=
    (stable_rd (k := 8) hF hVst htop hlive (by omega) (by omega)).trans hV8
  have hMV16 : M.getMem (V + 16#64) = BitVec.ofNat 64 zs.length :=
    (stable_rd (k := 16) hF hVst htop hlive (by omega) (by omega)).trans hV16
  obtain ⟨hwl0, hwl1⟩ := elist_rd hwsA (k := (s + (n - (k + 1))) / 64) (by simp [hws]; omega)
  obtain ⟨hzl0, hzl1⟩ := elist_rd hzs (k := (s + (n - (k + 1))) % 64) (by simp; omega)
  have hw0 : M.getMem (A + BitVec.ofNat 64 (16 * ((s + (n - (k + 1))) / 64))) =
      (Model.limbs (ws.getD ((s + (n - (k + 1))) / 64) 0)).1 := by
    rw [stable_rd hF hAst htop hlive (by omega) (by omega), hwl0]
    simp [List.getD_eq_getElem?_getD, hws, hl]
  have hw1 : M.getMem (A + BitVec.ofNat 64 (16 * ((s + (n - (k + 1))) / 64)) + 8#64) =
      (Model.limbs (ws.getD ((s + (n - (k + 1))) / 64) 0)).2 := by
    rw [← add_ofNat_add, stable_rd hF hAst htop hlive (by omega) (by omega), add_ofNat_add, hwl1]
    simp [List.getD_eq_getElem?_getD, hws, hl]
  have hz0 : M.getMem (Zp + BitVec.ofNat 64 (16 * ((s + (n - (k + 1))) % 64))) =
      (Model.limbs (zs.getD ((s + (n - (k + 1))) % 64) 0)).1 := by
    rw [stable_rd hF hZst htop hlive (by omega) (by omega), hzl0]
    simp [List.getD_eq_getElem?_getD, hm]
  have hz1 : M.getMem (Zp + BitVec.ofNat 64 (16 * ((s + (n - (k + 1))) % 64)) + 8#64) =
      (Model.limbs (zs.getD ((s + (n - (k + 1))) % 64) 0)).2 := by
    rw [← add_ofNat_add, stable_rd hF hZst htop hlive (by omega) (by omega), add_ofNat_add, hzl1]
    simp [List.getD_eq_getElem?_getD, hm]
  have hBm := hAt.1.2.2.1
  rw [hB] at hBm
  have hq16 : q.toNat + 16 * n < 2 ^ 64 := by omega
  have eq0 : (q + BitVec.ofNat 64 (16 * (n - (k + 1)))).toNat = q.toNat + 16 * (n - (k + 1)) :=
    toNat_add_ofNat (by omega)
  have eq8 : (q + BitVec.ofNat 64 (16 * (n - (k + 1)) + 8)).toNat = q.toNat + 16 * (n - (k + 1)) + 8 :=
    toNat_add_ofNat (by omega)
  have hR := And.intro h2 (And.intro h20 (And.intro h27 (And.intro h25 h26)))
  rv_introT hR
  rv_symTH hp stop [128, 268, 296, 338, 348] with [hL] using [hC']
  all_goals simp only [hSA, hS28, hS18, hMV8, hMV16, ← BitVec.ofNat_add,
    lane_eq (show s + (n - (k + 1)) < 2 ^ 64 by omega), col_eq (show s + (n - (k + 1)) < 2 ^ 64 by omega),
    q_sub8] at hc
  all_goals simp only [hSA, hS28, hS18, hMV8, hMV16, ← BitVec.ofNat_add,
    lane_eq (show s + (n - (k + 1)) < 2 ^ 64 by omega), col_eq (show s + (n - (k + 1)) < 2 ^ 64 by omega),
    q_sub8] at ⊢
  all_goals try (simp only [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  -- the lane index past `25`
  · exfalso
    rw [h28] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  -- the column past `eq_z`
  · exfalso
    rw [BitVec.le_def, and63 (by omega), BitVec.toNat_ofNat] at hc
    omega
  -- the product computed (label 134): its limbs named
  · have hP : Model.limbs (prod ws zs (s + (n - (k + 1)))) =
        Model.eMul (Model.limbs (ws.getD ((s + (n - (k + 1))) / 64) 0))
          (Model.limbs (zs.getD ((s + (n - (k + 1))) % 64) 0)) := by
      rw [prod, Model.eMul_eq]
    refine total_upd .x12 (v := (Model.limbs (prod ws zs (s + (n - (k + 1))))).1) ?_ ?_
    · rv_mem
      rw [hP, eMul_eq_halves, ← hw0, ← hw1, ← hz0, ← hz1]
      field_norm
      ac_rfl
    refine total_upd .x10 (v := (Model.limbs (prod ws zs (s + (n - (k + 1))))).2) ?_ ?_
    · rv_mem
      rw [hP, eMul_eq_halves, ← hw0, ← hw1, ← hz0, ← hz1]
      field_norm
      ac_rfl
    rv_symTH hp stop [128, 296] with [hL]
    all_goals simp only [hS18, ← BitVec.ofNat_add, q_sub8] at hc
    all_goals simp only [hS18, ← BitVec.ofNat_add, q_sub8] at ⊢
    -- back to the head
    · have hk1 : k ≠ 0 := by
        rintro rfl
        apply hc
        rw [h18]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := step_core (c := n - (k + 1)) (by omega) htl (by omega) hB
        hqb hSl hSA hS28 hS18 hF hAt hcode hel hret1_14 hret1_18 hret2_14 hret2_18 hret3_14 hret3_18 hret3_15
        hret3_19 hret2_19 hret1_19 ⟨rfl, rfl⟩
      refine ih (k - 1) _ _ (by omega) ⟨by omega, by rv_mem; rfl, by rv_mem; rfl,
        ?_, by rv_mem; rfl, ?_, c1, c2, c3, c4, c5, c6, c7, c8, fun j hj => c9 j (by omega)⟩
      · rv_mem
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rv_mem
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    -- the last product: the exit
    · have hlast : n - (k + 1) + 1 = n := by
        rw [h18] at hc
        have := congrArg BitVec.toNat hc
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
        omega
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := step_core (c := n - (k + 1)) (by omega) htl (by omega) hB
        hqb hSl hSA hS28 hS18 hF hAt hcode hel hret1_14 hret1_18 hret2_14 hret2_18 hret3_14 hret3_18 hret3_15
        hret3_19 hret2_19 hret1_19 ⟨rfl, rfl⟩
      refine hexit _ _ (by rv_mem; rfl) ?_ c1 c5 c6 c7 c8 fun j hj => c9 j (by omega)
      rv_mem
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

end Rv64mc.ProofF.Keccak.NextWeights
