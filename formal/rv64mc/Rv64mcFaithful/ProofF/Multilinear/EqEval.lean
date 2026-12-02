/-
  Rv64mcFaithful.ProofF.Multilinear.EqEval

  **`verifier::multilinear::eq_eval` meets `EqEvalC`** over any program holding its template, from `clmul`'s
  `ClmulC` and `assert_failed`'s `AbortsH`; and at the faithful image (`total_image`).

  `dot`'s shape (`Multilinear/Dot.lean`, whose pointer lemmas it reuses): unequal lengths reach `assert_failed`, empty
  slices return one, the loop walks both slices forward with the product over the first `j` pairs (`eqPre`), the end
  pointer in `s10`. Each pass multiplies by `1 + x + y`, its limbs `(x0 ^ y0 ^ 1, y1 ^ x1)` (`limbs_factor`).

  ## Main definitions

  * `eqPre`, `Inv`

  ## Main results

  * `eqPre_succ`, `eqEvalRust_eq`, `limbs_factor`
  * `body`, `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Multilinear.Dot

namespace Rv64mc.ProofF.Multilinear.EqEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Field Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ClmulC EqEvalC EqEvalStop ESliceH)
open Rv64mc.ProofF.Multilinear.Dot (fwd_ptr fwd_exit end_ptr)
open Rv64mc.GenF.Verifier.Multilinear.EqEval (Link tmpl)

/-- `eq_eval`'s accumulator after the first `j` pairs. -/
def eqPre (xs ys : List E) (j : Nat) : E := ((xs.zip ys).take j).foldl (fun r (x, y) => r * (1 + x + y)) 1

theorem eqPre_succ {xs ys : List E} {j : Nat} (hj : j < xs.length) (hl : xs.length = ys.length) :
    eqPre xs ys (j + 1) = eqPre xs ys j * (1 + xs[j] + ys[j]) := by
  have hz : j < (xs.zip ys).length := by simp [hl] at hj ⊢; omega
  rw [eqPre, List.take_succ_eq_append_getElem hz, List.foldl_append, List.getElem_zip]
  rfl

theorem eqEvalRust_eq {xs ys : List E} (hl : xs.length = ys.length) :
    Model.eqEvalRust xs ys = some (eqPre xs ys xs.length) := by
  simp only [Model.eqEvalRust, hl, ↓reduceIte, eqPre,
    List.take_of_length_le (by simp [hl] : (xs.zip ys).length ≤ ys.length)]

/-- `1 + x + y`'s limbs, in the code's order. -/
theorem limbs_factor (x y : E) : Model.limbs (1 + x + y) =
    ((Model.limbs x).1 ^^^ (Model.limbs y).1 ^^^ 1#64, (Model.limbs y).2 ^^^ (Model.limbs x).2) := by
  rw [← Model.eAdd_eq, ← Model.eAdd_eq, Model.limbs_one]
  simp only [Model.eAdd, Model.eOne, BitVec.zero_xor, Prod.mk.injEq]
  constructor <;> ac_rfl

/-- The loop's head (label 46) with `k + 1` pairs left. -/
def Inv (env : EnvH) (xs ys : List E) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ j, j + k + 1 = xs.length ∧ xs.length = ys.length ∧ R .x2 = top + 0xffffffffffffff90#64 ∧
    R .x25 = regs .x10 + BitVec.ofNat 64 (16 * j) + 8#64 ∧ R .x24 = regs .x12 + BitVec.ofNat 64 (16 * j) + 8#64 ∧
    R .x26 = regs .x12 + BitVec.ofNat 64 (16 * xs.length) + 8#64 ∧
    R .x8 = (Model.limbs (eqPre xs ys j)).1 ∧ R .x9 = (Model.limbs (eqPre xs ys j)).2 ∧ R .x27 = regs .x27 ∧
    FrameW (fun a => StackW env top (fun _ => False) a) m M ∧ env.Static M ∧ M.code = m.code ∧
    ∀ a, top + 0xffffffffffffff90#64 ≤ a → M.getMem a =
      ((((((((((((((m.setMem (top + 0xfffffffffffffff8#64) ret).setMem (top + 0xfffffffffffffff0#64)
        (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
        (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
        (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64)
        (regs .x22)).setMem (top + 0xffffffffffffffb8#64) (regs .x23)).setMem (top + 0xffffffffffffffb0#64)
        (regs .x24)).setMem (top + 0xffffffffffffffa8#64) (regs .x25)).setMem (top + 0xffffffffffffffa0#64)
        (regs .x26)).setMem (top + 0xffffffffffffff90#64)
        (BitVec.ofNat 64 (List.map Model.limbs xs).length)).setMem (top + 0xffffffffffffff98#64)
        (BitVec.ofNat 64 (List.map Model.limbs ys).length)).getMem a

set_option rv_sym.heap true in
/-- **The loop**, from its head with `Inv`. -/
theorem body {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC) (hn : 112 + needC ≤ need) {xs ys : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hx : ESliceH env top (regs .x10) (regs .x11) xs m) (hy : ESliceH env top (regs .x12) (regs .x13) ys m)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hw : WindowsH env top m)
    (hk : ∀ r' m', HoldsTH.post env (Rv64mc.ProofF.Shared.Contracts.EqEvalPost xs ys)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (h2 : regs .x2 = top) :
    ∀ k R M, Inv env xs ys ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 46, ret, top⟩ :: rest, R, M⟩ := by
  have hC' := keepAbove hC
  refine Total.loop (I := rvIsa) (Inv env xs ys ret top regs m) fun k R M hI ih => ?_
  obtain ⟨j, hI⟩ := hI
  obtain ⟨hjk, hl, -, -, -, -, -, -, -, hF, -, hcode, hkeep⟩ := id hI
  have hj : j < xs.length := by omega
  have hj' : j < ys.length := by omega
  have hbx := hx.1.2.1
  have hby := hy.1.2.1
  simp only [List.length_map, Layouts.E.byteSize] at hbx hby
  obtain ⟨ex0, ex8⟩ := hx.load hF hj
  obtain ⟨ey0, ey8⟩ := hy.load hF hj'
  have wx0 : inWindow (regs .x10 + BitVec.ofNat 64 (16 * j)) 8 = true := by simpa using hx.win hj 0 (by omega)
  have wx8 := hx.win hj 8 le_rfl
  have ax0 : (regs .x10 + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by simpa using hx.al hj 0 (by omega)
  have ax8 := hx.al hj 8 (by omega)
  have wy0 : inWindow (regs .x12 + BitVec.ofNat 64 (16 * j)) 8 = true := by simpa using hy.win hj' 0 (by omega)
  have wy8 := hy.win hj' 8 le_rfl
  have ay0 : (regs .x12 + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by simpa using hy.al hj' 0 (by omega)
  have ay8 := hy.al hj' 8 (by omega)
  rv_introT hI
  rv_symTH hp with [hL] using [hC']
  all_goals try with_reducible assumption
  · -- the back edge
    have hj1 : j + 1 ≠ xs.length := fun h => hc ((fwd_exit (by omega) hj).2 (by rw [← hl] at hby; omega))
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, hl, rfl, fwd_ptr _ _, fwd_ptr _ _, rfl, ?_, ?_, rfl, ?_,
      hret3_15, ?_, ?_⟩
    · rw [eqPre_succ hj hl, ← Model.eMul_eq, limbs_factor, ex0, ex8, ey0, ey8, eMul_eq_halves']
      generalize (Model.limbs xs[j]).1 ^^^ (Model.limbs ys[j]).1 ^^^ 1#64 = f1
      field_norm
      generalize Model.clmul (Model.limbs (eqPre xs ys j)).1 f1 = P0
      generalize Model.clmul (Model.limbs (eqPre xs ys j)).2 ((Model.limbs ys[j]).2 ^^^ (Model.limbs xs[j]).2) = P1
      generalize Model.clmul _ _ = PM
      ac_rfl
    · rw [eqPre_succ hj hl, ← Model.eMul_eq, limbs_factor, ex0, ex8, ey0, ey8, eMul_eq_halves']
      generalize (Model.limbs xs[j]).1 ^^^ (Model.limbs ys[j]).1 ^^^ 1#64 = f1
      field_norm
      generalize Model.clmul (Model.limbs (eqPre xs ys j)).1 f1 = P0
      generalize Model.clmul (Model.limbs (eqPre xs ys j)).2 ((Model.limbs ys[j]).2 ^^^ (Model.limbs xs[j]).2) = P1
      generalize Model.clmul _ _ = PM
      ac_rfl
    · have f1 := frameW_of hret1_14
      have f2 := frameW_of hret2_14
      have f3 := frameW_of hret3_14
      rv_frameTH
      all_goals exact stackW_sub 112 rfl (by omega)
    · rw [hret3_19, hret2_19, hret1_19, hcode]
    · intro a ha
      rw [hret3_18 a ha, hret2_18 a ha, hret1_18 a ha, hkeep a ha]
  · have f1 := frameW_of hret1_14
    have f2 := frameW_of hret2_14
    have f3 := frameW_of hret3_14
    show FrameW _ _ _
    rv_frameTH
    · rw [h2]; exact fun _ h => h
    all_goals rw [h2]; exact stackW_sub 112 rfl (by omega)
  · have hj1 : j + 1 = xs.length := (fwd_exit (by rw [← hl] at hby; omega) hj).1 hc
    refine ⟨_, eqEvalRust_eq hl, ?_, ?_⟩
    · rw [← hj1]; rw [eqPre_succ hj hl, ← Model.eMul_eq, limbs_factor, ex0, ex8, ey0, ey8, eMul_eq_halves']
      generalize (Model.limbs xs[j]).1 ^^^ (Model.limbs ys[j]).1 ^^^ 1#64 = f1
      field_norm
      generalize Model.clmul (Model.limbs (eqPre xs ys j)).1 f1 = P0
      generalize Model.clmul (Model.limbs (eqPre xs ys j)).2 ((Model.limbs ys[j]).2 ^^^ (Model.limbs xs[j]).2) = P1
      generalize Model.clmul _ _ = PM
      ac_rfl
    · rw [← hj1]; rw [eqPre_succ hj hl, ← Model.eMul_eq, limbs_factor, ex0, ex8, ey0, ey8, eMul_eq_halves']
      generalize (Model.limbs xs[j]).1 ^^^ (Model.limbs ys[j]).1 ^^^ 1#64 = f1
      field_norm
      generalize Model.clmul (Model.limbs (eqPre xs ys j)).1 f1 = P0
      generalize Model.clmul (Model.limbs (eqPre xs ys j)).2 ((Model.limbs ys[j]).2 ^^^ (Model.limbs xs[j]).2) = P1
      generalize Model.clmul _ _ = PM
      ac_rfl

set_option rv_sym.heap true in
/-- **`eq_eval` meets `EqEvalC`**, with its 112 bytes of frame above its callees' needs. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC needA : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC)
    (hA : AbortsH env p L.assertFailedUsizeUsize.idx needA) (hn : 112 + needC ≤ need) (hnA : 112 + needA ≤ need) :
    EqEvalC env p i need := by
  intro xs ys
  have hC' := keepAbove hC
  rv_autoTH hp with [hL] using [hC', hA]
  all_goals have hbx := hpre_6.1
  all_goals have hby := hpre_10.1
  all_goals simp only [List.length_map, Layouts.E.byteSize] at hbx hby
  · have hl : xs.length ≠ ys.length := fun h => hc (by rw [List.length_map, List.length_map, h])
    simp [Model.eqEvalRust, hl]
  · show FrameW _ _ _
    rv_frameTH
  · have hl : xs.length = ys.length := by
      have := congrArg BitVec.toNat hc_1
      simp only [List.length_map, BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have h0 : xs = [] := List.length_eq_zero_iff.1 (by
      have := congrArg BitVec.toNat hc
      rw [List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this)
    subst h0
    have h0 : ys = [] := List.length_eq_zero_iff.1 hl.symm
    subst h0
    exact ⟨1, by simp [Model.eqEvalRust], by simp [Model.limbs_one, Model.eOne],
      by simp [Model.limbs_one, Model.eOne]⟩
  have hl : xs.length = ys.length := by
    have := congrArg BitVec.toNat hc_1
    simp only [List.length_map, BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have h0 : xs.length ≠ 0 := fun h => hc (by rw [List.length_map, h])
  rw [hpre_2] at hpre_8 hpre_12
  have hend := end_ptr (regs .x12) xs.length
  refine body (top := top) hp hL hC hn ⟨⟨hpre_5, hpre_6⟩, hpre_7, hpre_8⟩ ⟨⟨hpre_9, hpre_10⟩, hpre_11, hpre_12⟩
    hpre_3 hpre_13 hpre_14 hk hpre_2 (xs.length - 1) _ _ ?_
  refine ⟨0, by omega, hl, rfl, by simp [Tactic.rf], by simp [Tactic.rf], ?_, ?_, ?_, rfl, ?_, ?_, ?_,
    fun _ _ => rfl⟩
  · simp only [Tactic.rf, List.length_map]; exact hend
  · simp [Tactic.rf, eqPre, Model.limbs_one, Model.eOne]
  · simp [Tactic.rf, eqPre, Model.limbs_one, Model.eOne]
  · rv_frameTH
  · rv_staticTH
  · simp only [MachineState.code_setMem]

open MachineChecked.RiscV.Lift in
/-- **`eq_eval` of the faithful image meets `EqEvalC`**, for every `need` at least its own (`GenF.Needs`' 272),
given `clmul`'s class mask in `env.data` and `assert_failed`'s `AbortsH` (track T's panic stub). -/
theorem total_image (env : EnvH) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hA : AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.AssertFailedUsizeUsize 0) {need : Nat}
    (hn : 272 ≤ need) :
    EqEvalC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.EqEval need :=
  total GenF.Verifier.Multilinear.EqEval.tmpl_eq GenF.Verifier.Multilinear.EqEval.wf
    (Field.Clmul.total_image env hd le_rfl) hA hn (by omega)

end Rv64mc.ProofF.Multilinear.EqEval

/--
info: 'Rv64mc.ProofF.Multilinear.EqEval.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Multilinear.EqEval.total_image
