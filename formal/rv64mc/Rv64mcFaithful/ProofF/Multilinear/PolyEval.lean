/-
  Rv64mcFaithful.ProofF.Multilinear.PolyEval

  **`verifier::multilinear::poly_eval` meets `PolyEvalC`** over any program holding its template, from `clmul`'s
  `ClmulC`; and at the faithful image (`total_image`).

  The entry runs to the loop's head (label 48), or, on an empty slice, returns zero. The loop walks the coefficients
  from the last down (`Total.loop` on the index `j`), its invariant `Inv` the legacy proof's Horner value over the
  coefficients above `j` (`Proof.Multilinear.PolyEval.hor`), the frame and the saved words; each pass multiplies by
  the point through three `clmul` calls with `reduce` inlined, closed by `eMul_eq_halves`, `field_norm` and `ac_rfl`.

  ## Main definitions

  * `Inv`

  ## Main results

  * `body`, `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Multilinear.Slice
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mc.Proof.Multilinear.PolyEval
import Rv64mc.GenF.Link.Verifier.Multilinear
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Multilinear.PolyEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Field Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ClmulC PolyEvalC ESliceH)
open Rv64mc.Proof.Multilinear.PolyEval (hor hor_step hor_len hor_zero step_limbs back_ptr exit_iff start_ptr)
open Rv64mc.GenF.Verifier.Multilinear.PolyEval (Link tmpl)

/-- The loop's head (label 48) about to read coefficient `j`. -/
def Inv (env : EnvH) (cs : List E) (pt : E) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  j < cs.length ∧ R .x2 = top + 0xffffffffffffff90#64 ∧ R .x9 = (Model.limbs pt).1 ∧
    R .x18 = (Model.limbs pt).2 ^^^ (Model.limbs pt).1 ∧ R .x25 = regs .x10 + 0xfffffffffffffff8#64 ∧
    R .x26 = regs .x10 + BitVec.ofNat 64 (16 * j) + 8#64 ∧
    R .x20 = (Model.limbs (hor cs pt (j + 1))).1 ∧ R .x19 = (Model.limbs (hor cs pt (j + 1))).2 ∧
    FrameW (fun a => StackW env top (fun _ => False) a) m M ∧ env.Static M ∧ M.code = m.code ∧
    ∀ a, top + 0xffffffffffffff90#64 ≤ a → M.getMem a =
      ((((((((((((((m.setMem (top + 0xfffffffffffffff8#64) ret).setMem (top + 0xfffffffffffffff0#64)
        (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
        (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
        (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64)
        (regs .x22)).setMem (top + 0xffffffffffffffb8#64) (regs .x23)).setMem (top + 0xffffffffffffffb0#64)
        (regs .x24)).setMem (top + 0xffffffffffffffa8#64) (regs .x25)).setMem (top + 0xffffffffffffffa0#64)
        (regs .x26)).setMem (top + 0xffffffffffffff98#64) (regs .x27)).setMem (top + 0xffffffffffffff90#64)
        (Model.limbs pt).2).getMem a

set_option rv_sym.heap true in
/-- **The loop**, from its head with `Inv` at any coefficient. -/
theorem body {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC) (hn : 112 + needC ≤ need) {cs : List E} {pt : E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hs : ESliceH env top (regs .x10) (regs .x11) cs m) (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hw : WindowsH env top m)
    (hk : ∀ r' m', HoldsTH.post env (Rv64mc.Spec.Multilinear.PolyEval.Post cs pt)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (h2 : regs .x2 = top) :
    ∀ j R M, Inv env cs pt ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩ := by
  have hC' := keepAbove hC
  refine Total.loop (I := rvIsa) (Inv env cs pt ret top regs m) fun j R M hI ih => ?_
  obtain ⟨hj, -, -, -, -, -, -, -, hF, -, hcode, hkeep⟩ := id hI
  have hb := hs.1.2.1
  simp only [List.length_map, Layouts.E.byteSize] at hb
  have hval : ((Model.limbs (hor cs pt j)).1, (Model.limbs (hor cs pt j)).2) =
      ((Model.eMul (Model.limbs (hor cs pt (j + 1))) (Model.limbs pt)).1 ^^^ (Model.limbs cs[j]).1,
        (Model.eMul (Model.limbs (hor cs pt (j + 1))) (Model.limbs pt)).2 ^^^ (Model.limbs cs[j]).2) := by
    rw [hor_step hj, step_limbs]
  obtain ⟨e0, e8⟩ := hs.load hF hj
  have w0 : inWindow (regs .x10 + BitVec.ofNat 64 (16 * j)) 8 = true := by simpa using hs.win hj 0 (by omega)
  have w8 := hs.win hj 8 le_rfl
  have a0 : (regs .x10 + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by simpa using hs.al hj 0 (by omega)
  have a8 := hs.al hj 8 (by omega)
  rv_introT hI
  rv_symTH hp with [hL] using [hC']
  all_goals try first | exact w0 | exact w8
  · -- the back edge
    have hj0 : j ≠ 0 := fun h0 => hc ((exit_iff (by omega)).2 h0)
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine ih k _ _ (by omega) ⟨by omega, rfl, rfl, rfl, rfl, back_ptr _ _, ?_, ?_, ?_, hret3_15, ?_, ?_⟩
    · have := congrArg Prod.fst hval
      simp only at this
      rw [this, e0, eMul_eq_halves]
      field_norm
      ac_rfl
    · have := congrArg Prod.snd hval
      simp only at this
      rw [this, e8, eMul_eq_halves]
      field_norm
      ac_rfl
    · have f1 := frameW_of hret1_14
      have f2 := frameW_of hret2_14
      have f3 := frameW_of hret3_14
      rv_frameTH
      all_goals exact stackW_sub 112 rfl (by omega)
    · rw [hret3_19, hret2_19, hret1_19, hcode]
    · intro a ha
      rw [hret3_18 a ha, hret2_18 a ha, hret1_18 a ha, hkeep a ha]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have f1 := frameW_of hret1_14
    have f2 := frameW_of hret2_14
    have f3 := frameW_of hret3_14
    show FrameW _ _ _
    rv_frameTH
    · rw [h2]; exact fun _ h => h
    all_goals rw [h2]; exact stackW_sub 112 rfl (by omega)
  · obtain rfl := (exit_iff (by omega)).1 hc
    refine ⟨?_, ?_⟩
    · have := congrArg Prod.fst hval
      simp only at this
      rw [← hor_zero, this, e0, eMul_eq_halves]
      field_norm
      ac_rfl
    · have := congrArg Prod.snd hval
      simp only at this
      rw [← hor_zero, this, e8, eMul_eq_halves]
      field_norm
      ac_rfl

set_option rv_sym.heap true in
/-- **`poly_eval` meets `PolyEvalC`**, with its 112 bytes of frame above `clmul`'s need. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC) (hn : 112 + needC ≤ need) :
    PolyEvalC env p i need := by
  intro cs pt
  have hC' := keepAbove hC
  rv_autoTH hp with [hL] using [hC']
  all_goals have hb := hpre_6.1
  all_goals simp only [List.length_map, Layouts.E.byteSize] at hb
  · show FrameW _ _ _
    rv_frameTH
  iterate 2
    have h0 : cs = [] := List.length_eq_zero_iff.1 (by
      have := congrArg BitVec.toNat hc
      rw [List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this)
    subst h0
    simp [Model.polyEvalRust, Model.limbs_zero, Model.eZero]
  have h0 : cs.length ≠ 0 := fun h => hc (by rw [List.length_map, h])
  rw [hpre_2] at hpre_8
  refine body (top := top) hp hL hC hn ⟨⟨hpre_5, hpre_6⟩, hpre_7, hpre_8⟩ hpre_3 hpre_11 hpre_12 hk hpre_2
    (cs.length - 1) _ _ ?_
  refine ⟨by omega, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · rw [List.length_map]; exact start_ptr (by omega) (by omega)
  · rw [show cs.length - 1 + 1 = cs.length by omega, hor_len, Model.limbs_zero]; rfl
  · rw [show cs.length - 1 + 1 = cs.length by omega, hor_len, Model.limbs_zero]; rfl
  · rv_frameTH
  · rv_staticTH
  · simp only [MachineState.code_setMem]

open MachineChecked.RiscV.Lift in
/-- **`poly_eval` of the faithful image meets `PolyEvalC`**, for every `need` at least its own (`GenF.Needs`' 272),
given `clmul`'s class mask in `env.data`. -/
theorem total_image (env : EnvH) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hn : 272 ≤ need) :
    PolyEvalC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.PolyEval need :=
  total GenF.Verifier.Multilinear.PolyEval.tmpl_eq GenF.Verifier.Multilinear.PolyEval.wf
    (Field.Clmul.total_image env hd le_rfl) hn

end Rv64mc.ProofF.Multilinear.PolyEval

/-- info: 'Rv64mc.ProofF.Multilinear.PolyEval.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.PolyEval.total_image
