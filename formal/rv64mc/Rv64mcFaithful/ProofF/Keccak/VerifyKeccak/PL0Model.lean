/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PL0Model

  **The Model's side of `verify_layer` at step 0** (part F): where the first layer has a value, the continuation
  moves from label 488's to label 564's at one step (`Cont.step564`, `RunL.one`); where it has none, the whole run
  fails without a panic (`mnone_layer0`, for `CompleteVerdict` only); and the call's stop is `verify_keccak`'s
  (`stop_layer0`, for `BoolVerdict` only).

  ## Main results

  * `kBody_eq`, `Cont.step564`, `RunL.one`, `mnone_layer0`, `stop_layer0`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PPoint
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Fail

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.ProofF.Shared

/-- `kBody` is the first layer, then `kFrom` at one step. -/
theorem kBody_eq (shape : Model.KeccakShape) (inst : List E) (first : KeccakClaim) (c : E) :
    kBody shape inst first c = Model.verifyLayerRust shape 0 first >>= fun cl => kFrom shape inst first c 1 cl := by
  simp only [kBody, kFrom, List.foldlM_cons, bind_assoc]

/-- `kBody`'s layers: the first, then the rest from its claim. -/
theorem fold0_eq (shape : Model.KeccakShape) (first : KeccakClaim) :
    (0 :: List.range' 1 (shape.depth - 1)).foldlM (fun c s ↦ Model.verifyLayerRust shape s c) first =
      Model.verifyLayerRust shape 0 first >>= fun cl =>
        (List.range' 1 (shape.depth - 1)).foldlM (fun c s ↦ Model.verifyLayerRust shape s c) cl := by
  simp only [List.foldlM_cons]

/-- **The first layer had a value**: the continuation moves to label 564's at one step. -/
theorem Cont.step564 {X : Ctx} {V : Vals} {t4 t' : Model.TState} {c' : KeccakClaim}
    (hc : Cont X (kBody X.shape X.inst (V.first X) V.c) (vkBodyFail X.shape (V.first X) V.c) t4)
    (h : (Model.verifyLayerRust X.shape 0 (V.first X)).run t4 = some (c', t')) :
    Cont X (kFrom X.shape X.inst (V.first X) V.c 1 c') (kFromFail X.shape (V.first X) V.c 1 c') t' := by
  refine ⟨hc.1.trans (by rw [kBody_eq, run_bind_eq h]), hc.2.trans ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · rcases hf with (hf | ⟨c'', t'', h'', hf⟩) | ⟨cl, t'', h'', hf⟩
    · exact absurd (VerifyLayer.vlFail_none hf) (by rw [h]; simp)
    · rw [h] at h''
      cases h''
      exact .inl hf
    · rw [fold0_eq, run_bind_eq h] at h''
      exact .inr ⟨cl, t'', h'', hf⟩
  · rcases hf with hf | ⟨cl, t'', h'', hf⟩
    · exact .inl (.inr ⟨c', t', h, hf⟩)
    · exact .inr ⟨cl, t'', by rw [fold0_eq, run_bind_eq h]; exact h'', hf⟩

/-- **After the first layer**, `RunL` at one step with its claim. -/
theorem RunL.one {X : Ctx} {V : Vals} {t4 t' : Model.TState} {c' : KeccakClaim} (hR : Run4 X V t4)
    (h : (Model.verifyLayerRust X.shape 0 (V.first X)).run t4 = some (c', t')) :
    RunL X { V with cl := c' } 1 t' := by
  refine ⟨t4, hR, ?_⟩
  change (layersTo X.shape (V.first X) 1).run t4 = some (c', t')
  simp only [layersTo, Nat.sub_self, List.range'_zero, List.foldlM_cons, List.foldlM_nil]
  rw [run_bind_eq h]
  rfl

/-- **The first layer's `Err`** (for `CompleteVerdict`): the whole run fails, without a panic. -/
theorem mnone_layer0 {X : Ctx} {V : Vals} {t4 : Model.TState}
    (hc : Cont X (kBody X.shape X.inst (V.first X) V.c) (vkBodyFail X.shape (V.first X) V.c) t4)
    (h : (Model.verifyLayerRust X.shape 0 (V.first X)).run t4 = none)
    (hnf : ¬ VerifyLayer.vlFail X.shape 0 (V.first X) t4) : MNone X := by
  refine ⟨hc.1.trans (by rw [kBody_eq]; simp [StateT.run_bind, h]), fun hf => ?_⟩
  rcases hc.2.1 hf with (hf | ⟨c'', t'', h'', -⟩) | ⟨cl, t'', h'', -⟩
  · exact hnf hf
  · rw [h] at h''; cases h''
  · rw [fold0_eq] at h''; simp [StateT.run_bind, h] at h''

/-- **The call's stop is `verify_keccak`'s** (for `BoolVerdict`): no room for the layer at label 488's top, or its
panic. -/
theorem stop_layer0 {X : Ctx} (G : Geo X) {V : Vals} {t4 : Model.TState} (hq : ReqOk X)
    (hc : Cont X (kBody X.shape X.inst (V.first X) V.c) (vkBodyFail X.shape (V.first X) V.c) t4)
    (h : ¬ Room X.env.alloc (X.τ + vkS488 X.ls) (VerifyLayer.vlP X.ls (X.ls - 3)) ∨
      VerifyLayer.vlFail X.shape 0 (V.first X) t4) :
    ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) ∨ vkFail X.shape X.inst X.output X.t := by
  rcases h with h | h
  · refine .inl fun hr => h ?_
    have e : vkSL 1 X.ls = vkSL 0 X.ls + VerifyLayer.vlP X.ls (X.ls - 3) := vkSL_succ X.ls (by norm_num)
    have hl := vkSL_le 1 X.ls
    unfold Room at hr ⊢
    rw [vkPR_eq G hq] at hr
    have e0 : vkSL 0 X.ls = vkS488 X.ls := rfl
    omega
  · exact .inr (hc.2.2 (.inl (.inl h)))

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.Cont.step564' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.Cont.step564
