/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.ModelL

  **The Model's lengths that `verify_keccak`'s parts share** (review of the cuts, m3), Env-free but for the cuts'
  `Ctx` and `Vals`: the shape at `depth = 12` (one segment bit, six slot bits), the segment's and the lanes'
  challenges (one and five), `lanes` (32), the claims' shape `Sized` (true of the first claim, kept by every layer),
  an `open`'s slot and row (6 and 64), the pack's point `low` (4), the slices (64), and `multilinear_eval`'s value
  on `mu` and `low`.

  ## Main results

  * `shape_eq`, `segments_eq`, `sbits_eq`, `slotBits_eq`, `packBits_eq`
  * `samples_length`, `seg_length`, `lp_length`, `lanes_length`
  * `sized_vkFirst`, `sized_verifyLayer`, `sized_layersTo`, `RunL.sized`
  * `open_length`, `RunO.os_length`, `RunI.is_length`, `RunS.low_length`, `RunN.sl_length`, `mle_isSome`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Cut
import Rv64mc.Model.Complete.A3
import Rv64mc.Model.Complete.B6

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared

/-! ## The shape at `depth = 12` -/

/-- `depth = 12` (`VkPre`), from any cut's frame. -/
theorem Ctx.depth12 {X : Ctx} (h : Ent X) : X.regs .x13 = 12#64 := h.2.2.2.2.2.1

theorem shape_eq {X : Ctx} (h : X.regs .x13 = 12#64) : X.shape = ⟨X.ls, 12⟩ := by
  simp [Ctx.shape, shapeOf, Ctx.ls, h]

theorem segments_eq {X : Ctx} (h : X.regs .x13 = 12#64) : X.shape.segments = 2 := by
  rw [shape_eq h, Model.segments_twelve, Model.keccakSegments_eq]

theorem sbits_eq {X : Ctx} (h : X.regs .x13 = 12#64) : X.sbits = 1 := by
  rw [Ctx.sbits, segments_eq h]; decide

theorem slotBits_eq {X : Ctx} (h : X.regs .x13 = 12#64) : X.shape.slotBits = 6 := by
  rw [shape_eq h, Model.slotBits_twelve, Model.qkeccakSlotBits_eq]

theorem packBits_eq (X : Ctx) : X.shape.packBits = X.ls - 4 := rfl

/-! ## The challenges and `lanes` -/

theorem samples_length {n : Nat} {t t' : Model.TState} {xs : List E} (h : (Model.TM.samples n).run t = some (xs, t')) :
    xs.length = n :=
  Model.Returns.samples n t xs t' h

theorem seg_length {X : Ctx} {V : Vals} {t2 : Model.TState} (hd : X.regs .x13 = 12#64) (h : Run2 X V t2) :
    V.seg.length = 1 := by
  obtain ⟨_, _, h⟩ := h
  rw [samples_length h, sbits_eq hd]

theorem lp_length {X : Ctx} {V : Vals} {t3 : Model.TState} (h : Run3 X V t3) : V.lp.length = 5 := by
  obtain ⟨_, _, h⟩ := h
  exact samples_length h

theorem lanes_length {V : Vals} (h : V.lp.length = 5) : V.lanes.length = 32 := by
  rw [Vals.lanes, Model.eqKernelRust_eq _ (by omega), Model.eqKernel_length, h]; rfl

/-! ## The claims' shape -/

/-- **The first claim is `Sized`**: its point `instance[4..] ++ segment`, `mu` the kernel of four coordinates, the
1,600 weights. -/
theorem sized_vkFirst {X : Ctx} {V : Vals} (hr : ReqOk X) (hs : V.seg.length = 1) : Sized X.ls (V.first X) := by
  obtain ⟨hl, -, h4⟩ := hr
  refine ⟨?_, ?_, by simp [Vals.first, vkFirst, vkWeights]⟩
  · simp only [Vals.first, vkFirst, List.length_append, List.length_drop, hl, hs]; omega
  · simp only [Vals.first, vkFirst]
    rw [Model.eqKernelRust_eq _ (by simp), Model.eqKernel_length, List.length_take, hl,
      Nat.min_eq_left h4]
    rfl

/-- The weights `linear_transpose` returns are 1,600. -/
theorem linearTranspose_length {w w' : List E} (h : Model.linearTransposeRust w = some w') : w'.length = 1600 := by
  unfold Model.linearTransposeRust at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [List.length_map, List.length_range]
  · cases h

/-- **A layer keeps `Sized`**: its `mu` is `instance_weights` (16), its point the first `sumcheck`'s (one coordinate
per coordinate of the claim's), its weights `linear_transpose`'s (1,600); at every shape. -/
theorem sized_verifyLayer {shape : Model.KeccakShape} {ls s : Nat} {c c' : KeccakClaim} {t t' : Model.TState}
    (hc : Sized ls c) (h : (Model.verifyLayerRust shape s c).run t = some (c', t')) : Sized ls c' := by
  have hR : Model.Returns (Model.verifyLayerRust shape s c) fun c' ↦
      c'.mu.length = 16 ∧ c'.point.length = c.point.length ∧ c'.weights.length = 1600 := by
    unfold Model.verifyLayerRust
    refine Model.Returns.bindAll fun _ ↦ Model.Returns.bindAll fun _ ↦ Model.Returns.bindAll fun _ ↦
      Model.Returns.bindAll fun s ↦ Model.Returns.bind (Model.Returns.sumcheck _ _ _) fun x hx ↦ ?_
    obtain ⟨_, _⟩ := x
    refine Model.Returns.bindAll fun y ↦ ?_
    obtain ⟨_, _⟩ := y
    refine Model.Returns.bindAll fun _ ↦ Model.Returns.bindAll fun _ ↦ Model.Returns.bindAll fun _ ↦
      Model.Returns.bindAll fun _ ↦ Model.Returns.bind (Model.Returns.ofOption _) fun w hw ↦ ?_
    exact Model.Returns.pure ⟨Model.instanceWeightsRust_length s, by simpa using hx, linearTranspose_length hw⟩
  obtain ⟨h1, h2, h3⟩ := hR t c' t' h
  exact ⟨h2.trans hc.1, h1, h3⟩

/-- Every fold of layers keeps `Sized`. -/
theorem sized_foldl {shape : Model.KeccakShape} {ls : Nat} :
    ∀ (steps : List Nat) (c c' : KeccakClaim) (t t' : Model.TState), Sized ls c →
      (steps.foldlM (fun c st ↦ Model.verifyLayerRust shape st c) c).run t = some (c', t') → Sized ls c'
  | [], c, c', t, t', hc, h => by
    simp only [List.foldlM_nil, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hc
  | s :: ss, c, c', t, t', hc, h => by
    rw [List.foldlM_cons, StateT.run_bind] at h
    cases h1 : (Model.verifyLayerRust shape s c).run t with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      exact sized_foldl ss p.1 c' p.2 t' (sized_verifyLayer hc h1) h

theorem sized_layersTo {shape : Model.KeccakShape} {ls s : Nat} {first cl : KeccakClaim} {t ts : Model.TState}
    (hf : Sized ls first) (h : (layersTo shape first s).run t = some (cl, ts)) : Sized ls cl :=
  sized_foldl _ _ _ _ _ hf h

/-- **The current claim is `Sized`** after any number of layers. -/
theorem RunL.sized {X : Ctx} {V : Vals} {s : Nat} {ts : Model.TState} (hd : X.regs .x13 = 12#64)
    (h : RunL X V s ts) : Sized X.ls V.cl := by
  obtain ⟨t4, ⟨t3, ⟨t2, h2, -⟩, -⟩, hl⟩ := h
  have hs := seg_length hd h2
  obtain ⟨_, ⟨hr, -⟩, -⟩ := h2
  exact sized_layersTo (sized_vkFirst hr hs) hl

/-! ## The openings, `low`, the slices -/

/-- **An `open`'s slot and row**: `slotBits` coordinates, 64 weights. -/
theorem open_length {shape : Model.KeccakShape} {c : KeccakClaim} {first count : Nat} {v : E} {t t' : Model.TState}
    {r : List E × List E × E} (h : (Model.openRust shape c first count v).run t = some (r, t')) :
    r.1.length = shape.slotBits ∧ r.2.1.length = 64 :=
  Model.Returns.keccakOpen shape c first count v t r t' h

theorem RunO.os_length {X : Ctx} {V : Vals} {t7 : Model.TState} (hd : X.regs .x13 = 12#64) (h : RunO X V t7) :
    V.os.1.length = 6 ∧ V.os.2.1.length = 64 := by
  obtain ⟨_, _, -, h, -⟩ := h
  rw [← slotBits_eq hd]
  exact open_length h

theorem RunS.low_length {X : Ctx} {V : Vals} {t8 : Model.TState} (h : RunS X V t8) : V.low.length = 4 := by
  obtain ⟨_, -, h⟩ := h
  simpa using Model.Returns.sumcheck _ _ _ _ _ _ h

theorem RunI.is_length {X : Ctx} {V : Vals} {t9 : Model.TState} (hd : X.regs .x13 = 12#64) (h : RunI X V t9) :
    V.is.1.length = 6 ∧ V.is.2.1.length = 64 := by
  obtain ⟨_, -, h⟩ := h
  rw [← slotBits_eq hd]
  exact open_length h

theorem RunN.sl_length {X : Ctx} {V : Vals} {t10 : Model.TState} (h : RunN X V t10) : V.sl.length = 64 := by
  obtain ⟨_, -, h⟩ := h
  exact Model.Returns.nextScalars 64 _ _ _ h

/-- **`multilinear_eval(&mu, &low)` has a value** on the layers' `mu` (16) and `low` (4). -/
theorem mle_isSome {mu low : List E} (h1 : mu.length = 16) (h2 : low.length = 4) :
    (Model.multilinearEvalRust mu low).isSome := by
  simp [Model.multilinearEvalRust, h1, h2]

end Rv64mc.ProofF.Keccak.VerifyKeccak

/--
info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.RunL.sized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.RunL.sized
