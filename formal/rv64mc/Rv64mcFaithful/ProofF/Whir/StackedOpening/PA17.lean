import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA18
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA6
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA5
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Basic

/-!
# A17: the final `sumcheck`, the point and closure 1 (labels 1804 to 1898)

`a17_proof` proves `A17Goal`.
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## The Model: `sumcheck` keeps `checked` -/

/-- A step that keeps the transcript's `checked`. -/
def KC {α : Type} (m : Model.TM α) : Prop := ∀ t a t', m.run t = some (a, t') → t'.checked = t.checked

theorem KC.bind {α β : Type} {m : Model.TM α} {f : α → Model.TM β} (hm : KC m) (hf : ∀ a, KC (f a)) :
    KC (m >>= f) := by
  intro t b t' h
  rw [StateT.run_bind] at h
  rcases hr : m.run t with _ | ⟨a, t1⟩ <;> rw [hr] at h
  · cases h
  · exact (hf a t1 b t' h).trans (hm t a t1 hr)

theorem KC.pure {α : Type} (a : α) : KC (Pure.pure a : Model.TM α) := by
  intro t b t' h
  simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]

theorem kc_nextScalar : KC Model.TM.nextScalar := by
  intro t a t' h
  simp only [Model.TM.nextScalar, StateT.run] at h
  split at h
  · rcases hs : t.sponge.observe _ with _ | s <;> rw [hs] at h
    · cases h
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
  · cases h

theorem kc_sample : KC Model.TM.sample := by
  intro t a t' h
  simp only [Model.TM.sample, StateT.run, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]

theorem kc_grindCheck (bits : Nat) : KC (Model.TM.grindCheck bits) := by
  intro t a t' h
  simp only [Model.TM.grindCheck, StateT.run] at h
  split_ifs at h with h0
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]
  · split at h
    · split at h
      · split_ifs at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]
      · cases h
    · cases h

theorem kc_nextScalars : ∀ n, KC (Model.TM.nextScalars n)
  | 0 => KC.pure _
  | n + 1 => KC.bind kc_nextScalar fun _ => KC.bind (kc_nextScalars n) fun _ => KC.pure _

theorem kc_roundPoly (count : Nat) (claim : E) : ∀ e, KC (Model.TM.sumcheckRoundPoly count claim e)
  | none => KC.bind kc_nextScalar fun _ => KC.bind (kc_nextScalars _) fun _ =>
      KC.bind (kc_grindCheck _) fun _ => KC.pure _
  | some _ => KC.bind (kc_nextScalars _) fun _ => KC.bind (kc_grindCheck _) fun _ => KC.pure _

theorem kc_sumcheck (count : Nat) : ∀ (es : List (Option E)) (acc : List E × E),
    KC (es.foldlM (Model.TM.sumcheckRound count) acc)
  | [], acc => KC.pure acc
  | e :: es, acc => by
    rw [List.foldlM_cons]
    exact KC.bind (KC.bind (kc_roundPoly count acc.2 e) fun _ => KC.bind kc_sample fun _ => KC.pure _)
      fun acc' => kc_sumcheck count es acc'

theorem sc_checked {c c' : E} {n : Nat} {eqs : List (Option E)} {tail : List E} {t t2 : Model.TState}
    (h : (Model.TM.sumcheck c n eqs).run t = some ((tail, c'), t2)) : t2.checked = t.checked :=
  kc_sumcheck n eqs ([], c) t _ t2 h

/-! ## The Model's rest after `sumcheck` -/

section Model

variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {s : Model.WhirLocals} {al : List E} {F : FReads}
  {c c' : E} {t' t2 : Model.TState} {tail : List E}

/-- `sumcheck`'s run at C14. -/
abbrev scRun (X : Ctx) (al : List E) (c : E) (t : Model.TState) : Option ((List E × E) × Model.TState) :=
  (Model.TM.sumcheck c 3 (List.replicate (X.logN - al.length) none)).run t

theorem afterSumcheck_run {basis : List E → Option E} {g : List Model.GluedClaimRust} {mu : Nat} {fo : List E}
    {t : Model.TState} : (afterSumcheck cfg basis g al mu fo tail c').run t =
      if t.checked then (terminalRest cfg basis g al mu fo tail c').run t else some ((), t) := by
  simp only [afterSumcheck, StateT.run_bind]
  rw [show Model.TM.checked.run t = some (t.checked, t) from rfl]
  cases t.checked <;> rfl

theorem rest_sc (hR : Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t')
    (hsc : scRun X al c t' = some ((tail, c'), t2)) :
    X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded tail c').run t2 := by
  unfold Rest at hR
  rw [hR]
  simp only [afterChecks, StateT.run_bind]
  rw [show (Model.TM.sumcheck c 3 (List.replicate (X.logN - al.length) none)).run t' = _ from hsc]
  rfl

theorem prest_sc (hP : PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t')
    (hsc : scRun X al c t' = some ((tail, c'), t2)) :
    vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2 := by
  unfold PRest afterChecksFail Then at hP
  rw [hP]
  constructor
  · rintro (hf | ⟨a, t'', h1, h2⟩)
    · have := sumcheckFail_none _ _ _ hf
      rw [show (List.foldlM (Model.TM.sumcheckRound 3) ([], c) (List.replicate (X.logN - al.length) none)).run t' =
        scRun X al c t' from rfl, hsc] at this
      cases this
    · cases h1.symm.trans hsc
      exact h2
  · exact fun h => .inr ⟨_, _, hsc, h⟩

theorem run_none_sc (hR : Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t')
    (hsc : scRun X al c t' = none) : X.run = none := by
  unfold Rest at hR
  rw [hR]
  simp only [afterChecks, StateT.run_bind]
  rw [show (Model.TM.sumcheck c 3 (List.replicate (X.logN - al.length) none)).run t' = _ from hsc]
  rfl

theorem nofail_sc (hP : PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t')
    (hsc : scRun X al c t' = none)
    (hnf : ¬ sumcheckFail 3 (List.replicate (X.logN - al.length) none) ([], c) t') :
    ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest afterChecksFail Then at hP
  rw [hP]
  rintro (hf | ⟨a, t'', h1, -⟩)
  · exact hnf hf
  · cases h1.symm.trans hsc

theorem run_unchecked (h : X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded
    tail c').run t2) (hc : t2.checked = false) : X.run = some ((), t2) := by
  rw [h, afterSumcheck_run, hc]
  rfl

/-- The point closure 1 is called at: the point rotated by the first level's folds. -/
abbrev rot (cfg : Model.WhirConfigRust) (pt : List E) : List E :=
  pt.drop (cfg.folds.getD 0 0) ++ pt.take (cfg.folds.getD 0 0)

theorem rest_c15 {w0 : E}
    (h : X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded tail c').run t2)
    (hc : t2.checked = true) (hb : basisRust X.cs sc (rot cfg (al ++ tail)) = some w0) :
    Rest X (do
      let weight ← Model.TM.ofOption (s.glued.foldlM (fun weight g => do
        let value ← g.weight.evaluate ((al ++ tail).drop g.foldStart)
        pure (weight + g.scalar * value)) w0)
      residualRest (X.logN - al.length) F.folded tail c' weight) t2 := by
  unfold Rest
  rw [h, afterSumcheck_run, hc]
  simp only [↓reduceIte, terminalRest, Model.terminalWeightRust]
  rw [show basisRust X.cs sc (List.drop (cfg.folds.getD 0 0) (al ++ tail) ++
    List.take (cfg.folds.getD 0 0) (al ++ tail)) = some w0 from hb]
  rfl

theorem prest_c15 {w0 : E}
    (h : vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2)
    (hc : t2.checked = true) (hb : basisRust X.cs sc (rot cfg (al ++ tail)) = some w0) :
    PRest X (fun _ => gluedSumFail (al ++ tail) s.glued) t2 := by
  unfold PRest
  rw [h]
  simp only [afterSumcheckFail, terminalFail, hc, true_and]
  rw [show basisRust X.cs sc (List.drop (cfg.folds.getD 0 0) (al ++ tail) ++
    List.take (cfg.folds.getD 0 0) (al ++ tail)) = some w0 from hb]

theorem fail_c1
    (h : vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2)
    (hc : t2.checked = true) (hb : basisRust X.cs sc (rot cfg (al ++ tail)) = none) :
    vsoFail X.t X.d X.cs X.regs := by
  rw [h]
  simp only [afterSumcheckFail, terminalFail, hc, true_and]
  rw [show basisRust X.cs sc (List.drop (cfg.folds.getD 0 0) (al ++ tail) ++
    List.take (cfg.folds.getD 0 0) (al ++ tail)) = none from hb]
  trivial

theorem fail_sc (hP : PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t')
    (hf : sumcheckFail 3 (List.replicate (X.logN - al.length) none) ([], c) t') : vsoFail X.t X.d X.cs X.regs := by
  unfold PRest afterChecksFail Then at hP
  exact hP.2 (.inl hf)

end Model

/-! ## The final level's state between C14 and C15 -/

/-- **What A17's interior keeps** (C14's `FN` with its allocator named and the blocks `ex` the part allocated):
`VFr`, the level's locals, the rounds, the subspace, `folded`, the queries (capacity `x27`, pointer `x26`), the words'
buffer (capacity `0x1e8`, pointer `x20`) where owned, `2^μ` in `0x1e0`, `RpAt`, `JAt`, `LvlAt`. -/
def K17 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (wo : Bool) (ex : List Hole) (δ : Nat)
    (g : LHeap) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bRd bSub bFo bQ bWd qc bV bS bR bF bA bG, VFr X cfg sc r M bV bS bR bF ∧
    LcAt X M ℓ al s.glued s.currentRoot bA bG ∧ AllocAt X.env.alloc M g lv ∧
    lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else [])) ++ ex ++
      X.live) ∧
    (∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else [])) ++ ex,
      b ∉ X.live) ∧
    g.list.hi ≤ X.τ + (δ + grownP al.length s.glued.length) ∧
    RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M F.folded bFo ∧
    r .x27 = BitVec.ofNat 64 qc ∧ BodyAtH 8 WEl M qc (r .x26) F.queries bQ ∧
    (wo = false ∨ ∃ cap, M.getMem (X.at_ 0x1e8) = BitVec.ofNat 64 cap ∧ 2 ^ 4 * cap < 2 ^ 64 ∧
      BufH (r .x20) (2 ^ 4 * cap) bWd) ∧
    M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al none (X.logN - al.length)

/-- The facts of the final level that no step changes. -/
def P17 (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) : Prop :=
  LvOk X cfg ℓ ∧ (∀ g ∈ s.glued, GluedFits X cfg ℓ al g) ∧
    Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ = cfg.folds.length - 1 ∧
    rs.length = foldOf cfg ℓ ∧ F.folded.length = 2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ ∧
    al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧
    F.queries.length = cfg.queries.getD ℓ 0

/-- The frame slots `K17` reads. -/
def k17Slots : List Nat :=
  lvSlots ++ [0x290, 0x298, 0x2a0, 0x220, 0x228, 0x230, 0x238, 0x240, 0x248, 0x128, 0x1e8, 0x1e0, 0x178, 0x130,
    0x138, 0x40, 0x170, 0x160]

theorem k17_keep {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {ex ex' : List Hole}
    {δ δ' : Nat} {g g' gk : LHeap} {lv lv' lk : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hK : K17 X cfg sc ℓ s al rs sub F wo ex δ g lv r M) (hgk : GhostOk X.env.alloc gk lk)
    (hlk : ∀ b ∈ lv, b ∉ ex → b ∈ lk)
    (hk : FrameW (fun a => StepW X.env lk (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (hsl : ∀ o ∈ k17Slots, M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hA : AllocAt X.env.alloc M' g' lv')
    (hperm : ∀ L, lv.Perm (L ++ ex ++ X.live) → lv'.Perm (L ++ ex' ++ X.live))
    (hnl : ∀ b ∈ ex', b ∉ X.live) (hhi : g'.list.hi ≤ X.τ + (δ' + grownP al.length s.glued.length))
    (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e20 : wo = true → r' .x20 = r .x20) (e24 : r' .x24 = r .x24)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (hc : M'.code = M.code) :
    K17 X cfg sc ℓ s al rs sub F wo ex' δ' g' lv' r' M' := by
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, hpm, hfr, -, hRd, hSb, ⟨hFo, hx8⟩,
    r27, hQ, hW, w1e0, hRp, ⟨j1, j2, j3⟩, ⟨l1, -, l3, l4⟩⟩ := hK
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hnd := hpm.nodup_iff.1 (canon_nodup hAt.1.2.2.1)
  have hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else [])) ++
      ex ++ X.live, b ∉ ex → b ∈ lk := fun b hb hbe => hlk b (hpm.symm.subset hb) hbe
  have hcx : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else [])),
      b ∉ ex := fun b hb hbe => (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 b hb b hbe rfl
  have hlx : ∀ b ∈ X.live, b ∉ ex := fun b hb hbe =>
    (List.nodup_append.1 hnd).2.2 b (List.mem_append_right _ hbe) b hb rfl
  have hlv : ∀ b ∈ X.live, b ∈ lk := fun b hb => hsub b (List.mem_append_right _ hb) (hlx b hb)
  have mC : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else [])) := fun b hb => List.mem_append_left _ hb
  have mD : ∀ b ∈ bRd ++ bSub ++ bFo ++ bQ, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else [])) :=
    fun b hb => List.mem_append_right _ (List.mem_append_left _ hb)
  have ag : ∀ b ∈ bRd ++ bSub ++ bFo ++ bQ, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := fun b hb =>
    own_agreeT hgk hlo' hlv hP.2.2.1 hk (hsub b (List.mem_append_left _ (List.mem_append_left _ (mD b hb)))
      (hcx b (mD b hb))) (hfr b (List.mem_append_left _ (mD b hb)))
  have sl : ∀ o, o ∈ k17Slots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  obtain ⟨hV', hLc'⟩ := lvParts_keepT hlo hP hgk (fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact hsub b (List.mem_append_left _ (List.mem_append_left _ (mC b hb))) (hcx b (mC b hb))
      · exact hlv b hb) (fun b hb => hfr b (List.mem_append_left _ (mC b hb)))
    hV hLc hk (fun o ho => hsl o (List.mem_append_left _ ho)) h2 hc
  have agS : ∀ b ∈ bSub, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := fun b hb => ag b (by simp [hb])
  obtain ⟨bs1, bs2, hk1, hk2, rfl⟩ := hSb
  refine ⟨bRd, bs1 ++ bs2, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV', hLc', hA, ?_, ?_, hhi,
    RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide)) (fun b hb => ag b (by simp [hb])),
    ⟨bs1, bs2, ?_, ?_, rfl⟩, ⟨?_, e8.trans hx8⟩, e27.trans r27, ?_, ?_, (sl _ (by decide)).trans w1e0, ?_, ?_,
    ⟨(sl _ (by decide)).trans l1, trivial, (sl _ (by decide)).trans l3, (sl _ (by decide)).trans l4⟩⟩
  · exact hperm _ (by simpa only [List.append_assoc] using hpm)
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hfr b (List.mem_append_left _ hb)
    · exact hnl b hb
  · refine KVecAtH.agree hk1 ?_ ?_ ?_ fun b hb => agS b (by simp [hb]) <;>
      simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
        X.at_add] <;> exact sl _ (by decide)
  · refine KVecAtH.agree hk2 ?_ ?_ ?_ fun b hb => agS b (by simp [hb]) <;>
      simp only [GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
        X.at_add] <;> exact sl _ (by decide)
  · rw [sl _ (by decide), e24]
    refine BodyAtH.agree hFo (by decide) (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ?_
    simp only [EEl, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he h1 h2 ⊢
    exact ⟨(agree_word h2 (k := 0) (by omega) (by omega) (by omega)).trans he.1,
      (agree_word h2 (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩
  · rw [e26]
    refine BodyAtH.agree hQ (by decide) (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ?_
    simp only [WEl] at he ⊢
    have := agree_word h2 (k := 0) (by omega) (by omega) (by omega)
    simp only [BitVec.add_zero] at this
    exact this.trans he
  · cases wo
    · exact .inl rfl
    · rcases hW with hW | ⟨cap, hc1, hc2, hc3⟩
      · exact .inl hW
      · exact .inr ⟨cap, (sl _ (by decide)).trans hc1, hc2, by rw [e20 rfl]; exact hc3⟩
  · unfold RpAt; rw [sl 0x178 (by decide), sl 0x298 (by decide)]; exact hRp
  · exact ⟨by rw [sl 0x130 (by decide), sl 0x240 (by decide)]; exact j1,
      by rw [sl 0x138 (by decide), sl 0x238 (by decide)]; exact j2,
      by rw [sl 0x40 (by decide), sl 0x138 (by decide)]; exact j3⟩

/-- **C14's `FN` as `K17`**, with nothing allocated yet. -/
theorem k17_of_fn {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {δ : Nat}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState}
    (h : FN X cfg sc ℓ s c al rs sub F wo (some .x20) δ t' r M) :
    (∃ g lv, K17 X cfg sc ℓ s al rs sub F wo [] δ g lv r M) ∧ P17 X cfg ℓ s al rs sub F ∧ Tr X M t' ∧
      ESl X M 0x1d0 0x1c8 c := by
  obtain ⟨hsub, hℓ, ⟨bRd, bSub, bFo, bQ, bWd, ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hV, hLc,
    ⟨g, lv, hAt, hpm, hfr, hhi⟩, hTr⟩, hRd, hSb, hFo, ⟨qc, r27, hQ⟩, hW⟩, hrs, hfl, -, hESl, w1e0, hRp, hJ,
    ⟨l1, -, l3, l4⟩, hal, hgl, hql, -, -⟩ := h
  refine ⟨⟨g, lv, bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, by simpa using hpm,
    by simpa using hfr, by simpa using hhi, hRd, hSb, hFo, r27, hQ, ?_, w1e0, hRp, hJ, ⟨l1, trivial, l3, l4⟩⟩,
    ⟨hOk, hGF, hsub, hℓ, hrs, hfl, hal, hgl, hql⟩, hTr, hESl⟩
  rcases hW with hW | ⟨cap, hc, -, -, hend, hbuf, -⟩
  · exact .inl hW
  · simp only [GenF.Layouts.SliceE.byteSize] at hend hbuf
    exact .inr ⟨cap, hc, by omega, hbuf⟩

/-- **A17's budget is within `vsoP`**: C14's, then every call's peak up to closure 1's, and the growth so far. -/
theorem a17_budget {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {s : Model.WhirLocals} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {δ : Nat} (hP7 : P17 X cfg ℓ s al rs sub F)
    (hδ : δ ≤ c15P X cfg ℓ al) :
    δ + grownP al.length s.glued.length ≤ vsoP X.logN X.rate X.cs := by
  obtain ⟨hOk, -, -, hℓ, -, -, hal, hgl, -⟩ := hP7
  have hb := a18_budget (na := al.length) (ng := s.glued.length) hOk hℓ hal
    (by rw [hal]; have := aBefore_le_sum cfg (ℓ + 1); rw [aBefore_succ hOk.2.2.2] at this; omega) (by omega)
  omega

/-- **C15's `Term` from `K17`**, checked, the point and `tail` the blocks allocated, the queries' pointer stored. -/
theorem term_of_k17 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {tail : List E} {c' : E}
    {δ tc : Nat} {t' : Model.TState} {g : LHeap} {lv bPt bTl : List Hole} {r : Reg → Word} {M : MachineState}
    (hK : K17 X cfg sc ℓ s al rs sub F false (bPt ++ bTl) δ g lv r M) (hP7 : P17 X cfg ℓ s al rs sub F)
    (hTr : Tr X M t') (hc : t'.checked = true) (hPt : EVecAtH M (X.at_ 0x2a8) ((al ++ tail).map Model.limbs) bPt)
    (r22 : r .x22 = BitVec.ofNat 64 tc)
    (hTl : BodyAtH GenF.Layouts.E.byteSize EEl M tc (M.getMem (X.at_ 0xc8)) tail bTl)
    (w1d0 : M.getMem (X.at_ 0x1d0) = r .x26) (r9 : r .x9 = M.getMem (X.at_ 0x2b0))
    (r18 : r .x18 = BitVec.ofNat 64 (al ++ tail).length) (w68 : M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length)
    (htl : tail.length = X.logN - al.length) (hE : ESl X M 0x1c8 0x1d8 c') (w1b8 : M.getMem (X.at_ 0x1b8) = 1#64) :
    Term X cfg sc ℓ s al rs sub F tail c' δ t' r M := by
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, hpm, hfr, hhi, hRd, hSb, hFo, r27, hQ,
    -, w1e0, hRp, hJ, ⟨-, -, l3, -⟩⟩ := hK
  obtain ⟨hOk, hGF, hsub, hℓ, -, hfl, hal, hgl, -⟩ := hP7
  refine ⟨hc, hsub, hℓ, ⟨bRd, bSub, bFo, bQ, bPt, bTl, qc, tc, ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hV, hLc,
    ⟨g, lv, hAt, ?_, ?_, by simpa using hhi⟩, hTr⟩, hRd, hSb, hFo, r27, by rw [w1d0]; exact hQ, hPt, r22, hTl⟩,
    r9, r18, w68, hfl, htl, hE, w1b8, w1e0, l3, hRp, hJ, hal, hgl⟩
  · simpa only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc] using hpm
  · intro b hb
    exact hfr b (by simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hb ⊢; tauto)

end Rv64mc.ProofF.Whir.StackedOpening
