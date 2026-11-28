/-
  LeanVM.Guest.Local.Run

  A function's body from the local walk of its segments between cut points, and what
  `Check.checkWins_run` concludes from it.
-/

module

public import LeanVM.Guest.Local.Walk
public import LeanVM.Guest.CheckSound

/-!
# A function's run from its local walk

The body is walked in segments, cut where the certificate's cuts start (`Cert.cutAt i`): segment
`i` is the top-level statements from cut `i`'s start to cut `i + 1`'s, the last one to the end.
Each segment has its own run predicate `R i`, whose statements' transfers may use the facts cut
`i` hands on (`Kn i`: its known cells, its conditional ones, its semantic pairs), which hold once
the statements before the cut do (`hkn`, the cut obligations). So a segment's top-level atoms
have the next cut as their deadline (`Walk.lean`), and the run's arrival there hands over to the
next segment's predicate (`hhand`). `body_of_segs` composes the segments' walks from the last
back to the first, each walked twice: once to its end with `True` (its statements then hold, so
the next cut's facts do), once with the rest of the body as continuation.

`localOk_run_of` then concludes as `Check.checkWins_run`: the body's semantics, its return and
post bounds, its frame in memory and its parameters' words, from the segments' walks with the
return words `RetW` as the walk's `kret`.
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check

@[expose] public section

/-- A body's top-level context. -/
def bodyCtx (body : List Stmt) : Ctx := ⟨sizeL body, 0, 0⟩

/-- Segment `i` of `body` cut at the starts `st`, `m` cuts: up to the next cut's start, the last
to the end. -/
def segOf (body : List Stmt) (st : ℕ → ℕ) (m i : ℕ) : List Stmt :=
  if i < m then (body.drop (st i)).take (st (i + 1) - st i) else body.drop (st i)

/-- The position segment `i`'s top-level atoms wait for: the next cut's, the body's end for the
last. -/
def segEnd (body : List Stmt) (st : ℕ → ℕ) (m i : ℕ) : ℕ :=
  if i < m then sizeL (body.take (st (i + 1))) else sizeL body

end

public section

theorem sizeL_append : ∀ (l1 l2 : List Stmt), sizeL (l1 ++ l2) = sizeL l1 + sizeL l2
  | [], l2 => by simp [sizeL]
  | s :: l1, l2 => by simp only [List.cons_append, sizeL, sizeL_append l1 l2]; omega

theorem take_split {α : Type} (l : List α) {a b : ℕ} (h : a ≤ b) :
    l.take b = l.take a ++ (l.drop a).take (b - a) := by
  rw [← List.take_add, Nat.add_sub_cancel' h]

theorem drop_split {α : Type} (l : List α) {a b : ℕ} (h : a ≤ b) :
    l.drop a = (l.drop a).take (b - a) ++ l.drop b := by
  conv_lhs => rw [← List.take_append_drop (b - a) (l.drop a)]
  rw [List.drop_drop, Nat.add_sub_cancel' h]

section Segs

variable {CR : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}

/-- **The body from its segments' walks.** -/
theorem body_of_segs {body : List Stmt} {st : ℕ → ℕ} {m : ℕ} {R : ℕ → Ctx → ℕ → List Stmt → Prop}
    {Fin : ℕ → Ctx → Prop} {Kn : ℕ → Prop}
    (hst0 : st 0 = 0) (hmono : ∀ i < m, st i ≤ st (i + 1))
    (hseg : ∀ i ≤ m, Kn i → AllOkL CR rd σ kret (R i) (Fin i) (bodyCtx body) (segEnd body st m i)
      (sizeL (body.take (st i))) (segOf body st m i))
    (hhand : ∀ i < m, Kn (i + 1) → R i (bodyCtx body) (sizeL (body.take (st (i + 1)))) [] →
      R (i + 1) (bodyCtx body) (sizeL (body.take (st (i + 1)))) (segOf body st m (i + 1)))
    (hend : R m (bodyCtx body) (sizeL body) [] → False)
    (hkn : ∀ i ≤ m, 0 < i → Stmt.HoldsList CR rd σ (body.take (st i)) True (fun _ ↦ True) → Kn i)
    (hkn0 : Kn 0) (hstart : R 0 (bodyCtx body) 0 (segOf body st m 0)) :
    Stmt.HoldsList CR rd σ body False kret := by
  have claim : ∀ d i, i + d = m → Kn i → R i (bodyCtx body) (sizeL (body.take (st i))) (segOf body st m i) →
      Stmt.HoldsList CR rd σ (body.take (st i)) True (fun _ ↦ True) →
      Stmt.HoldsList CR rd σ (body.drop (st i)) False kret := by
    intro d
    induction d with
    | zero =>
      intro i hi hK hR _
      rw [Nat.add_zero] at hi
      subst hi
      have hs : segOf body st i i = body.drop (st i) := by simp [segOf]
      have he : segEnd body st i i = sizeL body := by simp [segEnd]
      have hA := hseg i le_rfl hK
      rw [hs, he] at hA
      rw [hs] at hR
      have hsz : sizeL (body.take (st i)) + sizeL (body.drop (st i)) = sizeL body := by
        rw [← sizeL_append, List.take_append_drop]
      exact (walkL _ _ _ _ hsz hA False hR hend).1
    | succ d ih =>
      intro i hi hK hR hpre
      have him : i < m := by omega
      have hle := hmono i him
      have hs : segOf body st m i = (body.drop (st i)).take (st (i + 1) - st i) := by simp [segOf, him]
      have he : segEnd body st m i = sizeL (body.take (st (i + 1))) := by simp [segEnd, him]
      have hA := hseg i him.le hK
      rw [hs, he] at hA
      rw [hs] at hR
      have htake := take_split body hle
      have hsz : sizeL (body.take (st i)) + sizeL ((body.drop (st i)).take (st (i + 1) - st i)) =
          sizeL (body.take (st (i + 1))) := by rw [← sizeL_append, ← htake]
      -- the segment walked to its end: its statements hold, so the next cut's facts do
      have h1 := (walkL _ _ _ _ hsz hA True hR fun _ ↦ trivial).1
      have hpre' : Stmt.HoldsList CR rd σ (body.take (st (i + 1))) True (fun _ ↦ True) := by
        rw [htake, holdsList_append]
        exact holdsList_mono (fun _ _ _ h ↦ h) _ (fun _ ↦ holdsList_mono (fun _ _ _ h ↦ h) _ id
          (fun _ _ ↦ trivial) h1) (fun _ h ↦ h) hpre
      have hK' := hkn (i + 1) (by omega) (Nat.succ_pos _) hpre'
      -- the segment walked again, the rest of the body its continuation
      have h2 := (walkL _ _ _ _ hsz hA (Stmt.HoldsList CR rd σ (body.drop (st (i + 1))) False kret)
        hR fun hE ↦ ih (i + 1) (by omega) hK' (hhand i him hK' hE) hpre').1
      rw [drop_split body hle, holdsList_append]
      exact h2
  have := claim m 0 (by omega) hkn0 (by rw [hst0]; exact hstart) (by rw [hst0]; trivial)
  rwa [hst0, List.drop_zero] at this

end Segs

section Fn

variable {κ : ℕ} {L : MemoryImage κ} {G : Glob} {f : CompiledFunction} {cf : Fn} {C : Cert}
  {cert : String → Cert} {A : String → K → List E → List E → Prop} {Prog : Program}

/-- The words a function returns and what its return does: the frame's return words, back to the
caller with fewer than `k` steps left (but `main`), its post bounds after (`Check.RetWords`). -/
@[expose] def RetW (L : MemoryImage κ) (fp : K) (C : Cert) (nargs : ℕ) (main : Bool) (k : ℕ) (rs : List E) : Prop :=
  rs = frameWords L fp (2 + nargs) C.nret ∧
    (main = false → ∃ k' < k, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L k' r) ∧
    BndHolds L fp C.post

/-- **A function's run, from its body's semantics with the return words `RetW`**:
`Check.checkWins_run`'s conclusion, given the parameters' cells and whether the frame is `main`'s. -/
theorem run_of_body {main : Bool} (hfind : Prog.find? cf.name = some cf) (hκ : κ ≤ 32) {fp : K}
    (hfp : C.facts.fpOne = true → fp = 1) {k : ℕ} (hcert : cert cf.name = C)
    (hmain : main = C.facts.fpOne)
    (hparams : ∀ m (hm : m < cf.params.length), C.locs.getD cf.params[m].idx 0 = 2 + m)
    (hall : Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp C) cf.body False
      (RetW L fp C cf.params.length main k)) :
    BodyHoldsAt Prog L cert A cf.name fp (frameWords L fp 2 cf.params.length)
        (frameWords L fp (2 + cf.params.length) C.nret) ∧ BndHolds L fp C.post ∧
      (main = false → ∃ k' < k, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L k' r) ∧
      InMem κ fp ∧ cf.params.map (valG L fp C) = frameWords L fp 2 cf.params.length ∧
      Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp C) cf.body False
        (fun rs ↦ rs = frameWords L fp (2 + cf.params.length) C.nret) := by
  obtain ⟨rs, hw, hback, hpost⟩ := (holdsList_reach cf.body hall).resolve_left id
  have hpar : cf.params.map (valG L fp C) = frameWords L fp 2 cf.params.length := by
    apply List.ext_getElem (by simp [frameWords])
    intro m h1 h2
    simp only [List.getElem_map, frameWords, List.getElem_range, valG]
    rw [hparams m (by simpa using h1)]
  have hbody : Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp C) cf.body False
      (fun rs ↦ rs = frameWords L fp (2 + cf.params.length) C.nret) :=
    holdsList_mono (fun _ _ _ h ↦ h) cf.body id (fun rs h ↦ h.1) hall
  have hA : InMem κ fp := by
    cases main with
    | true =>
      have h1 : fp = 1 := hfp hmain.symm
      exact ⟨0, Nat.two_pow_pos _, by rw [h1]; simp [addressOfIndex]⟩
    | false =>
      obtain ⟨-, -, r, hr, -⟩ := hback rfl
      unfold retRegs at hr
      obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨i, hi, -⟩ := (Core.read_some_iff (by omega) L _ d).mp hd
      exact ⟨i, i.isLt, by simpa [addressOfIndex] using hi⟩
  have hval : frameVal L cert cf.name fp = valG L fp C := by rw [frameVal, hcert]
  exact ⟨⟨cf, hfind, hval ▸ hpar, hval ▸ hbody⟩, hpost, fun hm ↦ hback hm, hA, hpar, hbody⟩

/-- **A function's run from the local walk of its segments**: `Check.checkWins_run`'s conclusion,
the segments' run predicates `R i` given, their statements' transfers holding once their cut's
facts do (`hseg`), the run's arrival at a cut handing over to the next segment (`hhand`), never
falling off the body's end (`hend`), and starting at its entry (`hstart`). -/
theorem localOk_run_of {main : Bool} (hfind : Prog.find? cf.name = some cf) (hκ : κ ≤ 32) {fp : K}
    (hfp : C.facts.fpOne = true → fp = 1) {k : ℕ} (hcert : cert cf.name = C)
    (hsem : SemHolds G L fp C.sem)
    (hknown : ∀ i ≤ C.cuts.length, 0 < i → Stmt.HoldsList (RL Prog L cert A) L.read
      (valG L fp C) (cf.body.take (C.cutAt i).start) True (fun _ ↦ True) →
        MemKnown L fp (C.cutAt i).known ∧ MemIf L fp (C.cutAt i).knownIf ∧ SemHolds G L fp (C.cutAt i).sems)
    (hmain : main = C.facts.fpOne)
    (hparams : ∀ m (hm : m < cf.params.length), C.locs.getD cf.params[m].idx 0 = 2 + m)
    (hmono : ∀ i < C.cuts.length, (C.cutAt i).start ≤ (C.cutAt (i + 1)).start)
    {R : ℕ → Ctx → ℕ → List Stmt → Prop} {Fin : ℕ → Ctx → Prop}
    (hseg : ∀ i ≤ C.cuts.length, (MemKnown L fp (C.cutAt i).known ∧ MemIf L fp (C.cutAt i).knownIf ∧
        SemHolds G L fp (C.cutAt i).sems) →
      AllOkL (RL Prog L cert A) L.read (valG L fp C) (RetW L fp C cf.params.length main k) (R i) (Fin i)
        (bodyCtx cf.body) (segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i)
        (sizeL (cf.body.take (C.cutAt i).start)) (segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i))
    (hhand : ∀ i < C.cuts.length, (MemKnown L fp (C.cutAt (i + 1)).known ∧
        MemIf L fp (C.cutAt (i + 1)).knownIf ∧ SemHolds G L fp (C.cutAt (i + 1)).sems) →
      R i (bodyCtx cf.body) (sizeL (cf.body.take (C.cutAt (i + 1)).start)) [] →
        R (i + 1) (bodyCtx cf.body) (sizeL (cf.body.take (C.cutAt (i + 1)).start))
          (segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length (i + 1)))
    (hend : R C.cuts.length (bodyCtx cf.body) (sizeL cf.body) [] → False)
    (hstart : R 0 (bodyCtx cf.body) 0 (segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length 0)) :
    BodyHoldsAt Prog L cert A cf.name fp (frameWords L fp 2 cf.params.length)
        (frameWords L fp (2 + cf.params.length) C.nret) ∧ BndHolds L fp C.post ∧
      (main = false → ∃ k' < k, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L k' r) ∧
      InMem κ fp ∧ cf.params.map (valG L fp C) = frameWords L fp 2 cf.params.length ∧
      Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp C) cf.body False
        (fun rs ↦ rs = frameWords L fp (2 + cf.params.length) C.nret) := by
  refine run_of_body hfind hκ hfp hcert hmain hparams ?_
  refine body_of_segs (st := fun i ↦ (C.cutAt i).start) (m := C.cuts.length)
    (Kn := fun i ↦ MemKnown L fp (C.cutAt i).known ∧ MemIf L fp (C.cutAt i).knownIf ∧
      SemHolds G L fp (C.cutAt i).sems) rfl hmono hseg hhand hend hknown ?_ hstart
  exact ⟨fun _ h ↦ by simp [Cert.cutAt] at h, fun _ h ↦ by simp [Cert.cutAt] at h, hsem⟩

end Fn

end

end LeanVM.Guest.Local
