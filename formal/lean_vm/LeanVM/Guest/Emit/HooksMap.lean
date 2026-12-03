/-
  LeanVM.Guest.Emit.HooksMap

  A companion that carries another: its walk projects to the other's.
-/

module

public import LeanVM.Guest.Emit.EmitKH

/-!
# A companion's projection

A companion `C₂` may carry another, `C₁`, as a projection `π : C₂ → C₁` its hooks commute with
(`Hooks.Hom`): then the walk on `C₂`, projected, is the walk on `C₁` (`walkLH_map`). A check that
the kernel decides on `C₁` alone is so read by a proof that walks a richer companion beside it; and
two companions decided in one walk (`Hooks.prod`) each read back their own (`Hooks.hom_fst`,
`Hooks.hom_snd`).
-/

namespace LeanVM.Guest.Emit

@[expose] public section

variable {C₁ C₂ : Type}

/-- **The hooks of `C₂` carry those of `C₁`** through `π`. -/
structure Hooks.Hom (H₁ : Hooks C₁) (H₂ : Hooks C₂) (π : C₂ → C₁) : Prop where
  stmt : ∀ t st st' c, π (H₂.stmt t st st' c) = H₁.stmt t st st' (π c)
  iteIn : ∀ cv st st2 c, π (H₂.iteIn cv st st2 c) = H₁.iteIn cv st st2 (π c)
  iteElse : ∀ sA sA' c2 cA, π (H₂.iteElse sA sA' c2 cA) = H₁.iteElse sA sA' (π c2) (π cA)
  iteEnd1 : ∀ sA c2 cA, π (H₂.iteEnd1 sA c2 cA) = H₁.iteEnd1 sA (π c2) (π cA)
  iteEnd : ∀ sA sA' c2 cA cB, π (H₂.iteEnd sA sA' c2 cA cB) = H₁.iteEnd sA sA' (π c2) (π cA) (π cB)
  matchIn : ∀ x st st2 c, π (H₂.matchIn x st st2 c) = H₁.matchIn x st st2 (π c)
  armIn : ∀ c0 r, π (H₂.armIn c0 r) = H₁.armIn (π c0) (π r)
  armOut : ∀ sA sJ c0 r a, π (H₂.armOut sA sJ c0 r a) = H₁.armOut sA sJ (π c0) (π r) (π a)
  matchOut : ∀ c r, π (H₂.matchOut c r) = H₁.matchOut (π c) (π r)
  nil : ∀ st c, π (H₂.nil st c) = H₁.nil st (π c)
  force : ∀ c, π (H₂.force c) = H₁.force (π c)

/-- **Two companions side by side.** -/
def Hooks.prod {C₁ C₂ : Type} (H₁ : Hooks C₁) (H₂ : Hooks C₂) : Hooks (C₁ × C₂) where
  stmt t st st' c := (H₁.stmt t st st' c.1, H₂.stmt t st st' c.2)
  iteIn cv st st2 c := (H₁.iteIn cv st st2 c.1, H₂.iteIn cv st st2 c.2)
  iteElse sA sA' c2 cA := (H₁.iteElse sA sA' c2.1 cA.1, H₂.iteElse sA sA' c2.2 cA.2)
  iteEnd1 sA c2 cA := (H₁.iteEnd1 sA c2.1 cA.1, H₂.iteEnd1 sA c2.2 cA.2)
  iteEnd sA sA' c2 cA cB := (H₁.iteEnd sA sA' c2.1 cA.1 cB.1, H₂.iteEnd sA sA' c2.2 cA.2 cB.2)
  matchIn x st st2 c := (H₁.matchIn x st st2 c.1, H₂.matchIn x st st2 c.2)
  armIn c0 r := (H₁.armIn c0.1 r.1, H₂.armIn c0.2 r.2)
  armOut sA sJ c0 r a := (H₁.armOut sA sJ c0.1 r.1 a.1, H₂.armOut sA sJ c0.2 r.2 a.2)
  matchOut c r := (H₁.matchOut c.1 r.1, H₂.matchOut c.2 r.2)
  nil st c := (H₁.nil st c.1, H₂.nil st c.2)
  force c := (H₁.force c.1, H₂.force c.2)

theorem Hooks.hom_fst {C₁ C₂ : Type} (H₁ : Hooks C₁) (H₂ : Hooks C₂) : Hooks.Hom H₁ (H₁.prod H₂) Prod.fst :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem Hooks.hom_snd {C₁ C₂ : Type} (H₁ : Hooks C₁) (H₂ : Hooks C₂) : Hooks.Hom H₂ (H₁.prod H₂) Prod.snd :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Hooks that read their companions through `π`**: each hook's result, under `π`, is the same from the
companions' images under `π`. -/
structure Hooks.Resp (H : Hooks C₁) (π : C₁ → C₁) : Prop where
  stmt : ∀ t st st' c, π (H.stmt t st st' (π c)) = π (H.stmt t st st' c)
  iteIn : ∀ cv st st2 c, π (H.iteIn cv st st2 (π c)) = π (H.iteIn cv st st2 c)
  iteElse : ∀ sA sA' c2 cA, π (H.iteElse sA sA' (π c2) (π cA)) = π (H.iteElse sA sA' c2 cA)
  iteEnd1 : ∀ sA c2 cA, π (H.iteEnd1 sA (π c2) (π cA)) = π (H.iteEnd1 sA c2 cA)
  iteEnd : ∀ sA sA' c2 cA cB, π (H.iteEnd sA sA' (π c2) (π cA) (π cB)) = π (H.iteEnd sA sA' c2 cA cB)
  matchIn : ∀ x st st2 c, π (H.matchIn x st st2 (π c)) = π (H.matchIn x st st2 c)
  armIn : ∀ c0 r, π (H.armIn (π c0) (π r)) = π (H.armIn c0 r)
  armOut : ∀ sA sJ c0 r a, π (H.armOut sA sJ (π c0) (π r) (π a)) = π (H.armOut sA sJ c0 r a)
  matchOut : ∀ c r, π (H.matchOut (π c) (π r)) = π (H.matchOut c r)
  nil : ∀ st c, π (H.nil st (π c)) = π (H.nil st c)
  force : ∀ c, π (H.force (π c)) = π (H.force c)

/-- **The hooks, then `π`.** -/
def Hooks.post (H : Hooks C₁) (π : C₁ → C₁) : Hooks C₁ where
  stmt t st st' c := π (H.stmt t st st' c)
  iteIn cv st st2 c := π (H.iteIn cv st st2 c)
  iteElse sA sA' c2 cA := π (H.iteElse sA sA' c2 cA)
  iteEnd1 sA c2 cA := π (H.iteEnd1 sA c2 cA)
  iteEnd sA sA' c2 cA cB := π (H.iteEnd sA sA' c2 cA cB)
  matchIn x st st2 c := π (H.matchIn x st st2 c)
  armIn c0 r := π (H.armIn c0 r)
  armOut sA sJ c0 r a := π (H.armOut sA sJ c0 r a)
  matchOut c r := π (H.matchOut c r)
  nil st c := π (H.nil st c)
  force c := π (H.force c)

/-- **Hooks that read their companions through `π` carry the hooks followed by `π`**: their walk, under `π`, is
a walk from the companion's image (`walkLH_map`), so companions with one image walk to one image. -/
theorem Hooks.hom_post {H : Hooks C₁} {π : C₁ → C₁} (h : H.Resp π) : Hooks.Hom (H.post π) H π :=
  ⟨fun t st st' c ↦ (h.stmt t st st' c).symm, fun cv st st2 c ↦ (h.iteIn cv st st2 c).symm,
    fun sA sA' c2 cA ↦ (h.iteElse sA sA' c2 cA).symm, fun sA c2 cA ↦ (h.iteEnd1 sA c2 cA).symm,
    fun sA sA' c2 cA cB ↦ (h.iteEnd sA sA' c2 cA cB).symm, fun x st st2 c ↦ (h.matchIn x st st2 c).symm,
    fun c0 r ↦ (h.armIn c0 r).symm, fun sA sJ c0 r a ↦ (h.armOut sA sJ c0 r a).symm,
    fun c r ↦ (h.matchOut c r).symm, fun st c ↦ (h.nil st c).symm, fun c ↦ (h.force c).symm⟩

/-- A pair's companion projected. -/
def mapP (π : C₂ → C₁) (p : Emit.St × C₂) : Emit.St × C₁ := (p.1, π p.2)

section

variable {H₁ : Hooks C₁} {H₂ : Hooks C₂} {π : C₂ → C₁} (hm : Hooks.Hom H₁ H₂ π)
  (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ)
include hm

theorem sIteH_map (cv : Core.V) (z n : List Core.Stmt) (rz₁ rn₁ : Emit.St × C₁ → Emit.St × C₁)
    (rz₂ rn₂ : Emit.St × C₂ → Emit.St × C₂) (hz : ∀ q, mapP π (rz₂ q) = rz₁ (mapP π q))
    (hn : ∀ q, mapP π (rn₂ q) = rn₁ (mapP π q)) (p : Emit.St × C₂) :
    mapP π (sIteH H₂ X cl fs np cv z n rz₂ rn₂ p) = sIteH H₁ X cl fs np cv z n rz₁ rn₁ (mapP π p) := by
  have ez : ∀ x y, rz₁ (x, π y) = mapP π (rz₂ (x, y)) := fun x y ↦ (hz (x, y)).symm
  have en : ∀ x y, rn₁ (x, π y) = mapP π (rn₂ (x, y)) := fun x y ↦ (hn (x, y)).symm
  unfold sIteH
  rcases p with ⟨st, c⟩
  simp only [mapP]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rcases s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases s.tgts with _ | ⟨tB, ts⟩ <;> dsimp only
  cases n with
  | nil => simp only [List.isEmpty_nil, Bool.cond_true, ← hm.iteIn, ez, mapP, ← hm.iteEnd1]
  | cons a l =>
    dsimp only [List.isEmpty_cons, Bool.cond_false]
    rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;> dsimp only <;>
      simp only [← hm.iteIn, ez, mapP, ← hm.iteElse, en, ← hm.iteEnd]

theorem sMatchH_map (x : Core.V) (arms : List (List Core.Stmt))
    (ra₁ : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → Emit.St → C₁ → ℕ → Emit.St × C₁ → Emit.St × C₁)
    (ra₂ : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → Emit.St → C₂ → ℕ → Emit.St × C₂ → Emit.St × C₂)
    (ha : ∀ first jn one fpc nx sc0 ent c0 j q,
      mapP π (ra₂ first jn one fpc nx sc0 ent c0 j q) = ra₁ first jn one fpc nx sc0 ent (π c0) j (mapP π q))
    (p : Emit.St × C₂) :
    mapP π (sMatchH H₂ X cl fs np x arms ra₂ p) = sMatchH H₁ X cl fs np x arms ra₁ (mapP π p) := by
  have e : ∀ first jn one fpc nx sc0 ent c0 j x y, ra₁ first jn one fpc nx sc0 ent (π c0) j (x, π y) =
      mapP π (ra₂ first jn one fpc nx sc0 ent c0 j (x, y)) :=
    fun first jn one fpc nx sc0 ent c0 j x y ↦ (ha first jn one fpc nx sc0 ent c0 j (x, y)).symm
  unfold sMatchH
  rcases p with ⟨st, c⟩
  simp only [mapP]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rcases matchHead X cl x arms s (plumbsS X s.pre st0) with _ | ⟨jn, fp, one, tJ, st2⟩
  · rfl
  · dsimp only
    cases Nat.beq (Nat.land s.form 1) 1 with
    | false => simp only [← hm.matchIn, e, mapP, ← hm.matchOut]
    | true =>
      rcases s.chain with _ | ⟨a0, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;> simp only [← hm.matchIn, e, mapP, ← hm.matchOut]

theorem aConsH_map (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : Emit.St) (c0 : C₂) (j : ℕ)
    (a : List Core.Stmt) (as : List (List Core.Stmt)) (ra₁ : Emit.St × C₁ → Emit.St × C₁)
    (ras₁ : ℕ → Emit.St × C₁ → Emit.St × C₁) (ra₂ : Emit.St × C₂ → Emit.St × C₂)
    (ras₂ : ℕ → Emit.St × C₂ → Emit.St × C₂) (hr : ∀ q, mapP π (ra₂ q) = ra₁ (mapP π q))
    (hs : ∀ j q, mapP π (ras₂ j q) = ras₁ j (mapP π q)) (p : Emit.St × C₂) :
    mapP π (aConsH H₂ X cl fs np first jn one fpc nx sc0 ent c0 j a as ra₂ ras₂ p) =
      aConsH H₁ X cl fs np first jn one fpc nx sc0 ent (π c0) j a as ra₁ ras₁ (mapP π p) := by
  have e : ∀ x y, ra₁ (x, π y) = mapP π (ra₂ (x, y)) := fun x y ↦ (hr (x, y)).symm
  have f : ∀ j x y, ras₁ j (x, π y) = mapP π (ras₂ j (x, y)) := fun j x y ↦ (hs j (x, y)).symm
  rcases p with ⟨st, c⟩
  unfold aConsH
  cases as.isEmpty <;> simp only [mapP, ← hm.armIn, e, ← hm.armOut, f, Bool.cond_true, Bool.cond_false]

end

mutual
/-- **The walk on `C₂`, projected, is the walk on `C₁`.** -/
theorem walkLH_map {H₁ : Hooks C₁} {H₂ : Hooks C₂} {π : C₂ → C₁} (hm : Hooks.Hom H₁ H₂ π)
    (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (p : Emit.St × C₂),
      mapP π (walkLH H₂ X cl fs np ss p) = walkLH H₁ X cl fs np ss (mapP π p)
  | [], p => by
      show (lNil p.1, π (H₂.nil p.1 p.2)) = (lNil p.1, H₁.nil p.1 (π p.2))
      rw [hm.nil]
  | s :: ss, p => by
      show mapP π (walkLH H₂ X cl fs np ss (walkSH H₂ X cl fs np s (chainOk s (forceS p.1), H₂.force p.2))) =
        walkLH H₁ X cl fs np ss (walkSH H₁ X cl fs np s (chainOk s (forceS p.1), H₁.force (π p.2)))
      rw [walkLH_map hm X cl fs np ss, walkSH_map hm X cl fs np s]
      simp only [mapP, hm.force]

theorem walkSH_map {H₁ : Hooks C₁} {H₂ : Hooks C₂} {π : C₂ → C₁} (hm : Hooks.Hom H₁ H₂ π)
    (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (s : Core.Stmt) (p : Emit.St × C₂), mapP π (walkSH H₂ X cl fs np s p) = walkSH H₁ X cl fs np s (mapP π p)
  | .atom a, p => by
      show (_, π (H₂.stmt _ _ _ _)) = (_, H₁.stmt _ _ _ _)
      rw [hm.stmt]; rfl
  | .ite c z n, p =>
      sIteH_map hm X cl fs np c z n _ _ _ _ (walkLH_map hm X cl fs np z) (walkLH_map hm X cl fs np n) p
  | .match_ x arms, p =>
      sMatchH_map hm X cl fs np x arms _ _
        (fun first jn one fpc nx sc0 ent c0 j q ↦ walkAH_map hm X cl fs np arms first jn one fpc nx sc0 ent c0 j q) p
  | .call f args rets, p => by
      show (_, π (H₂.stmt _ _ _ _)) = (_, H₁.stmt _ _ _ _)
      rw [hm.stmt]; rfl
  | .callIf c f args, p => by
      show (_, π (H₂.stmt _ _ _ _)) = (_, H₁.stmt _ _ _ _)
      rw [hm.stmt]; rfl
  | .dispatch x fs' args rets, p => by
      show (_, π (H₂.stmt _ _ _ _)) = (_, H₁.stmt _ _ _ _)
      rw [hm.stmt]; rfl
  | .ret vs, p => by
      show (_, π (H₂.stmt _ _ _ _)) = (_, H₁.stmt _ _ _ _)
      rw [hm.stmt]; rfl

theorem walkAH_map {H₁ : Hooks C₁} {H₂ : Hooks C₂} {π : C₂ → C₁} (hm : Hooks.Hom H₁ H₂ π)
    (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : Emit.St) (c0 : C₂)
      (j : ℕ) (p : Emit.St × C₂), mapP π (walkAH H₂ X cl fs np as first jn one fpc nx sc0 ent c0 j p) =
        walkAH H₁ X cl fs np as first jn one fpc nx sc0 ent (π c0) j (mapP π p)
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | a :: as, first, jn, one, fpc, nx, sc0, ent, c0, j, p =>
      aConsH_map hm X cl fs np first jn one fpc nx sc0 ent c0 j a as _ _ _ _ (walkLH_map hm X cl fs np a)
        (fun j q ↦ walkAH_map hm X cl fs np as first jn one fpc nx sc0 ent c0 j q) p
end

end
end LeanVM.Guest.Emit
