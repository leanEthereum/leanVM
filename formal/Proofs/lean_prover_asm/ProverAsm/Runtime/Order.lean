module

public import Bridge.ProverAsm.Statement.Runtime.Claims

/-!
# The order of a dispatch's claims does not matter

`DrainPost` runs the claims of a tiling in some order that keeps each worker's claims in index
order (`Reorder`). If concurrent claims commute (`Commute`), every such order gives the run in index
order (`runClaims_reorder`); if they commute up to a relation that the claims respect, it gives the
run in index order up to that relation (`runClaims_reorder_upTo`). `ProverAsm.Runtime.Drain` applies
them to `drain`'s contract. `Tiles.runClaims_loop` takes the claims of a loop body over a tiling to the
loop over the tiled range: the shape of `for_each`, whose claims run their tasks in order. Every
claim of a tiling is one that the trampoline's contract covers (`Tiles.claimOf`).
-/

namespace ProverAsm.Runtime


@[expose] public section

theorem runClaims_append {σ : Type} (step : Claim → σ → σ) (l r : List Claim) (d : σ) :
    runClaims step (l ++ r) d = runClaims step r (runClaims step l d) := by
  induction l generalizing d with
  | nil => rfl
  | cons c l ih => exact ih (step c d)

theorem Reorder.perm {cs π : List Claim} (h : Reorder cs π) : cs.Perm π := by
  induction h with
  | refl => exact .refl _
  | swap _ _ ih => exact ((List.Perm.swap _ _ _).append_left _).trans ih

/-- Each claim of a tiling from `c` starts at `c` or later. -/
theorem Tiles.start_le {T c n : Nat} {cs : List Claim} (h : Tiles T c n cs) :
    ∀ k ∈ cs, c ≤ k.start := by
  induction cs generalizing c with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hs, hlt, -, -, ht⟩ := h
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · omega
    · have := ih ht k' hk'; omega

/-- The claims of a tiling are pairwise apart. -/
theorem Tiles.pairwise {T c n : Nat} {cs : List Claim} (h : Tiles T c n cs) :
    cs.Pairwise RangesApart := by
  induction cs generalizing c with
  | nil => exact .nil
  | cons k ks ih =>
    obtain ⟨-, -, -, -, ht⟩ := h
    exact .cons (fun k' hk' ↦ .inl (ht.start_le k' hk')) (ih ht)

/-- The claims of a tiling are run by workers below `T`. -/
theorem Tiles.worker_lt {T c n : Nat} {cs : List Claim} (h : Tiles T c n cs) :
    ∀ k ∈ cs, k.worker < T := by
  induction cs generalizing c with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨-, -, -, hw, ht⟩ := h
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact hw
    · exact ih ht k' hk'

/-- **Every claim of a tiling is one that the dispatch makes**: nonempty, ending by the last task,
and run by one of the workers. -/
theorem Tiles.claimOf {T c n : Nat} {cs : List Claim} (h : Tiles T c n cs) :
    ∀ k ∈ cs, ClaimOf T n k := by
  induction cs generalizing c with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hs, hlt, hle, hw, ht⟩ := h
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact ⟨by omega, hle, hw⟩
    · exact ih ht k' hk'

/-- **Any order that keeps each worker's claims in order gives the run in index order**, when
concurrent claims commute. -/
theorem runClaims_reorder {σ : Type} {eff : Claim → σ → σ} (he : Commute eff)
    {cs π : List Claim} (hp : cs.Pairwise RangesApart) (h : Reorder cs π) (d : σ) :
    runClaims eff π d = runClaims eff cs d := by
  induction h with
  | refl => rfl
  | @swap l r π a b hab _ ih =>
    have hsymm : ∀ {x y : Claim}, RangesApart x y → RangesApart y x := fun h ↦ h.symm
    have hp' : (l ++ b :: a :: r).Pairwise RangesApart :=
      hp.perm ((List.Perm.swap _ _ _).append_left _) hsymm
    have hab' : RangesApart a b := by
      have := List.pairwise_append.mp hp
      exact List.rel_of_pairwise_cons this.2.1 (List.mem_cons_self ..)
    rw [ih hp', runClaims_append, runClaims_append]
    show runClaims eff r (eff a (eff b _)) = runClaims eff r (eff b (eff a _))
    rw [he a b ⟨hab, hab'⟩]

theorem runClaims_congr {σ : Type} {Same : σ → σ → Prop} {eff : Claim → σ → σ}
    (hc : ∀ c d d', Same d d' → Same (eff c d) (eff c d')) :
    ∀ (l : List Claim) {d d' : σ}, Same d d' → Same (runClaims eff l d) (runClaims eff l d')
  | [], _, _, h => h
  | c :: l, _, _, h => runClaims_congr hc l (hc c _ _ h)

/-- **Up to a renaming, any order that keeps each worker's claims in order gives the run in index
order**, when concurrent claims commute up to the renaming and the claims respect it. -/
theorem runClaims_reorder_upTo {σ : Type} {Same : σ → σ → Prop} {eff : Claim → σ → σ}
    (hrefl : ∀ d, Same d d) (htrans : ∀ d d' d'', Same d d' → Same d' d'' → Same d d'')
    (hcongr : ∀ c d d', Same d d' → Same (eff c d) (eff c d')) (he : CommuteUpTo Same eff)
    {cs π : List Claim} (hp : cs.Pairwise RangesApart) (h : Reorder cs π) (d : σ) :
    Same (runClaims eff π d) (runClaims eff cs d) := by
  induction h with
  | refl => exact hrefl _
  | @swap l r π a b hab _ ih =>
    have hsymm : ∀ {x y : Claim}, RangesApart x y → RangesApart y x := fun h ↦ h.symm
    have hp' : (l ++ b :: a :: r).Pairwise RangesApart :=
      hp.perm ((List.Perm.swap _ _ _).append_left _) hsymm
    have hab' : RangesApart a b := by
      have := List.pairwise_append.mp hp
      exact List.rel_of_pairwise_cons this.2.1 (List.mem_cons_self ..)
    refine htrans _ _ _ (ih hp') ?_
    rw [runClaims_append, runClaims_append]
    exact runClaims_congr hcongr r (he b a ⟨fun h ↦ hab h.symm, hab'.symm⟩ _)

theorem Commute.upTo {σ : Type} {eff : Claim → σ → σ} (h : Commute eff) : CommuteUpTo Eq eff :=
  fun c c' hc d ↦ h c c' hc d

/-! ## Linearizable jobs -/

theorem runSteps_append {σ : Type} (l r : List (σ → σ)) (d : σ) :
    runSteps (l ++ r) d = runSteps r (runSteps l d) := by
  induction l generalizing d with
  | nil => rfl
  | cons f l ih => exact ih (f d)

/-- A claim's steps, lifted to every claim's local state, run its own steps on its own local
state and leave the others'. -/
theorem runSteps_lift {σ L : Type} (c : Claim) :
    ∀ (fs : List (σ × L → σ × L)) (s : σ × (Claim → L)),
      runSteps (fs.map (liftStep c)) s =
        ((runSteps fs (s.1, s.2 c)).1,
          fun c' ↦ if c' = c then (runSteps fs (s.1, s.2 c)).2 else s.2 c')
  | [], s => by
    simp only [List.map_nil, runSteps]
    refine Prod.ext rfl (funext fun c' ↦ ?_)
    by_cases h : c' = c
    · subst h; simp
    · simp [h]
  | f :: fs, s => by
    simp only [List.map_cons, runSteps]
    rw [runSteps_lift c fs]
    have e : (liftStep c f s).2 c = (f (s.1, s.2 c)).2 := by simp [liftStep]
    have e1 : (liftStep c f s).1 = (f (s.1, s.2 c)).1 := rfl
    rw [e, e1]
    refine Prod.ext rfl (funext fun c' ↦ ?_)
    by_cases h : c' = c
    · simp [h]
    · simp [h, liftStep]

/-- The steps of distinct claims, one after the other, each from its claim's starting local
state, are their effects one after the other. -/
theorem runSteps_flatMap {σ L : Type} {steps : Claim → List (σ × L → σ × L)} {l0 : Claim → L}
    {eff : Claim → σ → σ} (h : ∀ c d, (runSteps (steps c) (d, l0 c)).1 = eff c d) :
    ∀ (cs : List Claim) (d : σ) (ls : Claim → L), cs.Nodup → (∀ c ∈ cs, ls c = l0 c) →
      (runSteps (cs.flatMap fun c ↦ (steps c).map (liftStep c)) (d, ls)).1 = runClaims eff cs d
  | [], _, _, _, _ => rfl
  | c :: cs, d, ls, hn, hl => by
    obtain ⟨hc, hn⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons, runSteps_append, runSteps_lift]
    simp only
    rw [hl c (List.mem_cons_self ..), h, runSteps_flatMap h cs _ _ hn (fun c' hc' ↦ ?_)]
    · rfl
    · have : c' ≠ c := fun e ↦ hc (e ▸ hc')
      simp only [this, ite_false]
      exact hl c' (List.mem_cons_of_mem _ hc')

/-- The claims of a tiling are distinct. -/
theorem Tiles.nodup {T c n : Nat} {cs : List Claim} (h : Tiles T c n cs) : cs.Nodup :=
  h.pairwise.imp_of_mem fun ha _ hab e ↦ by
    subst e
    have := (h.claimOf _ ha).1
    rcases hab <;> omega

/-- The only interleaving of one list is that list. -/
theorem Interleaving.single {α : Type} {l ι : List α} (h : Interleaving [l] ι) : ι = l := by
  generalize hls : [l] = ls at h
  induction h generalizing l with
  | nil hn => exact (hn l (hls ▸ List.mem_singleton_self l)).symm
  | @step ls ι i x rest hi _ ih =>
    subst hls
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [ih rfl]
    | succ i => simp at hi

/-- With one worker, every claim of a tiling is the worker's. -/
theorem workerSteps_one {σ L : Type} (steps : Claim → List (σ × L → σ × L)) {c n : Nat}
    {cs : List Claim} (h : Tiles 1 c n cs) :
    workerSteps steps 1 cs = [cs.flatMap fun c ↦ (steps c).map (liftStep c)] := by
  have hf : cs.filter (·.worker == 0) = cs := List.filter_eq_self.mpr fun k hk ↦ by
    have := h.worker_lt k hk
    simp only [beq_iff_eq]
    omega
  simp [workerSteps, hf]

/-- **A job on one worker is linearizable** from every state, in index order. -/
theorem linearizable_one {σ L : Type} {steps : Claim → List (σ × L → σ × L)} {l0 : Claim → L}
    {eff : Claim → σ → σ} (h : ∀ c d, (runSteps (steps c) (d, l0 c)).1 = eff c d) :
    Linearizable (fun _ ↦ True) Eq steps l0 eff 1 :=
  ⟨h, fun _ _ cs ht ι hι d _ ↦ ⟨cs, List.Perm.refl cs, by
    rw [workerSteps_one steps ht] at hι
    rw [hι.single, runSteps_flatMap h cs d l0 ht.nodup fun _ _ ↦ rfl]⟩⟩

/-- A loop of `body` over the tasks of a claim, in order: what `for_each`'s range closure runs. -/
def loopEff {σ : Type} (body : Nat → σ → σ) (c : Claim) (d : σ) : σ :=
  (List.range' c.start (c.stop - c.start)).foldl (fun d i ↦ body i d) d

/-- **The claims of a loop over a tiling are the loop over the tiled range.** -/
theorem Tiles.runClaims_loop {σ : Type} (body : Nat → σ → σ) {T c n : Nat} {cs : List Claim}
    (h : Tiles T c n cs) (d : σ) :
    runClaims (loopEff body) cs d = (List.range' c (n - c)).foldl (fun d i ↦ body i d) d := by
  induction cs generalizing c d with
  | nil =>
    have : n - c = 0 := by have : n ≤ c := h; omega
    simp [runClaims, this]
  | cons k ks ih =>
    obtain ⟨hs, hlt, hle, -, ht⟩ := h
    rw [runClaims, ih ht, loopEff, ← List.foldl_append, hs]
    congr 1
    have := List.range'_append (s := c) (m := k.stop - c) (n := n - k.stop) (step := 1)
    rw [show c + 1 * (k.stop - c) = k.stop by omega, show k.stop - c + (n - k.stop) = n - c by omega]
      at this
    exact this

theorem foldl_comm_one {σ : Type} (body : Nat → σ → σ) (j : Nat) (l : List Nat)
    (h : ∀ i ∈ l, ∀ d, body i (body j d) = body j (body i d)) (d : σ) :
    l.foldl (fun d i ↦ body i d) (body j d) = body j (l.foldl (fun d i ↦ body i d) d) := by
  induction l generalizing d with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [h i (List.mem_cons_self ..) d]
    exact ih (fun i' hi' ↦ h i' (List.mem_cons_of_mem _ hi')) _

/-- Two loops over lists whose bodies commute pairwise commute. -/
theorem foldl_comm {σ : Type} (body : Nat → σ → σ) (l l' : List Nat)
    (h : ∀ i ∈ l, ∀ j ∈ l', ∀ d, body i (body j d) = body j (body i d)) (d : σ) :
    l.foldl (fun d i ↦ body i d) (l'.foldl (fun d j ↦ body j d) d) =
      l'.foldl (fun d j ↦ body j d) (l.foldl (fun d i ↦ body i d) d) := by
  induction l' generalizing d with
  | nil => rfl
  | cons j l' ih =>
    simp only [List.foldl_cons]
    rw [ih (fun i hi j' hj' ↦ h i hi j' (List.mem_cons_of_mem _ hj')),
      foldl_comm_one body j l (fun i hi ↦ h i hi j (List.mem_cons_self ..))]

/-- **Loops whose bodies commute at different tasks commute on concurrent claims.** -/
theorem commute_loopEff {σ : Type} (body : Nat → σ → σ)
    (h : ∀ i j, i ≠ j → ∀ d, body i (body j d) = body j (body i d)) :
    Commute (loopEff body) := by
  intro c c' hc d
  refine foldl_comm body _ _ (fun i hi j hj ↦ h i j ?_) d
  simp only [List.mem_range'_1] at hi hj
  rcases hc.2 <;> omega

/-- **`for_each` is deterministic**: if the body commutes at different tasks, every tiling of
`[0, n)`, assignment of workers and order that keeps each worker's claims in order give the loop
over `[0, n)`. -/
theorem forEach_deterministic {σ : Type} (body : Nat → σ → σ)
    (h : ∀ i j, i ≠ j → ∀ d, body i (body j d) = body j (body i d)) {T n : Nat}
    {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (d : σ) :
    runClaims (loopEff body) π d = (List.range n).foldl (fun d i ↦ body i d) d := by
  rw [runClaims_reorder (commute_loopEff body h) ht.pairwise hr, ht.runClaims_loop,
    Nat.sub_zero, List.range_eq_range']

/-- `l` with its entry for `t` set to `v`. -/
def setAt {M : Type} (l : Nat → M) (t : Nat) (v : M) : Nat → M := fun t' ↦ if t' = t then v else l t'

@[simp] theorem setAt_same {M : Type} (l : Nat → M) (t : Nat) (v : M) : setAt l t v t = v := by
  simp [setAt]

theorem setAt_ne {M : Type} (l : Nat → M) {t t' : Nat} (v : M) (h : t' ≠ t) : setAt l t v t' = l t' := by
  simp [setAt, h]

end

end ProverAsm.Runtime
