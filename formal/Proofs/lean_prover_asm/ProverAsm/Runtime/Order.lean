module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The order of a dispatch's claims does not matter

`DrainPost` runs the claims of a tiling in some order that keeps each worker's claims in index
order (`Reorder`). If concurrent claims commute (`Commute`), every such order gives the run in index
order (`runClaims_reorder`), so a dispatch is the claims run one after the other in index order
(`DrainPost.inOrder`). `Tiles.runClaims_loop` takes the claims of a loop body over a tiling to the
loop over the tiled range: the shape of `for_each`, whose claims run their tasks in order.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

theorem runClaims_append {σ : Type} (step : Claim → σ → σ) (l r : List Claim) (d : σ) :
    runClaims step (l ++ r) d = runClaims step r (runClaims step l d) := by
  induction l generalizing d with
  | nil => rfl
  | cons c l ih => exact ih (step c d)

/-- Two claims' ranges are apart. -/
def RangesApart (a b : Claim) : Prop := a.stop ≤ b.start ∨ b.stop ≤ a.start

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

/-- **A dispatch runs its claims in index order**: if concurrent claims commute, `drain`'s
postcondition holds of the tiling's own order. -/
theorem DrainPost.inOrder {S T : Nat} {job : Job} {c : Nat} {eff : Claim → DataMem → DataMem}
    {m m' : MachineData} (he : Commute eff) (h : DrainPost S T job c eff m m') :
    (∃ cs, Tiles T c job.tasks cs ∧
      SameOutside (runClaims eff cs m.dmem) m'.dmem
        (fun q ↦ scratch m (S + drainFrame) q ∨
          InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q)) ∧ Saved m m' := by
  obtain ⟨⟨cs, π, ht, hr, hs⟩, hsv⟩ := h
  exact ⟨⟨cs, ht, by rwa [← runClaims_reorder he ht.pairwise hr]⟩, hsv⟩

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

end

end ProverAsm.Runtime
