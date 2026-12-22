module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The order of a dispatch's claims does not matter

`DrainPost` runs the claims of a tiling in some order that keeps each worker's claims in index
order (`Reorder`). If concurrent claims commute (`Commute`), every such order gives the run in index
order (`runClaims_reorder`); if they commute up to a renaming of the blocks that the allocator hands
out during the dispatch, it gives the run in index order up to that renaming
(`runClaims_reorder_upTo`). So a dispatch is the claims run one after the other in index order, up to
the renaming (`DrainPost.inOrder`), and a call site's model that does not depend on where the blocks
are sees exactly that run (`DrainPost.inOrder_model`). `Tiles.runClaims_loop` takes the claims of a loop body over a tiling to the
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

/-- Equality is a renaming of no block, for claims that do not allocate. -/
theorem upToBlocks_eq (eff : Claim → DataMem → DataMem) :
    UpToBlocks eff Eq (fun _ _ ↦ False) (fun _ ↦ False) :=
  ⟨fun _ ↦ rfl, fun _ _ h ↦ h.symm, fun _ _ _ h h' ↦ h.trans h', fun _ _ _ h ↦ h ▸ rfl,
    fun _ _ h _ _ _ _ ↦ h ▸ rfl⟩

theorem Commute.upTo {σ : Type} {eff : Claim → σ → σ} (h : Commute eff) : CommuteUpTo Eq eff :=
  fun c c' hc d ↦ h c c' hc d

/-- **A dispatch runs its claims in index order**, up to the renaming of the blocks it allocates:
if concurrent claims commute up to it, `drain`'s postcondition holds of the tiling's own order. -/
theorem DrainPost.inOrder {S T : Nat} {job : Job} {c : Nat} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop}
    {m m' : MachineData} (hu : UpToBlocks eff Same B P) (he : CommuteUpTo Same eff)
    (h : DrainPost S T job c eff Same m m') :
    (∃ cs d, Tiles T c job.tasks cs ∧ Same d (runClaims eff cs m.dmem) ∧
      SameOutside d m'.dmem
        (fun q ↦ scratch m (S + drainFrame) q ∨
          InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q)) ∧ Saved m m' := by
  obtain ⟨⟨cs, π, d, ht, hr, hs, hso⟩, hsv⟩ := h
  exact ⟨⟨cs, d, ht, hu.trans _ _ _ hs (runClaims_reorder_upTo hu.refl hu.trans hu.congr he
    ht.pairwise hr _), hso⟩, hsv⟩

/-- **A call site's model of memory sees the claims run in index order**: a model `abs` that does
not depend on where the allocator put the blocks (it is the same on states that `Same` relates)
takes the memory that `drain` leaves, outside the scratch stack and the counter, to its value on
the claims' run in index order. -/
theorem DrainPost.inOrder_model {M : Type} {S T : Nat} {job : Job} {c : Nat}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {m m' : MachineData}
    (hu : UpToBlocks eff Same B P) (he : CommuteUpTo Same eff) (abs : DataMem → M)
    (habs : ∀ d d', Same d d' → abs d = abs d') (h : DrainPost S T job c eff Same m m') :
    ∃ cs d, Tiles T c job.tasks cs ∧ abs d = abs (runClaims eff cs m.dmem) ∧
      SameOutside d m'.dmem
        (fun q ↦ scratch m (S + drainFrame) q ∨
          InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q) := by
  obtain ⟨⟨cs, d, ht, hs, hso⟩, -⟩ := h.inOrder hu he
  exact ⟨cs, d, ht, habs _ _ hs, hso⟩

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
