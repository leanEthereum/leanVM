module

public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Linearize

/-!
# From the model's steps to the machine's

The machine instance of the Merkle sink. A claim's steps run on the shared memory and the claim's
own state (its registers and stack across an atomic: the task's place in its absorb, the
`fetch_add`'s result), `steps c : List (D × L → D × L)` from `l0 c`; an interleaving runs each step
on the memory and its own claim's state (`liftStep`, `workerSteps`), as the pool contract's
`Linearizable` states. The model itself, with no claim-local state, is linearizable up to
equality (`model_linearizable`).

The machine's step of task `t` of claim `c` (`cstep c t`) is the code of an absorb from one atomic
to the next, a contract of the absorb's machine proof. `Rep (d, ls) x` represents the model's
configuration `x` in the memory and the claims' states. If each machine step simulates the model's
(`SimulatesL`), then:

- the machine's claims are linearizable (`sim_linearizableL`), from every memory that, with the
  claims' initial states, represents a dispatch's start (`MPreL`), up to `SameConfL`: both
  memories represent, with some claims' states, the same configuration;
- a reading of memory that sees only the represented configuration (`ReadsConfL`) is the same
  after the claims run whole in any order (`sim_orderL`), and on memories that `SameConfL` relates
  (`ReadsConfL.same`): what `DrainPost.ofLinearizable` asks of its `abs`.

The core (`sim_run`, `labels_interleaving_perm`) is generic in the machine's state and labels.
-/

namespace ProverAsm.Runtime

@[expose] public section

/-- The labels of an interleaving: the map of an interleaving is an interleaving of the maps. -/
theorem Interleaving.map_of {α β : Type} {f : α → β} {ls : List (List α)} {ι : List α}
    (h : Interleaving ls ι) : Interleaving (ls.map (List.map f)) (ι.map f) := by
  induction h with
  | nil hall =>
    refine .nil fun l hl ↦ ?_
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    rw [hall l' hl']; rfl
  | @step ls ι i x rest hi _ ih =>
    refine .step i (by rw [List.getElem?_map, hi]; rfl) ?_
    rw [← List.map_set]
    exact ih

namespace Ctx

variable {cx : Ctx}

/-- A linearizable job stays linearizable up to a weaker relation. -/
theorem linearizable_mono {D L : Type} {Pre : D → Prop} {Same Same' : D → D → Prop}
    {steps : Claim → List (D × L → D × L)} {l0 : Claim → L} {eff : Claim → D → D} {T : Nat}
    (h : Linearizable Pre Same steps l0 eff T) (hs : ∀ a b, Same a b → Same' a b) :
    Linearizable Pre Same' steps l0 eff T :=
  ⟨h.1, fun c n cs ht ι hι d hd ↦ by
    obtain ⟨π, hp, h'⟩ := h.2 c n cs ht ι hι d hd
    exact ⟨π, hp, hs _ _ h'⟩⟩

/-! ## The claims' blocks -/

/-- The blocks of claim `c`, task `i` absorbing block `first + i`. -/
def claimBlocks (first : Nat) (c : Claim) : List Nat := (claimTasks c).map (first + ·)

theorem claimBlocks_nodup (first : Nat) (c : Claim) : (claimBlocks first c).Nodup :=
  nodup_map_add first (List.nodup_range' 1 (by decide))

/-- A claim's labels: `131` steps of each of its blocks, in turn. -/
theorem claimLabels_eq (first : Nat) (c : Claim) :
    claimLabels first c = (claimBlocks first c).flatMap fun k ↦ List.replicate 131 k := by
  rw [claimLabels, claimBlocks, List.flatMap_map]

theorem mem_claimBlocks_of_labels {first t : Nat} {c : Claim} (h : t ∈ claimLabels first c) :
    t ∈ claimBlocks first c := by
  rw [claimLabels_eq] at h
  obtain ⟨k, hk, ht⟩ := List.mem_flatMap.mp h
  rw [List.eq_of_mem_replicate ht]; exact hk

/-- Claims whose blocks are pairwise apart. -/
def BlocksApart (first : Nat) (cs : List Claim) : Prop :=
  ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → ∀ t ∈ claimBlocks first c₁, t ∉ claimBlocks first c₂

/-- The claims of a tiling have their blocks apart. -/
theorem blocksApart_of_tiles {T c n : Nat} {cs : List Claim} (ht : Tiles T c n cs) (first : Nat) :
    BlocksApart first cs := by
  have hblk : ∀ (k : Claim) t, t ∈ claimBlocks first k → first + k.start ≤ t ∧ t < first + k.stop :=
    fun k t ht ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      simp only [claimTasks, List.mem_range'_1] at hi
      omega
  intro c₁ h₁ c₂ h₂ hne t ht₁ ht₂
  have ha : RangesApart c₁ c₂ := by
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h₂
    have hi : i₁ ≠ i₂ := fun e ↦ hne (by subst e; rfl)
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · exact List.pairwise_iff_getElem.mp ht.pairwise i₁ i₂ hi₁ hi₂ h
    · exact Or.symm (List.pairwise_iff_getElem.mp ht.pairwise i₂ i₁ hi₂ hi₁ h)
  have := hblk c₁ t ht₁
  have := hblk c₂ t ht₂
  unfold RangesApart at ha
  omega

theorem BlocksApart.perm {first : Nat} {cs π : List Claim} (h : BlocksApart first cs)
    (hp : π.Perm cs) : BlocksApart first π :=
  fun c₁ h₁ c₂ h₂ ↦ h c₁ (hp.mem_iff.mp h₁) c₂ (hp.mem_iff.mp h₂)

/-- The workers' label lists of a tiling, interleaved, are a permutation of the claims' labels. -/
theorem labels_interleaving_perm {first T c n : Nat} {cs : List Claim} (ht : Tiles T c n cs)
    {ι : List Nat}
    (hι : Interleaving ((List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap
      (claimLabels first)) ι) :
    ι.Perm (cs.flatMap (claimLabels first)) := by
  refine hι.perm.trans ?_
  show ((List.range T).flatMap fun w ↦ (cs.filter (·.worker == w)).flatMap (claimLabels first)).Perm _
  rw [← List.flatMap_assoc]
  refine ((workers_perm cs T).flatMap_right _).trans ?_
  rw [List.filter_eq_self.mpr fun k hk ↦ by simpa using ht.worker_lt k hk]

theorem tiling_count {first T c n : Nat} {cs : List Claim} (ht : Tiles T c n cs) (t : Nat) :
    (cs.flatMap (claimLabels first)).count t = 0 ∨ 130 ≤ (cs.flatMap (claimLabels first)).count t := by
  rw [tiling_labels ht]
  exact labels_count first (List.nodup_range' 1 (by decide)) t

/-! ## The claim-local form -/

section Local

variable {D L : Type}

/-- The machine's claim `c`: the steps of its tasks' labels, task `t`'s step `cstep c t`. -/
def mStepsL (cstep : Claim → Nat → D × L → D × L) (first : Nat) (c : Claim) :
    List (D × L → D × L) :=
  (claimLabels first c).map (cstep c)

/-- **Each machine step simulates the model's**, under `Rep` of the memory and the claims' states:
a step of claim `c` on one of its own blocks `t`, when no other claim holds `t` mid-absorb (`held`,
a claim's state holding the place of a task it runs). Only the claim that runs a task knows where
the task is (in its registers), so a claim steps only its own blocks, and a tiling gives each block
to one claim (`sim_runL`). -/
def SimulatesL (cx : Ctx) (Rep : D × (Claim → L) → MerkleConf → Prop) (held : L → Nat → Prop)
    (cstep : Claim → Nat → D × L → D × L) (first : Nat) : Prop :=
  ∀ c t, t ∈ claimBlocks first c → ∀ d ls x, Rep (d, ls) x → (∀ c', c' ≠ c → ¬ held (ls c') t) →
    Rep (liftStep c (cstep c t) (d, ls)) (cx.advStep t x)

/-- **The steps of claims whose blocks are apart simulate the model's**: each step on a block of its
own claim, the claims outside `cs` holding none of their blocks. -/
theorem sim_runL {Rep : D × (Claim → L) → MerkleConf → Prop} {held : L → Nat → Prop}
    {cstep : Claim → Nat → D × L → D × L} {first : Nat} (hs : SimulatesL cx Rep held cstep first)
    (hown : ∀ d ls x, Rep (d, ls) x → ∀ c t, held (ls c) t → t ∈ claimBlocks first c)
    {cs : List Claim} (hap : BlocksApart first cs) :
    ∀ (ℓ : List (Claim × Nat)) (m : D × (Claim → L)) (x : MerkleConf),
      (∀ a ∈ ℓ, a.1 ∈ cs ∧ a.2 ∈ claimBlocks first a.1) → Rep m x →
      (∀ c', c' ∉ cs → ∀ c ∈ cs, ∀ t ∈ claimBlocks first c, ¬ held (m.2 c') t) →
      Rep (ℓ.foldl (fun m a ↦ liftStep a.1 (cstep a.1 a.2) m) m)
        (cx.runLabels (ℓ.map Prod.snd) x)
  | [], _, _, _, h, _ => h
  | a :: ℓ, m, x, hℓ, h, hout => by
    obtain ⟨hc, ht⟩ := hℓ a List.mem_cons_self
    have hfree : ∀ c', c' ≠ a.1 → ¬ held (m.2 c') a.2 := fun c' hne hh ↦ by
      by_cases hc' : c' ∈ cs
      · exact hap c' hc' a.1 hc hne a.2 (hown m.1 m.2 x h c' a.2 hh) ht
      · exact hout c' hc' a.1 hc a.2 ht hh
    refine sim_runL hs hown hap ℓ _ _ (fun b hb ↦ hℓ b (List.mem_cons_of_mem _ hb))
      (hs a.1 a.2 ht m.1 m.2 x h hfree) fun c' hc' c hcs t htc hh ↦ ?_
    have hne : c' ≠ a.1 := fun e ↦ hc' (e ▸ hc)
    simp only [liftStep, hne, ↓reduceIte] at hh
    exact hout c' hc' c hcs t htc hh

/-- A dispatch's start, on the machine: the memory, with the claims' initial states, represents
one. -/
def MPreL (cx : Ctx) (Rep : D × (Claim → L) → MerkleConf → Prop) (l0 : Claim → L) (d : D) : Prop :=
  ∃ x, Rep (d, l0) x ∧ cx.Pre x

/-- Both memories represent, with some claims' states, the same configuration. -/
def SameConfL (Rep : D × (Claim → L) → MerkleConf → Prop) (a b : D) : Prop :=
  ∃ la lb x, Rep (a, la) x ∧ Rep (b, lb) x

/-- A reading of memory that sees only the represented configuration. -/
def ReadsConfL {A : Type} (Rep : D × (Claim → L) → MerkleConf → Prop) (abs : D → A) : Prop :=
  ∀ a b la lb x, Rep (a, la) x → Rep (b, lb) x → abs a = abs b

theorem ReadsConfL.same {A : Type} {Rep : D × (Claim → L) → MerkleConf → Prop} {abs : D → A}
    (h : ReadsConfL Rep abs) {a b : D} (hs : SameConfL Rep a b) : abs a = abs b := by
  obtain ⟨la, lb, x, hx, hy⟩ := hs
  exact h a b la lb x hx hy

/-- An interleaving's run is the lifted steps' fold. -/
theorem runSteps_eq_foldl (cstep : Claim → Nat → D × L → D × L) :
    ∀ (ι : List (Claim × Nat)) (m : D × (Claim → L)),
      runSteps (ι.map fun a ↦ liftStep a.1 (cstep a.1 a.2)) m =
        ι.foldl (fun m a ↦ liftStep a.1 (cstep a.1 a.2) m) m
  | [], _ => rfl
  | _ :: ι, _ => runSteps_eq_foldl cstep ι _

/-- The claims' labels, each with its claim. -/
def claimPairs (first : Nat) (c : Claim) : List (Claim × Nat) := (claimLabels first c).map (c, ·)

theorem claimPairs_map (cstep : Claim → Nat → D × L → D × L) (first : Nat) (c : Claim) :
    (claimPairs first c).map (fun a ↦ liftStep a.1 (cstep a.1 a.2)) =
      (mStepsL cstep first c).map (liftStep c) := by
  simp [claimPairs, mStepsL, Function.comp_def]

theorem claimPairs_snd (first : Nat) (c : Claim) : (claimPairs first c).map Prod.snd = claimLabels first c := by
  simp [claimPairs, Function.comp_def]

/-- The run of the claims whole, on the machine, is the fold of their labelled steps. -/
theorem runClaims_mStepsL {cstep : Claim → Nat → D × L → D × L}
    {l0 : Claim → L} (first : Nat) {cs : List Claim} (hnd : cs.Nodup) (d : D) :
    runClaims (fun c d ↦ (runSteps (mStepsL cstep first c) (d, l0 c)).1) cs d =
      ((cs.flatMap (claimPairs first)).foldl (fun m a ↦ liftStep a.1 (cstep a.1 a.2) m) (d, l0)).1 := by
  rw [← runSteps_flatMap (fun _ _ ↦ rfl) cs d l0 hnd fun _ _ ↦ rfl, ← runSteps_eq_foldl,
    List.map_flatMap]
  simp only [claimPairs_map]

/-- A claim's labelled steps are on its own blocks. -/
theorem mem_claimPairs {first : Nat} {c : Claim} {a : Claim × Nat} (h : a ∈ claimPairs first c) :
    a.1 = c ∧ a.2 ∈ claimBlocks first c := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, mem_claimBlocks_of_labels ht⟩

/-- The claims' labelled steps, in turn, are on blocks of their own claims. -/
theorem mem_flatMap_claimPairs {first : Nat} {cs : List Claim} {a : Claim × Nat}
    (h : a ∈ cs.flatMap (claimPairs first)) : a.1 ∈ cs ∧ a.2 ∈ claimBlocks first a.1 := by
  obtain ⟨c, hc, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨rfl, ht⟩ := mem_claimPairs ha
  exact ⟨hc, ht⟩

/-- **The machine's claims are linearizable**, when each machine step simulates the model's and the
claims hold only their own blocks, none at their first state: every interleaving of the workers'
steps, from a memory that represents a dispatch's start, ends in a memory that represents the same
configuration as the claims run whole in index order. -/
theorem sim_linearizableL {Rep : D × (Claim → L) → MerkleConf → Prop} {held : L → Nat → Prop}
    {cstep : Claim → Nat → D × L → D × L} {first : Nat} (hs : SimulatesL cx Rep held cstep first)
    (hown : ∀ d ls x, Rep (d, ls) x → ∀ c t, held (ls c) t → t ∈ claimBlocks first c)
    (l0 : Claim → L) (h0 : ∀ c t, ¬ held (l0 c) t) (T : Nat) :
    Linearizable (MPreL cx Rep l0) (SameConfL Rep) (mStepsL cstep first) l0
      (fun c d ↦ (runSteps (mStepsL cstep first c) (d, l0 c)).1) T := by
  refine ⟨fun _ _ ↦ rfl, fun c n cs ht ι hι d ⟨x, hx, hpre⟩ ↦ ⟨cs, List.Perm.refl cs, ?_⟩⟩
  have hw : workerSteps (mStepsL cstep first) T cs =
      ((List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap (claimPairs first)).map
        (List.map fun a ↦ liftStep a.1 (cstep a.1 a.2)) := by
    simp only [workerSteps, List.map_map, Function.comp_def, List.map_flatMap, claimPairs_map]
  rw [hw] at hι
  obtain ⟨ι', hι', rfl⟩ := Interleaving.of_map _ hι
  -- The labels of the interleaving are an interleaving of the workers' labels.
  have hι2 := Interleaving.map_of (f := Prod.snd) hι'
  have hw2 : (((List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap (claimPairs first)).map
      (List.map Prod.snd)) = (List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap
        (claimLabels first) := by
    simp only [List.map_map, Function.comp_def, List.map_flatMap, claimPairs_snd]
  rw [hw2] at hι2
  have hp := labels_interleaving_perm ht hι2
  rw [runSteps_eq_foldl, runClaims_mStepsL first ht.nodup]
  have hap := blocksApart_of_tiles ht first
  -- Each step of the interleaving is on a block of its own claim of the tiling.
  have hmem : ∀ a ∈ ι', a.1 ∈ cs ∧ a.2 ∈ claimBlocks first a.1 := fun a ha ↦ by
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp (hι'.perm.mem_iff.mp ha)
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨c', hc', hac⟩ := List.mem_flatMap.mp hal
    obtain ⟨rfl, ht'⟩ := mem_claimPairs hac
    exact ⟨(List.mem_filter.mp hc').1, ht'⟩
  have hout : ∀ c', c' ∉ cs → ∀ c ∈ cs, ∀ t ∈ claimBlocks first c, ¬ held ((d, l0).2 c') t :=
    fun c' _ _ _ t _ ↦ h0 c' t
  have h1 := sim_runL hs hown hap ι' (d, l0) x hmem hx hout
  have h2 := sim_runL hs hown hap (cs.flatMap (claimPairs first)) (d, l0) x
    (fun _ ha ↦ mem_flatMap_claimPairs ha) hx hout
  rw [List.map_flatMap] at h2
  simp only [claimPairs_snd] at h2
  rw [runLabels_perm_conf hpre hp fun t ↦ by rw [hp.count_eq]; exact tiling_count ht t] at h1
  exact ⟨_, _, _, h1, h2⟩

/-- **A reading that sees only the builder does not see the claims' order**: from a memory that
represents a dispatch's start, the claims of a tiling run whole in any order. -/
theorem sim_orderL {A : Type} {Rep : D × (Claim → L) → MerkleConf → Prop} {held : L → Nat → Prop}
    {cstep : Claim → Nat → D × L → D × L} {first : Nat} (hs : SimulatesL cx Rep held cstep first)
    (hown : ∀ d ls x, Rep (d, ls) x → ∀ c t, held (ls c) t → t ∈ claimBlocks first c)
    {l0 : Claim → L} (h0 : ∀ c t, ¬ held (l0 c) t)
    {abs : D → A} (habs : ReadsConfL Rep abs) {T c n : Nat} {cs π : List Claim}
    (ht : Tiles T c n cs) (hp : π.Perm cs) {d : D} (hd : MPreL cx Rep l0 d) :
    abs (runClaims (fun c d ↦ (runSteps (mStepsL cstep first c) (d, l0 c)).1) π d) =
      abs (runClaims (fun c d ↦ (runSteps (mStepsL cstep first c) (d, l0 c)).1) cs d) := by
  obtain ⟨x, hx, hpre⟩ := hd
  rw [runClaims_mStepsL first (hp.nodup_iff.mpr ht.nodup), runClaims_mStepsL first ht.nodup]
  have hp' : (π.flatMap (claimLabels first)).Perm (cs.flatMap (claimLabels first)) :=
    hp.flatMap_right _
  have hap := blocksApart_of_tiles ht first
  have hout : ∀ (ds : List Claim) c', c' ∉ ds → ∀ c ∈ ds, ∀ t ∈ claimBlocks first c,
      ¬ held ((d, l0).2 c') t := fun _ c' _ _ _ t _ ↦ h0 c' t
  have h1 := sim_runL hs hown (hap.perm hp) (π.flatMap (claimPairs first)) (d, l0) x
    (fun _ ha ↦ mem_flatMap_claimPairs ha) hx (hout π)
  have h2 := sim_runL hs hown hap (cs.flatMap (claimPairs first)) (d, l0) x
    (fun _ ha ↦ mem_flatMap_claimPairs ha) hx (hout cs)
  rw [List.map_flatMap] at h1 h2
  simp only [claimPairs_snd] at h1 h2
  rw [runLabels_perm_conf hpre hp' fun t ↦ by rw [hp'.count_eq]; exact tiling_count ht t] at h1
  exact habs _ _ _ _ _ h1 h2

/-- **The deep pass's absorbs are linearizable** (`Linearize.lean`'s `interleaving_eq` as the pool
contract states it): the model's steps, with no claim-local state, from a dispatch's start, every
interleaving ending in the configuration of the claims run whole in index order. -/
theorem model_linearizable (first T : Nat) :
    Linearizable (fun x : MerkleConf ↦ cx.Pre x) Eq
      (mStepsL (fun _ t (p : MerkleConf × Unit) ↦ (cx.advStep t p.1, p.2)) first) (fun _ ↦ ())
      (fun c d ↦ (runSteps (mStepsL (fun _ t (p : MerkleConf × Unit) ↦ (cx.advStep t p.1, p.2)) first c)
        (d, ())).1) T := by
  have hs : SimulatesL cx (fun m x ↦ m.1 = x) (fun _ _ ↦ False)
      (fun _ t (p : MerkleConf × Unit) ↦ (cx.advStep t p.1, p.2)) first :=
    fun _ _ _ _ _ _ h _ ↦ by subst h; rfl
  -- `MPreL` of this representation is `Pre`.
  have hP : MPreL cx (fun m x ↦ m.1 = x) (fun _ : Claim ↦ ()) = fun x ↦ cx.Pre x := by
    funext x; apply propext
    constructor
    · rintro ⟨y, h, hy⟩
      have e : x = y := h
      subst e; exact hy
    · intro h; exact ⟨x, rfl, h⟩
  have h := sim_linearizableL hs (fun _ _ _ _ _ _ h ↦ h.elim) (fun _ ↦ ()) (fun _ _ h ↦ h) T
  rw [hP] at h
  exact linearizable_mono h fun _ _ ⟨_, _, _, ha, hb⟩ ↦ ha.trans hb.symm

end Local

end Ctx

end

end ProverAsm.Runtime
