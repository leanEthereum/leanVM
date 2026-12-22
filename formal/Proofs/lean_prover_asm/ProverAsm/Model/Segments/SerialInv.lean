module

public import ProverAsm.Model.Segments.SerialClean

/-!
# The serial run keeps its counts bounded and its linked cells linked

Two invariants of `Mem`, kept by each of its operations and so by the serial run, as
`SerialClean.lean` does for `Mem.Clean`:

- `Mem.CountsLe`: no cell's access count passes the highest count `counts`;
- `Mem.LinkedLinks`: a linked cell has a link.

`Mem.SerialOk` bundles them with `Mem.Clean`: what the run with segments carries from state to
state (`loops_spec`) and assumes at a dispatch's start (`DispatchSoundRel`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover

@[expose] public section

namespace Mem

variable {T : Type} {m m' : Mem T}

/-- **No count past `counts`**: every cell's access count is at most the highest count. -/
def CountsLe (m : Mem T) : Prop := ∀ k, (m.cells k).count ≤ m.counts

/-- **A linked cell has a link.** -/
def LinkedLinks (m : Mem T) : Prop := ∀ x, (m.cells x).state = .linked → ∃ z, z ∈ m.links x

/-- What the run with segments carries of the serial memory: nothing past `used`, no count past
`counts`, and a link at every linked cell. -/
def SerialOk (m : Mem T) : Prop := m.Clean ∧ m.CountsLe ∧ m.LinkedLinks

theorem counts_ensure (m : Mem T) (c : Nat) : (m.ensure c).counts = m.counts := by
  unfold Mem.ensure Mem.grow Mem.reserve; split <;> rfl

/-! ## Counts -/

/-- `m'` has `m`'s counts and highest count. -/
def SameCounts (m m' : Mem T) : Prop :=
  (∀ i, (m'.cells i).count = (m.cells i).count) ∧ m'.counts = m.counts

theorem SameCounts.refl (m : Mem T) : SameCounts m m := ⟨fun _ ↦ rfl, rfl⟩

theorem SameCounts.trans {m1 m2 m3 : Mem T} (h1 : SameCounts m1 m2) (h2 : SameCounts m2 m3) :
    SameCounts m1 m3 :=
  ⟨fun i ↦ (h2.1 i).trans (h1.1 i), h2.2.trans h1.2⟩

theorem SameCounts.countsLe (h : SameCounts m m') (hm : m.CountsLe) : m'.CountsLe := fun k ↦ by
  rw [h.1 k, h.2]; exact hm k

theorem sameCounts_ensure (m : Mem T) (c : Nat) : SameCounts m (m.ensure c) :=
  ⟨fun i ↦ by rw [Execute.Mem.cells_ensure], counts_ensure m c⟩

theorem sameCounts_store {c : Nat} {v : E} {b : Bool} (h : m.store c v = .ok (b, m')) :
    SameCounts m m' := by
  rw [Execute.store_eq] at h
  split at h
  · cases h
  · cases h
    refine ⟨fun i ↦ ?_, counts_ensure m c⟩
    simp only [Execute.Mem.cells_setCell, Execute.Mem.cells_ensure]
    split <;> simp_all

theorem sameCounts_spreadTo {v : E} : ∀ {ps todo todo' : List Nat} {m m' : Mem T},
    Mem.spreadTo v ps (todo, m) = .ok (todo', m') → SameCounts m m'
  | [], _, _, _, _, h => by cases h; exact .refl _
  | p :: ps, todo, todo', m, m', h => by
    rw [Execute.Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i b m1 hst
      exact (sameCounts_store hst).trans (sameCounts_spreadTo h)

theorem sameCounts_spreadLoop {v : E} : ∀ (n : Nat) {todo : List Nat} {m m' : Mem T},
    Mem.spreadLoop v n todo m = .ok m' → SameCounts m m'
  | 0, _, _, _, h => by cases h; exact .refl _
  | n + 1, todo, m, m', h => by
    rcases todo with _ | ⟨q, todo⟩
    · rw [Execute.Mem.spreadLoop_nil] at h; cases h; exact .refl _
    · rw [Execute.Mem.spreadLoop_cons] at h
      split at h
      · cases h
      · rename_i todo1 m1 hst
        exact (SameCounts.refl m : SameCounts m (m.setLinks q [])).trans
          ((sameCounts_spreadTo hst).trans (sameCounts_spreadLoop n h))

theorem sameCounts_put {c : Nat} {v : E} (h : m.put c v = .ok m') : SameCounts m m' := by
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b m1 hst
    have h1 := sameCounts_store hst
    split at h
    · exact h1.trans (sameCounts_spreadLoop _ h)
    · cases h; exact h1

theorem sameCounts_linkTo (m : Mem T) (x y : Nat) : SameCounts m (m.linkTo x y) := by
  unfold Mem.linkTo
  dsimp only
  refine (sameCounts_ensure m x).trans ?_
  split
  · refine ⟨fun i ↦ ?_, rfl⟩
    simp only [Execute.Mem.cells_setLinks, Execute.Mem.cells_setCell]
    split <;> simp_all
  · exact .refl _

theorem CountsLe.put {c : Nat} {v : E} (h : m.CountsLe) (hs : m.put c v = .ok m') :
    m'.CountsLe := (sameCounts_put hs).countsLe h

theorem CountsLe.link (h : m.CountsLe) (a b : Nat) : (m.link a b).CountsLe :=
  (sameCounts_linkTo _ b a).countsLe ((sameCounts_linkTo m a b).countsLe h)

theorem read_counts (m : Mem T) (c : Nat) :
    (m.read c).2.2.counts = max m.counts ((m.cells c).count + 1) := by
  unfold Mem.read
  dsimp only
  split <;> simp only [Execute.Mem.cells_ensure] <;>
    exact congrArg (fun x ↦ max x ((m.cells c).count + 1)) (counts_ensure m c)

theorem bump_counts (m : Mem T) (c : Nat) :
    (m.bump c).2.counts = max m.counts ((m.cells c).count + 1) := by
  unfold Mem.bump
  simp [counts_ensure]

theorem CountsLe.read (h : m.CountsLe) (c : Nat) : (m.read c).2.2.CountsLe := by
  intro k
  rw [Execute.read_cells, read_counts]
  split
  · subst_vars; exact le_max_right _ _
  · exact le_trans (h k) (le_max_left _ _)

theorem CountsLe.bump (h : m.CountsLe) (c : Nat) : (m.bump c).2.CountsLe := by
  intro k
  rw [Execute.bump_cells, bump_counts]
  split
  · subst_vars; exact le_max_right _ _
  · exact le_trans (h k) (le_max_left _ _)

theorem CountsLe.derefCell {a2 a3 : Nat} (h : m.CountsLe) (hs : m.derefCell a2 a3 = .ok m') :
    m'.CountsLe := by
  unfold Mem.derefCell at hs
  split at hs
  · exact h.put hs
  · split at hs
    · exact h.put hs
    · cases hs; exact h.link a2 a3

/-! ## Linked cells -/

theorem LinkedLinks.ensure (h : m.LinkedLinks) (c : Nat) : (m.ensure c).LinkedLinks := by
  intro x hx
  rw [Execute.Mem.cells_ensure] at hx
  rw [Execute.Mem.links_ensure]
  exact h x hx

/-- A store writes its cell and keeps the links. -/
theorem LinkedLinks.store {c : Nat} {v : E} {b : Bool} (h : m.LinkedLinks)
    (hs : m.store c v = .ok (b, m')) :
    m'.LinkedLinks ∧ (m'.cells c).state = .written ∧ ∀ i, i ≠ c → m'.cells i = m.cells i := by
  rw [Execute.store_eq] at hs
  split at hs
  · cases hs
  · cases hs
    refine ⟨fun x hx ↦ ?_, by simp, fun i hi ↦ by simp [hi]⟩
    simp only [Execute.Mem.cells_setCell, Execute.Mem.cells_ensure] at hx
    split at hx
    · cases hx
    · simpa using h x hx

/-- A pass of `spread` keeps a link at every linked cell, and its stack unlinked. -/
theorem LinkedLinks.spreadTo {v : E} : ∀ {ps todo todo' : List Nat} {m m' : Mem T},
    m.LinkedLinks → (∀ c ∈ todo, (m.cells c).state ≠ .linked) →
    Mem.spreadTo v ps (todo, m) = .ok (todo', m') →
    m'.LinkedLinks ∧ ∀ c ∈ todo', (m'.cells c).state ≠ .linked
  | [], _, _, _, _, h, ht, hs => by cases hs; exact ⟨h, ht⟩
  | p :: ps, todo, todo', m, m', h, ht, hs => by
    rw [Execute.Mem.spreadTo_cons] at hs
    split at hs
    · cases hs
    · rename_i b m1 hst
      obtain ⟨h1, hp, hother⟩ := h.store hst
      refine LinkedLinks.spreadTo h1 ?_ hs
      have ht1 : ∀ c ∈ todo, (m1.cells c).state ≠ .linked := fun c hc ↦ by
        by_cases hcp : c = p
        · subst hcp; rw [hp]; exact fun h ↦ by cases h
        · rw [hother c hcp]; exact ht c hc
      split
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · rw [hp]; exact fun h ↦ by cases h
        · exact ht1 c hc
      · exact ht1

theorem LinkedLinks.spreadLoop {v : E} : ∀ (n : Nat) {todo : List Nat} {m m' : Mem T},
    m.LinkedLinks → (∀ c ∈ todo, (m.cells c).state ≠ .linked) →
    Mem.spreadLoop v n todo m = .ok m' → m'.LinkedLinks
  | 0, _, _, _, h, _, hs => by cases hs; exact h
  | n + 1, todo, m, m', h, ht, hs => by
    rcases todo with _ | ⟨q, todo⟩
    · rw [Execute.Mem.spreadLoop_nil] at hs; cases hs; exact h
    · rw [Execute.Mem.spreadLoop_cons] at hs
      split at hs
      · cases hs
      · rename_i todo1 m1 hst
        -- The cell taken off the stack is not linked, so clearing its links keeps the invariant.
        have hq : (m.setLinks q []).LinkedLinks := by
          intro x hx
          rw [Execute.Mem.cells_setLinks] at hx
          have hxq : x ≠ q := fun hxq ↦ ht q List.mem_cons_self (hxq ▸ hx)
          obtain ⟨z, hz⟩ := h x hx
          exact ⟨z, by simp [hxq, hz]⟩
        obtain ⟨h1, ht1⟩ := hq.spreadTo
          (fun c hc ↦ by rw [Execute.Mem.cells_setLinks]; exact ht c (List.mem_cons_of_mem _ hc))
          hst
        exact LinkedLinks.spreadLoop n h1 ht1 hs

theorem LinkedLinks.put {c : Nat} {v : E} (h : m.LinkedLinks) (hs : m.put c v = .ok m') :
    m'.LinkedLinks := by
  rw [Execute.put_eq] at hs
  split at hs
  · cases hs
  · rename_i b m1 hst
    obtain ⟨h1, hc, -⟩ := h.store hst
    split at hs
    · exact h1.spreadLoop _ (fun c' hc' ↦ by
        rw [List.mem_singleton.1 hc', hc]; exact fun h ↦ by cases h) hs
    · cases hs; exact h1

theorem LinkedLinks.linkTo (h : m.LinkedLinks) (x y : Nat) : (m.linkTo x y).LinkedLinks := by
  have he := h.ensure x
  unfold Mem.linkTo
  dsimp only
  generalize hm1 : (if ((m.ensure x).cells x).state = .unwritten then
    (m.ensure x).setCell x { (m.ensure x).cells x with state := .linked } else m.ensure x) = m1
  have hl1 : m1.links = (m.ensure x).links := by subst hm1; split <;> rfl
  have hc1 : ∀ i, i ≠ x → m1.cells i = (m.ensure x).cells i := by
    intro i hi; subst hm1; split <;> simp [hi]
  intro z hz
  by_cases hzx : z = x
  · subst hzx; exact ⟨y, by simp⟩
  · simp only [Execute.Mem.cells_setLinks, hc1 z hzx] at hz
    obtain ⟨w, hw⟩ := he z hz
    rw [Mem.links_ensure] at hw
    exact ⟨w, by simp [hzx, hl1, hw]⟩

theorem LinkedLinks.link (h : m.LinkedLinks) (a b : Nat) : (m.link a b).LinkedLinks :=
  (h.linkTo a b).linkTo b a

theorem LinkedLinks.read (h : m.LinkedLinks) (c : Nat) : (m.read c).2.2.LinkedLinks := by
  intro x hx
  rw [Execute.read_cells] at hx
  rw [Execute.read_links]
  split at hx
  · cases hx
  · exact h x hx

theorem LinkedLinks.bump (h : m.LinkedLinks) (c : Nat) : (m.bump c).2.LinkedLinks := by
  intro x hx
  rw [Execute.bump_cells] at hx
  rw [Execute.bump_links]
  split at hx
  · subst_vars
    have := h.ensure x x (by simpa using hx)
    rwa [Mem.links_ensure] at this
  · exact h x hx

theorem LinkedLinks.derefCell {a2 a3 : Nat} (h : m.LinkedLinks)
    (hs : m.derefCell a2 a3 = .ok m') : m'.LinkedLinks := by
  unfold Mem.derefCell at hs
  split at hs
  · exact h.put hs
  · split at hs
    · exact h.put hs
    · cases hs; exact h.link a2 a3

/-- The memory `execute_once` starts from has no count and no linked cell. -/
theorem serialOk_new (g : T) : (Mem.new g).SerialOk :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ Nat.le_refl 0, fun _ h ↦ by cases h⟩

theorem SerialOk.ensure (h : m.SerialOk) (c : Nat) : (m.ensure c).SerialOk :=
  ⟨h.1.ensure c, (sameCounts_ensure m c).countsLe h.2.1, h.2.2.ensure c⟩

theorem SerialOk.put {c : Nat} {v : E} (h : m.SerialOk) (hs : m.put c v = .ok m') :
    m'.SerialOk :=
  ⟨h.1.put hs, h.2.1.put hs, h.2.2.put hs⟩

end Mem

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Cell CellState Plan Run WalkState GPowTable Machine Preserves
  walkStep walkStep_eq_M walkStepM_pres)

@[expose] public section

variable {T : Type} [GPowTable T]

/-- `Mem`'s operations keep `SerialOk`. -/
theorem mem_serialOk_preserves : Preserves (M := Mem T) Mem.SerialOk where
  ensure _ c h := h.ensure c
  written _ _ h := h
  get _ _ h := h
  read _ c h := ⟨h.1.read c, h.2.1.read c, h.2.2.read c⟩
  put _ _ _ _ h hs := h.put hs
  bump _ c h := ⟨h.1.bump c, h.2.1.bump c, h.2.2.bump c⟩
  derefCell _ _ _ _ h hs := ⟨h.1.derefCell hs, h.2.1.derefCell hs, h.2.2.derefCell hs⟩
  row _ _ h := h
  gNote _ _ h := h
  gGrow _ _ h := h
  gPow _ _ h := h
  gLogBelow _ _ _ h := h

/-- `Mem`'s operations never lower the highest count. -/
theorem mem_countsGe_preserves (k : Nat) : Preserves (M := Mem T) fun m ↦ k ≤ m.counts where
  ensure m c h := by show k ≤ (m.ensure c).counts; rw [Mem.counts_ensure]; exact h
  written _ _ h := h
  get _ _ h := h
  read m c h := by
    show k ≤ (m.read c).2.2.counts
    rw [Mem.read_counts]; exact le_trans h (le_max_left _ _)
  put m c v m' h hs := by rw [(Mem.sameCounts_put hs).2]; exact h
  bump m c h := by
    show k ≤ (m.bump c).2.counts
    rw [Mem.bump_counts]; exact le_trans h (le_max_left _ _)
  derefCell m a b m' h hs := by
    change m.derefCell a b = .ok m' at hs
    unfold Mem.derefCell at hs
    split at hs
    · rw [(Mem.sameCounts_put hs).2]; exact h
    · split at hs
      · rw [(Mem.sameCounts_put hs).2]; exact h
      · cases hs
        show k ≤ ((m.linkTo a b).linkTo b a).counts
        rw [((Mem.sameCounts_linkTo m a b).trans (Mem.sameCounts_linkTo _ b a)).2]
        exact h
  row _ _ h := h
  gNote _ _ h := h
  gGrow _ _ h := h
  gPow _ _ h := h
  gLogBelow _ _ _ h := h

/-- The serial walk never lowers the highest count. -/
theorem walk_counts_le {plan : Plan} {stop : Stop} {x : WalkState T} {b : Bool} {t : WalkState T}
    (h : Walk (execInterp plan) stop x (.ok (b, t))) : x.1.counts ≤ t.1.counts := by
  generalize hr : (Except.ok (b, t) : Except Execute.ExecError (Bool × WalkState T)) = r at h
  have key : ∀ {y z : WalkState T}, (execInterp plan).step y = .ok z → ∀ k, k ≤ y.1.counts →
      k ≤ z.1.counts := fun hst k hk ↦
    walkStepM_pres (mem_countsGe_preserves k) hk ((walkStep_eq_M _ _ _ _).trans hst)
  suffices ∀ k, k ≤ x.1.counts → k ≤ t.1.counts from this _ le_rfl
  induction h with
  | halt => cases hr; exact fun _ h ↦ h
  | fault => cases hr
  | stopped => cases hr; exact fun _ h ↦ h
  | fail => cases hr
  | next _ _ hst _ ih => exact fun k hk ↦ ih hr k (key hst k hk)

/-- A pass of the serial loop keeps `SerialOk`. -/
theorem walkStep_serialOk {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run}
    {y : Mem T × Run × Array KeccakState} (hm : m.SerialOk) (hy : walkStep plan ks m r = .ok y) :
    y.1.SerialOk :=
  walkStepM_pres mem_serialOk_preserves hm ((walkStep_eq_M plan ks m r).trans hy)

/-- **The serial run keeps `SerialOk`.** -/
theorem reaches_serialOk {plan : Plan} {x t : WalkState T} (h : Reaches (execInterp plan) x t)
    (hx : x.1.SerialOk) : t.1.SerialOk := by
  induction h with
  | refl => exact hx
  | step _ hst _ ih => exact ih (walkStep_serialOk hx hst)

/-- The serial walk keeps `SerialOk`. -/
theorem walk_serialOk {plan : Plan} {stop : Stop} {x : WalkState T} {b : Bool} {t : WalkState T}
    (h : Walk (execInterp plan) stop x (.ok (b, t))) (hx : x.1.SerialOk) : t.1.SerialOk := by
  generalize hr : (Except.ok (b, t) : Except Execute.ExecError (Bool × WalkState T)) = r at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih => exact ih (walkStep_serialOk hx hst) hr

end

end ProverAsm.Model.Segments
