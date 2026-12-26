module

public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Frame
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Stages

/-!
# What the concurrent absorbs keep

A configuration (`MerkleConf`) is the builder and each task's place (`AbsorbPc`); task `β` absorbs block
`β`. `Inv x B φ J` describes every configuration an interleaving of the absorbs' steps reaches, with
`B` the blocks begun and, as ghost state, each group's status at each stage (`φ`, `GS`): pending, held
by a task about to climb it, climbed by a task about to arrive with it, or arrived. It says:

- which nodes are written, exactly (`nodes`): the begun blocks' levels up to the cut, and the band of
  every climbed or arrived group; each the specification's (`good`);
- each unit's count, exactly (`count`): its arrived groups' nodes, and nothing at other levels
  (`count0`);
- a group is held only once available (`rng`: its block begun, or every group of its unit arrived),
  and an available group is not pending (`live`): the arrival that completes a unit holds it;
- a holder stands where `complete` would (`held`, `climbed`), holds one group (`inj`), and a begun
  task holds a group or is done (`done`).

A configuration with no holder (`Quiescent`) is fixed by `B`: its builder is the same for every such
configuration (`Inv.builder_eq`). `Inv.begin` shows that a claimed block's step keeps the invariant.
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters LeanVM.Semantics
  LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-- A group's status. -/
inductive GS where
  | pend
  | held (t : Nat)
  | climbed (t : Nat)
  | arr
  deriving DecidableEq

/-- Task `t` holds the group: about to climb it or to arrive with it. -/
def GS.Holds : GS → Nat → Prop
  | .held t', t => t' = t
  | .climbed t', t => t' = t
  | _, _ => False

/-- The group's band is written: climbed or arrived. -/
def GS.Climbed : GS → Prop
  | .climbed _ => True
  | .arr => True
  | _ => False

theorem GS.ne_pend_of_holds {x : GS} {t : Nat} (h : x.Holds t) : x ≠ .pend := by
  cases x <;> simp_all [GS.Holds]

/-- A configuration: the builder, and each task's place. -/
abbrev MerkleConf := Builder × (Nat → AbsorbPc)

/-- The data of the absorbs: the tree's shape, the permutation, the specification's word, the leaf
hasher, and the blocks' rows, which hash to the word's leaves. -/
structure Ctx where
  sh : Shape
  π : KeccakState → KeccakState
  word : Word
  lh : LeafHasher
  rows : Nat → List (List UInt8)
  rows_len : ∀ β, (rows β).length = 2 ^ sh.b
  leaf : ∀ β < 2 ^ (sh.h - sh.b), ∀ i < 2 ^ sh.b,
    lh.hash π ((rows β).getD i []) = specNode π word 0 (β * 2 ^ sh.b + i)

/-- Task `t`'s place set to `p`. -/
def upd (pcs : Nat → AbsorbPc) (t : Nat) (p : AbsorbPc) : Nat → AbsorbPc :=
  fun t' ↦ if t' = t then p else pcs t'

/-- Status `v` for group `g` of stage `s`. -/
def setφ (φ : Nat → Nat → GS) (s g : Nat) (v : GS) : Nat → Nat → GS :=
  fun s' g' ↦ if s' = s ∧ g' = g then v else φ s' g'

theorem setφ_same (φ : Nat → Nat → GS) (s g : Nat) (v : GS) : setφ φ s g v s g = v := by
  simp [setφ]

theorem setφ_other {φ : Nat → Nat → GS} {s g s' g' : Nat} (v : GS) (h : ¬ (s' = s ∧ g' = g)) :
    setφ φ s g v s' g' = φ s' g' := by
  simp only [setφ]; rw [ite_eq_right h]

/-- No task holds a group. -/
def Quiescent (φ : Nat → Nat → GS) : Prop := ∀ s g t, ¬ (φ s g).Holds t

namespace Ctx

variable (cx : Ctx)

/-- Node `i` of level `j ≤ c` lies in block `β`. -/
def inBlock (β j i : Nat) : Prop :=
  j ≤ cx.sh.c ∧ β * 2 ^ cx.sh.b / 2 ^ j ≤ i ∧ i < (β * 2 ^ cx.sh.b + 2 ^ cx.sh.b) / 2 ^ j

/-- Node `i` of level `j` lies in the band that group `g` of stage `s` climbs. -/
def inBand (s g j i : Nat) : Prop :=
  ∃ d, 1 ≤ d ∧ d ≤ cx.sh.bandH s ∧ j = cx.sh.L s + d ∧ g * 2 ^ cx.sh.K s / 2 ^ d ≤ i ∧
    i < (g * 2 ^ cx.sh.K s + 2 ^ cx.sh.K s) / 2 ^ d

/-- Group `g` of stage `s` is available: its block begun, or every group of its unit arrived. -/
def avail (B : Nat → Bool) (φ : Nat → Nat → GS) : Nat → Nat → Prop
  | 0, g => B g = true
  | s + 1, g => ∀ g' < cx.sh.R s, φ s (g * cx.sh.R s + g') = .arr

/-- The arrived groups of unit `u` of stage `s`. -/
def cnt (φ : Nat → Nat → GS) (s u : Nat) : Nat :=
  (List.range (cx.sh.R s)).countP fun g' ↦ φ s (u * cx.sh.R s + g') == .arr

/-- **The invariant of the concurrent absorbs**: see the module docstring. -/
structure Inv (x : MerkleConf) (B : Nat → Bool) (φ : Nat → Nat → GS) (J : Nat → Bool) : Prop where
  numLeaves : x.1.numLeaves = 2 ^ cx.sh.h
  lanes : x.1.lanes = cx.sh.lanes
  cut : x.1.cut = cx.sh.c
  leaves : x.1.leaves = cx.lh
  good : Good cx.π cx.word x.1
  blocks : ∀ β, B β = true → β < 2 ^ (cx.sh.h - cx.sh.b)
  rng : ∀ s g, φ s g ≠ .pend → cx.sh.IsStage s ∧ g < cx.sh.G s ∧ cx.avail B φ s g
  top : ∀ s g t, φ s g = .climbed t → ¬ cx.sh.Top s
  live : ∀ s g, cx.sh.IsStage s → g < cx.sh.G s → cx.avail B φ s g → φ s g ≠ .pend
  base : ∀ s g, φ s g ≠ .pend → ∀ i, g * 2 ^ cx.sh.K s ≤ i → i < g * 2 ^ cx.sh.K s + 2 ^ cx.sh.K s →
    x.1.Written (cx.sh.L s) i
  held : ∀ s g t, φ s g = .held t →
    x.2 t = .node (64 - s) (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s)
  climbed : ∀ s g t, φ s g = .climbed t →
    x.2 t = .arrive (64 - (s + 1)) (cx.sh.L s + cx.sh.H s) (g * 2 ^ (cx.sh.K s - cx.sh.H s))
      (2 ^ (cx.sh.K s - cx.sh.H s))
  inj : ∀ s g s' g' t, (φ s g).Holds t → (φ s' g').Holds t → s = s' ∧ g = g'
  task : ∀ s g t, (φ s g).Holds t → B t = true ∧ J t = true
  done : ∀ t, J t = true → B t = true → (∃ s g, (φ s g).Holds t) ∨ x.2 t = .done
  count : ∀ s u, cx.sh.IsStage s → ¬ cx.sh.Top s →
    x.1.units (cx.sh.L s + cx.sh.H s) u = 2 ^ (cx.sh.K s - cx.sh.H s) * cx.cnt φ s u
  count0 : ∀ l u, (∀ s, cx.sh.IsStage s → ¬ cx.sh.Top s → l ≠ cx.sh.L s + cx.sh.H s) →
    x.1.units l u = 0
  nodes : ∀ j i, x.1.Written j i ↔
    (∃ β, B β = true ∧ cx.inBlock β j i) ∨ ∃ s g, (φ s g).Climbed ∧ cx.inBand s g j i

/-- A claimed block's step: task `β` begins absorbing block `β` (its leaves). -/
def beginStep (β : Nat) (x : MerkleConf) : MerkleConf :=
  ((absorbStep cx.π (.claimed (β * 2 ^ cx.sh.b) (cx.rows β)) x.1).1,
    upd x.2 β (absorbStep cx.π (.claimed (β * 2 ^ cx.sh.b) (cx.rows β)) x.1).2)

/-- A later step of task `t`. -/
def advStep (t : Nat) (x : MerkleConf) : MerkleConf :=
  ((absorbStep cx.π (x.2 t) x.1).1, upd x.2 t (absorbStep cx.π (x.2 t) x.1).2)

variable {cx}

theorem G_zero : cx.sh.G 0 = 2 ^ (cx.sh.h - cx.sh.b) := by
  unfold Shape.G; rw [Shape.L_zero, Shape.K_zero]
  have := cx.sh.c_le_b
  congr 1; omega

/-! ## No holder: the builder is fixed -/

theorem Inv.arr_iff {x : MerkleConf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool}
    (hI : cx.Inv x B φ J) (hq : Quiescent φ) (s g : Nat) :
    φ s g = .arr ↔ cx.sh.IsStage s ∧ g < cx.sh.G s ∧ cx.avail B φ s g := by
  constructor
  · intro h; exact hI.rng s g (by rw [h]; exact GS.noConfusion)
  · rintro ⟨h1, h2, h3⟩
    have hne := hI.live s g h1 h2 h3
    cases hφ : φ s g with
    | pend => exact absurd hφ hne
    | held t => exact absurd (show (φ s g).Holds t by rw [hφ]; rfl) (hq s g t)
    | climbed t => exact absurd (show (φ s g).Holds t by rw [hφ]; rfl) (hq s g t)
    | arr => rfl

theorem Inv.pend_or_arr {x : MerkleConf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool}
    (_ : cx.Inv x B φ J) (hq : Quiescent φ) (s g : Nat) : φ s g = .pend ∨ φ s g = .arr := by
  cases hφ : φ s g with
  | pend => exact .inl rfl
  | held t => exact absurd (show (φ s g).Holds t by rw [hφ]; rfl) (hq s g t)
  | climbed t => exact absurd (show (φ s g).Holds t by rw [hφ]; rfl) (hq s g t)
  | arr => exact .inr rfl

/-- Without holders, the statuses are fixed by the begun blocks. -/
theorem Inv.φ_eq {x y : MerkleConf} {B : Nat → Bool} {φ φ' : Nat → Nat → GS} {J J' : Nat → Bool}
    (hx : cx.Inv x B φ J) (hy : cx.Inv y B φ' J') (qx : Quiescent φ) (qy : Quiescent φ') :
    ∀ s g, φ s g = φ' s g := by
  intro s
  induction s with
  | zero =>
    intro g
    have h := (hx.arr_iff qx 0 g).trans (hy.arr_iff qy 0 g).symm
    rcases hx.pend_or_arr qx 0 g with h1 | h1 <;> rcases hy.pend_or_arr qy 0 g with h2 | h2 <;>
      simp_all
  | succ s ih =>
    intro g
    have hav : cx.avail B φ (s + 1) g ↔ cx.avail B φ' (s + 1) g := by
      simp only [avail, ih]
    have h : φ (s + 1) g = .arr ↔ φ' (s + 1) g = .arr := by
      rw [hx.arr_iff qx, hy.arr_iff qy, hav]
    rcases hx.pend_or_arr qx (s + 1) g with h1 | h1 <;>
      rcases hy.pend_or_arr qy (s + 1) g with h2 | h2 <;> simp_all

theorem builder_ext {a b : Builder} (h1 : a.numLeaves = b.numLeaves) (h2 : a.cut = b.cut)
    (h3 : a.leaves = b.leaves) (h4 : a.lanes = b.lanes) (h5 : a.nodes = b.nodes)
    (h6 : a.units = b.units) : a = b := by
  cases a; cases b; simp_all

/-- **Without holders, the builder is fixed by the begun blocks.** -/
theorem Inv.builder_eq {x y : MerkleConf} {B : Nat → Bool} {φ φ' : Nat → Nat → GS} {J J' : Nat → Bool}
    (hx : cx.Inv x B φ J) (hy : cx.Inv y B φ' J') (qx : Quiescent φ) (qy : Quiescent φ') :
    x.1 = y.1 := by
  have hφ : φ = φ' := funext fun s ↦ funext fun g ↦ hx.φ_eq hy qx qy s g
  subst hφ
  refine builder_ext (hx.numLeaves.trans hy.numLeaves.symm) (hx.cut.trans hy.cut.symm)
    (hx.leaves.trans hy.leaves.symm) (hx.lanes.trans hy.lanes.symm) ?_ ?_
  · funext j i
    have hw : x.1.Written j i ↔ y.1.Written j i := (hx.nodes j i).trans (hy.nodes j i).symm
    cases hxn : x.1.nodes j i with
    | none =>
      cases hyn : y.1.nodes j i with
      | none => rfl
      | some v => exact absurd (hw.mpr (by simp [Written, hyn])) (by simp [Written, hxn])
    | some v =>
      cases hyn : y.1.nodes j i with
      | none => exact absurd (hw.mp (by simp [Written, hxn])) (by simp [Written, hyn])
      | some w => rw [hx.good j i v hxn, hy.good j i w hyn]
  · funext l u
    by_cases hl : ∃ s, cx.sh.IsStage s ∧ ¬ cx.sh.Top s ∧ l = cx.sh.L s + cx.sh.H s
    · obtain ⟨s, h1, h2, rfl⟩ := hl
      rw [hx.count s u h1 h2, hy.count s u h1 h2]
    · have h : ∀ s, cx.sh.IsStage s → ¬ cx.sh.Top s → l ≠ cx.sh.L s + cx.sh.H s :=
        fun s h1 h2 h3 ↦ hl ⟨s, h1, h2, h3⟩
      rw [hx.count0 l u h, hy.count0 l u h]

/-- The invariant of a quiescent configuration does not see the job, nor the tasks' places. -/
theorem Inv.retarget {x : MerkleConf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool}
    (hI : cx.Inv x B φ J) (hq : Quiescent φ) (pcs : Nat → AbsorbPc) (J' : Nat → Bool)
    (hJ' : ∀ t, J' t = true → B t = false) : cx.Inv (x.1, pcs) B φ J' where
  numLeaves := hI.numLeaves
  lanes := hI.lanes
  cut := hI.cut
  leaves := hI.leaves
  good := hI.good
  blocks := hI.blocks
  rng := hI.rng
  top := hI.top
  live := hI.live
  base := hI.base
  held := fun s g t h ↦ absurd (show (φ s g).Holds t by rw [h]; rfl) (hq s g t)
  climbed := fun s g t h ↦ absurd (show (φ s g).Holds t by rw [h]; rfl) (hq s g t)
  inj := fun s g _ _ t h ↦ absurd h (hq s g t)
  task := fun s g t h ↦ absurd h (hq s g t)
  done := fun t hJ hB ↦ absurd hB (by rw [hJ' t hJ]; decide)
  count := hI.count
  count0 := hI.count0
  nodes := hI.nodes

/-! ## The claim and a claimed block's step -/

/-- **A task not begun moves anywhere and keeps the invariant**: the claim's step, which changes only
its task's place. -/
theorem Inv.place {x : MerkleConf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool}
    (hI : cx.Inv x B φ J) {t : Nat} (hB : B t = false) (pc : AbsorbPc) :
    cx.Inv (x.1, upd x.2 t pc) B φ J := by
  have hne : ∀ t', B t' = true → t' ≠ t := fun t' h e ↦ by rw [e, hB] at h; cases h
  have hpc : ∀ t', B t' = true → upd x.2 t pc t' = x.2 t' := fun t' h ↦ by simp [upd, hne t' h]
  exact { hI with
    held := fun s g t' h ↦ by
      rw [show (x.1, upd x.2 t pc).2 t' = x.2 t' from hpc t' (hI.task s g t' (by rw [h]; rfl)).1]
      exact hI.held s g t' h
    climbed := fun s g t' h ↦ by
      rw [show (x.1, upd x.2 t pc).2 t' = x.2 t' from hpc t' (hI.task s g t' (by rw [h]; rfl)).1]
      exact hI.climbed s g t' h
    done := fun t' hJ hb ↦ by
      rw [show (x.1, upd x.2 t pc).2 t' = x.2 t' from hpc t' hb]
      exact hI.done t' hJ hb }

/-- **A claimed block's step keeps the invariant**: block `β` of the job, not begun, in the tree,
begins, and its group at stage `0` is held by its task. -/
theorem Inv.begin {x : MerkleConf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool}
    (hI : cx.Inv x B φ J) {β : Nat} (hJ : J β = true) (hB : B β = false)
    (hβ : β < 2 ^ (cx.sh.h - cx.sh.b)) :
    cx.Inv (cx.beginStep β x) (fun β' ↦ B β' || β' == β) (setφ φ 0 β (.held β)) J := by
  obtain ⟨hpc, hst, hw⟩ := start_exact (π := cx.π) (β := β) x.1 (cx.rows β) (cx.rows_len β)
    hI.cut cx.sh.c_le_b cx.sh.c_le
  have hcb := cx.sh.c_le_b
  -- The group was pending, and its task held nothing.
  have hpend : φ 0 β = .pend := by
    refine Decidable.byContradiction fun h ↦ ?_
    have := (hI.rng 0 β h).2.2
    simp only [avail] at this
    rw [hB] at this; exact Bool.false_ne_true this
  have hnot : ∀ s g, ¬ (φ s g).Holds β := fun s g h ↦ by
    have := (hI.task s g β h).1; rw [hB] at this; exact Bool.false_ne_true this
  have hB' : ∀ t, ((fun β' ↦ B β' || β' == β) t = true) ↔ B t = true ∨ t = β := by
    intro t; simp
  -- Away from the new group, the statuses are the old ones.
  have hφ : ∀ s g, ¬ (s = 0 ∧ g = β) → setφ φ 0 β (.held β) s g = φ s g :=
    fun s g h ↦ setφ_other _ h
  have harr : ∀ s g, setφ φ 0 β (.held β) s g = .arr ↔ φ s g = .arr := by
    intro s g
    by_cases h : s = 0 ∧ g = β
    · obtain ⟨rfl, hg⟩ := h; subst g; rw [setφ_same, hpend]; simp
    · rw [hφ s g h]
  have hclimbed : ∀ s g, (setφ φ 0 β (.held β) s g).Climbed ↔ (φ s g).Climbed := by
    intro s g
    by_cases h : s = 0 ∧ g = β
    · obtain ⟨rfl, hg⟩ := h; subst g; rw [setφ_same, hpend]; simp [GS.Climbed]
    · rw [hφ s g h]
  have havail : ∀ s g, cx.avail (fun β' ↦ B β' || β' == β) (setφ φ 0 β (.held β)) s g ↔
      cx.avail B φ s g ∨ (s = 0 ∧ g = β) := by
    intro s g
    cases s with
    | zero => simp only [avail, hB']; simp
    | succ s => simp only [avail, harr]; simp
  have hcnt : ∀ s u, cx.cnt (setφ φ 0 β (.held β)) s u = cx.cnt φ s u := by
    intro s u; unfold cnt; congr 1; funext g'; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, harr]
  have hun : (cx.beginStep β x).1.units = x.1.units := by
    show (absorbStep cx.π (.claimed (β * 2 ^ cx.sh.b) (cx.rows β)) x.1).1.units = _
    rw [hst]
  have hpcs : ∀ t, t ≠ β → (cx.beginStep β x).2 t = x.2 t := fun t ht ↦ by
    show upd x.2 β _ t = _; simp [upd, ht]
  have hpcβ : (cx.beginStep β x).2 β = .node 64 cx.sh.c (β * 2 ^ (cx.sh.b - cx.sh.c)) (2 ^ (cx.sh.b - cx.sh.c)) := by
    show upd x.2 β _ β = _; simp only [upd, ite_true]; exact hpc
  have hW : ∀ j i, (cx.beginStep β x).1.Written j i ↔ x.1.Written j i ∨ cx.inBlock β j i := hw
  refine {
    numLeaves := ?_, lanes := ?_, cut := ?_, leaves := ?_, good := ?_, blocks := ?_, rng := ?_,
    top := ?_, live := ?_, base := ?_, held := ?_, climbed := ?_, inj := ?_, task := ?_,
    done := ?_, count := ?_, count0 := ?_, nodes := ?_ }
  · exact (congrArg Builder.numLeaves hst).trans hI.numLeaves
  · exact (congrArg Builder.lanes hst).trans hI.lanes
  · exact (congrArg Builder.cut hst).trans hI.cut
  · exact (congrArg Builder.leaves hst).trans hI.leaves
  · -- The block's nodes are the specification's.
    show Good cx.π cx.word (absorbStep cx.π (.claimed (β * 2 ^ cx.sh.b) (cx.rows β)) x.1).1
    have hleaf : ∀ i < (cx.rows β).length, x.1.leaves.hash cx.π ((cx.rows β).getD i []) =
        specNode cx.π cx.word 0 (β * 2 ^ cx.sh.b + i) := by
      intro i hi; rw [hI.leaves]; exact cx.leaf β hβ i (cx.rows_len β ▸ hi)
    have h1 := good_hashLeaves hI.good (β * 2 ^ cx.sh.b) (cx.rows β) hleaf
    have hfold : ∀ (c : Nat) (ks : List Nat) (st' : Builder), Good cx.π cx.word st' →
        Good cx.π cx.word (ks.foldl (fun st k ↦ st.climb cx.π 0 (β * 2 ^ cx.sh.b + k * c) c st.cut) st') := by
      intro c ks
      induction ks with
      | nil => intro st' h'; exact h'
      | cons k ks ih => intro st' h'; rw [List.foldl_cons]; exact ih _ (good_climb h' _ _ _ _)
    simp only [absorbStep]
    split
    · exact h1
    · exact hfold _ _ _ h1
  · intro t ht
    rcases (hB' t).mp ht with h | rfl
    · exact hI.blocks t h
    · exact hβ
  · intro s g hne
    by_cases h : s = 0 ∧ g = β
    · obtain ⟨rfl, hg⟩ := h; subst g
      exact ⟨Shape.isStage_zero, by rw [G_zero]; exact hβ, (havail 0 β).mpr (.inr ⟨rfl, rfl⟩)⟩
    · rw [hφ s g h] at hne
      obtain ⟨h1, h2, h3⟩ := hI.rng s g hne
      exact ⟨h1, h2, (havail s g).mpr (.inl h3)⟩
  · intro s g t hc
    by_cases h : s = 0 ∧ g = β
    · obtain ⟨rfl, hg⟩ := h; subst g; rw [setφ_same] at hc; cases hc
    · rw [hφ s g h] at hc; exact hI.top s g t hc
  · intro s g h1 h2 h3
    by_cases h : s = 0 ∧ g = β
    · obtain ⟨rfl, hg⟩ := h; subst g; rw [setφ_same]; exact GS.noConfusion
    · rw [hφ s g h]
      rcases (havail s g).mp h3 with h3 | h3
      · exact hI.live s g h1 h2 h3
      · exact absurd h3 h
  · intro s g hne i h1 h2
    by_cases h : s = 0 ∧ g = β
    · obtain ⟨rfl, hg⟩ := h; subst g
      refine (hW _ i).mpr (.inr ⟨Nat.le_refl _, ?_, ?_⟩)
      · rw [Shape.L_zero, pow_mul_div_pow hcb]; exact h1
      · rw [Shape.L_zero, show β * 2 ^ cx.sh.b + 2 ^ cx.sh.b = (β + 1) * 2 ^ cx.sh.b by
          rw [Nat.succ_mul], pow_mul_div_pow hcb, Nat.succ_mul]; exact h2
    · rw [hφ s g h] at hne
      exact (hW _ i).mpr (.inl (hI.base s g hne i h1 h2))
  · intro s g t hh
    by_cases h : s = 0 ∧ g = β
    · obtain ⟨rfl, hg⟩ := h; subst g
      rw [setφ_same] at hh; cases hh
      exact hpcβ
    · rw [hφ s g h] at hh
      have ht : t ≠ β := fun e ↦ hnot s g (by rw [hh, e]; rfl)
      rw [hpcs t ht]; exact hI.held s g t hh
  · intro s g t hh
    by_cases h : s = 0 ∧ g = β
    · obtain ⟨rfl, hg⟩ := h; subst g; rw [setφ_same] at hh; cases hh
    · rw [hφ s g h] at hh
      have ht : t ≠ β := fun e ↦ hnot s g (by rw [hh, e]; rfl)
      rw [hpcs t ht]; exact hI.climbed s g t hh
  · intro s g s' g' t h1 h2
    by_cases ha : s = 0 ∧ g = β <;> by_cases hb : s' = 0 ∧ g' = β
    · exact ⟨ha.1.trans hb.1.symm, ha.2.trans hb.2.symm⟩
    · obtain ⟨rfl, hg⟩ := ha; subst g
      rw [setφ_same] at h1; cases h1
      rw [hφ _ _ hb] at h2; exact absurd h2 (hnot _ _)
    · obtain ⟨rfl, hg⟩ := hb; subst g'
      rw [setφ_same] at h2; cases h2
      rw [hφ _ _ ha] at h1; exact absurd h1 (hnot _ _)
    · rw [hφ _ _ ha] at h1; rw [hφ _ _ hb] at h2; exact hI.inj _ _ _ _ _ h1 h2
  · intro s g t hh
    by_cases h : s = 0 ∧ g = β
    · obtain ⟨rfl, hg⟩ := h; subst g; rw [setφ_same] at hh; cases hh
      exact ⟨(hB' β).mpr (.inr rfl), hJ⟩
    · rw [hφ s g h] at hh
      obtain ⟨h1, h2⟩ := hI.task s g t hh
      exact ⟨(hB' t).mpr (.inl h1), h2⟩
  · intro t hJt hBt
    by_cases ht : t = β
    · subst ht; exact .inl ⟨0, t, by rw [setφ_same]; rfl⟩
    · rcases (hB' t).mp hBt with hBt | ht'
      · rcases hI.done t hJt hBt with ⟨s, g, hh⟩ | hd
        · have h : ¬ (s = 0 ∧ g = β) := fun ⟨e1, e2⟩ ↦ by
            subst e1; subst e2; rw [hpend] at hh; exact hh
          exact .inl ⟨s, g, by rw [hφ s g h]; exact hh⟩
        · exact .inr (by rw [hpcs t ht]; exact hd)
      · exact absurd ht' ht
  · intro s u h1 h2; rw [hun, hcnt]; exact hI.count s u h1 h2
  · intro l u h; rw [hun]; exact hI.count0 l u h
  · intro j i
    rw [hW, hI.nodes]
    simp only [hB', hclimbed]
    constructor
    · rintro ((⟨β', h1, h2⟩ | h) | h)
      · exact .inl ⟨β', .inl h1, h2⟩
      · exact .inr h
      · exact .inl ⟨β, .inr rfl, h⟩
    · rintro (⟨β', h1 | rfl, h2⟩ | h)
      · exact .inl (.inl ⟨β', h1, h2⟩)
      · exact .inr h2
      · exact .inl (.inr h)

end Ctx

end

end ProverAsm.Runtime
