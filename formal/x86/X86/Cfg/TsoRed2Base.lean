module

public import X86.Cfg.TsoOwn

/-!
# Tools for the reduction from x86-TSO: forced outcomes, the frame on outcomes, the derivation's measure

* **Forced outcomes** (`step1_forced`): every outcome of Kraken's step satisfies every postcondition the step
  satisfies, so an outcome a proof picks (`Outcome`) is covered by any `step1` fact about the same state.
* **The frame on outcomes** (`frame_outcome`): with `KrakenFrame`, each outcome of a step on a larger memory is an
  `Outcome` of the step on the smaller one with the extension added back. This is how a TSO step on a thread's full
  view is matched with the disciplined SC step on its restricted view (`combines_restrict` builds the extension).
* **The measure** (`Succ`, `acc_of_eventually`): a derivation of `Eventually trans Q x` makes `x` accessible for the
  relation "a forced successor of a state where `Q` fails"; its transitive closure is then well founded at `x` too
  (`Acc.transGen`), which carries the simulation's outer induction across several SC steps at once.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- **Every outcome of an effect is forced**: it satisfies every postcondition the effect satisfies. -/
theorem Effects.All_forced {e : Effects} {P : MachineState → Prop} (h : e.All P) :
    e.All fun s0 ↦ ∀ P', e.All P' → P' s0 := by
  induction e with
  | done a => exact fun _ h' ↦ h'
  | undefined ret ih => exact fun v ↦ Effects.All_imp (ih v (h v)) fun _ hs P' h' ↦ hs P' (h' v)
  | require_read_access _ ok ih => exact Effects.All_imp (ih () h) fun _ hs P' h' ↦ hs P' h'
  | require_write_access _ ok ih => exact Effects.All_imp (ih () h) fun _ hs P' h' ↦ hs P' h'
  | require_exec_access _ ok ih => exact Effects.All_imp (ih () h) fun _ hs P' h' ↦ hs P' h'
  | _ => exact h

/-- Every outcome of Kraken's step is forced. -/
theorem step1_forced [Layout] [Labels] {e : Executable} {s : MachineState} {P : MachineState → Prop}
    (h : step1 e s P) : step1 e s fun s0 ↦ ∀ P', step1 e s P' → P' s0 :=
  Effects.All_forced h

/-- `d` restricted to `A` and `D` restricted to the rest combine to `D`, when `d` and `D` agree on `A`. -/
theorem combines_restrict {d D : DataMem} {A : BitVec 64 → Prop} (h : ∀ p, A p → d[p]? = D[p]?) :
    Combines (restrictTo d A) (restrictTo D fun p ↦ ¬ A p) D := by
  refine ⟨fun p hp ↦ ?_, fun p ↦ ?_⟩
  · change (restrictTo D fun p ↦ ¬ A p)[p]? = none
    change ((restrictTo d A)[p]?).isSome at hp
    by_cases ha : A p
    · exact getElem?_restrictTo_of_not (A := fun p ↦ ¬ A p) (fun hn ↦ hn ha)
    · rw [getElem?_restrictTo_of_not ha] at hp
      cases hp
  · change D[p]? = ((restrictTo d A)[p]?).or (restrictTo D fun p ↦ ¬ A p)[p]?
    by_cases ha : A p
    · rw [getElem?_restrictTo_of ha, getElem?_restrictTo_of_not (A := fun p ↦ ¬ A p) (fun hn ↦ hn ha), h p ha]
      cases D[p]? <;> rfl
    · rw [getElem?_restrictTo_of_not ha, getElem?_restrictTo_of (A := fun p ↦ ¬ A p) ha, Option.none_or]

/-! ## The measure of a derivation -/

/-- `x'` is a forced successor of `x`, a state where `Q` fails: every step `x` takes reaches it. -/
def Succ {S : Type} (trans : S → (S → Prop) → Prop) (Q : S → Prop) (x' x : S) : Prop :=
  ¬ Q x ∧ ∀ P, trans x P → P x'

/-- **A derivation is a measure**: what inevitably reaches `Q` is accessible for `Succ`. -/
theorem acc_of_eventually {S : Type} {trans : S → (S → Prop) → Prop} {Q : S → Prop} {x : S}
    (h : Eventually trans Q x) : Acc (Succ trans Q) x := by
  induction h with
  | done x hq => exact ⟨_, fun _ hy ↦ absurd hq hy.1⟩
  | step x mid ht _ ih => exact ⟨_, fun y hy ↦ ih y (hy.2 mid ht)⟩

/-- A forced successor inevitably reaches `Q` too. -/
theorem eventually_succ {S : Type} {trans : S → (S → Prop) → Prop} {Q : S → Prop} {x x' : S}
    (h : Eventually trans Q x) (hs : Succ trans Q x' x) : Eventually trans Q x' := by
  cases h with
  | done _ hq => exact absurd hq hs.1
  | step _ mid ht hm => exact hm x' (hs.2 mid ht)

/-- The same along several forced steps. -/
theorem eventually_transGen {S : Type} {trans : S → (S → Prop) → Prop} {Q : S → Prop} {x x' : S}
    (h : Eventually trans Q x) (hs : Relation.TransGen (Succ trans Q) x' x) : Eventually trans Q x' := by
  revert h
  induction hs with
  | single hs => exact fun h ↦ eventually_succ h hs
  | tail _ hs ih => exact fun h ↦ ih (eventually_succ h hs)

variable [Host]

/-- An outcome of a step that does not fault is an `Outcome` once it is forced. -/
theorem outcome_of_forced {s s0 : MachineState} {P : MachineState → Prop} (h : step1 Host.exe s P)
    (hf : ∀ P', step1 Host.exe s P' → P' s0) : Outcome s s0 :=
  ⟨step1_imp h fun _ _ ↦ trivial, hf⟩

/-- **The frame on outcomes**: each outcome of a step on `D`, which combines the step's memory with a disjoint `F`,
is an `Outcome` `s0` of the step on the smaller memory, with the same registers and program counter and `F` added
back to its memory. -/
theorem frame_outcome (hF : KrakenFrame) {s : MachineState} {F D : DataMem} {P : MachineState → Prop}
    (hc : Combines s.data.dmem F D) (h : step1 Host.exe s P) :
    step1 Host.exe ⟨{ s.data with dmem := D }, s.pc⟩ fun s' ↦ ∃ s0, Outcome s s0 ∧ P s0 ∧ s0.pc = s'.pc ∧
      { s'.data with dmem := s0.data.dmem } = s0.data ∧ Combines s0.data.dmem F s'.data.dmem :=
  step1_imp (hF s F D _ hc (step1_forced h)) fun _ ⟨s0, hf, hpc, hd, hcb⟩ ↦
    ⟨s0, outcome_of_forced h hf, hf P h, hpc, hd, hcb⟩


end

end X86.Conc
