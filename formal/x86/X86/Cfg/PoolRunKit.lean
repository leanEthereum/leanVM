module

public import X86.Cfg.PoolSegs
public import X86.Cfg.PoolRelStep
public import X86.Cfg.PoolRelRuns

/-!
# The pool's composition: the kit

`athreadStepR_imp` (a step's postcondition weakened), `IA` (`I` or Abort with no run left: the invariant
`eventually_runsE` runs on, Abort being in `PoolCode2R`'s goal), `PostA` (`eventually_runsE`'s step postcondition
for `IA`) and its introduction rules from the site lemmas' conclusions; bounds of the 32-bit words from the
invariant.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

theorem dexec_imp {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {P Q : CState × Ghost → Prop}
    (hPQ : ∀ y, P y → Q y) (h : dexec O σ g i P) : dexec O σ g i Q := by
  intro t ht hr
  obtain ⟨h1, h2, h3⟩ := h t ht hr
  refine ⟨fun he ↦ ?_, fun he hl ↦ ?_, fun he hl ↦ ?_⟩
  · obtain ⟨hex, hall⟩ := h1 he
    exact ⟨hex, fun σ' hc ↦ by obtain ⟨hw, g', hf, hp⟩ := hall σ' hc; exact ⟨hw, g', hf, hPQ _ hp⟩⟩
  · exact step1_imp (h2 he hl) fun _ ⟨hw, g', hg, hp⟩ ↦ ⟨hw, g', hg, hPQ _ hp⟩
  · exact step1_imp (h3 he hl) fun _ ⟨hw, hp⟩ ↦ ⟨hw, hPQ _ hp⟩

/-- **A thread's step, its postcondition weakened.** -/
theorem athreadStepR_imp {O : Oracle} {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
    {U : BitVec 64 → Prop} {x : DState} {i : Nat} {P Q : DState → Prop} (hPQ : ∀ y, P y → Q y)
    (h : athreadStepR O errno F m0 U x i P) : athreadStepR O errno F m0 U x i Q := by
  intro t ht hr
  obtain ⟨h1, h2, h3⟩ := h t ht hr
  refine ⟨fun hb ↦ ?_, fun hb hpc ↦ ?_, fun hb hpc ↦ ?_⟩
  · have h1 := h1 hb
    unfold TileEndR at h1 ⊢
    intros
    exact hPQ _ (by apply h1 <;> assumption)
  · obtain ⟨he, hra, a1, a2, a3, a4, a5, a6⟩ := h2 hb hpc
    exact ⟨he, hra, a1, a2, a3, a4, a5, hPQ _ a6⟩
  · obtain ⟨a1, a2⟩ := h3 hb hpc
    exact ⟨a1, dexec_imp (fun _ ⟨b1, b2⟩ ↦ ⟨b1, hPQ _ b2⟩) a2⟩

/-- **The invariant with Abort**: `I`, or a thread aborted and no run left. -/
def IA (c : Ctx) (x : DState) (m : (Nat × Nat × Nat) × Nat) (f : Nat → Option Run) : Prop :=
  I c x m f ∨ (Aborted x.1.1 ∧ ∀ k, f k = none)

/-- **`eventually_runsE`'s step postcondition** for `IA`, from the measure `m`, the runs `f` and the chosen next
steps `M`. -/
def PostA (c : Ctx) (m : (Nat × Nat × Nat) × Nat) (f : Nat → Option Run) (M : Nat → Run → Prop) (y : DState) :
    Prop :=
  ∃ m' f', IA c y m' f' ∧
    (ltM m' m ∨ m' = m ∧ ∃ k a b, f k = some a ∧ ¬ a.at ∧ M k b ∧ f' = upd f k (some b))

/-- `IA`'s runs: finitely many, each reaching its site. -/
theorem IA_runs {c : Ctx} : ∀ x m f, IA c x m f →
    (∃ N, ∀ k, N ≤ k → f k = none) ∧ ∀ k r, f k = some r → Eventually (lstep c.toEnv) Run.at r := by
  rintro x m f (h | ⟨-, hf⟩)
  · exact I_runs x m f h
  · exact ⟨⟨0, fun k _ ↦ hf k⟩, fun k r hk ↦ by rw [hf k] at hk; cases hk⟩

theorem postA_lt {c : Ctx} {m : (Nat × Nat × Nat) × Nat} {f : Nat → Option Run} {M : Nat → Run → Prop}
    {y : DState} (h : ∃ m' f', I c y m' f' ∧ ltM m' m) : PostA c m f M y := by
  obtain ⟨m', f', h1, h2⟩ := h
  exact ⟨m', f', .inl h1, .inl h2⟩

/-- Abort below a measure whose protocol part is not the least. -/
theorem postA_abort {c : Ctx} {m : (Nat × Nat × Nat) × Nat} {f : Nat → Option Run} {M : Nat → Run → Prop}
    {y : DState} (hm : 0 < m.1.1) (h : Aborted y.1.1) : PostA c m f M y :=
  ⟨((0, 0, 0), 0), fun _ ↦ none, .inr ⟨h, fun _ ↦ rfl⟩, .inl (.inl (.inl hm))⟩

theorem postA_local {c : Ctx} {m : (Nat × Nat × Nat) × Nat} {f : Nat → Option Run} {M : Nat → Run → Prop}
    {y : DState} (h : ∃ m' f', I c y m' f' ∧ (ltM m' m ∨
      m' = m ∧ ∃ k a b, f k = some a ∧ ¬ a.at ∧ M k b ∧ f' = upd f k (some b))) : PostA c m f M y := by
  obtain ⟨m', f', h1, h2⟩ := h
  exact ⟨m', f', .inl h1, h2⟩

/-! ## Bounds -/

/-- After publication the workers are `T - 1`: `sleeping` and `running` fit 32 bits. -/
theorem counts_lt {c : Ctx} (hc : CtxOk c) {ps : PS} (hinv : Inv c.F.n c.T ps) (hpo : ps.d.post = true) :
    ps.sleeping < 2 ^ 32 ∧ ps.running < 2 ^ 32 := by
  have h1 := hinv.started (hinv.stPost (.inr hpo))
  have h2 : ps.sleeping ≤ ps.ws.length := List.countP_le_length
  have h3 : ps.running ≤ ps.ws.length := List.countP_le_length
  have := hc.T32
  omega

end

end X86.Conc.Rel
