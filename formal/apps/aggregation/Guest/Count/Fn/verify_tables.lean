/-
  Guest.Count.Fn.verify_tables

  `verify_tables`' words interface at the deployed frame sizes and weights (`vtWords`, `vtWeights`), from the words
  certificates (`wSB`, `wSK`), the `W` count certificates (`kuSB`, `kuSK`) and the function level's `shared_selector_tables`
  bounds (`ss_totalLeOn`, `ss_weightLeOn`) and its weight bound as one closed form (`vtWForm`, `vtWeightB_form`).
  Its largest bound is `Count/VtMax`'s.
-/

module

public import Guest.CoreRef
public import Guest.Count.StaticW
public import Guest.Functions.Tables.VtWords
public import Guest.Functions.Selectors.SharedWeight
public import Guest.Data.NameStrings
public import Guest.Functions.Selectors.InterfaceP
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.Count

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

theorem vtPairs_ok : (vtPairs.all fun p => wOkB p.2 p.1) = true := by decide +kernel

/-- Each callee but those bounded apart has a words certificate in `vtPairs`, in any order. -/
theorem vtPairs_names : (Functions.Tables.vtKidS.filter (fun g => g != (fn_idx% verify_tables_loop0) &&
    g != fn_idx% «shared_selector_tables» &&
    g != (fn_idx% shared_selector_tables_loop0))).all
    (fun g => (vtPairs.map Prod.fst).contains g) = true := by decide +kernel

theorem vt_kids_totalLe : ∀ g ∈ Functions.Tables.vtKidS, g ≠ (fn_idx% verify_tables_loop0) →
    g ≠ (fn_idx% shared_selector_tables_loop0) →
    g ≠ fn_idx% «shared_selector_tables» → TotalLe coreProgram BytecodeLevel.fs g (fun _ => wSB g) := by
  intro g hg h1 h3 h2
  have hm : g ∈ vtPairs.map Prod.fst := by
    have h := List.all_eq_true.mp vtPairs_names g (List.mem_filter.mpr ⟨hg, by simp [h1, h2, h3]⟩)
    simpa using h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  exact wSB_totalLe (List.all_eq_true.mp vtPairs_ok p hp)

/-- The four partial nibble selectors' words, at most. -/
noncomputable def kSp : ℕ :=
  max (max (wSB fn_idx% «sel_partial_nibble__L0») (wSB fn_idx% «sel_partial_nibble__L1»))
    (max (wSB fn_idx% «sel_partial_nibble__L2») (wSB fn_idx% «sel_partial_nibble__L3»))

theorem totalLe_mono {f : FnId} {B B' : ℕ} (h : TotalLe coreProgram BytecodeLevel.fs f fun _ => B)
    (hB : B ≤ B') : TotalLe coreProgram BytecodeLevel.fs f fun _ => B' :=
  fun rd t args rets hn hv hb => (h rd t args rets hn hv hb).trans hB

theorem sp_totalLe : ∀ j < 4,
    TotalLe coreProgram BytecodeLevel.fs (Functions.Tables.lName Functions.selPartialNibbleS j) (fun _ => kSp) := by
  intro j hj
  interval_cases j
  · rw [show Functions.Tables.lName Functions.selPartialNibbleS 0 = fn_idx% «sel_partial_nibble__L0» by decide]
    exact totalLe_mono (wSB_totalLe (j := wIdx fn_idx% «sel_partial_nibble__L0») (by decide +kernel)) (by unfold kSp; omega)
  · rw [show Functions.Tables.lName Functions.selPartialNibbleS 1 = fn_idx% «sel_partial_nibble__L1» by decide]
    exact totalLe_mono (wSB_totalLe (j := wIdx fn_idx% «sel_partial_nibble__L1») (by decide +kernel)) (by unfold kSp; omega)
  · rw [show Functions.Tables.lName Functions.selPartialNibbleS 2 = fn_idx% «sel_partial_nibble__L2» by decide]
    exact totalLe_mono (wSB_totalLe (j := wIdx fn_idx% «sel_partial_nibble__L2») (by decide +kernel)) (by unfold kSp; omega)
  · rw [show Functions.Tables.lName Functions.selPartialNibbleS 3 = fn_idx% «sel_partial_nibble__L3» by decide]
    exact totalLe_mono (wSB_totalLe (j := wIdx fn_idx% «sel_partial_nibble__L3») (by decide +kernel)) (by unfold kSp; omega)

/-- Every opcode at once: the kernel evaluates each function's count certificates once, not once
per opcode. -/
private theorem vtPairs_okW_all : (vtPairs.all fun p =>
    [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].all fun op => kuOkB op p.2 p.1) = true := by
  decide +kernel

theorem vtPairs_okW (op : Opcode) : (vtPairs.all fun p => kuOkB op p.2 p.1) = true := by
  have h := vtPairs_okW_all
  simp only [List.all_eq_true] at h ⊢
  exact fun p hp => h p hp op (by cases op <;> simp)

theorem vt_kids_weightLe (op : Opcode) : ∀ g ∈ Functions.Tables.vtKidS, g ≠ (fn_idx% verify_tables_loop0) →
    g ≠ (fn_idx% shared_selector_tables_loop0) →
    g ≠ fn_idx% «shared_selector_tables» →
      WeightLe coreProgram (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) g (fun _ => kuSB op g) := by
  intro g hg h1 h3 h2
  have hm : g ∈ vtPairs.map Prod.fst := by
    have h := List.all_eq_true.mp vtPairs_names g (List.mem_filter.mpr ⟨hg, by simp [h1, h2, h3]⟩)
    simpa using h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  exact kuSB_weightLe (List.all_eq_true.mp (vtPairs_okW op) p hp)

/-- A loop's certificate per iteration, as `Budget.LoopW`. -/
theorem loopW_of {ω : FnId → ℕ} {f : FnId} {K : ℕ} (h : LoopWeightLe ω f K) :
    Budget.LoopW ω f K := fun rd t args rets a e hn hv hb ha he hae heo =>
  h rd t args rets a e hn hv hb ha he hae heo

/-- The four partial nibble selectors' weights, at most. -/
noncomputable def kSpW (op : Opcode) : ℕ :=
  max (max (kuSB op fn_idx% «sel_partial_nibble__L0») (kuSB op fn_idx% «sel_partial_nibble__L1»))
    (max (kuSB op fn_idx% «sel_partial_nibble__L2») (kuSB op fn_idx% «sel_partial_nibble__L3»))

theorem weightLe_mono {ω : FnId → ℕ} {f : FnId} {B B' : ℕ}
    (h : WeightLe coreProgram ω f fun _ => B) (hB : B ≤ B') : WeightLe coreProgram ω f fun _ => B' :=
  fun rd t args rets hn hv hb => (h rd t args rets hn hv hb).trans hB

theorem sp_weightLe (op : Opcode) : ∀ j < 4, WeightLe coreProgram (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op)
    (Functions.Tables.lName Functions.selPartialNibbleS j) (fun _ => kSpW op) := by
  intro j hj
  interval_cases j
  · rw [show Functions.Tables.lName Functions.selPartialNibbleS 0 = fn_idx% «sel_partial_nibble__L0» by decide]
    exact weightLe_mono (kuSB_weightLe (j := wIdx fn_idx% «sel_partial_nibble__L0») (by cases op <;> decide +kernel)) (by unfold kSpW; omega)
  · rw [show Functions.Tables.lName Functions.selPartialNibbleS 1 = fn_idx% «sel_partial_nibble__L1» by decide]
    exact weightLe_mono (kuSB_weightLe (j := wIdx fn_idx% «sel_partial_nibble__L1») (by cases op <;> decide +kernel)) (by unfold kSpW; omega)
  · rw [show Functions.Tables.lName Functions.selPartialNibbleS 2 = fn_idx% «sel_partial_nibble__L2» by decide]
    exact weightLe_mono (kuSB_weightLe (j := wIdx fn_idx% «sel_partial_nibble__L2») (by cases op <;> decide +kernel)) (by unfold kSpW; omega)
  · rw [show Functions.Tables.lName Functions.selPartialNibbleS 3 = fn_idx% «sel_partial_nibble__L3» by decide]
    exact weightLe_mono (kuSB_weightLe (j := wIdx fn_idx% «sel_partial_nibble__L3») (by cases op <;> decide +kernel)) (by unfold kSpW; omega)

/-- **`verify_tables`' words facts at `BytecodeLevel.fs`.** -/
noncomputable def vtWords : Functions.Tables.VtWords BytecodeLevel.fs where
  Kf := wSB
  Ksh := BytecodeLevel.fs fn_idx% «shared_selector_tables» +
    (BytecodeLevel.fs (fn_idx% shared_selector_tables_loop0) + 15 * (wSK (fn_idx% shared_selector_tables_loop0) - BytecodeLevel.fs (fn_idx% shared_selector_tables_loop0))) + kSp
  K10 := wSK (fn_idx% verify_tables_loop0) - BytecodeLevel.fs (fn_idx% verify_tables_loop0)
  hKf := vt_kids_totalLe
  hsh := Functions.Tables.ss_totalLeOn (wSK (fn_idx% shared_selector_tables_loop0) - BytecodeLevel.fs (fn_idx% shared_selector_tables_loop0)) kSp
    (by simpa only [wSKt_eq] using wSKt_totalLeOn (j := idx% shared_selector_tables_loop0) (by decide +kernel)) sp_totalLe
    (BytecodeLevel.fs_tailKey_le _)
  h10 := by simpa only [wSKt_eq] using wSKt_totalLeOn (j := idx% verify_tables_loop0) (by decide +kernel)
  hK10 := by decide +kernel
  htk10 := BytecodeLevel.fs_tailKey_le _

/-- **`verify_tables`' weights facts at the xmss arm's weights.** -/
noncomputable def vtWeights : Functions.Tables.VtWeights fun op => BytecodeLevel.ωArm BytecodeLevel.xmssArmC op where
  Kvw := kuSB
  Wss := fun op => BytecodeLevel.ωArm BytecodeLevel.xmssArmC op fn_idx% «shared_selector_tables» + 15 * kuSK op (fn_idx% shared_selector_tables_loop0) +
    kSpW op
  Kw10 := fun op => kuSK op (fn_idx% verify_tables_loop0)
  hKvw := vt_kids_weightLe
  hssw := fun op => Functions.Tables.ss_weightLeOn _ _ _
    (loopW_of (kuSK_loop (j := idx% shared_selector_tables_loop0) (by cases op <;> decide +kernel))) (sp_weightLe op)
  h10w := fun op => loopW_of (kuSK_loop (j := idx% verify_tables_loop0) (by cases op <;> decide +kernel))

/-- **`verify_tables`' weight bound as one closed form** in an opcode's frame weights `ω` and the `W`
certificates' bounds `KB`, `KK` (`kuSB`, `kuSK` at the opcode): what `Count/VsWB` instantiates. -/
noncomputable def vtWForm (ω KB KK : FnId → ℕ) : ℕ :=
  ω fn_idx% «verify_tables» + (Functions.Tables.vtBs KB
    (ω fn_idx% «shared_selector_tables» + 15 * KK (fn_idx% shared_selector_tables_loop0) +
      max (max (KB fn_idx% «sel_partial_nibble__L0») (KB fn_idx% «sel_partial_nibble__L1»))
        (max (KB fn_idx% «sel_partial_nibble__L2») (KB fn_idx% «sel_partial_nibble__L3»)))
    (32 * KK (fn_idx% verify_tables_loop0))).sum

theorem vtWeightB_form (op : Opcode) :
    Functions.Tables.vtWeightB vtWeights op = vtWForm (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) (kuSB op) (kuSK op) := by
  unfold Functions.Tables.vtWeightB vtWForm
  dsimp only [vtWeights, kSpW]

end
end LeanVM.Guest.Count
