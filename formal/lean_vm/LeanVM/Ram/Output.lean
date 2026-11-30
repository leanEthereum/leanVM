module

public import LeanVM.Ram.Runs
import LeanVM.Ram.Bridge
import LeanVM.Ram.Rules.Kit

/-!
# The compiled program's output

The prelude reads the input into an array and calls function `0` on it with the dictionary empty
(the memory above the heap never written), the entry's run (`RunsBodyS`) returns the output list,
the epilogue writes it out: `outputWithin_of_runsBody`. The price is the run's plus the input's
and the output's (`Price.io`).
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram encodeValue)
open LeanVM.Machine (Program State)

@[expose] public section

/-- The price of the prelude and the epilogue, on an input of `n` numbers and an output of `o`:
the static cells, `3A + 5` a number read, `5A + 5` a number written, the call of function `0`. -/
def Price.io (P : MachineProgram) (n o : ℕ) : ℕ :=
  preludePrice (layoutOf P) A + (3 * A + 5) * n + (5 * A + 5) * o + 6 * A + 4

/-- The prelude, the run of function `0`, the epilogue: past the program's end, `out` written. -/
private theorem runs_of_body {P : MachineProgram} {l out : List ℕ} {d : Dict} {c : ℕ}
    (hP : RamSupported P = true)
    (h : RunsBodyS P 0 Dict.empty [encodeValue l.toArray] (encodeValue out) d c)
    (hH : heapBound P l.length c ≤ heapCap) :
    ∃ s', Steps (compile P) (initState l) s' ∧ (compile P)[s'.pc]? = none ∧ s'.output = out ∧
      s'.cost ≤ c + Price.io P l.length out.length := by
  have hmf : 2 ≤ (layoutOf P).maxFrame := by rw [layoutOf_maxFrame]; omega
  have hmul : ((layoutOf P).maxFrame + 2) * (c + 1) =
      ((layoutOf P).maxFrame + 2) * c + ((layoutOf P).maxFrame + 2) := Nat.mul_succ _ _
  unfold heapBound at hH
  obtain ⟨s₁, w₁, pc₁, hHP₁, h₁, hf₁, hz₁⟩ := prelude_spec (P := P) (l := l)
    (Hmax := heapCap - 1) (by omega) limbs_heapTop
  obtain ⟨s₂, D₂, h₂, pc₂, -, -, hv₂⟩ :=
    h hP pc₁ h₁.cap hf₁ (fun k ↦ hz₁ _ (by have := heapCap_le_dictAddr k; omega))
      (by rw [hHP₁]; omega)
  have hHP₂ := h₂.hp_grow
  have cost₂ := h₂.run.cost_le
  obtain ⟨s₃, st₃, pc₃, out₃, cost₃⟩ :=
    epilogue_spec limbs_heapTop pc₂ (h₂.inv.below (by omega)) hv₂
  refine ⟨s₃, w₁.steps.trans (h₂.run.steps.trans st₃), ?_, ?_, ?_⟩
  · rw [pc₃, ← compile_length]; exact List.getElem?_eq_none (Nat.le_refl _)
  · rw [out₃, h₂.run.output_eq, w₁.output_eq]; rfl
  · have := w₁.cost_le
    simp only [Price.io, preludePrice, initState] at this ⊢
    omega

/-- `outputWithin` within its size bound: the run's output, if within the budget. -/
private theorem outputWithin_eq {Q : Program} {S B : ℕ} {l : List ℕ} (h : Q.size ≤ S) :
    Machine.outputWithin Q S B l = (Machine.run Q (B + 1) (initState l)).bind fun s ↦
      if s.cost ≤ B then some s.output else none := by
  unfold Machine.outputWithin; rw [ite_eq_left h]; rfl

/-- **The output**: where function `0` maps the input array to the list `out` at price `c` from
the empty dictionary, and the heap stays below `heapCap` (`heapBound`), the compiled program
outputs `out` within any size bound above its size and any budget above `c + Price.io`. -/
theorem outputWithin_of_runsBody {P : MachineProgram} {l out : List ℕ} {d : Dict} {c S B : ℕ}
    (hP : RamSupported P = true)
    (h : RunsBodyS P 0 Dict.empty [encodeValue l.toArray] (encodeValue out) d c)
    (hS : (compile P).size ≤ S) (hH : heapBound P l.length c ≤ heapCap)
    (hB : c + Price.io P l.length out.length ≤ B) :
    Machine.outputWithin (compile P) S B l = some out := by
  obtain ⟨s', hs, hend, hout, hcost⟩ := runs_of_body hP h hH
  have hr : Machine.run (compile P) (B + 1) (initState l) = some s' :=
    run_of_steps hs hend (by simp only [initState]; omega)
  rw [outputWithin_eq hS, hr, Option.bind_some, ite_eq_left (by omega), hout]

/-- Any output it gives is `out`. -/
theorem outputWithin_of_runsBody_eq {P : MachineProgram} {l out w : List ℕ} {d : Dict}
    {c S B : ℕ} (hP : RamSupported P = true)
    (h : RunsBodyS P 0 Dict.empty [encodeValue l.toArray] (encodeValue out) d c)
    (hH : heapBound P l.length c ≤ heapCap)
    (hw : Machine.outputWithin (compile P) S B l = some w) : w = out := by
  obtain ⟨s', hs, hend, hout, -⟩ := runs_of_body hP h hH
  by_cases hS : (compile P).size ≤ S
  · rw [outputWithin_eq hS] at hw
    obtain ⟨s'', hr, hw⟩ := Option.bind_eq_some_iff.1 hw
    rw [run_eq_of_steps hs hend hr] at hw
    split_ifs at hw
    cases hw
    exact hout
  · simp [Machine.outputWithin, hS] at hw

end

end LeanVM.Ram
