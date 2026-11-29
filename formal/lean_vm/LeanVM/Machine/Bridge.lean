module

public import LeanVM.Machine.Encode
public import LeanVM.Parameters.Field

/-!
# From the compiler's machine to the statement's

* `decodeExecution_encode`: on the statement's machine, decoding inverts the encoding;
* **`outputWithin_translate`**: a run of a supported program's entry on a value without closures,
  of price `c`, is the translated program's output within any size bound at least its size and any
  budget at least `8c`; any output of the translated program is that run's value
  (`outputWithin_translate_eq`).
-/

namespace LeanVM.Machine

open LeanVM.Cost (MachineValue MachineProgram)
open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile

public section

theorem decodeE_encode (x : E) : decodeExtensionElement (encode x) = some x := by
  simp only [encode, decodeExtensionElement, Nat.toUInt64_eq, UInt64.ofNat_toNat,
    show ∀ a : K, K.ofLane a.lane = a from fun _ ↦ rfl, ofLimbs_limb]

theorem mapM_decodeE (l : List E) : (l.map encode).mapM decodeExtensionElement = some l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.mapM_cons, decodeE_encode, ih]

/-- **Decoding inverts encoding.** -/
theorem decodeExecution_encode (prog : LeanIsaProgram) (t : Execution prog) :
    decodeExecution prog (encode t) = some t := by
  obtain ⟨κ, mem, steps⟩ := t
  have hm : ((Array.ofFn fun i ↦ encode (mem i)).toList.mapM decodeExtensionElement) =
      some (List.ofFn mem) := by
    have : (List.ofFn fun i ↦ encode (mem i)) = (List.ofFn mem).map encode := by
      rw [List.map_ofFn]; rfl
    rw [Array.toList_ofFn, this, mapM_decodeE]
  show decodeExecution prog (.block 0 #[.nat κ, .block 0 (Array.ofFn fun i ↦ encode (mem i)),
    .nat steps]) = _
  simp only [decodeExecution]
  rw [hm]
  simp only [List.length_ofFn, ↓reduceDIte, Option.some.injEq, Execution.mk.injEq, true_and,
    and_true, heq_eq_eq]
  funext i
  simp

/-- An empty block decodes to no execution. -/
theorem decodeExecution_empty (prog : LeanIsaProgram) (k : ℕ) :
    decodeExecution prog (.block k #[]) = none := by
  unfold decodeExecution; split <;> simp_all

/-- **The translated output**: a run of a supported program's entry on a value without closures,
within the budget eight times its price. -/
theorem outputWithin_translate {P : MachineProgram} (hP : Supported P) {x v : MachineValue} {c : ℕ}
    (h : Cost.RunsBody P 0 [x] v c) (hx : closureFree x = true) {S B : ℕ}
    (hS : (translate P).size ≤ S) (hB : 8 * c ≤ B) :
    outputWithin (translate P) S B (trValue (Layout.ofProgram P).keys x) =
      some (trValue (Layout.ofProgram P).keys v) := by
  obtain ⟨c', hc', hr⟩ := simulate hP h (by simpa using hx)
  exact outputWithin_of_runs hS (by simpa using hr) (by omega)

/-- **Any output of the translated program** is the translated value of the entry's run. -/
theorem outputWithin_translate_eq {P : MachineProgram} (hP : Supported P) {x v : MachineValue}
    {c : ℕ} (h : Cost.RunsBody P 0 [x] v c) (hx : closureFree x = true) {S B : ℕ} {w : Value}
    (hw : outputWithin (translate P) S B (trValue (Layout.ofProgram P).keys x) = some w) :
    w = trValue (Layout.ofProgram P).keys v := by
  obtain ⟨c', -, hr⟩ := simulate hP h (by simpa using hx)
  obtain ⟨c'', hw⟩ := runsBody_of_outputWithin hw
  exact (RunsBody.unique hw (by simpa using hr)).1

/-- On the compiler's machine, an output within a budget is a run within it. -/
theorem cost_runsBody_le_of_outputWithin {P : MachineProgram} {s b : ℕ} {x v : MachineValue}
    (h : Cost.outputWithin P s b x = some v) : ∃ c, c ≤ b ∧ Cost.RunsBody P 0 [x] v c := by
  unfold Cost.outputWithin Cost.runMachineProgram at h
  split at h
  · split at h
    · rename_i v' c hr
      split at h
      · obtain rfl : v' = v := Option.some.inj h
        exact ⟨c, by omega, b + 1, hr⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

end

end LeanVM.Machine
