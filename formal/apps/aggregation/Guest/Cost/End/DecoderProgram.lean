module

public import Guest.Cost.Decoder.CompiledEntry
public import Cost.Size
public import Guest.Cost.Lang
import Cost.Rules.CoreData
import Cost.Rules.CoreCall

/-!
# The decoder's program

`decoderProgram`: function `0` calls the compiled entry `decoderFlatD`
(`Guest/Cost/Decoder/CompiledEntry.lean`) on the empty dictionary's token and the input array and
returns the pair's second component (`decoderMainBody`), then the compiled bodies at the
compiler's indices (`MachineProgram.ofList`). Function `0` runs from the input array to that
component at `decoderPrice` (**`decoderProgram_runs`**).

The program's definition lives apart from the proofs about it so that its evaluation
(`Guest/Cost/End/DecoderSize.lean`) imports only this module.
-/

namespace LeanVM.Ram.End

open Cost.Ram

open Cost.Ram.Lang
open Cost.Ram.Lang (MachineProgram Term encodeValue Includes includes_ofList)
open LeanVM.Ram.Decoder

@[expose] public section

/-- **Function `0`**: the entry on the empty dictionary's token and the input, the pair's second
component. -/
def decoderMainBody : Term :=
  .field 1 (.call decoderFlatDC.costIdx [.literal dictToken, .position 0])

/-- The program's bodies: function `0`, then the entry's dependencies at their indices. -/
def decoderBodies : List (ℕ × Term) :=
  (0, decoderMainBody) :: decoderFlatDC.costDeps

/-- **The decoder program.** -/
def decoderProgram : MachineProgram := MachineProgram.ofList decoderBodies

/-- **The program's price** on the input array `a`: the entry's from the empty dictionary and
function `0`'s own (the call of two arguments, the field, the body). -/
noncomputable def decoderPrice (a : Array ℕ) : ℕ :=
  decoderFlatDC.price Dict.empty a + (Price.call 2 + Price.field + Price.body)

/-- The bodies' indices increase from `0`. -/
theorem decoderBodies_incr : incrFromB 0 decoderBodies = true := by
  decide +kernel

theorem decoderBodies_ne : decoderBodies ≠ [] := List.cons_ne_nil _ _

/-- Indices increasing from `k` are at least `k` and distinct. -/
private theorem incrFrom_nodup : ∀ {k : ℕ} {l : List (ℕ × Term)}, IncrFrom k l →
    (∀ p ∈ l, k ≤ p.1) ∧ (l.map (·.1)).Nodup
  | _, [], _ => by simp
  | _, (i, _) :: _, ⟨hk, hl⟩ => by
    obtain ⟨h1, h2⟩ := incrFrom_nodup hl
    refine ⟨fun p hp ↦ ?_, List.nodup_cons.2 ⟨fun h ↦ ?_, h2⟩⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hk
      · exact Nat.le_of_succ_le (Nat.le_trans (Nat.succ_le_succ hk) (h1 p hp))
    · simp only [List.mem_map] at h
      obtain ⟨p, hp, e⟩ := h
      have := h1 p hp
      omega

theorem decoderProgram_includes_all : Includes decoderProgram decoderBodies :=
  includes_ofList _ (incrFrom_nodup (IncrFrom.of_incrFromB decoderBodies_incr)).2

/-- The program holds the entry's dependencies. -/
theorem decoderProgram_includes : Includes decoderProgram decoderFlatDC.costDeps :=
  decoderProgram_includes_all.mono fun _ hp ↦ List.mem_cons_of_mem _ hp

/-- **Function `0`'s run** on the input array `a`: to the entry's output from the empty
dictionary, at `decoderPrice a`. -/
theorem decoderProgram_runs (a : Array ℕ) :
    RunsBodyS decoderProgram 0 Dict.empty [encodeValue a]
      (encodeValue (decoderFlatD Dict.empty a).2) (decoderFlatD Dict.empty a).1
      (decoderPrice a) := by
  have hx : RunsS decoderProgram [encodeValue a] Dict.empty (.position 0) (encodeValue a)
      Dict.empty 0 := RunsS.var rfl
  have hc := RunsS.call (RunsListS.cons (RunsS.val dictToken) (RunsListS.cons hx RunsListS.nil))
    (decoderFlatDC.costSpec _ decoderProgram_includes Dict.empty a)
  refine (RunsBodyS.intro (decoderProgram_includes_all.get List.mem_cons_self)
    (RunsS.field hc rfl)).of_eq ?_
  simp only [decoderPrice, List.length_cons, List.length_nil, Nat.reduceAdd]
  omega

end

end LeanVM.Ram.End
