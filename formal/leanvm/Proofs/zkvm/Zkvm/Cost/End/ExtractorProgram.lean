module

public import Zkvm.Cost.Extractor.CompiledEntry
public import Cost.Size
public import Zkvm.Cost.Lang
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import Cost.Rules.CoreData
import Cost.Rules.CoreCall

/-!
# The extractor's program

`extractorProgram`: function `0` calls the compiled entry `extractorFlatD`
(`Zkvm/Cost/Extractor/CompiledEntry.lean`) on the empty dictionary's token and the input array and
returns the pair's second component (`extractorMainBody`), then the compiled bodies at the
compiler's indices (`MachineProgram.ofList`). Function `0` runs from the input array to that
component at `extractorPrice` (**`extractorProgram_runs`**).

The program's definition lives apart from the proofs about it so that its evaluation
(`Zkvm/Cost/End/ExtractorSize.lean`) imports only this module.
-/

namespace LeanVM.Ram.End

open Cost.Ram

open Cost.Ram.Lang
open Cost.Ram.Lang (MachineProgram Term encodeValue Includes includes_ofList)
open LeanVM.Ram.Extractor

@[expose] public section

/-- **Function `0`**: the entry on the empty dictionary's token and the input, the pair's second
component. -/
def extractorMainBody : Term :=
  .field 1 (.call extractorFlatDC.costIdx [.literal dictToken, .position 0])

/-- The program's bodies: function `0`, then the entry's dependencies at their indices. -/
def extractorBodies : List (ℕ × Term) := (0, extractorMainBody) :: extractorFlatDC.costDeps

/-- **The extractor program.** -/
def extractorProgram : MachineProgram := MachineProgram.ofList extractorBodies

/-- Function `0`'s own price: the call of two arguments, the field, the body. -/
def mainPrice : ℕ := Price.call 2 + Price.field + Price.body

/-- **The program's price** on the input array `a`: the entry's from the empty dictionary and
function `0`'s own. -/
noncomputable def extractorPrice (a : Array ℕ) : ℕ := extractorFlatDC.price Dict.empty a + mainPrice

/-- The bodies' indices increase from `0`. -/
theorem extractorBodies_incr : incrFromB 0 extractorBodies = true := by
  decide +kernel

theorem extractorBodies_ne : extractorBodies ≠ [] := List.cons_ne_nil _ _

/-- Indices increasing from `k` are at least `k` and distinct. -/
theorem IncrFrom.nodup : ∀ {k : ℕ} {l : List (ℕ × Term)}, IncrFrom k l →
    (∀ p ∈ l, k ≤ p.1) ∧ (l.map (·.1)).Nodup
  | _, [], _ => by simp
  | _, (i, _) :: _, ⟨hk, hl⟩ => by
    obtain ⟨h1, h2⟩ := IncrFrom.nodup hl
    refine ⟨fun p hp ↦ ?_, List.nodup_cons.2 ⟨fun h ↦ ?_, h2⟩⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hk
      · exact Nat.le_of_succ_le (Nat.le_trans (Nat.succ_le_succ hk) (h1 p hp))
    · simp only [List.mem_map] at h
      obtain ⟨p, hp, e⟩ := h
      have := h1 p hp
      omega

theorem extractorProgram_includes_all : Includes extractorProgram extractorBodies :=
  includes_ofList _ (IncrFrom.nodup (IncrFrom.of_incrFromB extractorBodies_incr)).2

/-- The program holds the entry's dependencies. -/
theorem extractorProgram_includes : Includes extractorProgram extractorFlatDC.costDeps :=
  extractorProgram_includes_all.mono fun _ hp ↦ List.mem_cons_of_mem _ hp

/-- **Function `0`'s run** on the input array `a`: to the entry's output from the empty
dictionary, at `extractorPrice a`. -/
theorem extractorProgram_runs (a : Array ℕ) :
    RunsBodyS extractorProgram 0 Dict.empty [encodeValue a]
      (encodeValue (extractorFlatD Dict.empty a).2) (extractorFlatD Dict.empty a).1
      (extractorPrice a) := by
  have hx : RunsS extractorProgram [encodeValue a] Dict.empty (.position 0) (encodeValue a)
      Dict.empty 0 := RunsS.var rfl
  have hc := RunsS.call (RunsListS.cons (RunsS.val dictToken) (RunsListS.cons hx RunsListS.nil))
    (extractorFlatDC.costSpec _ extractorProgram_includes Dict.empty a)
  refine (RunsBodyS.intro (extractorProgram_includes_all.get List.mem_cons_self)
    (RunsS.field hc rfl)).of_eq ?_
  simp only [extractorPrice, mainPrice, List.length_cons, List.length_nil, Nat.reduceAdd]
  omega

end

end LeanVM.Ram.End
