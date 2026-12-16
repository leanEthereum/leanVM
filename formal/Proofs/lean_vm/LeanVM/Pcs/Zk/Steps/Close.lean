module

public import LeanVM.Pcs.Zk.Steps.MerkleUntilBad
public import LeanVM.Pcs.Zk.Steps.MerkleBad
public import LeanVM.Pcs.Zk.Steps.TrimBad
public import LeanVM.Pcs.Zk.Steps.WordsUntilBad

/-!
# The two steps with an error

Each step agrees until a bad event, and the bad event is unlikely: `merkleLazy_close` (from
`merkleLazy_untilBad` and `merkleLazy_bad_le`) and `words_close` (from `words_untilBad` and
`trimBad_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

open OracleComp OracleSpec
open scoped ENNReal

/-- **From `H1` to `H2`** (`merkleLazy_close`): for a distinguisher of at most `Q` calls of `π`
and `π⁻¹`, `romWorld` and the Merkle-lazy world output `true` with probabilities within
`lazyError Q`, both ways. -/
theorem merkleLazy_close (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let b ← romWorld distinguisher}[b = true] ≤
        Pr{let b ← hybrid2 distinguisher}[b = true] + ENNReal.ofReal (lazyError Q) ∧
      Pr{let b ← hybrid2 distinguisher}[b = true] ≤
        Pr{let b ← romWorld distinguisher}[b = true] + ENNReal.ofReal (lazyError Q) := by
  obtain ⟨h1, h2⟩ := merkleLazy_untilBad distinguisher
  have hbad := merkleLazy_bad_le distinguisher Q hD
  exact ⟨le_add_of_le_add h1 hbad, le_add_of_le_add h2 hbad⟩

/-- **From the distinguisher's words to the simulator's** (`words_close`): for a distinguisher of
at most `Q` calls of `π` and `π⁻¹`, `H2'` on the distinguisher's words and on the simulator's
output `true` with probabilities within `trimError Q`, both ways. -/
theorem words_close (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let b ← hybrid2' realPick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' fakePick distinguisher}[b = true] + ENNReal.ofReal (trimError Q) ∧
      Pr{let b ← hybrid2' fakePick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' realPick distinguisher}[b = true] + ENNReal.ofReal (trimError Q) := by
  obtain ⟨h1, h2⟩ := words_untilBad distinguisher
  have hbad := trimBad_le distinguisher Q hD
  exact ⟨le_add_of_le_add h1 hbad, le_add_of_le_add h2 hbad⟩

end LeanPcs.Zk

end
