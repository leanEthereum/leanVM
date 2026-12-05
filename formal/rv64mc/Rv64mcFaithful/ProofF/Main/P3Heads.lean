/-
  Rv64mcFaithful.ProofF.Main.P3Heads

  **The openings' heads** (labels 173, 202, 228 and 286): each head at a measure from every head below it
  (`seg173`, `seg202`, `seg228`, `seg286`), so every head holds (`heads_of_steps`). The openings' budget facts
  (`PathsFits`, `LeafFits`, `SibsFits`) and `K400` are hypotheses.

  ## Main results

  * `heads`: `K173`, `K202`, `K228` and `K286`
  * `k173`: `K173` in the shape `total_of` takes
-/

import Rv64mcFaithful.ProofF.Main.P3Phase
import Rv64mcFaithful.ProofF.Main.P3Sibs

namespace Rv64mc.ProofF.Main

open Rv64mc.GenF.Main (Link)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Every opening head** from `Ok`, the openings' budget facts and `K400`. -/
theorem heads (hO : Ok V L need) (hPF : PathsFits) (hLF : LeafFits) (hSF : SibsFits) (h400 : K400 V) :
    K173 V ∧ K202 V ∧ K228 V ∧ K286 V :=
  heads_of_steps (by have := hO.fx.len; unfold maxDecodeWords at this; exact this)
    (fun N ih => seg173 hO hPF h400 N ih) (seg202 hO hLF hSF h400) (seg228 hO hSF h400) (seg286 hO h400)

/-- **The openings' head `K173`**, as `total_of` takes it. -/
theorem k173 : ∀ V : Ent, Ok V L need → PathsFits → LeafFits → SibsFits → K400 V → K173 V :=
  fun _ hO hPF hLF hSF h400 => (heads hO hPF hLF hSF h400).1

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heads

/-- info: 'Rv64mc.ProofF.Main.k173' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k173

end Rv64mc.ProofF.Main
