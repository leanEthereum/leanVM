/-
  LeanVM.Guest.B1.Main.CompleteP

  Uniform placed completeness by trees whose pops are given (`CompleteAtDP`), and nodes popping given entries.
-/

module

public import LeanVM.Guest.B1.Main.RelAtInP

/-!
# Completeness with pops

`CompleteAtDP … ps`: `CompleteAtD` by a tree popping `ps rd` on each memory `rd` it serves. The entries are a function of the reader, as a heap witness hint's are read through it; the honest ones are usually constant.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- **`CompleteAtD` by a tree popping `ps rd` on the memory `rd`.** -/
def CompleteAtDP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId) (Lin : Layout)
    (args : List E) (Out : List E → Layout → Prop) (ps : Reader → List Pop) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout : Layout), Out rets Lout ∧
    Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ ∀ rd, LowDef k rd → MemL rd (Lout ++ Lown ++ Lin) →
      RelAtInP coreProgram fs cert rd (RegionL Lin) (RegionL Lout) fp n f args rets (ps rd)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
  {Out : List E → Layout → Prop} {ps : Reader → List Pop}

/-! ## Composition -/

/-! ## Regions and nodes -/

theorem RelAtInP.dmono {rd : Reader} {R D D' : ℕ → Prop} {fp n : ℕ} {rets : List E} {ps : List Pop}
    (h : RelAtInP coreProgram fs cert rd R D fp n f args rets ps) (hD : ∀ i, D' i → D i) :
    RelAtInP coreProgram fs cert rd R D' fp n f args rets ps :=
  let ⟨t, ⟨hn, hv, hb, hp, ht, hl, hd⟩, hT⟩ := h
  ⟨t, ⟨hn, hv, hb, hp, ht, hl, fun i hi => hd i (hD i hi)⟩, hT⟩

end
end LeanVM.Guest.B1
