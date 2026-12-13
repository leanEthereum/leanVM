/-
  Guest.Functions.Whir.CompleteIface

  The completeness interface of `open_stacked`: the run it completes on, the hypothesis on
  that run (openings that agree wherever they meet).
-/

module

public import Zkvm.FiatShamir.WithHash
public import Guest.AcceptableChild
public import Guest.Functions.Whir.Split

/-!
# `open_stacked`'s completeness: the interface

**The run.** An honest child's stacked WHIR opening is an accepting run of `whirOpen μ r target`
(`RunsWith`) from the sponge `⟨capOf S, []⟩` (the state `S` of the caller's sponge, nothing
waiting), the words `xs` and the openings `os`, the stack's root committed with its shape.

**The hypothesis on the run**, without which the statement is false, as `AcceptableChild` states
it for the whole proof: `StepsAgree μ r lanes target S xs os root`, at every query step of the run
(`Limits.queryStepsOf`), two openings giving one node of the tree a digest give it the same
(`Limits.OpeningsAgree`). The guest opens each distinct position once and ties its path to the one
before it, so openings meeting at a node must agree there; the Spec checks each opening alone
against the root.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Functions Common
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.Transcript

@[expose] public section

/-! ## The run's hypothesis -/

/-- **The openings agree**: at every query step of the run of `whirOpen μ r target`
from the sponge state `S` (nothing waiting) on `xs` and `os`, the root committed, the step's
openings agree wherever they meet. -/
def StepsAgree (μ r lanes : ℕ) (target : E) (S : KeccakState) (xs : List E)
    (os : List (List Opening)) (root : Digest256) : Prop :=
  ∀ b ∈ Limits.queryStepsOf (whirOpen μ r target) ⟨⟨S, [], none⟩, xs, os, [(root, stackRow μ r lanes)]⟩,
    Limits.OpeningsAgree b.1 b.2

/-! ## Memory layouts -/

end
end LeanVM.Guest.Functions.Whir
