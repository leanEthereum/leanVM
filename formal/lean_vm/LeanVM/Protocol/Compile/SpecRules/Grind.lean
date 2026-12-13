/-
  LeanVM.Protocol.Compile.SpecRules.Grind

  The per-message security target, and a follower that starts with a challenge.
-/

module

public import LeanVM.Parameters.Field
import LeanVM.Protocol.Field
public import Statement.Verifier.Transcript
public import Statement.LeanVmVerifier
public import Mathlib.Basic.ENNReal.Basic

/-!
# Grinds

Every verifier message's round-by-round error, after the grind before it, is at most
`εmsg = 2^-securityBits` (`SECURITY_BITS`, `crates/verifier/src/transcript.rs`).

`q.StartsSample R`: `q` starts with a challenge, or returns at once a value satisfying `R`, what
the follower of a program that may end on a grind must do (`EndToEnd.Sound.Moves`).
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters VerifierProgram

@[expose] public section

variable {α : Type}

/-! ## The per-message target -/

/-- The round-by-round error every verifier message is held to after its grind,
`2^-securityBits`. -/
noncomputable def εmsg : ENNReal := 2⁻¹ ^ securityBits

/-! ## A follower that starts with a challenge -/

namespace VerifierProgram

/-- `q` starts with a challenge, or returns at once a value satisfying `R`. -/
def StartsSample (R : α → Prop) : VerifierProgram α → Prop
  | sample _ => True
  | ret a => R a
  | _ => False

theorem StartsSample.mono {R R' : α → Prop} (hR : ∀ a, R a → R' a) :
    ∀ {q : VerifierProgram α}, q.StartsSample R → q.StartsSample R'
  | sample _, _ => trivial
  | ret a, h => hR a h

end VerifierProgram

end
end LeanVM.Protocol.Compile
