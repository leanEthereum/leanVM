/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Parts

  **`Run.lean`'s `Parts` from the round's part**: `grind` is `grind_ok` (part 4), `push` is `push_part` (part 5);
  `round` (parts 2 and 3) is the hypothesis `hround`, in the form `total_of`'s `hparts` passes the context.

  ## Main results

  * `parts_of`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Latch

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Runtime.FromElemOpt (Unwritten)

/-- **`Parts` for every context of `total_of`**, given the round's part. -/
theorem parts_of {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nG nD nP needF : Nat} (hG : GrindCheckC env p L.grindCheck.idx nG) (hnG : 0x150 + nG ≤ need)
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x150 + nD ≤ need)
    (hPE : Rv64mc.ProofF.Shared.Contracts.PolyEvalC env p L.polyEval.idx nP) (hnP : 0x150 + nP ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need)
    (hround : ∀ (X : Ctx) (Q : State rvIsa → Prop) (rest : List Frame), X.env = env → X.Ok need →
      Cx X.env X.live X.bs X.top X.regs X.m → Stop X p Q → ∀ k,
      (∀ R M, Gd X k R M → At X p i Q rest 666 R M) → (∀ R M, Gd0 X k R M → At X p i Q rest 424 R M) →
      (∀ R M, Er X R M → At X p i Q rest 994 R M) → ∀ R M, Rd X k R M → At X p i Q rest 144 R M) :
    ∀ (X : Ctx) (Q : State rvIsa → Prop) (rest : List Frame), X.env = env → X.Ok need →
      Cx X.env X.live X.bs X.top X.regs X.m → Unwritten X.env X.live X.regs X.m (X.regs .x10) 40 → Stop X p Q →
      Parts X p i Q rest := by
  intro X Q rest he O C U hS
  subst he
  exact ⟨hround X Q rest rfl O C hS, fun k hSm hE => grind_ok hp hL O C hG hnG hDe hnF hS k hSm hE,
    fun k hRd hRet => push_part hp hL O C U hD hnD hPE hnP hDe hnF k hRd hRet⟩

end Rv64mc.ProofF.Transcript.Sumcheck
