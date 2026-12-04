/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Round

  **A round's polynomial** (`round_ok`): from `Rd k` at label 72, the head's dispatch on equality `k` (`head_ok`),
  then the `Some` arm (`some_ok`, part 2) or the `None` arm (`none_ok`, part 3), to `Gd`, `Gd0`, `Er` or the stops;
  stated as `parts_of`'s `hround`.

  ## Main results

  * `round_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeF
import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Parts

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared.Contracts (ClmulC)

/-- **A round, from its head to its polynomial**, for every context (`parts_of`'s `hround`). -/
theorem round_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA nD nN nCl nC needF : Nat}
    (hab : AbortsH env p L.panicFmt.idx needA) (hnA : 0x150 + needA ≤ need)
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x150 + nD ≤ need)
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x150 + nN ≤ need)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx)
    (hCl : ClmulC env p L.clmul.idx nCl) (hnCl : 0x150 + nCl ≤ need)
    (hCV : ConcatVecEC env p L.concat.idx nC) (hnC : 0x150 + nC ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need) :
    ∀ (X : Ctx) (Q : State rvIsa → Prop) (rest : List Frame), X.env = env → X.Ok need →
      Cx X.env X.live X.bs X.top X.regs X.m → Stop X p Q → ∀ k,
      (∀ R M, Gd X k R M → At X p i Q rest 666 R M) → (∀ R M, Gd0 X k R M → At X p i Q rest 424 R M) →
      (∀ R M, Er X R M → At X p i Q rest 994 R M) → ∀ R M, Rd X k R M → At X p i Q rest 144 R M := by
  intro X Q rest he O C hS k hGd hGd0 hE R M h
  subst he
  exact head_ok hp O C (fun _ _ => some_ok hp hL O C hNS hnN hF hH hCl hnCl hCV hnC hDe hnF hS hE hGd)
    (fun _ _ => none_ok hp hL O C hab hnA hD hnD hNS hnN hF hH hCV hnC hDe hnF hS hE hGd0 hGd) h

end Rv64mc.ProofF.Transcript.Sumcheck
