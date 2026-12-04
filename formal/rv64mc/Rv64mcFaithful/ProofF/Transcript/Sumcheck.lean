/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck

  **`verifier::transcript::Transcript::sumcheck` keeps its contract** (`SumcheckC`, `Shared/Contracts/Sumcheck.lean`)
  on any program holding its faithful template (542 instructions, a frame of `0x150` bytes), from the contracts of
  `allocate_first_fit` (`AffSpecT`), `halt` (`HaltH`), `HoleList::deallocate` (`DeallocSpecTC`), `grind_check`
  (`GrindCheckC`), `Sponge::duplex` (`DuplexC`), `poly_eval` (`PolyEvalC`), `panic_fmt` (`AbortsH`), `next_scalars`
  (`NextScalarsC`), `clmul` (`ClmulC`) and `concat` (`ConcatVecEC`): `total_of` over the rounds' parts
  (`parts_of`), the round's polynomial by `round_ok`.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Round
import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Run

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared.Contracts (ClmulC PolyEvalC)

/-- **`sumcheck` keeps `SumcheckC`** over any program holding its template, from its callees' contracts, each with
its need below `need` less the frame's `0x150` bytes. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hLk : LinkOk L) (hae : env.alloc = AllocEnv.image) {need needA nD nN nCl nC nG nP needF : Nat}
    (hneed : GenF.Needs.Verifier.Transcript.Sumcheck ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hDe : DeallocSpecTC env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need)
    (hG : GrindCheckC env p L.grindCheck.idx nG) (hnG : 0x150 + nG ≤ need)
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x150 + nD ≤ need)
    (hPE : PolyEvalC env p L.polyEval.idx nP) (hnP : 0x150 + nP ≤ need)
    (hab : AbortsH env p L.panicFmt.idx needA) (hnA : 0x150 + needA ≤ need)
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x150 + nN ≤ need)
    (hCl : ClmulC env p L.clmul.idx nCl) (hnCl : 0x150 + nCl ≤ need)
    (hCV : ConcatVecEC env p L.concat.idx nC) (hnC : 0x150 + nC ≤ need) :
    SumcheckC env p i need :=
  total_of hp hL hLk hae hneed hF hH hDe hnF (parts_of hp hL hG hnG hD hnD hPE hnP hDe hnF
    (round_ok hp hL hab hnA hD hnD hNS hnN hF hH hCl hnCl hCV hnC hDe hnF))

end Rv64mc.ProofF.Transcript.Sumcheck

/-- info: 'Rv64mc.ProofF.Transcript.Sumcheck.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Transcript.Sumcheck.total
