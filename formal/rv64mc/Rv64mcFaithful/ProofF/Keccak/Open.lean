/-
  Rv64mcFaithful.ProofF.Keccak.Open

  **`keccak::open` meets `OpenC`** over any program holding its template (`total_of`), by `total_of_parts`
  (`Open/Parts.lean`) with the goals proved in `Open/P*.lean`: `EntryGoal`, `FillGoal`, `SumGoal`, `LoopsGoal`,
  `SegGoal`, `InnerGoal`, `LatchGoal`, `OkGoal`, `ErrGoal`. It still takes T's announced `TranscriptAtH.keep`
  (`TrKeepT`), the goal not proved yet (`LaneGoal`), and `Fx` at every top with room.

  ## Main results

  * `total_of`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PEntry
import Rv64mcFaithful.ProofF.Keccak.Open.PFill
import Rv64mcFaithful.ProofF.Keccak.Open.PSetup
import Rv64mcFaithful.ProofF.Keccak.Open.PSeg
import Rv64mcFaithful.ProofF.Keccak.Open.PInner
import Rv64mcFaithful.ProofF.Keccak.Open.PLoops
import Rv64mcFaithful.ProofF.Keccak.Open.PErr
import Rv64mcFaithful.ProofF.Keccak.Open.POk
import Rv64mcFaithful.ProofF.Keccak.Open.PSumC

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)

/-- **`keccak::open` is total** over any program holding its template, from T's announced `TranscriptAtH.keep`
and the goal not proved yet. -/
theorem total_of (hTK : TrKeepT) {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}
    (hL : LaneGoal env p i L nS nE nC need)
    (hfx : ∀ top m, WindowsH env top m → top.toNat % 16 = 0 → env.stackLimit.toNat + need ≤ top.toNat →
      Fx env p i L nS nE nC top m) :
    OpenC env p i need :=
  total_of_parts (entry_proof hTK) (fill_proof hTK) (sum_proof hTK) (loops_proof hTK) (seg_proof hTK) hL
    (inner_proof hTK env p i L nS nE nC need) latch_proof (ok_proof hTK) err_proof hfx

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.total_of
