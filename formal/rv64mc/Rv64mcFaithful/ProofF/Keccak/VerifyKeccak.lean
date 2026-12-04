/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak

  **`verify_keccak` meets `VerifyKeccakC`** over any program holding its template (`total_of`), by `total_of_parts`
  (`VerifyKeccak/Parts.lean`) with the sixteen goals proved in `VerifyKeccak/P*.lean`. It takes `Fx` at every top
  with room.

  ## Main results

  * `total_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PEntry
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PPoint
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLanes
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PWeight
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PFirst
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PL0Call
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLayer
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLatch
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POut
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PInputs
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PCheck
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSkip
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POk
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PErrL
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PErrT
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PDrops

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link)

/-- **`verify_keccak` is total** over any program holding its template, given `Fx` (the template, its callees'
contracts, the static data) at every top with room for `need`. -/
theorem total_of {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}
    (hfx : ∀ top m, WindowsH env top m → top.toNat % 16 = 0 → env.stackLimit.toNat + need ≤ top.toNat →
      Fx env p i L n top m) :
    VerifyKeccakC env p i need :=
  total_of_parts entry_proof point_proof lanes_proof weight_proof first_proof layer0_proof layer_proof latch_proof
    outputs_proof inputs_proof check_proof skip_proof ok_proof errl_proof errt_proof drops_proof hfx

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.total_of
