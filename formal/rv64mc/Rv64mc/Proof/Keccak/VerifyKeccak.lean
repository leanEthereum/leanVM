/-
  Rv64mc.Proof.Keccak.VerifyKeccak

  **`verify_keccak` meets `VerifyKeccakC`** over any program holding its template (`total_of`), by `total_of_parts`
  (`VerifyKeccak/Parts.lean`) with the sixteen goals proved in `VerifyKeccak/P*.lean`. It takes `Fx` at every top
  with room.

  ## Main results

  * `total_of`
-/

import Rv64mc.Proof.Keccak.VerifyKeccak.PEntry
import Rv64mc.Proof.Keccak.VerifyKeccak.PPoint
import Rv64mc.Proof.Keccak.VerifyKeccak.PLanes
import Rv64mc.Proof.Keccak.VerifyKeccak.PWeight
import Rv64mc.Proof.Keccak.VerifyKeccak.PFirst
import Rv64mc.Proof.Keccak.VerifyKeccak.PL0Call
import Rv64mc.Proof.Keccak.VerifyKeccak.PLayer
import Rv64mc.Proof.Keccak.VerifyKeccak.PLatch
import Rv64mc.Proof.Keccak.VerifyKeccak.POut
import Rv64mc.Proof.Keccak.VerifyKeccak.PInputs
import Rv64mc.Proof.Keccak.VerifyKeccak.PCheck
import Rv64mc.Proof.Keccak.VerifyKeccak.PSkip
import Rv64mc.Proof.Keccak.VerifyKeccak.POk
import Rv64mc.Proof.Keccak.VerifyKeccak.PErrL
import Rv64mc.Proof.Keccak.VerifyKeccak.PErrT
import Rv64mc.Proof.Keccak.VerifyKeccak.PDrops

namespace Rv64mc.Proof.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link)

/-- **`verify_keccak` is total** over any program holding its template, given `Fx` (the template, its callees'
contracts, the static data) at every top with room for `need`. -/
theorem total_of {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}
    (hfx : ∀ top m, WindowsH env top m → top.toNat % 16 = 0 → env.stackLimit.toNat + need ≤ top.toNat →
      Fx env p i L n top m) :
    VerifyKeccakC env p i need :=
  total_of_parts entry_proof point_proof lanes_proof weight_proof first_proof layer0_proof layer_proof latch_proof
    outputs_proof inputs_proof check_proof skip_proof ok_proof errl_proof errt_proof drops_proof hfx

end Rv64mc.Proof.Keccak.VerifyKeccak

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccak.total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccak.total_of
