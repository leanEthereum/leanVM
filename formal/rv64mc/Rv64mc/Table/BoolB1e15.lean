/-
  Rv64mc.Table.BoolB1e15

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 15:

  * `memsetW`: `memset` (no abort, `RuntimeT.memset`) with `NEXT` kept, from its destination `Placed`.
  * `keccakFW`: `keccak_f` (no abort, `HashT.keccakFT`) with `NEXT` kept, from its state `Placed`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.HashT
import Rv64mc.Proof.Runtime.MemsetKeccakB
import Rv64mc.Gen.Link.Core
import Rv64mc.Gen.Link.Verifier.Hash

namespace Rv64mc.Table.BoolB1e15

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

section
variable (env : Env)

/-- `memset` keeps `NEXT`. -/
theorem memsetW :
    HoldsT env (liftProg fns) Idx.Memset Needs.Memset (Runtime.MemsetKeccakB.MemsetPreBP env)
      (fun r m r' m' => Runtime.MemsetT.MemsetPostT r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Runtime.CopyOut :=
  HoldsT.within (Pre := Runtime.MemsetKeccakB.MemsetPreBP) (B := fun _ _ => 0)
    (Runtime.MemsetKeccakB.memsetP (RuntimeT.memset env))
    (fun hE => Runtime.MemsetKeccakB.memsetP (RuntimeT.memset (env.lowerHeap hE)))
    fun _ _ _ _ _ h _ => Runtime.MemsetKeccakB.memsetP_lower h (by omega)

/-- `keccak_f` keeps `NEXT`, over its tables. -/
theorem keccakFW (hd : HashT.KeccakTables env) :
    HoldsT env (liftProg fns) Idx.Verifier.Hash.KeccakF Needs.Verifier.Hash.KeccakF
      (Runtime.MemsetKeccakB.KeccakPreBP env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Hash.KeccakF.Out :=
  HoldsT.within (Pre := Runtime.MemsetKeccakB.KeccakPreBP) (B := fun _ _ => 0)
    (Runtime.MemsetKeccakB.keccakP (HashT.keccakFT env hd))
    (fun hE => Runtime.MemsetKeccakB.keccakP (HashT.keccakFT (env.lowerHeap hE) hd))
    fun _ _ _ _ _ h _ => Runtime.MemsetKeccakB.keccakP_lower h (by omega)

end

end Rv64mc.Table.BoolB1e15

/-- info: 'Rv64mc.Table.BoolB1e15.memsetW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e15.memsetW

/-- info: 'Rv64mc.Table.BoolB1e15.keccakFW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e15.keccakFW
