/-
  Rv64mc.Table.HashP8P2b

  Track P2b's partial contracts of the hash functions, at the image: `keccak_f` (function 114) against its
  windows-free contract `Spec.Hash.KeccakF.spec`, from `Proof.Hash.KeccakFP.spec_ok` over `memcpy`'s and `memset`'s
  partial contracts (`Table/RuntimeP8P1`), its constant tables an environment fact (`HashT.KeccakTables`, which
  `Final/EnvFacts.hk` discharges at `Rv64mc.env`) and their alignment checked here on the image's addresses.

  ## Main results

  * `keccakF`
-/

import Rv64mc.Proof.Hash.KeccakFP.Entry
import Rv64mc.Table.RuntimeP8P1
import Rv64mc.Table.HashT

namespace Rv64mc.Table.HashP8P2b

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)

/-- **`keccak_f` at the image** (function 114), windows-free, over its tables. -/
theorem keccakF (hd : HashT.KeccakTables env) :
    Spec.Hash.KeccakF.spec env (liftProg fns) Idx.Verifier.Hash.KeccakF Needs.Verifier.Hash.KeccakF := fun ws =>
  Holds.mono_need (Proof.Hash.KeccakFP.spec_ok (needC := 16) Verifier.Hash.KeccakF.tmpl_eq Verifier.Hash.KeccakF.wf
    hd (by unfold Proof.Hash.KeccakFP.TablesAligned DataRef.Aligned; decide)
    (Holds.mono_need (RuntimeP8P1.memcpy env) (by decide)) (Holds.mono_need (RuntimeP8P1.memset env) (by decide))
    ws) (by decide)

end Rv64mc.Table.HashP8P2b

/-- info: 'Rv64mc.Table.HashP8P2b.keccakF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2b.keccakF
