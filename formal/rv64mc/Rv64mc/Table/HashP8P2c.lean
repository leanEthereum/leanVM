/-
  Rv64mc.Table.HashP8P2c

  Track P2c's partial contracts at the image: the `NEXT`-keeping second contracts (`Spec/Runtime/KeepsNext.lean`)
  of `xor_block` (function 123, `Proof.Hash.XorBlockN.ok`), `keccak_f` (function 114, `Proof.Hash.KeccakFP.spec_okN`
  over `memcpy`'s and `memset`'s partial contracts, its tables an environment fact, `HashT.KeccakTables`) and
  `Input::word` (function 4, `Proof.Runtime.InputWordN.ok`). `keccak_f`'s also takes `NEXT`'s data reference
  (`hnext`, the environment's allocator fact), which puts `NEXT` at a multiple of 8. `keccak_hash` (function 122)
  against its corrected contract `Spec.Hash.KeccakHash.specS`, from `Proof.Hash.KeccakHashP.ok` over them.

  ## Main results

  * `next_aligned`, `xorBlockN`, `keccakFN`, `keccakHashS`, `inputWordN`
-/

import Rv64mc.Proof.Hash.XorBlockN
import Rv64mc.Proof.Runtime.InputWordN
import Rv64mc.Proof.Hash.KeccakFP.Entry
import Rv64mc.Proof.Hash.KeccakHashP.Entry
import Rv64mc.Table.RuntimeP8P1
import Rv64mc.Table.HashT
import Rv64mc.Gen.Link.Misc

namespace Rv64mc.Table.HashP8P2c

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)

/-- `NEXT`'s address, from its data reference, is a multiple of 8. -/
theorem next_aligned (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    env.nextAddr.toNat % 8 = 0 := by
  rw [← hnext]; decide

/-- **`xor_block` at the image** (function 123), keeping `NEXT`. -/
theorem xorBlockN : Spec.Hash.XorBlock.specRN env (liftProg fns) Idx.Verifier.Hash.XorBlock
    Needs.Verifier.Hash.XorBlock :=
  Proof.Hash.XorBlockN.ok env _ _ _ Verifier.Hash.XorBlock.tmpl_eq (by decide)

/-- **`keccak_f` at the image** (function 114), keeping `NEXT`, over its tables. -/
theorem keccakFN (hd : HashT.KeccakTables env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    Spec.Hash.KeccakF.specN env (liftProg fns) Idx.Verifier.Hash.KeccakF Needs.Verifier.Hash.KeccakF := fun ws =>
  Holds.mono_need (Proof.Hash.KeccakFP.spec_okN (needC := 16) (next_aligned env hnext) Verifier.Hash.KeccakF.tmpl_eq
    Verifier.Hash.KeccakF.wf hd (by unfold Proof.Hash.KeccakFP.TablesAligned DataRef.Aligned; decide)
    (Holds.mono_need (RuntimeP8P1.memcpy env) (by decide)) (Holds.mono_need (RuntimeP8P1.memset env) (by decide))
    ws) (by decide)

/-- **`keccak_hash` at the image** (function 122), against its corrected contract `KeccakHash.specS`, over its
    callees' instances, `keccak_f`'s tables and `NEXT`'s data reference. -/
theorem keccakHashS (hd : HashT.KeccakTables env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    Spec.Hash.KeccakHash.specS env (liftProg fns) Idx.Verifier.Hash.KeccakHash Needs.Verifier.Hash.KeccakHash :=
  Proof.Hash.KeccakHashP.ok (needC := 672) (next_aligned env hnext) Verifier.Hash.KeccakHash.tmpl_eq
    Verifier.Hash.KeccakHash.wf (Holds.mono_need (RuntimeP8P1.memcpy env) (by decide))
    (Holds.mono_need (RuntimeP8P1.memset env) (by decide)) (fun ws bs => Holds.mono_need (xorBlockN env ws bs)
    (by decide)) (keccakFN env hd hnext)

/-- **`Input::word` at the image** (function 4), keeping `NEXT`. -/
theorem inputWordN :
    Spec.Runtime.InputWordSpecN env (liftProg fns) Idx.VerifierRv64.Input.Word Needs.VerifierRv64.Input.Word :=
  Proof.Runtime.InputWordN.ok VerifierRv64.Input.Word.link VerifierRv64.Input.Word.tmpl_eq VerifierRv64.Input.Word.wf
    (Table.Runtime.halt env)

end Rv64mc.Table.HashP8P2c

/-- info: 'Rv64mc.Table.HashP8P2c.xorBlockN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2c.xorBlockN

/-- info: 'Rv64mc.Table.HashP8P2c.keccakFN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2c.keccakFN

/-- info: 'Rv64mc.Table.HashP8P2c.keccakHashS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2c.keccakHashS

/-- info: 'Rv64mc.Table.HashP8P2c.inputWordN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2c.inputWordN
