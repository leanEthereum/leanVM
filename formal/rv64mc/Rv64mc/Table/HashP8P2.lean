/-
  Rv64mc.Table.HashP8P2

  Track P2's partial contracts of the hash functions, at the image: `xor_block` (function 123) under its corrected
  contract (`Spec.Hash.XorBlock.specR`), from `Proof.Hash.XorBlock.ok`; `Digest::words` (function 144) windowed, from its
  total contract (`Proof.Bridge.DigestWordsW`).

  ## Main results

  * `xorBlock`, `digestWordsW`
-/

import Rv64mc.Proof.Hash.XorBlock
import Rv64mc.Proof.Bridge.DigestWordsW
import Rv64mc.Table.CopyUseT
import Rv64mc.Gen.Needs
import Rv64mc.Gen.Link.Verifier.Hash

namespace Rv64mc.Table.HashP8P2

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)

/-- **`xor_block` at the image** (function 123), under its corrected contract. -/
theorem xorBlock : Spec.Hash.XorBlock.specR env (liftProg fns) Idx.Verifier.Hash.XorBlock
    Needs.Verifier.Hash.XorBlock :=
  Proof.Hash.XorBlock.ok env _ _ _ Verifier.Hash.XorBlock.tmpl_eq (by decide)

/-- **`Digest::words` at the image** (function 144), windowed. -/
theorem digestWordsW : Proof.Bridge.DigestWordsW.specW env (liftProg fns) Idx.Verifier.Hash.Digest.Words
    Needs.Verifier.Hash.Digest.Words :=
  Proof.Bridge.DigestWordsW.ofT (CopyUseT.digestWords env)

end Rv64mc.Table.HashP8P2

/-- info: 'Rv64mc.Table.HashP8P2.xorBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2.xorBlock

/-- info: 'Rv64mc.Table.HashP8P2.digestWordsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2.digestWordsW
