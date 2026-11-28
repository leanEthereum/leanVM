/-
  Rv64mc.Table.HashP8P2

  Track P2's partial contracts of the hash functions, at the image: `xor_block` (function 123) under its corrected
  contract (`Spec.Hash.XorBlock.specR`), from `Proof.Hash.XorBlock.ok`; `Digest::words` (function 144) windowed,
  from its total contract (`Proof.Bridge.DigestWordsW`); `keccak_f` (function 114): its functional total contract
  (`Proof.Hash.KeccakF.entry_ok`) and the windowed partial one from it (`Proof.Bridge.KeccakFW`), over its constant
  tables (`HashT.KeccakTables`, which `Final/EnvFacts.hk` discharges at `Rv64mc.env`).

  ## Main results

  * `xorBlock`, `digestWordsW`, `keccakFT2`, `keccakFW`
-/

import Rv64mc.Proof.Hash.XorBlock
import Rv64mc.Proof.Bridge.DigestWordsW
import Rv64mc.Proof.Bridge.KeccakFW
import Rv64mc.Table.HashT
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

/-- **`keccak_f`'s functional total contract at the image** (function 114), over its tables. -/
theorem keccakFT2 (hd : HashT.KeccakTables env) :
    Proof.Bridge.KeccakFW.specT env (liftProg fns) Idx.Verifier.Hash.KeccakF Needs.Verifier.Hash.KeccakF := fun ws =>
  HoldsT.mono_need (Proof.Hash.KeccakF.entry_ok (needC := 16) Verifier.Hash.KeccakF.tmpl_eq Verifier.Hash.KeccakF.wf
    hd (CopyUseT.memcpy env) (HoldsT.mono_need (RuntimeT.memset env) (by decide)) ws) (by decide)

/-- **`keccak_f` at the image** (function 114), windowed, over its tables. -/
theorem keccakFW (hd : HashT.KeccakTables env) :
    Proof.Bridge.KeccakFW.specW env (liftProg fns) Idx.Verifier.Hash.KeccakF Needs.Verifier.Hash.KeccakF :=
  Proof.Bridge.KeccakFW.ofT (keccakFT2 env hd)

end Rv64mc.Table.HashP8P2

/-- info: 'Rv64mc.Table.HashP8P2.xorBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2.xorBlock

/-- info: 'Rv64mc.Table.HashP8P2.digestWordsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2.digestWordsW

/-- info: 'Rv64mc.Table.HashP8P2.keccakFT2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2.keccakFT2

/-- info: 'Rv64mc.Table.HashP8P2.keccakFW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.HashP8P2.keccakFW
