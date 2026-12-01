/-
  Rv64mc.Final.EnvFactsP11

  The environment facts `Table.WalkP8P11.verifyExecutionCW` takes beyond `Final/EnvFacts.lean`'s, at the image's
  environment `env`: the static data ends at `NEXT`'s address (`hhi`, by definition of `env`), and four tables' words
  in the static data (`hz`, `hwb`, `hz11`, `hz4`), by the kernel's evaluation of `inDataCheck` on the image, as
  `Final/EnvFacts.lean` proves the others.

  ## Main results

  * `hhi`, `hz`, `hwb`, `hz11`, `hz4`
-/

import Rv64mc.Final.EnvFacts

namespace Rv64mc.EnvFacts

open RiscvZkvm.Rv64 MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Table Tools.ToLean

theorem hhi : env.staticHi = env.nextAddr := rfl

kernel_eq hz_check : inDataCheck [(Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91,
    Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)] = true

theorem hz : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91,
    Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)] :=
  inData_of_check hz_check

kernel_eq hwb_check : inDataCheck [(Verifier.Bus.VerifyBusBalance.link.d_c16_4cbbd8ca,
    Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)] = true

theorem hwb : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c16_4cbbd8ca,
    Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)] :=
  inData_of_check hwb_check

kernel_eq hz11_check : inDataCheck [(Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d,
    Verifier.Keccak.VerifyLayer.d_c264_44b8aa4d_words)] = true

theorem hz11 : DataRef.InData env [(Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d,
    Verifier.Keccak.VerifyLayer.d_c264_44b8aa4d_words)] :=
  inData_of_check hz11_check

kernel_eq hz4_check : inDataCheck [(Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91,
    Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words)] = true

theorem hz4 : DataRef.InData env [(Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91,
    Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words)] :=
  inData_of_check hz4_check

end Rv64mc.EnvFacts

/-- info: 'Rv64mc.EnvFacts.hhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.EnvFacts.hhi

/-- info: 'Rv64mc.EnvFacts.hz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.EnvFacts.hz

/-- info: 'Rv64mc.EnvFacts.hwb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.EnvFacts.hwb

/-- info: 'Rv64mc.EnvFacts.hz11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.EnvFacts.hz11

/-- info: 'Rv64mc.EnvFacts.hz4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.EnvFacts.hz4
