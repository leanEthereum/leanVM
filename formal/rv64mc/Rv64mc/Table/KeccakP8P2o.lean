/-
  Rv64mc.Table.KeccakP8P2o

  Wave 8's track P2o at the image (`liftProg Gen.fns`): `keccak::open` (function 139) computes `Model.openRust`
  (`openF`, `OpenW.FnT`, under `Open.Pre`'s bounds `depth ≤ 24` and `first + count < 2^32`) and its windowed partial
  contract (`openW`), over its callees' functional `Table` theorems. Also the static `&[None; 4]` that
  `verify_keccak` (site 450) and `verify_bus_balance` (site 288) pass to `sumcheck`, the same `12` zero words of
  `.rodata`: between the heap's end and `NEXT`'s address, and `4` `None`s wherever the static data is in place
  (`noneKeccak`, `noneBus`), its words the data hypothesis of each. Open hypotheses: `keccak_f`'s constant tables,
  the carry-less multiplication table, the static data's tables named below, the allocator's two facts.

  ## Main results

  * `noneKeccak`, `noneBus`, `openF`, `openW`
-/

import Rv64mc.Table.KeccakP8P2n
import Rv64mc.Table.RuntimeP8P3j
import Rv64mc.Table.RuntimeP8P1
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Keccak.OpenW

namespace Rv64mc.Table.KeccakP8P2o

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Keccak Rv64mc.Proof.Transcript
open Rv64mc.Proof.Field

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`verify_keccak`'s `&[None; 4]`** (site 450): static, and four `None`s where the static data is in place. -/
theorem noneKeccak (hz : DataRef.InData env [(Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91,
      Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words)]) :
    Spec.Transcript.InStatic env (Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.hi +
      Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.lo) (Layouts.OptionE.byteSize * 4) ∧
    ∀ M, env.Static M → Spec.Transcript.Sumcheck.OptionsAt M (Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.hi +
      Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.lo) (List.replicate 4 none) := by
  refine ⟨?_, fun M hs => VerifyLayerW.optionsAt_nones (hz.words List.mem_cons_self) hs
    KeccakP8P2n.rodataNones.2.2.1 KeccakP8P2n.rodataNones.2.2.2 (by decide)⟩
  unfold Spec.Transcript.InStatic
  rw [hend, ← hnext]
  decide

/-- **`verify_bus_balance`'s `&[None; 4]`** (site 288): static, and four `None`s where the static data is in
    place. -/
theorem noneBus (hz : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91,
      Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)]) :
    Spec.Transcript.InStatic env (Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91.hi +
      Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91.lo) (Layouts.OptionE.byteSize * 4) ∧
    ∀ M, env.Static M → Spec.Transcript.Sumcheck.OptionsAt M (Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91.hi +
      Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91.lo) (List.replicate 4 none) := by
  refine ⟨?_, fun M hs => VerifyLayerW.optionsAt_nones (hz.words List.mem_cons_self) hs
    KeccakP8P2n.rodataNones.2.1.1 KeccakP8P2n.rodataNones.2.1.2 (by decide)⟩
  unfold Spec.Transcript.InStatic
  rw [hend, ← hnext]
  decide

variable (hk : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hfe : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
include hk hc hdiv hfe

/-- **`keccak::open` at the image** (function 139): the mirror's `open`. -/
theorem openF : OpenW.FnT env (liftProg fns) Idx.Verifier.Keccak.Open Needs.Verifier.Keccak.Open :=
  OpenW.total env _ _ _ Verifier.Keccak.Open.tmpl_eq Verifier.Keccak.Open.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeP8P3j.fromElemOptionEF env hnext hend hfe) (TranscriptP8P3m.sumcheckF env hk hc hnext hend)
    (RuntimeT.sliceIndexFail env) (MultilinearP8P2l.eqKernelF env hc hdiv hnext hend) (RuntimeT.memset env)
    (RuntimeP8P1.memset env) (RuntimeT.panicBoundsCheck env) (FieldT.eMul env hc) (CopyUseT.memcpy env)
    (RuntimeP8P1.memcpy env)

/-- `keccak::open`'s windowed partial contract at the image. -/
theorem openW : OpenW.specW env (liftProg fns) Idx.Verifier.Keccak.Open Needs.Verifier.Keccak.Open :=
  OpenW.ofT (openF env hnext hend hk hc hdiv hfe)

end Rv64mc.Table.KeccakP8P2o

/-- info: 'Rv64mc.Table.KeccakP8P2o.noneKeccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2o.noneKeccak

/-- info: 'Rv64mc.Table.KeccakP8P2o.noneBus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2o.noneBus

/-- info: 'Rv64mc.Table.KeccakP8P2o.openF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2o.openF

/-- info: 'Rv64mc.Table.KeccakP8P2o.openW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2o.openW
