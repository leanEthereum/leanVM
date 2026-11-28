/-
  Rv64mc.Table.TranscriptP8P1

  `Transcript::samples` at the image with `memcpy` and `Vec<E>::reserve` proved (`Table/RuntimeP8P1.builtinMemcpy`,
  `Table/AllocP8P1.reserveE`). Left: `alloc`'s two facts about the image (`hnext`, `hend`), `keccak_f`'s contract,
  and `memset`'s first contract `MemsetSpec`, which `Sponge::duplex`'s proof takes and which is false of the template
  (track P4: `Spec/Runtime/MemsetOwned.lean`); removing it takes `duplex` re-proved against `MemsetSpecO`.

  ## Main results

  * `samples`
-/

import Rv64mc.Table.Transcript
import Rv64mc.Table.AllocP8P1

namespace Rv64mc.Table.TranscriptP8P1

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`Transcript::samples` at the image** (function 132), with `memcpy` and `reserve` proved. -/
theorem samples
    (hsb : Spec.Runtime.MemsetSpec env (liftProg fns) Idx.CompilerBuiltins.Mem.Memset Needs.CompilerBuiltins.Mem.Memset)
    (hkf : Spec.Hash.KeccakF.spec env (liftProg fns) Idx.Verifier.Hash.KeccakF Needs.Verifier.Hash.KeccakF) :
    Spec.Transcript.Samples.spec env (liftProg fns) 132 Needs.Verifier.Transcript.Transcript.Samples :=
  Table.Transcript.samples env (RuntimeP8P1.builtinMemcpy env) hsb hkf (Table.Runtime.alloc env hnext hend)
    (AllocP8P1.reserveE env hnext hend)

end Rv64mc.Table.TranscriptP8P1

/-- info: 'Rv64mc.Table.TranscriptP8P1.samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P1.samples
