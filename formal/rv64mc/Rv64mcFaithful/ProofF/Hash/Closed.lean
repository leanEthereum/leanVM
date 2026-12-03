/-
  Rv64mcFaithful.ProofF.Hash.Closed

  **`Bytecode::new`'s contracts at the faithful image with no machine hypothesis**: `newContractT_image_k`
  (`Mem/Closure.lean`) with `keccak_hash`'s contract (`KeccakHashImage.keccakHash_image`, need `1152`), so the only
  hypotheses left are environment facts: the image's allocator (`hae`), `TAG`'s two words (`htag0`, `htag1`),
  `keccak_f`'s tables (`KeccakFData`) and an 8-aligned stack limit (`hsl`). The exact-stop form
  (`newContractT_image_c`), the no-abort form (`newContract_image_c`) and the total form (`newContractTH_image_c`)
  mirror `BytecodeNew/Total.lean`'s `newContractT_image`, `newContract_image` and `newContractTH_image`, at the stack
  `needNew 0 16 1152`; the `_le` forms hold at every larger stack (`HoldsTH.mono_need`).

  ## Main results

  * `newContractT_image_c`, `newContract_image_c`, `newContractTH_image_c`
  * `newContractT_image_le`, `newContract_image_le`, `newContractTH_image_le`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakHashImage

namespace Rv64mc.ProofF.Hash.Closed

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.ProofF.BytecodeNew (NewContractT NewContract NewPre NewPost NewOut newP needNew newContract_of_exact
  newContractTH_of_exact)
open Rv64mc.ProofF.Shared (KeccakFData)

/-- **`Bytecode::new` of the faithful image meets its exact-stop contract** from environment facts only. -/
theorem newContractT_image_c {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) :
    NewContractT env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New (needNew 0 16 1152) :=
  Mem.Closure.newContractT_image_k hae htag0 htag1 (Hash.KeccakHash.keccakHash_image hdata hsl (le_refl 1152))

/-- **`Bytecode::new` of the faithful image meets its contract** (no abort under `Room`) from environment facts
only. -/
theorem newContract_image_c {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) :
    NewContract env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New (needNew 0 16 1152) :=
  newContract_of_exact (newContractT_image_c hae htag0 htag1 hdata hsl)

/-- **`Bytecode::new` of the faithful image meets its total contract** (a stop only without `Room` for `newP`)
from environment facts only. -/
theorem newContractTH_image_c {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) (ws : List Word) :
    ContractTH env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New (needNew 0 16 1152)
      (NewPre env ws) (NewPost env ws) (fun regs _ a => NewOut regs a) (fun _ _ => newP ws)
      (fun _ _ => env.alloc.top) :=
  newContractTH_of_exact (newContractT_image_c hae htag0 htag1 hdata hsl) ws

/-- `newContractT_image_c` at any stack of at least `needNew 0 16 1152`. -/
theorem newContractT_image_le {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat} (hn : needNew 0 16 1152 ≤ need) :
    NewContractT env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New need :=
  fun ws live own τ => (newContractT_image_c hae htag0 htag1 hdata hsl ws live own τ).mono_need hn

/-- `newContract_image_c` at any stack of at least `needNew 0 16 1152`. -/
theorem newContract_image_le {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat} (hn : needNew 0 16 1152 ≤ need) :
    NewContract env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New need :=
  fun ws live own τ => (newContract_image_c hae htag0 htag1 hdata hsl ws live own τ).mono_need hn

/-- `newContractTH_image_c` at any stack of at least `needNew 0 16 1152`. -/
theorem newContractTH_image_le {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) (ws : List Word) {need : Nat}
    (hn : needNew 0 16 1152 ≤ need) :
    ContractTH env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New need
      (NewPre env ws) (NewPost env ws) (fun regs _ a => NewOut regs a) (fun _ _ => newP ws)
      (fun _ _ => env.alloc.top) :=
  fun live own τ => (newContractTH_image_c hae htag0 htag1 hdata hsl ws live own τ).mono_need hn

end Rv64mc.ProofF.Hash.Closed

/-- info: 'Rv64mc.ProofF.Hash.Closed.newContractT_image_c' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Hash.Closed.newContractT_image_c

/-- info: 'Rv64mc.ProofF.Hash.Closed.newContract_image_c' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Hash.Closed.newContract_image_c

/-- info: 'Rv64mc.ProofF.Hash.Closed.newContractTH_image_c' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Hash.Closed.newContractTH_image_c

/-- info: 'Rv64mc.ProofF.Hash.Closed.newContractT_image_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Hash.Closed.newContractT_image_le

/-- info: 'Rv64mc.ProofF.Hash.Closed.newContract_image_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Hash.Closed.newContract_image_le

/-- info: 'Rv64mc.ProofF.Hash.Closed.newContractTH_image_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Hash.Closed.newContractTH_image_le
