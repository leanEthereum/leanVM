/-
  Rv64mc.Proof.Mem.Closure

  **Wave T1's closure at the faithful image**: the C wrappers `memcpy` and `memmove` meet `MemcpyGH` and
  `MemmoveGH` (through `compiler_builtins`' bodies), so `MemcpyH`; with them the allocator's contracts
  (`alloc_image_m`) lose their `MemcpyH` premise, `keccak_f` meets `KeccakFC` from environment facts only, and
  `Bytecode::new`'s exact-stop contract (`newContractT_image`) needs only `KeccakH` (wave T2) besides environment
  facts.

  The environment facts: the heap's end 8-aligned (`AllocEnv.image`'s), the stack limit 8-aligned (the image's
  `0xb0000000`), `keccak_f`'s tables (`KeccakFData`), and `Bytecode::new`'s `hae`, `htag0`, `htag1`.

  ## Main results

  * `memcpy_image`, `memmove_image`, `memcpyH_image`
  * `alloc_image_c`: `alloc_image_m` with no machine hypothesis
  * `keccakF_closed`
  * `newContractT_image_k`: `Bytecode::new` from `KeccakH` alone
-/

import Rv64mc.Proof.Mem.MemcpyImage
import Rv64mc.Proof.Mem.MemmoveImage
import Rv64mc.Proof.Mem.Memset
import Rv64mc.Proof.Mem.Wrappers
import Rv64mc.Proof.Hash.KeccakFImage
import Rv64mc.Proof.BytecodeNew.Total

namespace Rv64mc.Proof.Mem.Closure

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.Proof.BytecodeNew (MemcpyGH MemcpyH KeccakH NewContractT needNew memcpyH_of_G newContractT_image)
open Rv64mc.Proof.Hash.KeccakF (KeccakFC KeccakFData keccakF_image)
open Rv64mc.Proof.Alloc.Hyps
open Rv64mc.Proof.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.Proof.Alloc.Deallocate (DeallocSpecTC)

/-- **The C wrapper `memcpy` of the faithful image meets `MemcpyGH`**, at every stack need from 16. -/
theorem memcpy_image (env : EnvH) {need : Nat} (hn : 16 ≤ need) :
    MemcpyGH env (liftProg Gen.fns) Gen.Idx.Memcpy need :=
  Wrappers.memcpy Gen.Memcpy.tmpl_eq Gen.Memcpy.wf (Memcpy.builtins_image env hn)

/-- **The C wrapper `memmove` of the faithful image meets `MemmoveGH`**, at every stack need from 16. -/
theorem memmove_image (env : EnvH) {need : Nat} (hn : 16 ≤ need) :
    MemmoveGH env (liftProg Gen.fns) Gen.Idx.Memmove need :=
  Wrappers.memmove Gen.Memmove.tmpl_eq Gen.Memmove.wf (Memmove.builtins_image env hn)

/-- **`memcpy` of the faithful image meets the pilot's `MemcpyH`**, on a heap whose end is 8-aligned. -/
theorem memcpyH_image (env : EnvH) (htop : env.alloc.top % 8 = 0) {need : Nat} (hn : 16 ≤ need) :
    MemcpyH env (liftProg Gen.fns) Gen.Idx.Memcpy need :=
  memcpyH_of_G htop (memcpy_image env hn)

/-- **Every allocator contract at the faithful image**, from environment facts only: `alloc_image_m` at
`memcpy`'s need 16. -/
theorem alloc_image_c (env : EnvH) (htop : env.alloc.top % 8 = 0) :
    AffSpecT env (liftProg Gen.fns) Gen.Idx.LinkedListAllocator.Hole.HoleList.AllocateFirstFit ∧
    (∀ need, 80 ≤ need →
      DeallocSpecTC env (liftProg Gen.fns) Gen.Idx.LinkedListAllocator.Hole.HoleList.Deallocate need) ∧
    (∀ need, 48 ≤ need → RustAllocSpecT env (liftProg Gen.fns) Gen.Idx.Rustc.RustAlloc need) ∧
    (∀ need, 176 ≤ need →
      FinishGrowSpecT env (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecInner.FinishGrow need) ∧
    (∀ need, 224 ≤ need →
      GrowOneSpecT env 2 2 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecU16.GrowOne need ∧
      GrowOneSpecT env 8 8 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecK.GrowOne need ∧
      GrowOneSpecT env 8 16 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecE.GrowOne need ∧
      GrowOneSpecT env 8 24 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecVecForm.GrowOne need ∧
      GrowOneSpecT env 8 32 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecFoldRound.GrowOne need ∧
      GrowOneSpecT env 8 40 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne need ∧
      GrowOneSpecT env 8 48 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecColumnClaim.GrowOne need ∧
      GrowOneSpecT env 8 80 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecGluedClaim.GrowOne need ∧
      DoReserveSpecT env (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal
        need) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Alloc.alloc_image_m env (memcpyH_image env htop (le_refl 16))
  exact ⟨h1, h2, h3, fun need h => h4 need (by omega) h, fun need h => h5 need (by omega) h⟩

/-- **`keccak_f` of the faithful image meets `KeccakFC`**, from environment facts only, at every need from
656 (its frame 640 and `memcpy`'s 16). -/
theorem keccakF_closed {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat}
    (hn : 656 ≤ need) : KeccakFC env (liftProg Gen.fns) Gen.Idx.Verifier.Hash.KeccakF need :=
  keccakF_image hdata hsl (memcpy_image env (le_refl 16)) (Memset.memset_image env 0) (by omega)

/-- **`Bytecode::new` of the faithful image meets its exact-stop contract from `KeccakH` alone**, besides
`newContractT_image`'s environment facts: `memcpy` and `memset` discharged. -/
theorem newContractT_image_k {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
    {needK : Nat} (hkec : KeccakH env (liftProg Gen.fns) Gen.Idx.Verifier.Hash.KeccakHash needK) :
    NewContractT env (liftProg Gen.fns) Gen.Idx.Verifier.Bytecode.Bytecode.New (needNew 0 16 needK) :=
  newContractT_image hae htag0 htag1 (memcpy_image env (le_refl 16))
    (Memset.memsetH_image env (by rw [hae]; decide) 0) hkec

end Rv64mc.Proof.Mem.Closure

/-- info: 'Rv64mc.Proof.Mem.Closure.memcpy_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Mem.Closure.memcpy_image

/-- info: 'Rv64mc.Proof.Mem.Closure.memcpyH_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Mem.Closure.memcpyH_image

/-- info: 'Rv64mc.Proof.Mem.Closure.alloc_image_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Mem.Closure.alloc_image_c

/-- info: 'Rv64mc.Proof.Mem.Closure.keccakF_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Mem.Closure.keccakF_closed

/-- info: 'Rv64mc.Proof.Mem.Closure.newContractT_image_k' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Mem.Closure.newContractT_image_k

/-- info: 'Rv64mc.Proof.Mem.Closure.memmove_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Mem.Closure.memmove_image
