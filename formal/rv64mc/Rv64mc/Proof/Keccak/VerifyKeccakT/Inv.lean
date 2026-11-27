/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Inv

  The states at which `verify_keccak`'s proof is cut (template label `k` is program counter `2 k`; the stack pointer
  is `top - 2544`, so `sp + k` is `top + (2 ^ 64 - 2544 + k)`): after the grind (`I81`), after the lanes'
  `eq_kernel` (`I114`), after the weights' loop (`I162`), after `last` (`I214`), after the layers (`I326`, also at
  label 370), at the inputs' `sumcheck` (`I441`), after the slices' `next_scalars` (`I512`), and the epilogue
  (`FInv`, label 65). Each names the registers and frame words the rest of the function reads.

  ## Main definitions

  * `SlOk`, `I81`, `I114`, `I162`, `I214`, `I326`, `I441`, `I512`, `FInv`

  ## Main results

  * `ownSlice_mono`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Calls

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)

/-- A slice of `l` elements at `q` with some capacity's `VecOk`. -/
def SlOk (env : Env) (M : MachineState) (q l : Word) : Prop := ∃ c, VecOk env M c q l

/-- After the grind (label 81): the stack pointer, the result in `s1`, the transcript in `s2`, `log_steps` in `s3`
    (`instance`'s length, at least `4`), `depth` in `s4`, `instance` in `s5`, `output` at `sp + 0x48`, `BaseM`. -/
def I81 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x9 = regs .x10 ∧ R .x18 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 ∧ R .x21 = regs .x14 ∧ 4 ≤ (regs .x15).toNat ∧
    M.getMem (top + 18446744073709549144#64) = regs .x16 ∧ BaseM env ret top regs m M

/-- The frame words kept from label 105 on: the result at `sp + 0x40`, the transcript at `sp + 0x38`, `instance`
    at `sp + 0x20`, `log_steps - 4` at `sp + 0x10`. -/
def F2 (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709549136#64) = regs .x10 ∧ M.getMem (top + 18446744073709549128#64) = regs .x11 ∧
    M.getMem (top + 18446744073709549104#64) = regs .x14 ∧
    M.getMem (top + 18446744073709549088#64) = regs .x15 - 4#64

/-- After the lanes' `eq_kernel` (label 114): `F2`, `output` at `sp + 0x48`, the segment's challenges (`sp + 0x50`,
    pointer and length also in `s0`, `s1`), the point (`sp + 0x68`) and the lanes' kernel (`sp + 0x80`) `VecT`. -/
def I114 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ 4 ≤ (regs .x15).toNat ∧
    F2 top regs M ∧ M.getMem (top + 18446744073709549144#64) = regs .x16 ∧
    VecT env M (top + 18446744073709549152#64) 16 ∧ R .x8 = M.getMem (top + 18446744073709549160#64) ∧
    R .x9 = M.getMem (top + 18446744073709549168#64) ∧ VecT env M (top + 18446744073709549176#64) 16 ∧
    VecT env M (top + 18446744073709549200#64) 16 ∧ BaseM env ret top regs m M

/-- After the weights' loop (label 162): as `I114`, the segment's pointer and length at `sp + 0x30`, `sp + 0x28`,
    the lanes' pointer and length in `s6`, `s7`, the weights (capacity `s10`, pointer at `sp + 0x18`, length `s5`)
    `VecOk`. -/
def I162 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ 4 ≤ (regs .x15).toNat ∧
    F2 top regs M ∧ M.getMem (top + 18446744073709549144#64) = regs .x16 ∧
    VecT env M (top + 18446744073709549152#64) 16 ∧
    M.getMem (top + 18446744073709549120#64) = M.getMem (top + 18446744073709549160#64) ∧
    M.getMem (top + 18446744073709549112#64) = M.getMem (top + 18446744073709549168#64) ∧
    VecT env M (top + 18446744073709549176#64) 16 ∧ VecT env M (top + 18446744073709549200#64) 16 ∧
    R .x22 = M.getMem (top + 18446744073709549208#64) ∧ R .x23 = M.getMem (top + 18446744073709549216#64) ∧
    VecOk env M (R .x26) (M.getMem (top + 18446744073709549096#64)) (R .x21) ∧ BaseM env ret top regs m M

/-- After `last` (label 214): the transcript in `s11`, `F2`, the point `VecT`, the weights `VecOk`. -/
def I214 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x27 = regs .x11 ∧
    4 ≤ (regs .x15).toNat ∧ F2 top regs M ∧ VecT env M (top + 18446744073709549176#64) 16 ∧
    VecOk env M (R .x26) (M.getMem (top + 18446744073709549096#64)) (R .x21) ∧ BaseM env ret top regs m M

/-- After the layers (label 326, and label 370 when there is one layer): the transcript in `s11`, `F2`, the first
    claim (`sp + 0x98`) and the last (`sp + 0xf0`) `ClaimT`, the last claim's `mu` pointer and length in `s7`,
    `s6`. -/
def I326 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x27 = regs .x11 ∧
    4 ≤ (regs .x15).toNat ∧ F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549224#64) ∧
    VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
    R .x23 = M.getMem (top + 18446744073709549320#64) ∧ R .x22 = M.getMem (top + 18446744073709549328#64) ∧
    BaseM env ret top regs m M

/-- At the inputs' `sumcheck` (label 441): as `I326` without the first claim; the outputs' point capacity in `s0`,
    the niche `-1` (no committed outputs) or the capacity of the vector whose pointer and length are at `sp + 0x150`,
    `sp + 0x158`. -/
def I441 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x27 = regs .x11 ∧
    4 ≤ (regs .x15).toNat ∧ F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
    R .x23 = M.getMem (top + 18446744073709549320#64) ∧ R .x22 = M.getMem (top + 18446744073709549328#64) ∧
    (R .x8 = 18446744073709551615#64 ∨
      VecOk env M (R .x8) (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64))) ∧
    BaseM env ret top regs m M

/-- After the slices' `next_scalars` (label 512): the transcript in `s11`, the result at `sp + 0x40`,
    `log_steps - 4` at `sp + 0x10`, the last claim `ClaimT` with its `mu` in `s7`, `s6`, the outputs' capacity at
    `sp + 0x38` (`-1` or `VecOk` as in `I441`), the inputs' `low` (`s10`, `s5`) and slot (`s2`, `s8`) `SlOk`, `-1` in
    `s1`, the scalars' header at `sp + 0x560` in `s3`, `s4`, `a2`, `VecT` unless `Err`. -/
def I512 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧
    M.getMem (top + 18446744073709549136#64) = regs .x10 ∧
    M.getMem (top + 18446744073709549088#64) = regs .x15 - 4#64 ∧
    VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
    R .x23 = M.getMem (top + 18446744073709549320#64) ∧ R .x22 = M.getMem (top + 18446744073709549328#64) ∧
    (M.getMem (top + 18446744073709549128#64) = 18446744073709551615#64 ∨
      VecOk env M (M.getMem (top + 18446744073709549128#64)) (M.getMem (top + 18446744073709549408#64))
        (M.getMem (top + 18446744073709549416#64))) ∧
    SlOk env M (R .x26) (R .x21) ∧ SlOk env M (R .x18) (R .x24) ∧ R .x9 = 18446744073709551615#64 ∧
    R .x19 = M.getMem (top + 18446744073709550448#64) ∧ R .x20 = M.getMem (top + 18446744073709550456#64) ∧
    R .x12 = M.getMem (top + 18446744073709550464#64) ∧
    (M.getMem (top + 18446744073709550448#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709550448#64) 16) ∧
    BaseM env ret top regs m M

/-- At the epilogue (label 65): the stack pointer, `BaseM`, the result `ResOk`. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ BaseM env ret top regs m M ∧ ResOk env M (regs .x10)

/-- **An `OwnSlice` kept** as `NEXT` grows and the stack pointer goes down. -/
theorem ownSlice_mono {env : Env} {m M : MachineState} {top top' a : Word} {n : Nat}
    (h : OwnSlice env m top a n) (hn : (env.next m).toNat ≤ (env.next M).toNat) (ht : top'.toNat ≤ top.toNat) :
    OwnSlice env M top' a n :=
  h.imp_right fun ⟨⟨ho, hlt⟩, hw⟩ => ⟨⟨ho.imp (fun h => by omega) (fun h => by omega), hlt⟩, hw⟩

end Rv64mc.Proof.Keccak.VerifyKeccakT
