/-
  Rv64mc.Proof.WalkC.HypF4

  `verify_keccak`'s (function 60) contract with its openings fresh, in the form `walk`'s `S6E` takes; derived from
  track P13b's `VerifyKeccakFr.FnFr` by `HypF4Fr.hypF4_of_fnFr` (`Table/KeccakP8P13b.verifyKeccakFr`). It is
  `VerifyKeccakW.FnT` (functional, total, `AbortStop`) with one more conjunct: on `Ok(openings)` the buffers of the
  returned openings (the inputs' point, the slices, the outputs' point when `Some`) are fresh, between the entry's
  and the return's `NEXT` (or empty). `walk`'s `S7` stores the outputs' claim into the column claims' spare capacity,
  which lies below the entry's `NEXT`; freshness puts the openings apart from it.

  ## Main definitions

  * `FreshOr`, `OpeningsFresh`, `VkFresh`, `HypF4`

  ## Main results

  * `fnT_of_F4`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime

/-- **The vector at `a` (of `16`-byte elements, `n` of them) is empty or its buffer fresh** between `m` and `m'`. -/
def FreshOr (env : Env) (m m' : MachineState) (a : Word) (n : Nat) : Prop :=
  n = 0 ∨ env.Fresh m m' (vecPtr m' a) (Layouts.E.byteSize * n)

/-- **The openings `o` at `a` have fresh buffers**: the inputs' point (`+ 0`), the slices (`+ 24`), and on `Some`
    the outputs' point (`+ 48`). -/
def OpeningsFresh (env : Env) (m m' : MachineState) (a : Word) (o : Model.KeccakOpenings) : Prop :=
  FreshOr env m m' (a + BitVec.ofNat 64 Layouts.KeccakOpenings.inputs) o.inputs.1.length ∧
    FreshOr env m m' (a + BitVec.ofNat 64 (Layouts.KeccakOpenings.inputs + 24)) o.inputs.2.length ∧
    match o.outputs with
    | some (pt, _) => FreshOr env m m' (a + BitVec.ofNat 64 Layouts.KeccakOpenings.outputs) pt.length
    | none => True

/-- **The new conjunct**: on `Ok(openings)` (the Model's result at the entry's shape), the openings at the result
    (`a0`) have fresh buffers. -/
def VkFresh (env : Env) (t : Model.TState) (inst output : List E) (regs : Reg → Word) (m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) : Prop :=
  match (Model.verifyKeccakRust (Spec.Keccak.VerifyKeccak.shapeOf regs) inst output).run t with
  | some (o, _) => OpeningsFresh env m m' (regs .x10) o
  | none => True

/-- **F4: `verify_keccak`'s functional total contract with fresh openings**, for every transcript state, `instance`
    and `output`. -/
def HypF4 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t inst output, HoldsT env p i need (Keccak.VerifyKeccakW.PreF env t inst output)
    (fun regs m r' m' => Keccak.VerifyKeccakW.PostF env t inst output regs m r' m' ∧
      VkFresh env t inst output regs m r' m') Keccak.VerifyKeccakT.Out AbortStop

/-- F4 gives `VerifyKeccakW.FnT`. -/
theorem fnT_of_F4 {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : HypF4 env p i need) :
    Keccak.VerifyKeccakW.FnT env p i need :=
  fun t inst output => Isa.TContract.mono (h t inst output) (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ⟨⟨ha, hf, hst, hP.1⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.WalkC
