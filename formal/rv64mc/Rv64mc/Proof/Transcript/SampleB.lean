/-
  Rv64mc.Proof.Transcript.SampleB

  `Sponge::sample` never aborts (`specB`): `SampleT`'s total contract with no stopping set, under the same
  precondition (`SampleT.PreT`), returning the sponge `SpongeT` with no ground challenge waiting (`TranscriptOkB
  .Ground`): it takes a waiting one, else permutes by `duplex` (`DuplexB`), which keeps the tag `None`'s. The proof
  is `SampleT`'s over `DuplexB`. It does not allocate.

  ## Main definitions

  * `PostB`, `specB`

  ## Main results

  * `total`, `preT_lower`
-/

import Rv64mc.Proof.Transcript.SampleT
import Rv64mc.Proof.Transcript.DuplexB

namespace Rv64mc.Proof.Transcript.SampleB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.SpongeReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript.SampleT (PreT)
open Rv64mc.Gen.Verifier.Transcript.Sponge.Sample (Link tmpl)

/-- The postcondition with no abort: the sponge `SpongeT`, no ground challenge waiting. -/
def PostB (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (regs .x10) ∧ Ground m' (regs .x10) false

/-- **`Sponge::sample` with no abort**: `SampleT.PreT` to `PostB`, writing at most the sponge. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostB env) Sample.Out

set_option rv_sym.heap true in
/-- **`Sponge::sample` never aborts.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 16 + needD ≤ need)
    (hdx : DuplexB.specB env p L.duplex.idx needD) : specB env p i need := by
  show HoldsT env p i need (PreT env)
    (fun regs _ _ m' => SpongeT env m' (regs .x10) ∧ m'.getMem (regs .x10) = 0#64) Sample.Out
  rv_autoT hp with [hL, (by omega : env.stackLimit.toNat + 16 ≤ top.toNat), hpre_13.top_le] using [hdx]
  all_goals first
    | exact Or.inl rfl
    | (rw [hret1_21]; exact MachineState.getMem_setMem_eq)

variable {env : Env}

/-- `SampleT.PreT` at a heap end no lower than `NEXT`: the sponge owned. -/
theorem preT_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreT env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreT (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨hS, ho⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  exact ⟨TranscriptOkB.SpongeT.lower hS ho hlim hn hle, ho⟩

end Rv64mc.Proof.Transcript.SampleB

/-- info: 'Rv64mc.Proof.Transcript.SampleB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SampleB.total
