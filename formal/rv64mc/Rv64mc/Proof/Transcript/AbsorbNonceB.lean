/-
  Rv64mc.Proof.Transcript.AbsorbNonceB

  `Sponge::absorb_nonce` never aborts when no ground challenge waits (`specB`): `AbsorbNonceT`'s total contract with
  no stopping set, under `PreB`, `AbsorbNonceT.PreT` and the ground state `none` (`TranscriptOkB.Ground`), what
  `absorb`'s assert asks (`AbsorbB`), returning the sponge `SpongeT` with the ground state `some`: the challenge the
  permutation drew waits for the next `sample`. The proof is `AbsorbNonceT`'s over `AbsorbB` and `DuplexB`. It does
  not allocate.

  ## Main definitions

  * `PreB`, `PostB`, `specB`

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Transcript.AbsorbNonceT
import Rv64mc.Proof.Transcript.AbsorbB

namespace Rv64mc.Proof.Transcript.AbsorbNonceB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.SpongeReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript.AbsorbNonceT (PreT)
open Rv64mc.Gen.Verifier.Transcript.Sponge.AbsorbNonce (Link tmpl)

/-- The precondition with no abort: `AbsorbNonceT.PreT` and no ground challenge waiting. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (regs .x10) false

/-- The postcondition with no abort: the sponge `SpongeT`, a ground challenge waiting. -/
def PostB (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (regs .x10) ∧ Ground m' (regs .x10) true

/-- **`Sponge::absorb_nonce` with no abort**: `PreB` to `PostB`, writing at most the sponge. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) AbsorbNonce.Out

set_option rv_sym.heap true in
/-- **`Sponge::absorb_nonce` never aborts with no ground challenge waiting.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needD : Nat} (hnA : 16 + needA ≤ need) (hnD : 16 + needD ≤ need)
    (hab : AbsorbB.specB env p L.absorb.idx needA)
    (hdx : DuplexB.specB env p L.duplex.idx needD) : specB env p i need := by
  show HoldsT env p i need (fun regs m => PreT env regs m ∧ m.getMem (regs .x10) = 0#64)
    (fun regs _ _ m' => SpongeT env m' (regs .x10) ∧ m'.getMem (regs .x10) = 1#64) AbsorbNonce.Out
  have hab' : HoldsT env p L.absorb.idx needA (fun regs m => AbsorbT.PreT env regs m ∧ m.getMem (regs .x10) = 0#64)
      (fun regs _ _ m' => SpongeT env m' (regs .x10) ∧ m'.getMem (regs .x10) = 0#64) Absorb.Out := hab
  rv_autoT hp with [hL, (by omega : env.stackLimit.toNat + 16 ≤ top.toNat), hpre_14.top_le] using [hab', hdx]
  exact Or.inr rfl

variable {env : Env}

/-- `PreB` at a heap end no lower than `NEXT`: the sponge owned. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hS, ho⟩, hg⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  exact ⟨⟨TranscriptOkB.SpongeT.lower hS ho hlim hn hle, ho⟩, hg⟩

end Rv64mc.Proof.Transcript.AbsorbNonceB

/-- info: 'Rv64mc.Proof.Transcript.AbsorbNonceB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.AbsorbNonceB.total
