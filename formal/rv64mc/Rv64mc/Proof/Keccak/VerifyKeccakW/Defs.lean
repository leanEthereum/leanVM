/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.Defs

  The functional total contract of `verify_keccak` (`FnT`: `VerifyKeccakT.PreT` and `VerifyKeccak.Pre` to
  `VerifyKeccakT.PostT` and `VerifyKeccak.Post`), its windowed partial form (`specW`, `ofT`), and the invariants at the
  joins of its parts, each `VerifyKeccakT`'s with values: `Rest` (the transcript at `tk`, and the whole run at `t`
  the run of what is left from `tk`), after the lanes' kernel (`I114W`), after the first layer (`J264W`), at the
  inputs' `sumcheck` (`I441W`) and at the epilogue (`FInvW`, the contract's `Post`). `instance` and `output` are
  allocated, so every memory with `BaseM` holds them (`inst_keep`, `out_keep`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `shOf`, `Rest`, `FInvW`, `I114W`, `J264W`, `I441W`

  ## Main results

  * `ofT`, `live_keep`, `inst_keep`, `out_keep`, `ret_okW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Total
import Rv64mc.Proof.Keccak.VerifyKeccakW.Model
import Rv64mc.Proof.Keccak.VerifyLayerW.Total
import Rv64mc.Proof.Keccak.OpenW
import Rv64mc.Spec.Keccak.VerifyKeccak
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- The functional precondition: the safety one and the first contract's. -/
def PreF (env : Env) (t : Model.TState) (inst output : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Keccak.VerifyKeccak.Pre env t inst output regs m

/-- The functional postcondition: the safety one and the first contract's. -/
def PostF (env : Env) (t : Model.TState) (inst output : List E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Spec.Keccak.VerifyKeccak.Post env t inst output regs m r' m'

/-- **The functional total contract of `verify_keccak`**, for every transcript state, `instance` and `output`. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t inst output, HoldsT env p i need (PreF env t inst output) (PostF env t inst output) Out AbortStop

/-- **The windowed partial contract** under `FnT`'s precondition: `VerifyKeccak.Post`. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t inst output, HoldsW env p i need (PreF env t inst output) (Spec.Keccak.VerifyKeccak.Post env t inst output) Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun t inst output => ((h t inst output).holds_abort_code).mono (fun _ _ h => h)
    (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩) (fun _ _ _ _ h => h)

/-- The shape at the entry's registers. -/
abbrev shOf (regs : Reg → Word) : Model.KeccakShape := Spec.Keccak.VerifyKeccak.shapeOf regs

/-- **What is left to run**: the transcript (`a1` at the entry) is `tk`, and the whole run from `t` is `k`'s from
    `tk`. -/
def Rest (env : Env) (M : MachineState) (regs : Reg → Word) (t : Model.TState) (inst output : List E)
    (k : Model.TM Model.KeccakOpenings) (tk : Model.TState) : Prop :=
  (Model.verifyKeccakRust (shOf regs) inst output).run t = k.run tk ∧ TranscriptAt env M (regs .x11) tk

/-- At the epilogue (label 65): `FInv` and the contract's `Post`. -/
def FInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  FInv env ret top regs m R M ∧ Spec.Keccak.VerifyKeccak.Post env t inst output regs m R M

/-- **After the lanes' kernel** (label 114): `I114`, the segment's challenges at `sp + 0x50`, the point
    `instance[4..] ++ segment` at `sp + 0x68`, the lanes' kernel at `sp + 0x80`, and what is left `afterLanes`. -/
def I114W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  I114 env ret top regs m R M ∧ ∃ (segment lanePt : List E) (tk : Model.TState),
    Rest env M regs t inst output
      (afterLanes (shOf regs) inst output segment (Model.eqKernelRust lanePt)) tk ∧
    segment.length = segBits (shOf regs) ∧ lanePt.length = 5 ∧
    MuW env M (top + 18446744073709549152#64) segment ∧
    MuW env M (top + 18446744073709549176#64) (inst.drop 4 ++ segment) ∧
    MuW env M (top + 18446744073709549200#64) (Model.eqKernelRust lanePt)

/-- **After the first layer** (label 264): `J264`, `committed` in `s9`, `s8`, the first claim at `sp + 0x98` (with a
    point and `1600` weights), `verify_layer`'s result at `sp + 0x560` as its `Post` says, and what is left
    `afterFirst`, from the transcript `tk` before the layer. -/
def J264W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  J264 env ret top regs m R M ∧ ∃ (first : KeccakClaim) (committed : E) (tk : Model.TState),
    (Model.verifyKeccakRust (shOf regs) inst output).run t = (afterFirst (shOf regs) inst first committed).run tk ∧
    R .x25 = (Model.limbs committed).1 ∧ R .x24 = (Model.limbs committed).2 ∧
    ClaimAt env M (top + 18446744073709549224#64) first ∧ Sized first ∧
    match (Model.verifyLayerRust (shOf regs) 0 first).run tk with
    | some (c', t') => ClaimAt env M (top + 18446744073709550448#64) c' ∧ TranscriptAt env M (regs .x11) t'
    | none => M.getMem (top + 18446744073709550448#64) = 18446744073709551615#64

/-- The committed outputs held at label 441: none, the niche in `s0`; or their point a vector at `sp + 0x148` (its
    capacity also in `s0`) and their word's limbs in `s9` and at `sp + 0x48`. -/
def OutsAt (env : Env) (top : Word) (outputs : Option (List E × E)) (R : Reg → Word) (M : MachineState) : Prop :=
  match outputs with
  | none => R .x8 = 18446744073709551615#64
  | some (pt, w) => MuW env M (top + 18446744073709549400#64) pt ∧
      R .x8 = M.getMem (top + 18446744073709549400#64) ∧ R .x25 = (Model.limbs w).1 ∧
      M.getMem (top + 18446744073709549144#64) = (Model.limbs w).2

/-- **At the inputs' `sumcheck`** (label 441): `I441`, the last claim at `sp + 0xf0`, the committed outputs
    (`OutsAt`), and what is left `inputsOf`. -/
def I441W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  I441 env ret top regs m R M ∧ ∃ (claim : KeccakClaim) (outputs : Option (List E × E)) (tk : Model.TState),
    Rest env M regs t inst output (inputsOf (shOf regs) claim outputs) tk ∧
    ClaimAt env M (top + 18446744073709549312#64) claim ∧ OutsAt env top outputs R M

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **What is allocated at the entry is kept** by every memory with `BaseM`, the result and the transcript in the
    caller's frame. -/
theorem live_keep {a : Word} {n : Nat} (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hS : top.toNat ≤ (regs .x10).toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTn : (regs .x11).toNat + Layouts.Transcript.byteSize < 2 ^ 64) (hl : env.Live m a n) : Keeps m M a n := by
  have hf := hB.1.1
  have hn := hf.1
  have hlay := env.layout
  intro b hb
  refine hf.2.2 b fun hw => ?_
  unfold Env.Live at hl; unfold InRange at hb
  have := hf.2.1
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · rw [hw] at hb; omega
  · simp only [Out, InRange, Layouts.Sponge.byteSize] at hw
    rcases hw with hw | hw | hw
    · omega
    · omega
    · rw [hw] at hb
      have : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
        toNat_add_ofNat (by simp only [Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at hTn ⊢; omega)
      omega

/-- **`instance` kept.** -/
theorem inst_keep {t : Model.TState} {inst output : List E} (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat ≤ top.toNat) (h2 : regs .x2 = top) :
    EListAt M (regs .x14) (inst.map Model.limbs) := by
  obtain ⟨-, ⟨hT, hS, -⟩, ⟨-, hI⟩, hL, -⟩ := hP
  rw [h2] at hT hS
  exact hI.keep (by simpa using live_keep hB hlim hS.1 hT.1 hT.2 hL)

/-- **`output` kept.** -/
theorem out_keep {t : Model.TState} {inst output : List E} (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat ≤ top.toNat) (h2 : regs .x2 = top) :
    EListAt M (regs .x16) (output.map Model.limbs) := by
  obtain ⟨-, ⟨hT, hS, -⟩, -, -, hO, hl, hL, -⟩ := hP
  rw [h2] at hT hS
  exact hO.keep (by simpa [hl] using live_keep hB hlim hS.1 hT.1 hT.2 hL)

set_option rv_sym.heap true in
/-- **The epilogue and the return** (label 65), with the contract's `Post`. -/
theorem ret_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {inst output : List E}
    (hk : ∀ r' m', HoldsT.post env (PostF env t inst output) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 2544 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, ⟨hM, hT, hO, hP⟩, hRes⟩, hV⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF, hst, ⟨hT, h2 ▸ hO, hP, hRes⟩, hV⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

end Rv64mc.Proof.Keccak.VerifyKeccakW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.ofT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.ofT

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.live_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.live_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.inst_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.inst_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.out_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.out_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.ret_okW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.ret_okW
