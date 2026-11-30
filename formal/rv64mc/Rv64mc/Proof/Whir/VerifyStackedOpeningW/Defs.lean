/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningW.Defs

  The functional contract of `verify_stacked_opening` (`lib.rs`, function 66) with no abort, and what its parts
  share, fixed before the parts.

  **The contract** (`FnB`): from `VerifyStackedOpeningB.PreB` (the no-abort precondition), `StackedOpening.PreAl`
  (the partial one, the transcript's leaves aligned) and at least one claim, the run returns with
  `VerifyStackedOpeningT.PostT` and `StackedOpening.Post`: `Ok` and the transcript at the mirror's last state exactly
  where `Model.verifyStackedOpeningRust` succeeds, an `Err` exactly where it fails. It never aborts, so `specW`, its
  windowed partial form, follows (`ofB`). With no claim, `powers(gamma, 0)` returns a `Vec` whose pointer its
  contract leaves unstated, so `verify_whir`'s `BasisEnvAt` (the scales `EVecAt`, their buffer below `NEXT`) has no
  ground there; `walk`, the one caller, passes at least two claims (`Model.walkBodyRust`).

  **The mirror** (`run_big`, `run_ok`): past `512` claims it fails; else it samples `gamma` (`gamOf`, the transcript
  then `t1Of`), and its run is `verify_whir`'s at the target `targetOf` (the `dot` of the scales `scalesOf`, the
  powers of `gamma`, with the claims' values `valsOf`) and the closure `StackedOpening.basisRust`.

  **What is kept** (`Kp`): `NEXT` no lower and every word below the entry's `NEXT` or at or above the entry's stack
  top kept, but for the transcript's sponge once `sample` ran (`[a, a + k)`, `k = 328`). The caller's objects (the
  transcript, its proof, the root, the claims) follow (`kp_transcript`, `kp_digest`, `kp_claims`, ...).

  **The parts' states**: `LInvF` (the copy loop's head, the values copied so far `ValsTo`), `MInvF` (before
  `sample`, the values' block holding `valsOf`), `PInvF` (after `powers`: the sponge sampled, the scales at `sp`).

  ## Main definitions

  * `PreF`, `PostF`, `FnB`, `specW`, `gamOf`, `t1Of`, `scalesOf`, `valsOf`, `targetOf`, `Kp`, `ValsTo`, `LX`,
    `LInvF`, `MX`, `MInvF`, `PX`, `PInvF`

  ## Main results

  * `ofB`, `scalesOf_length`, `run_big`, `run_ok`, `Kp.refl`, `Kp.mono`, `Kp.frame`, `Kp.store`, `Kp.of_frameF`,
    `Kp.live`, `Kp.heap`, `imp_post`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningB
import Rv64mc.Proof.Whir.VerifyWhirW.Defs
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Multilinear.DotOwn

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Whir

/-! ## The contract -/

/-- **The functional precondition**: the no-abort one, the partial one, at least one claim. -/
def PreF (env : Env) (t : Model.TState) (root : List (BitVec 8)) (cs : List (Model.StackWeightRust × E))
    (regs : Reg → Word) (m : MachineState) : Prop :=
  VerifyStackedOpeningB.PreB env regs m ∧ StackedOpening.PreAl env t root cs regs m ∧ cs ≠ []

/-- **The functional postcondition**: the total one and the partial one. -/
def PostF (env : Env) (t : Model.TState) (root : List (BitVec 8)) (cs : List (Model.StackWeightRust × E))
    (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  VerifyStackedOpeningT.PostT env regs m r' m' ∧ StackedOpening.Post env t root cs regs m r' m'

/-- **`verify_stacked_opening`'s functional contract with no abort**: `PreF` to `PostF`, writing at most the
    transcript and the root. -/
def FnB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t root cs, HoldsT env p i need (PreF env t root cs) (PostF env t root cs) VerifyStackedOpeningT.Out

/-- **`verify_stacked_opening`'s windowed partial contract** under `PreF`: `StackedOpening.Post`. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t root cs, HoldsW env p i need (PreF env t root cs) (StackedOpening.Post env t root cs) StackedOpening.OutR

theorem ofB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnB env p i need) : specW env p i need :=
  fun t root cs =>
    ((h t root cs).holds_stop_code fun _ _ _ _ _ h => h.elim).mono (fun _ _ h => h)
      (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩) fun _ _ _ _ h => h

/-! ## The mirror -/

/-- The challenge `gamma`. -/
abbrev gamOf (t : Model.TState) : E := t.sponge.sample.1

/-- The transcript after `sample`. -/
abbrev t1Of (t : Model.TState) : Model.TState := { t with sponge := t.sponge.sample.2 }

/-- The scales, `powers(gamma, n)`. -/
abbrev scalesOf (t : Model.TState) (n : Nat) : List E := (Model.powersM (Model.limbs (gamOf t)) n).map Model.ofLimbsW

/-- The claims' values. -/
abbrev valsOf (cs : List (Model.StackWeightRust × E)) : List E := cs.map (·.2)

/-- The target, `dot(scales, values)`. -/
abbrev targetOf (t : Model.TState) (cs : List (Model.StackWeightRust × E)) : E :=
  LeanVM.Protocol.Verifier.dot (scalesOf t cs.length) (valsOf cs)

theorem scalesOf_length (t : Model.TState) (n : Nat) : (scalesOf t n).length = n := by
  have : ∀ (a b : E) k, (LeanVM.Protocol.Verifier.powersFrom a b k).length = k := by
    intro a b k
    induction k generalizing a with
    | zero => rfl
    | succ k ih => simp [LeanVM.Protocol.Verifier.powersFrom, ih]
  simp [scalesOf, Model.powersM_eq, LeanVM.Protocol.Verifier.powers, this]

/-- **Past `512` claims the mirror fails.** -/
theorem run_big {root : List (BitVec 8)} {L R : Nat} {cs : List (Model.StackWeightRust × E)} (t : Model.TState)
    (h : 512 < cs.length) : (Model.verifyStackedOpeningRust root L R cs).run t = none := by
  simp [Model.verifyStackedOpeningRust, Model.TM.require, StateT.run, bind, StateT.bind,
    show ¬ cs.length ≤ 512 by omega]

/-- **Else its run is `verify_whir`'s** from the sampled transcript. -/
theorem run_ok {root : List (BitVec 8)} {L R : Nat} {cs : List (Model.StackWeightRust × E)} (t : Model.TState)
    (h : cs.length ≤ 512) : (Model.verifyStackedOpeningRust root L R cs).run t =
      (Model.verifyWhirRust L R (targetOf t cs) root (StackedOpening.basisRust cs (scalesOf t cs.length))).run
        (t1Of t) := by
  have hd : Model.dotRust (scalesOf t cs.length) (valsOf cs) = some (targetOf t cs) :=
    Model.dotRust_eq (by rw [scalesOf_length, List.length_map])
  have hr : (Model.TM.require (cs.length ≤ 512)).run t = some ((), t) := by
    simp [Model.TM.require, StateT.run, h]
  simp only [Model.verifyStackedOpeningRust, StateT.run_bind, hr]
  simp only [StateT.run, Model.TM.sample, bind, Option.bind]
  simp only [hd, Model.TM.ofOption]
  rfl

/-- **The partial postcondition at a result word `x`**, sealed for the executor: `StackedOpening.Post` reads the
    result's registers only through `a0`. -/
@[irreducible] def SPost (env : Env) (t : Model.TState) (root : List (BitVec 8))
    (cs : List (Model.StackWeightRust × E)) (regs : Reg → Word) (x : Word) (m' : MachineState) : Prop :=
  StackedOpening.StepPost env (Model.verifyStackedOpeningRust root (regs .x12).toNat (regs .x13).toNat cs) t regs
    (fun _ => x) m'

theorem post_of_sPost {env : Env} {t : Model.TState} {root : List (BitVec 8)}
    {cs : List (Model.StackWeightRust × E)} {regs r' : Reg → Word} {m m' : MachineState}
    (h : SPost env t root cs regs (r' .x10) m') : StackedOpening.Post env t root cs regs m r' m' := by
  unfold SPost at h; exact h

/-- The postcondition the parts' continuations take: `PostT` and `SPost`. -/
def PostS (env : Env) (t : Model.TState) (root : List (BitVec 8)) (cs : List (Model.StackWeightRust × E))
    (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  VerifyStackedOpeningT.PostT env regs m r' m' ∧ SPost env t root cs regs (r' .x10) m'

/-- **The result `29`** (more than `512` claims) where the mirror fails. -/
theorem sPost_big {env : Env} {t : Model.TState} {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    {regs : Reg → Word} {m' : MachineState} (h : 512 < cs.length) : SPost env t root cs regs 29#64 m' := by
  unfold SPost StackedOpening.StepPost
  rw [run_big t h]
  show (29#64 : Word) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag
  decide

/-! ## What is kept -/

/-- **What the function keeps of its caller's memory**: `NEXT` no lower, every word below the entry's `NEXT` or at
    or above `top` kept, but for `[a, a + k)`. -/
def Kp (env : Env) (top : Word) (m M : MachineState) (a : Word) (k : Nat) : Prop :=
  (env.next m).toNat ≤ (env.next M).toNat ∧
    ∀ b : Word, ¬ InRange a k b → (b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat) →
      M.getMem b = m.getMem b

section Kp

variable {env : Env} {top a : Word} {k : Nat} {m M X : MachineState}

theorem Kp.refl : Kp env top m m a k := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Kp.mono {k' : Nat} (h : Kp env top m M a k) (hk : k ≤ k') : Kp env top m M a k' :=
  ⟨h.1, fun b hb hl => h.2 b (fun h' => hb ⟨h'.1, by have := h'.2; omega⟩) hl⟩

/-- **`Kp` across a frame** from a stack top no higher than `top`, writing nothing `Kp` keeps. -/
theorem Kp.frame {sp : Word} {out : Word → Prop} (h : Kp env top m M a k) (hf : env.Frame sp out M X)
    (hsp : sp.toNat ≤ top.toNat) (hlim : env.stackLimit.toNat ≤ sp.toNat)
    (hout : ∀ b, out b → ¬ InRange a k b → (b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat) → False) :
    Kp env top m X a k := by
  have hlay := env.layout
  have hM := h.1
  have hM1 := hf.1
  refine ⟨Nat.le_trans h.1 hf.1, fun b hb hl => ?_⟩
  rw [← h.2 b hb hl]
  refine hf.2.2 b fun hw => ?_
  have hX := hf.2.1
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · subst hw; omega
  · exact hout b hw hb hl

/-- **`Kp` across a store** at a word the function owns: below `top`, at or above the entry's `NEXT`, not `NEXT`'s. -/
theorem Kp.store {c v : Word} (h : Kp env top m M a k) (hlo : (env.next m).toNat ≤ c.toNat)
    (hhi : c.toNat < top.toNat) (hc : c ≠ env.nextAddr) : Kp env top m (M.setMem c v) a k := by
  have hn : env.next (M.setMem c v) = env.next M := MachineState.getMem_setMem_ne (Ne.symm hc)
  refine ⟨by rw [hn]; exact h.1, fun b hb hl => ?_⟩
  rw [MachineState.getMem_setMem_ne (fun e => by subst e; omega)]
  exact h.2 b hb hl

/-- **A frame with no `out` from `top`** gives `Kp`. -/
theorem Kp.of_frameF (hf : env.Frame top Tactic.F m M) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    Kp env top m M a k := by
  have hlay := env.layout
  refine ⟨hf.1, fun b _ hl => hf.2.2 b fun hw => ?_⟩
  have hX := hf.2.1
  have h1 := hf.1
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · subst hw; omega
  · exact hw

/-- A word of a live object kept. -/
theorem Kp.live {b : Word} {n : Nat} (h : Kp env top m M a k) (hl : env.Live m b n) (hb : b.toNat + n < 2 ^ 64)
    {c : Nat} (hc : c + 8 ≤ n) (hna : ¬ InRange a k (b + BitVec.ofNat 64 c)) :
    M.getMem (b + BitVec.ofNat 64 c) = m.getMem (b + BitVec.ofNat 64 c) :=
  h.2 _ hna (.inl (by unfold Env.Live at hl; rw [toNat_add_ofNat (by omega)]; omega))

theorem Kp.heap (h : Kp env top m M a k) (hk : ∀ b, InRange a k b → top.toNat ≤ b.toNat)
    (hlim : (env.next m).toNat ≤ top.toNat) : HeapKept env m M :=
  ⟨h.1, fun b hb => h.2 b (fun h' => by have := hk b h'; omega) (.inl hb)⟩

end Kp

/-! ## The parts' states -/

/-- **The first `j` values copied** into the block at `q`. -/
def ValsTo (M : MachineState) (q : Word) (cs : List (Model.StackWeightRust × E)) (j : Nat) : Prop :=
  ∀ i (hi : i < cs.length), i < j → EAt M (q + BitVec.ofNat 64 (16 * i)) (Model.limbs cs[i].2)

/-- `LInvF`'s values: nothing written since the entry but the stack and fresh blocks, `n - (k + 1)` values copied. -/
def LX (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (cs : List (Model.StackWeightRust × E))
    (q : Word) (k : Nat) (M : MachineState) : Prop :=
  Kp env top m M (regs .x10) 0 ∧ ValsTo M q cs ((regs .x15).toNat - (k + 1))

/-- **The copy loop's head with values** (step 46): `LInvB`, nothing written since the entry but the stack and fresh
    blocks, the `n - (k + 1)` values copied. -/
def LInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (cs : List (Model.StackWeightRust × E))
    (q : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  VerifyStackedOpeningB.LInvB env ret top regs m q k R M ∧ LX env top regs m cs q k M

/-- `MInvF`'s values: nothing written since the entry but the stack and fresh blocks, the block at `q` holding the
    values. -/
def MX (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (cs : List (Model.StackWeightRust × E))
    (q : Word) (M : MachineState) : Prop :=
  Kp env top m M (regs .x10) 0 ∧ EListAt M q ((valsOf cs).map Model.limbs) ∧ env.Live M q (16 * cs.length)

/-- **Before `sample` with values** (step 59): `MInvB`, nothing written since the entry but the stack and fresh
    blocks, the block at `q` holding the values. -/
def MInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (cs : List (Model.StackWeightRust × E))
    (q : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  VerifyStackedOpeningB.MInvB env ret top regs m q R M ∧ MX env top regs m cs q M

/-- `PInvF`'s values: nothing written since the entry but the stack, fresh blocks and the sponge, the sponge
    sampled, the values' block, the scales at `sp`. -/
def PX (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (cs : List (Model.StackWeightRust × E)) (q : Word) (M : MachineState) : Prop :=
  Kp env top m M (regs .x10) Layouts.Sponge.byteSize ∧ SpongeAt M (regs .x10 + BitVec.ofNat 64 0) (t1Of t).sponge ∧
    EListAt M q ((valsOf cs).map Model.limbs) ∧ env.Live M q (16 * cs.length) ∧
    RingWeight.EVecAt env M (top + 18446744073709551488#64) (scalesOf t cs.length)

/-- **After `powers` with values** (step 71): `PInvB`, nothing written since the entry but the stack, fresh blocks
    and the sponge, the sponge sampled, the values' block, the scales at `sp`. -/
def PInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (cs : List (Model.StackWeightRust × E)) (q : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  VerifyStackedOpeningB.PInvB env ret top regs m q R M ∧ PX env top regs m t cs q M

/-! ## Callees' values beside their total contracts -/

/-- **A partial contract's postcondition where its precondition holds**, added to a total contract. -/
theorem imp_post {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat} {Pre P' : (Reg → Word) → MachineState → Prop}
    {Post Post' Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out Out' : (Reg → Word) → MachineState → Word → Prop} (ht : HoldsT env p f need Pre Post Out Stop)
    (hp : Holds env p f need P' Post' Out') :
    HoldsT env p f need Pre (fun regs m r' m' => Post regs m r' m' ∧ (P' regs m → Post' regs m r' m')) Out
      Stop := by
  intro Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ hstop hk
  by_cases h : P' regs m
  · exact (ht.of_holds hp) Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hP, h⟩, hal⟩, hw⟩ hstop
      fun r' m' ⟨⟨ha, hf, hs', hR⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs', hR.1, fun _ => hR.2⟩, hc⟩
  · exact ht Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ hstop
      fun r' m' ⟨⟨ha, hf, hs', hR⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs', hR, fun h' => absurd h' h⟩, hc⟩

end Rv64mc.Proof.Whir.VerifyStackedOpeningW
