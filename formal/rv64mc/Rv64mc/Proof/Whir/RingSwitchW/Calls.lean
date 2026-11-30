/-
  Rv64mc.Proof.Whir.RingSwitchW.Calls

  What `ring_switch`'s functional proof (`RingSwitchW`) takes of its callees, of the Model and of memory.

  * The mirror's run: `grind_check(13)` failing (`rs_err`) or not, then `samples(16)`, which never fails
    (`samples_some`), giving the target and the weight (`rs_ok`); the coefficients' length (`coeffs_length`).
  * The callees' functional contracts with their functional halves sealed for the executor: `samples`' total and
    partial contracts combined (`SsF`, `ssW`), `ring_coefficients`' (`rcW`) and `ring_target`'s (`rtW`) functional
    total contracts; `grind_check`'s is `SumcheckRoundPolyW.gcW`.
  * Memory: the entry's heap kept by the entry's frame (`heap_entry`), the slot's eight stores keeping what lies
    apart from it (`keeps_stores`), a prefix of a list of `E`s (`elist_take`).

  ## Main definitions

  * `SsF`, `SsS`, `SsQ`, `RcS`, `RcQ`, `RtS`, `RtQ`

  ## Main results

  * `samples_some`, `rs_err`, `rs_ok`, `coeffs_length`, `ssF_of`, `ssW`, `rcW`, `rtW`, `heap_entry`,
    `keeps_stores`, `elist_take`
-/

import Rv64mc.Proof.Whir.RingSwitchT
import Rv64mc.Proof.Whir.RingCoefficientsW
import Rv64mc.Proof.Transcript.SumcheckRoundPolyW
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Spec.Whir.RingSwitchR
import Rv64mc.Spec.Transcript.Samples

namespace Rv64mc.Proof.Whir.RingSwitchW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Spec.Whir.RingSwitch (CoefficientsPreAl CoefficientsPost TargetPreR TargetPost SwitchPreR)

/-! ## The mirror's run -/

section Run

open Model

theorem samples_some : ∀ (n : ℕ) (t : TState), ∃ xs t', (TM.samples n).run t = some (xs, t') ∧ xs.length = n
  | 0, t => ⟨[], t, rfl, rfl⟩
  | n + 1, t => by
    obtain ⟨xs, t', h, hl⟩ := samples_some n { t with sponge := t.sponge.sample.2 }
    refine ⟨t.sponge.sample.1 :: xs, t', ?_, by simp [hl]⟩
    simp only [StateT.run] at h
    simp only [TM.samples, StateT.run, bind, StateT.bind, TM.sample, Option.bind, h, Pure.pure, StateT.pure]

variable {point s : List E} {t : TState}

theorem rs_err (h : (TM.grindCheck 13).run t = none) : (ringSwitchRust point s).run t = none := by
  simp only [StateT.run] at h
  simp only [ringSwitchRust, StateT.run, bind, StateT.bind, h]
  rfl

theorem rs_ok {t1 t2 : TState} {xs : List E} (h1 : (TM.grindCheck 13).run t = some ((), t1))
    (h2 : (TM.samples 16).run t1 = some (xs, t2)) :
    (ringSwitchRust point s).run t = some ((ringTargetRust s (xs.take 8) (xs.drop 8),
      ⟨point, ringCoefficientsRust (xs.take 8) (xs.drop 8)⟩), t2) := by
  simp only [StateT.run] at h1 h2
  simp only [ringSwitchRust, StateT.run, bind, StateT.bind, h1, h2, Option.bind, Pure.pure, StateT.pure]

theorem coeffs_length (f g : List E) : (ringCoefficientsRust f g).length = f.length * g.length := by
  suffices ∀ (acc : List E × List E), (f.foldl (fun (acc : List E × List E) fP ↦
      (acc.1 ++ acc.2.map (fP * ·), acc.2.map (frobenius8Rust · 1))) acc).1.length =
      acc.1.length + f.length * acc.2.length by
    simpa [ringCoefficientsRust] using this ([], g)
  induction f with
  | nil => intro acc; simp
  | cons x f ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_map, List.length_cons]
    rw [Nat.succ_mul]
    omega

end Run

/-! ## The callees' contracts, sealed for the executor -/

/-- `samples`' total and partial contracts combined. -/
def SsF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need (fun regs m => Transcript.SamplesT.PreT env regs m ∧ Samples.Pre env t regs m)
    (fun regs m r' m' => Transcript.SamplesT.PostT env regs m r' m' ∧ Samples.Post env t regs m r' m')
    (NextScalar.Out Layouts.Vec.byteSize) (Stop := AbortStop)

theorem ssF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (ht : Transcript.SamplesT.specT env p i need)
    (hp : Samples.spec env p i need) : SsF env p i need := fun t => ht.of_holds (hp t)

@[irreducible] def SsS (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  Samples.Pre env t regs m
@[irreducible] def SsQ (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Samples.Post env t regs m r' m'

theorem ssS {env : Env} {t : Model.TState} {regs : Reg → Word} {m : MachineState} :
    SsS env t regs m ↔ Samples.Pre env t regs m := by unfold SsS; rfl
theorem ssQ {env : Env} {t : Model.TState} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : SsQ env t regs m r' m' ↔ Samples.Post env t regs m r' m' := by unfold SsQ; rfl

theorem ssW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SsF env p i need) (t : Model.TState) :
    HoldsT env p i need (fun regs m => Transcript.SamplesT.PreT env regs m ∧ SsS env t regs m)
      (fun regs m r' m' => Transcript.SamplesT.PostT env regs m r' m' ∧ SsQ env t regs m r' m')
      (NextScalar.Out Layouts.Vec.byteSize) (Stop := AbortStop) := by
  unfold SsS SsQ; exact h t

@[irreducible] def RcS (env : Env) (f g : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  CoefficientsPreAl env f g regs m
@[irreducible] def RcQ (env : Env) (f g : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  CoefficientsPost env f g regs m r' m'

theorem rcS {env : Env} {f g : List E} {regs : Reg → Word} {m : MachineState} :
    RcS env f g regs m ↔ CoefficientsPreAl env f g regs m := by unfold RcS; rfl
theorem rcQ {env : Env} {f g : List E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : RcQ env f g regs m r' m' ↔ CoefficientsPost env f g regs m r' m' := by unfold RcQ; rfl

theorem rcW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : RingCoefficientsW.FnT env p i need)
    (f g : List E) :
    HoldsT env p i need (fun regs m => RingCoefficientsT.PreT env regs m ∧ RcS env f g regs m)
      (fun regs m r' m' => RingCoefficientsT.PostT env regs m r' m' ∧ RcQ env f g regs m r' m')
      (Spec.Whir.SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  unfold RcS RcQ; exact h f g

@[irreducible] def RtS (env : Env) (s f g : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  TargetPreR env s f g regs m
@[irreducible] def RtQ (s f g : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  TargetPost s f g regs m r' m'

theorem rtS {env : Env} {s f g : List E} {regs : Reg → Word} {m : MachineState} :
    RtS env s f g regs m ↔ TargetPreR env s f g regs m := by unfold RtS; rfl
theorem rtQ {s f g : List E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    RtQ s f g regs m r' m' ↔ TargetPost s f g regs m r' m' := by unfold RtQ; rfl

theorem rtW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : RingTargetW.FnT env p i need) (s f g : List E) :
    HoldsT env p i need (fun regs m => RingTargetT.PreT env regs m ∧ RtS env s f g regs m) (RtQ s f g)
      (Stop := AbortStop) := by
  unfold RtS RtQ; exact h s f g

/-! ## Memory -/

/-- **The entry's heap kept** by a memory the entry's frame (`RingSwitchT.Out`) reaches: the slot and the
    transcript are in a caller's frame. -/
theorem heap_entry {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState}
    {point s : List E} (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hf : env.Frame top (RingSwitchT.Out regs m) m M) :
    HeapKept env m M := by
  have hlay := env.layout
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hf.1 hf.2.1
  obtain ⟨⟨-, hT1, hS1, -⟩, -⟩ := hS
  rw [h2] at hT1 hS1
  unfold InFrame at hT1 hS1
  simp only [Layouts.Transcript.byteSize, Layouts.ResultERingWeight.byteSize] at hT1 hS1
  refine HeapKept.of_frame hf hnx fun b h => ?_
  have : top.toNat ≤ b.toNat := by
    rcases h with h | h | h
    · unfold InRange at h; omega
    · unfold InRange at h; omega
    · rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]; omega
  have := hf.2.1
  omega

/-- **The slot's eight stores keep** a range apart from the slot. -/
theorem keeps_stores {M : MachineState} {a b : Word} {n : Nat} {v0 v1 v2 v3 v4 v5 v6 v7 : Word}
    (ha : a.toNat + 64 < 2 ^ 64) (hb : a.toNat + 64 ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) :
    Keeps M (RingSwitchT.Stores M a v0 v1 v2 v3 v4 v5 v6 v7) b n := by
  have e : ∀ k : Nat, k < 64 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have hk : ∀ (N : MachineState) (c v : Word), a.toNat ≤ c.toNat → c.toNat < a.toNat + 64 →
      Keeps N (N.setMem c v) b n := fun N c v h1 h2 => Keeps.setMem fun h => by unfold InRange at h; omega
  exact (((((((hk _ _ _ (Nat.le_refl _) (by omega)).trans (hk _ _ _ (by rw [e 8 (by omega)]; omega)
    (by rw [e 8 (by omega)]; omega))).trans (hk _ _ _ (by rw [e 16 (by omega)]; omega)
    (by rw [e 16 (by omega)]; omega))).trans (hk _ _ _ (by rw [e 24 (by omega)]; omega)
    (by rw [e 24 (by omega)]; omega))).trans (hk _ _ _ (by rw [e 32 (by omega)]; omega)
    (by rw [e 32 (by omega)]; omega))).trans (hk _ _ _ (by rw [e 40 (by omega)]; omega)
    (by rw [e 40 (by omega)]; omega))).trans (hk _ _ _ (by rw [e 48 (by omega)]; omega)
    (by rw [e 48 (by omega)]; omega))).trans (hk _ _ _ (by rw [e 56 (by omega)]; omega)
    (by rw [e 56 (by omega)]; omega))

/-- A prefix of `E`s read where the whole list is. -/
theorem elist_take {m : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAt m a es) (k : Nat) :
    EListAt m a (es.take k) := by
  have h1 := h.1
  simp only [Layouts.E.byteSize] at h1
  refine ⟨by simp only [Layouts.E.byteSize, List.length_take]; omega, fun j hj => ?_⟩
  simp only [List.length_take] at hj
  rw [List.getElem_take]
  exact h.2 j (by omega)

end Rv64mc.Proof.Whir.RingSwitchW
