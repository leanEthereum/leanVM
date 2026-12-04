/-
  Rv64mcFaithful.ProofF.Walk.Obligations.Ground

  **Where `walk`'s steps leave the sponge with no ground** (`Ground0`), so that a later grind or read cannot panic.
  Neutral: it imports no completeness module (`Rv64mc/Model/Complete`) and no `BoolVerdict` obligation module.

  * `Keeps m`: `m` leaves the transcript as it found it (`ofOption`, `require`, `whenChecked`, `pure`,
    `stream_position`).
  * `EndsG m`: `m` ends with no ground from any start; it holds of a bind whose continuation ends so, or whose first
    step ends so and whose continuation keeps the state (`next_scalar`, `read_ood`, `verify_keccak`, the Keccak
    phase, `verify_bus_balance`).
  * `KeepsG m`: from a state with no ground, `m` ends in one with none (`announced`, `commit`).

  ## Main definitions

  * `Keeps`, `EndsG`, `KeepsG`

  ## Main results

  * `walkT0_ground0`, `announced_keepsG`, `commit_keepsG`, `readOod_endsG`, `vbb_ground0`, `verifyKeccak_endsG`,
    `keccakPhase_endsG`, `not_readOodFail`
-/

import Rv64mcFaithful.ProofF.Walk.Stages
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail

namespace Rv64mc.ProofF.Walk.Obligations

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared

/-! ## Steps that keep the state -/

/-- **`m` leaves the transcript as it found it.** -/
def Keeps {α : Type} (m : Model.TM α) : Prop := ∀ t a t', m.run t = some (a, t') → t' = t

theorem keeps_ofOption {α : Type} (o : Option α) : Keeps (Model.TM.ofOption o) :=
  fun _ _ _ h => ofOption_state h

theorem ofOption_eq {α : Type} {o : Option α} {a : α} {t t' : Model.TState}
    (h : (Model.TM.ofOption o).run t = some (a, t')) : o = some a := by
  cases o <;> simp_all [Model.TM.ofOption, Model.TM.fail, StateT.run, pure, StateT.pure]

theorem keeps_require (c : Prop) [Decidable c] : Keeps (Model.TM.require c) :=
  fun _ _ _ h => require_state h

theorem keeps_pure {α : Type} (a : α) : Keeps (Pure.pure a : Model.TM α) := by
  intro t b t' h
  simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem keeps_bind {α β : Type} {m : Model.TM α} {k : α → Model.TM β} (hm : Keeps m) (hk : ∀ a, Keeps (k a)) :
    Keeps (m >>= k) := by
  intro t b t' h
  obtain ⟨a, t₁, h1, h2⟩ := bind_some_inv h
  rw [hk a _ _ _ h2, hm _ _ _ h1]

theorem keeps_whenChecked {body : Model.TM Unit} (hb : Keeps body) : Keeps (Model.TM.whenChecked body) :=
  fun _ _ _ h => whenChecked_state (fun _ _ h => hb _ _ _ h) h

theorem keeps_streamPosition : Keeps Model.TM.streamPosition := by
  intro t a t' h
  simp only [Model.TM.streamPosition, StateT.run, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-! ## Steps that end with no ground -/

/-- **`m` ends with no ground**, whatever it starts from. -/
def EndsG {α : Type} (m : Model.TM α) : Prop := ∀ t a t', m.run t = some (a, t') → Ground0 t'

theorem endsG_bind {α β : Type} {m : Model.TM α} {k : α → Model.TM β} (hk : ∀ a, EndsG (k a)) :
    EndsG (m >>= k) := by
  intro t b t' h
  obtain ⟨a, t₁, -, h2⟩ := bind_some_inv h
  exact hk a _ _ _ h2

theorem endsG_bind_keeps {α β : Type} {m : Model.TM α} {k : α → Model.TM β} (hm : EndsG m)
    (hk : ∀ a, Keeps (k a)) : EndsG (m >>= k) := by
  intro t b t' h
  obtain ⟨a, t₁, h1, h2⟩ := bind_some_inv h
  rw [hk a _ _ _ h2]
  exact hm _ _ _ h1

theorem endsG_nextScalar : EndsG Model.TM.nextScalar := fun _ _ _ h => nextScalar_ground0 h

theorem endsG_nextScalars_succ (n : Nat) : EndsG (Model.TM.nextScalars (n + 1)) := by
  intro t vs t' h
  obtain ⟨v, t₁, h1, h⟩ := bind_some_inv h
  obtain ⟨vs', t₂, h2, h⟩ := bind_some_inv h
  simp only [StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ nextScalars_ground0 (nextScalar_ground0 h1) h2

theorem readOod_endsG (vars bits : Nat) : EndsG (Model.readOodRust vars bits) := by
  unfold Model.readOodRust
  exact endsG_bind fun _ => endsG_bind fun _ => endsG_bind_keeps endsG_nextScalar fun _ => keeps_pure _

theorem verifyKeccak_endsG (shape : Model.KeccakShape) (inst output : List E) :
    EndsG (Model.verifyKeccakRust shape inst output) := by
  unfold Model.verifyKeccakRust
  dsimp only
  repeat (first
    | exact endsG_bind_keeps (endsG_nextScalars_succ 63) fun _ => keeps_bind (keeps_whenChecked
        (keeps_bind (keeps_ofOption _) fun _ => keeps_bind (keeps_ofOption _) fun _ => keeps_require _))
        fun _ => keeps_pure _
    | refine endsG_bind fun _ => ?_
    | split)

theorem keccakPhase_endsG (l : Model.LayoutRust) (evs : List (List E × List E)) :
    EndsG (Model.keccakPhaseRust l evs) := by
  unfold Model.keccakPhaseRust
  exact endsG_bind fun _ => endsG_bind fun _ => endsG_bind fun _ =>
    endsG_bind_keeps (verifyKeccak_endsG _ _ _) fun _ => keeps_bind keeps_streamPosition fun _ => keeps_pure _

/-- **`verify_bus_balance` leaves no ground**: its last transcript call is `next_scalar`. -/
theorem vbb_ground0 {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t t' : Model.TState}
    {bus : Model.BusResultRust} (h : (Model.verifyBusBalanceRust l bc).run t = some (bus, t')) : Ground0 t' := by
  revert h
  refine fun h => (?_ : EndsG (Model.verifyBusBalanceRust l bc)) t bus t' h
  unfold Model.verifyBusBalanceRust
  refine endsG_bind fun _ => endsG_bind fun _ => endsG_bind fun _ => endsG_bind fun _ => endsG_bind fun x => ?_
  obtain ⟨cr, pt, tv⟩ := x
  refine endsG_bind fun _ => endsG_bind fun _ => endsG_bind fun _ => endsG_bind fun _ => ?_
  refine endsG_bind fun _ => endsG_bind fun x => ?_
  obtain ⟨sp, cl⟩ := x
  refine endsG_bind_keeps endsG_nextScalar fun _ => ?_
  refine keeps_bind (keeps_whenChecked (keeps_bind (keeps_ofOption _) fun _ => keeps_bind (keeps_require _)
    fun _ => keeps_bind (keeps_ofOption _) fun _ => keeps_require _)) fun _ => ?_
  refine keeps_bind (keeps_ofOption _) fun _ => keeps_bind (keeps_ofOption _) fun _ => ?_
  refine keeps_bind (keeps_ofOption _) fun x => ?_
  obtain ⟨f1, t0⟩ := x
  refine keeps_bind (keeps_ofOption _) fun x => ?_
  obtain ⟨f2, t1⟩ := x
  refine keeps_bind (keeps_ofOption _) fun x => ?_
  obtain ⟨f3, t2⟩ := x
  exact keeps_pure _

/-! ## Steps that keep no ground -/

/-- **`m` keeps no ground**: from a state with none it ends in one with none. -/
def KeepsG {α : Type} (m : Model.TM α) : Prop := ∀ t a t', Ground0 t → m.run t = some (a, t') → Ground0 t'

theorem keepsG_of_keeps {α : Type} {m : Model.TM α} (h : Keeps m) : KeepsG m :=
  fun t a t' h0 h1 => (h t a t' h1) ▸ h0

theorem keepsG_bind {α β : Type} {m : Model.TM α} {k : α → Model.TM β} (hm : KeepsG m)
    (hk : ∀ a, KeepsG (k a)) : KeepsG (m >>= k) := by
  intro t b t' h0 h
  obtain ⟨a, t₁, h1, h2⟩ := bind_some_inv h
  exact hk a _ _ _ (hm _ _ _ h0 h1) h2

/-- **The transcript `walk` starts from has no ground**: `SpongeRust.new` starts with none. -/
theorem walkT0_ground0 (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    Ground0 (walkT0 bc pi pf) := rfl

theorem announced_keepsG (bc : Model.BytecodeRust) : KeepsG (Model.announcedRust bc) := by
  unfold Model.announcedRust
  refine keepsG_bind (fun _ _ _ h0 h => nextScalars_ground0 h0 h) fun _ => keepsG_of_keeps ?_
  exact keeps_bind (keeps_require _) fun _ => keeps_bind (keeps_require _) fun _ =>
    keeps_bind (keeps_ofOption _) fun _ => keeps_bind (keeps_require _) fun _ => keeps_pure _

theorem commit_keepsG (height width : Nat) : KeepsG (Model.TM.commit height width) := by
  unfold Model.TM.commit
  refine keepsG_bind (fun _ _ _ h0 h => nextScalars_ground0 h0 h) fun _ => keepsG_bind ?_ fun _ =>
    keepsG_of_keeps (keeps_pure _)
  intro t a t' h0 h
  simp only [Model.TM.ghostRoot, StateT.run, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact h0

/-! ## `read_ood` -/

/-- **`read_ood` does not panic** from a state with no ground, for at least one sample. -/
theorem not_readOodFail {mu : Nat} {t : Model.TState} (h0 : Ground0 t) (hmu : 1 ≤ mu) : ¬ readOodFail mu t := by
  obtain ⟨m, rfl⟩ : ∃ m, mu = m + 1 := ⟨mu - 1, by omega⟩
  rintro (h | ⟨t1, -, z, t2, h2, h3⟩)
  · exact not_grindFail h0 h
  · exact not_nextScalarFail (samples_succ_ground0 h2) h3

/-- info: 'Rv64mc.ProofF.Walk.Obligations.walkT0_ground0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms walkT0_ground0

/--
info: 'Rv64mc.ProofF.Walk.Obligations.announced_keepsG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms announced_keepsG

/-- info: 'Rv64mc.ProofF.Walk.Obligations.commit_keepsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms commit_keepsG

/-- info: 'Rv64mc.ProofF.Walk.Obligations.readOod_endsG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readOod_endsG

/-- info: 'Rv64mc.ProofF.Walk.Obligations.vbb_ground0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vbb_ground0

/--
info: 'Rv64mc.ProofF.Walk.Obligations.verifyKeccak_endsG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyKeccak_endsG

/--
info: 'Rv64mc.ProofF.Walk.Obligations.keccakPhase_endsG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms keccakPhase_endsG

/-- info: 'Rv64mc.ProofF.Walk.Obligations.not_readOodFail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_readOodFail

end Rv64mc.ProofF.Walk.Obligations
