module

public import X86Bridge.PinMoves

/-!
# A grind whose challenge lies outside `K`: `grindS`

The Keccak GKR's layer takes `s` by `grind_sample` (`prove_layer`, `crates/stable_prover/keccak_gkr/src/layer.rs`): the
least passing nonce whose challenge has a nonzero second limb, which `formal/` writes `Script.grindSample`
(`.grind true`). `Mv.grindS` is that move and `Match.grindS` (`PinMoves`) matches it beside `.grind true`:
`match_grindSample` (a `grindS` then a sample beside `formal/`'s `grind_sample` and its challenge).

Before `grindS`, no `Match` reached past a `.grind true`: `Stuck S` (every path of `S` a `Match` could take meets
`.grind true`). That obstruction is now the statement about programs without `grindS` (`NoGS`) it always was:
`match_not_stuck`, and `no_match_keccak` (no such program matches the raw Keccak script, `keccakProve_stuck`).
`grindSample_matched` shows it no longer binds: a stuck script with a `Match`.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover.KeccakGkr (layerProve layersProve keccakProve keccakPhaseProve)
open X86.Pilot.StackOpenModel (Mv)
open X86.Model (V)
open X86Bridge.BatchAD (vE)

/-- **Every path of the script a `Match` could take meets a grind outside `K`.** -/
inductive Stuck {β : Type} : Script β → Prop where
  | grindK {S : Script β} : Stuck (.grind true S)
  | send {x : E} {S : Script β} (h : Stuck S) : Stuck (.send x S)
  | sample {S : E → Script β} (h : ∀ c, Stuck (S c)) : Stuck (.sample S)
  | grind {o : Bool} {S : Script β} (h : Stuck S) : Stuck (.grind o S)
  | commit {w : Word} {S : Script β} (h : Stuck S) : Stuck (.commit w S)
  | query {S : List (List K) → Script β} (h : ∀ r, Stuck (S r)) : Stuck (.query S)

/-- **A program without `grindS` moves.** -/
inductive NoGS {α : Type} : Mv α → Prop where
  | ret {a : α} : NoGS (.ret a)
  | send {x : V} {k : Mv α} (h : NoGS k) : NoGS (.send x k)
  | sample {k : V → Mv α} (h : ∀ c, NoGS (k c)) : NoGS (.sample k)
  | grind {bits : Nat} {k : Mv α} (h : NoGS k) : NoGS (.grind bits k)
  | hint {ps : List X86.Pilot.StackOpenModel.Path} {k : Mv α} (h : NoGS k) : NoGS (.hint ps k)

/-- **No `Match` of a stuck script by a program without `grindS`.** -/
theorem match_not_stuck {α γ β : Type} {Q : α → γ → β → Trees → Prop} {nt : Trees} {held : Bool}
    {M : Mv α} {P : VerifierProgram γ} {S : Script β} (hm : Match Q nt held M P S) (hM : NoGS M) : ¬ Stuck S := by
  revert hM
  induction hm with
  | ret _ => intro _ h; cases h
  | send _ _ ih => intro hM h; cases hM with | send hM => cases h with | send h => exact ih hM h
  | sample _ ih => intro hM h; cases hM with | sample hM => cases h with | sample h => exact ih 0 (hM 0) (h _)
  | grind _ _ _ ih => intro hM h; cases hM with | grind hM => cases h with | grind h => exact ih hM h
  | grindS _ _ _ _ => intro hM; cases hM
  | grind0 _ ih => intro hM; cases hM with | grind hM => exact ih hM
  | hint _ ih => intro hM; cases hM with | hint hM => exact ih hM
  | commit _ _ _ ih =>
    intro hM h
    cases hM with | send hM => cases hM with | send hM => cases h with | commit h => exact ih hM h
  | query hi _ ih =>
    intro hM h
    obtain ⟨r, hr⟩ := answerT_some _ hi
    cases hM with | hint hM => cases h with | query h => exact ih r hr hM (h r)

/-! ## Stuck scripts -/

theorem kbind_assoc {α β γ : Type} (S : Script α) (f : α → Script β) (g : β → Script γ) :
    (S.bind f).bind g = S.bind fun a => (f a).bind g := by
  induction S with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind o k ih => simp only [Script.bind, ih]
  | commit w k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

theorem stuck_bind {α β : Type} {S : Script α} (h : Stuck S) (f : α → Script β) : Stuck (S.bind f) := by
  induction h with
  | grindK => exact .grindK
  | send _ ih => exact .send ih
  | sample _ ih => exact .sample fun c => ih c
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query fun r => ih r

theorem stuck_sendList {β : Type} {g : Unit → Script β} (hg : Stuck (g ())) :
    ∀ xs : List E, Stuck ((Script.sendList xs).bind g)
  | [] => hg
  | _ :: xs => .send (stuck_sendList hg xs)

theorem stuck_sampleN {β : Type} {g : List E → Script β} (hg : ∀ zs, Stuck (g zs)) :
    ∀ n, Stuck ((Script.sampleN n).bind g)
  | 0 => hg []
  | n + 1 => by
    show Stuck (Script.sample fun c => ((Script.sampleN n).bind fun xs => .ret (c :: xs)).bind g)
    exact .sample fun c => by
      rw [kbind_assoc]
      exact stuck_sampleN (g := fun xs => g (c :: xs)) (fun zs => hg (c :: zs)) n

/-- The layer's challenge `s` has a proof of work. -/
theorem layerBits_ne : grindingBits (productBits - 1) ≠ 0 := by decide

/-- **A layer is stuck at `s`**, whatever follows. -/
theorem layerProve_stuck {β : Type} (col : ℕ → K) (P d : ℕ) (claim : KeccakClaim)
    (f : KeccakClaim → Script β) : Stuck ((layerProve col P d claim).bind f) := by
  unfold layerProve
  dsimp only
  rw [kbind_assoc]
  refine stuck_sendList ?_ _
  rw [kbind_assoc]
  unfold Script.grindSample
  rw [ite_eq_right layerBits_ne]
  exact .grindK

theorem layersProve_stuck {β : Type} (col : ℕ → K) (P d : ℕ) (ds : List ℕ) (claim : KeccakClaim)
    (f : KeccakClaim → Script β) : Stuck ((layersProve col P (d :: ds) claim).bind f) := by
  show Stuck (((layerProve col P d claim).bind fun c => layersProve col P ds c).bind f)
  rw [kbind_assoc]
  exact layerProve_stuck col P d claim _

/-- **The honest Keccak script is stuck.** -/
theorem keccakProve_stuck (col : ℕ → K) (P : ℕ) (inst output : List E) :
    Stuck (keccakProve col P inst output) := by
  unfold keccakProve
  have h0 : grindingBits (keccakSegmentBits + keccakLaneBits) = 0 := by decide
  rw [h0]
  refine stuck_sampleN (fun seg => stuck_sampleN (fun lp => ?_) _) _
  exact .send (layersProve_stuck col P 0 _ _ _)

/-- **No model program without `grindS` matches the raw Keccak script.** -/
theorem no_match_keccak {α γ : Type} {Q : α → γ → Unit → Trees → Prop} {nt : Trees} {held : Bool}
    {M : Mv α} {P : VerifierProgram γ} (τ : ℕ) (cols : Array (Array K)) (ev : List (List E × List E)) (hM : NoGS M) :
    ¬ Match Q nt held M P (keccakPhaseProve τ cols ev) :=
  fun hm => match_not_stuck hm hM (keccakProve_stuck _ _ _ _)

/-! ## `grindS` beside `grind_sample` -/

/-- **A `grindS` then a sample matches `formal/`'s `grind_sample` and its challenge.** -/
theorem match_grindSample {α γ β : Type} {Q : α → γ → β → Trees → Prop} {nt : Trees} {bits : Nat}
    (h0 : 0 < bits) (h64 : bits < 64) {k : V → Mv α} {P : E → VerifierProgram γ} {S : E → Script β}
    (h : ∀ c, Match Q nt false (k c) (P (vE c)) (S (vE c))) :
    Match Q nt false (.grindS bits (.sample k)) (.grind bits (.sample P)) ((Script.grindSample bits).bind S) := by
  unfold Script.grindSample
  rw [ite_eq_right (Nat.pos_iff_ne_zero.1 h0)]
  exact Match.grindS h0 h64 (Match.sample h)

/-- The layer's `s` has fewer than 64 bits. -/
theorem layerBits_lt : grindingBits (productBits - 1) < 64 := by decide

/-- **The obstruction is gone**: the layer's `grind_sample` is stuck, and a `grindS` matches it. -/
theorem grindSample_matched : ∃ M : Mv V,
    Match (fun (a : V) (a' b : E) (_ : Trees) => vE a = a' ∧ a' = b) [] false M
      (.grind (grindingBits (productBits - 1)) (.sample .ret))
      ((Script.grindSample (grindingBits (productBits - 1))).bind Script.ret) ∧
    Stuck ((Script.grindSample (grindingBits (productBits - 1))).bind Script.ret) := by
  refine ⟨.grindS _ (.sample .ret), match_grindSample (Nat.pos_iff_ne_zero.2 layerBits_ne) layerBits_lt
    fun _ => Match.ret ⟨rfl, rfl⟩, ?_⟩
  unfold Script.grindSample
  rw [ite_eq_right layerBits_ne]
  exact .grindK

end X86Bridge.Pin

end
