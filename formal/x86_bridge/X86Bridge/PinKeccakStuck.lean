module

public import X86Bridge.PinMoves

/-!
# P11's obstruction: a grind whose challenge lies outside `K` matches no move

`Match` (`PinMoves`) consumes a script's grind only beside a model's grind, and only when the script's grind takes
any passing nonce (`.grind false`). The Keccak GKR's layer takes `s` by `grind_sample` (`prove_layer`,
`crates/stable_prover/keccak_gkr/src/layer.rs`): the least passing nonce whose challenge has a nonzero second limb,
which `formal/` writes `Script.grindSample` (`.grind true`). `Mv` has no move for that search, so no `Match` reaches
past it: `Stuck S` (every path of `S` a `Match` could take meets `.grind true`), `match_not_stuck`.

`keccakProve_stuck`: the honest Keccak script is `Stuck` (its first layer's `grindSample` has `3` bits), so
`no_match_keccak`: no model program matches the raw script `keccakPhaseProve`. `ProvePhases.keccak` runs the
script `alongside` the verifier, which keeps its grinds; it is stuck the same way on every run whose checks pass
before the first layer's grind (the first layer's product check, which holds for an honest claim).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover.KeccakGkr (layerProve layersProve keccakProve keccakPhaseProve)
open X86.Pilot.StackOpenModel (Mv)

/-- **Every path of the script a `Match` could take meets a grind outside `K`.** -/
inductive Stuck {β : Type} : Script β → Prop where
  | grindK {S : Script β} : Stuck (.grind true S)
  | send {x : E} {S : Script β} (h : Stuck S) : Stuck (.send x S)
  | sample {S : E → Script β} (h : ∀ c, Stuck (S c)) : Stuck (.sample S)
  | grind {o : Bool} {S : Script β} (h : Stuck S) : Stuck (.grind o S)
  | commit {w : Word} {S : Script β} (h : Stuck S) : Stuck (.commit w S)
  | query {S : List (List K) → Script β} (h : ∀ r, Stuck (S r)) : Stuck (.query S)

/-- **No `Match` of a stuck script.** -/
theorem match_not_stuck {α γ β : Type} {Q : α → γ → β → Nat → Prop} {nt : Nat} {held : Bool} {M : Mv α}
    {P : VerifierProgram γ} {S : Script β} (hm : Match Q nt held M P S) : ¬ Stuck S := by
  induction hm with
  | ret _ => intro h; cases h
  | send _ _ ih => intro h; cases h with | send h => exact ih h
  | sample _ ih => intro h; cases h with | sample h => exact ih 0 (h _)
  | grind _ _ _ ih => intro h; cases h with | grind h => exact ih h
  | grind0 _ ih => exact ih
  | hint _ ih => exact ih
  | commit _ _ _ ih => intro h; cases h with | commit h => exact ih h
  | query _ _ ih => intro h; cases h with | query h => exact ih [] (h [])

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

/-- **No model program matches the raw Keccak script.** -/
theorem no_match_keccak {α γ : Type} {Q : α → γ → Unit → Nat → Prop} {nt : Nat} {held : Bool} {M : Mv α}
    {P : VerifierProgram γ} (τ : ℕ) (cols : Array (Array K)) (ev : List (List E × List E)) :
    ¬ Match Q nt held M P (keccakPhaseProve τ cols ev) :=
  fun hm => match_not_stuck hm (keccakProve_stuck _ _ _ _)

end X86Bridge.Pin

end
