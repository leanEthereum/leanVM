module

public import LeanSphincs.Proof.CoverBound.IndexFactor
public import LeanSphincs.Proof.CoverPotential.Groups

@[expose] public section

/-! The cached landed pairs of a signed message: the probability that the scan signs with one of them
(`hitMass`), and the reveals of the cached reads of a signing call. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open leanSphincs.LoopWalk
open leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

section Reveal

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate) (parameter : PublicParameter) (data : PublicData)
  (m : Message)

/-- The probability that the scan from a uniform start signs with a cached landed pair of the message. -/
noncomputable def hitMass (s : State) (m : Message) : ℝ≥0∞ :=
  (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
    ∑ ρ, walk nextRand landing (stOf parameter data m s) (fun _ => 1) 0 0 digestAttemptLimit ρ

theorem walk_hit_split (st : Randomness → St) (x : ℝ≥0∞) (attempts : ℕ) (ρ : Randomness) :
    walk nextRand landing st (fun _ => 1) x 0 attempts ρ ≤
      x + walk nextRand landing st (fun _ => 1) 0 0 attempts ρ := by
  have h := walk_add (σ := nextRand) (p := landing) st (fun _ => 0) (fun _ => 1) x 0 0 0 attempts ρ
  simp only [zero_add, add_zero] at h
  rw [h]
  exact add_le_add (walk_le landing_le_one st (fun _ => bot_le) le_rfl bot_le attempts ρ) le_rfl

theorem cached_reads_reveals {α : Type} : ∀ {n : ℕ} (x : Fin n → HashInput) (w : Fin n → HashOutput)
    (state : State), (∀ i, model.Plain (x i)) → (∀ i, state.cache (x i) = some (w i)) →
    ∀ (rest : (Fin n → HashOutput) → OracleComp CostSpec α) (budget : ℕ)
      (out : Run HashInput Coordinate α × State),
      out ∈ support (interp tg initial model (Concrete.sequenceFin (fun i =>
        (liftM (CostSpec.query (.inl (.inr (.inl (x i))))) : OracleComp CostSpec HashOutput)) >>= rest)
        budget state) →
      out.1.2.1 = [] ∨ ∃ b o, o ∈ support (interp tg initial model (rest w) b state) ∧
        out.1.2.1 = o.1.2.1
  | 0, _, w, state, _, _, rest, budget, out, hout => by
      rw [Concrete.sequenceFin, pure_bind] at hout
      refine Or.inr ⟨budget, out, ?_, rfl⟩
      rwa [show w = Fin.elim0 from funext fun i => i.elim0]
  | n + 1, x, w, state, hp, hc, rest, budget, out, hout => by
      have hstep : (Concrete.sequenceFin (fun i =>
          (liftM (CostSpec.query (.inl (.inr (.inl (x i))))) : OracleComp CostSpec HashOutput)) >>= rest) =
          liftM (CostSpec.query (.inl (.inr (.inl (x 0))))) >>= fun head =>
            (Concrete.sequenceFin fun i : Fin n =>
              (liftM (CostSpec.query (.inl (.inr (.inl (x i.succ))))) : OracleComp CostSpec HashOutput)) >>=
              fun values => rest (Fin.cons head values) := by
        rw [Concrete.sequenceFin]
        simp only [bind_assoc, pure_bind]
        rfl
      rw [hstep, interp_ordinary] at hout
      split_ifs at hout with hbudget
      · rw [ordinaryStep_plain _ _ _ _ (hp 0)] at hout
        rw [readOutside_cached _ state (w 0) (hc 0), pure_bind, support_map] at hout
        obtain ⟨o1, ho1, rfl⟩ := hout
        rcases cached_reads_reveals (Fin.tail x) (Fin.tail w) state (fun i => hp i.succ)
          (fun i => hc i.succ) (fun values => rest (Fin.cons (w 0) values)) (budget - 1) o1 ho1 with
          h | ⟨b, o, ho, heq⟩
        · exact Or.inl h
        · rw [Fin.cons_self_tail] at ho
          exact Or.inr ⟨b, o, ho, heq⟩
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact Or.inl rfl

theorem finish_reveals_ok (ρ : Randomness) (b : ℕ) (s' : State) (u : DigestCall → HashOutput)
    (hparse : ∀ call, model.Plain (pblk parameter data (m, ρ) call))
    (hc : ∀ call, s'.cache (pblk parameter data (m, ρ) call) = some (u call))
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (finishCostSource parameter data m ρ) b s')) :
    ∀ c ∈ out.1.2.1, ForsOk (truncateMessageDigest u) c := by
  rw [finishCostSource_eq] at hout
  rcases cached_reads_reveals tg initial model (pblk parameter data (m, ρ)) u s' hparse hc _ b out hout with
    h | ⟨b', o, ho, heq⟩
  · intro c hcmem
    rw [h] at hcmem
    cases hcmem
  · intro c hcmem
    rw [heq] at hcmem
    exact interp_reveals tg initial model _ (revealsIn_finishRest parameter data m ρ _) b' s' o ho c hcmem

end Reveal

end leanSphincs.Security.ForsPotential
