module

public import LeanSphincs.Proof.CoverPotential.OneCoin
public import LeanSphincs.Proof.Own.SignCount
public import LeanSphincs.Proof.Own.PayInv

@[expose] public section

/-! The one-coin FORS potential at the adversary's own count. The potential and the count of cached digests
are read at a level `y`, the number of paid hash queries still allowed, not at the interpreter
budget: a paid query takes the level from `y + 1` to `y`, a signing call keeps it. The payments of the rest of
the run are a payment functional (`GoodO`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  leanSphincs.Base.Domination leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-! ### Paid programs -/

section GoodO

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- A program whose final value is paid by the potential at the level `y` and the payments `E`. -/
def GoodO (L : QueryLog SigningSpec) (prog : OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E : PayFn) :
    Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate),
    Prepared initial s → PInv parameter data s P → MInv parameter data s Ms → DInv R d →
      CountInvOwn parameter data Qtot L s y →
      ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] * finalValue parameter data tg initial R out ≤
        potO parameter data w b0 Fail tg initial Lmax s P Ms L d y + b0 * E budget s

theorem goodO_pure (hw : w ≤ 1) (L : QueryLog SigningSpec) (forgery : SignedMessage) (verified : Bool) (y : ℕ) :
    GoodO parameter data w b0 Fail Qtot Lmax tg initial model L (pure (forgery, L, verified)) y
      (fun _ _ => 0) := by
  intro budget s P Ms d R hprep hP hM hD hC
  rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
  refine le_trans ?_ le_self_add
  unfold finalValue
  simp only [Option.elim, List.append_nil]
  split_ifs with hcov
  swap
  · exact bot_le
  obtain ⟨⟨hvalid, digest, hdig, hland, hunsigned, hcovered⟩, hreal⟩ := hcov
  set q : Pair := (forgery.message, forgery.signature.randomness) with hq
  unfold HiddenBridge.cachedDigest at hdig
  cases h0 : pcache parameter data q.1 s q.2 with
  | none =>
      have h0' : (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
          s.cache (messageDigestInput parameter data.root forgery.message forgery.signature.randomness)) = none := h0
      rw [h0'] at hdig; cases hdig
  | some a =>
      have h0' : (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
          s.cache (messageDigestInput parameter data.root forgery.message forgery.signature.randomness)) = some a := h0
      rw [h0'] at hdig
      have hdig' : truncateMessageDigest a = digest := by
        simpa using hdig
      subst hdig'
      have hlanded : LandedIn parameter data s q :=
        ⟨a firstCall, first_of_pcache parameter data h0,
          by rwa [digestIndex_truncate] at hland⟩
      have hqP := (hP.mem q).2 hlanded
      have hv : pview parameter data s q = Lifetime.localDigestView (truncateMessageDigest a) := by
        simp only [pview, h0, Option.elim, viewOf]
      unfold potO
      rw [ite_eq_right (by
        rintro (h | h)
        · exact hreal h
        · exact absurd hvalid (by simp [SigningTranscript.Valid]; omega))]
      refine le_trans ?_ le_self_add
      unfold coreO
      refine le_trans ?_ (le_trans (List.le_sum_of_mem (List.mem_map_of_mem hqP)) (le_self_add.trans le_self_add))
      unfold candO
      rw [ite_eq_left (show Unsigned L q from hunsigned)]
      split_ifs
      · exact le_rfl
      · unfold candValueO
        calc (1 : ℝ≥0∞) ≤ witnessFn (pview parameter data s q) d := by
              unfold witnessFn
              rw [hv]
              exact witness_pos_of_covered hD _ hcovered
          _ ≤ _ := base_le_termO hw (witness_props _) s Ms L _ d _ _

end GoodO

/-! ### Signing a message for the first time -/

section SignState

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  {parameter : PublicParameter} {data : PublicData} (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  {m : Message}

/-- The invariants hold in the state after a signing call on a message whose signature was not requested:
the level `y` is kept, whatever the interpreter budget. -/
theorem sign_paramsS_own (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (budget y : ℕ) (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate)
    (hprep : Prepared initial s) (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) (hD : DInv R d)
    (L : QueryLog SigningSpec) (hm : MsgLive L m) (hC : CountInvOwn parameter data Qtot L s y)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) (hr : out.1.1 = some r) :
    Prepared initial out.2 ∧ PInv parameter data out.2 (newPairs parameter data m s out.2 ++ P) ∧
      MInv parameter data out.2 (addMsg Ms m) ∧
      DInv (R ++ out.1.2.1) (discAfter parameter data m s d out) ∧
      CountInvOwn parameter data Qtot (L ++ [⟨m, r⟩]) out.2 y ∧
      (∀ q ∈ P, pview parameter data out.2 q = pview parameter data s q) := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := sign_paramsS tg initial model Fail (Fintype.card Randomness + budget)
    hparse hfail budget s P Ms d R hprep hP hM hD (countInv_card parameter data s budget) out hout r hr
  exact ⟨h1, h2, h3, h4, countInvOwn_sign tg initial model m hC hm budget out hout r, h6⟩

end SignState

section SignPointMainO

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot : ℕ) (m : Message)

/-- The potential after a signing call, read at any level `k' ≤ y`, for every interpreter budget. -/
theorem sign_pointO (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (budget y : ℕ) (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (R : List Coordinate) (hprep : Prepared initial s) (hP : PInv parameter data s P)
    (hM : MInv parameter data s Ms) (hD : DInv R d)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) (hr : out.1.1 = some r) {k' : ℕ} (hk : k' ≤ y) :
    (if Realized tg initial out.2 ∨ signatureLimit < (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length then 0
      else coreO parameter data w b0 Fail out.2 (newPairs parameter data m s out.2 ++ P) (addMsg Ms m)
        (L ++ [⟨m, r⟩]) (discAfter parameter data m s d out)
        (signatureLimit - (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length) k') ≤
      if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
      else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) y out := by
  obtain ⟨_, hP', _, _, _, hview⟩ := sign_paramsS tg initial model Fail (Fintype.card Randomness + budget)
    hparse hfail budget s P Ms d R hprep hP hM hD (countInv_card parameter data s budget) out hout r hr
  have hext := interp_extends tg initial model _ budget s out hout
  have hpost := source_post tg initial model parameter data m (fun ρ call => hparse (m, ρ) call) Fail hfail
    budget s hprep out hout r hr
  have hshape := sign_shape parameter data Fail m hpost out rfl hr
  by_cases hcase : Realized tg initial out.2 ∨ signatureLimit < (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length
  · rw [ite_eq_left hcase]; exact bot_le
  rw [ite_eq_right hcase]
  have hreal : ¬Realized tg initial s := fun h => hcase (Or.inl (realized_of_extends tg initial hext h))
  have hlen : L.length < signatureLimit := by
    have := hcase
    simp only [List.length_append, List.length_singleton, not_or, not_lt] at this
    omega
  rw [ite_eq_right (by push Not; exact ⟨hreal, hlen⟩)]
  have hn : signatureLimit - (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length = signatureLimit - (L.length + 1) := by simp
  rw [hn]
  set n := signatureLimit - (L.length + 1) with hndef
  unfold coreO canonO
  rw [List.map_append, List.sum_append]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  ·
    rcases hshape with ⟨hnew, _⟩ | ⟨ρ, u, hnew, _, h0, hl, hs0, _, hfl, hsig⟩ | ⟨_, _, _, hnew, _⟩
    · unfold newPairs; rw [hnew]; simp
    · have hv : pview parameter data out.2 (m, ρ) = viewOf u := pview_of_pcache (q := (m, ρ)) h0
      have hlist : newPairs parameter data m s out.2 = [(m, ρ)] := by
        unfold newPairs; rw [hnew, Finset.toList_singleton]; rfl
      rw [hlist]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      refine le_trans ?_ (freshNewWeight_ge hr hs0 h0 hl (fun v => if v.1 ∈ Fail then 1 else 0))
      unfold candO
      rw [hv]
      split_ifs with hu hF hF'
      · exact le_rfl
      · exfalso
        rcases r with _ | sig
        · exact hF (hfl rfl)
        · exact not_unsigned_signed (m := m) (L := L) (sig := sig) (by rw [hsig sig rfl]; exact hu)
      · exact bot_le
      · exact le_rfl
    · unfold newPairs; rw [hnew]; simp
  ·
    refine List.sum_le_sum fun q hq => ?_
    unfold candO
    by_cases hU' : Unsigned (L ++ [⟨m, r⟩] : QueryLog SigningSpec) q
    · have hU := unsigned_of_append hU'
      rw [ite_eq_left hU', ite_eq_left hU, hview q hq]
      split_ifs with hF
      · exact le_rfl
      · unfold candValueO
        rw [hview q hq]
        refine post_term_leO tg initial model parameter data w Fail m hw (witness_props _) hparse hfail budget s Ms L d
          hprep out hout r hr (· = q) (fun sig hsig _ heq => ?_) n hk
        subst hsig
        exact not_unsigned_signed (m := m) (L := L) (by rw [heq]; exact hU')
    · rw [ite_eq_right hU']
      exact bot_le
  ·
    refine mul_le_mul' (by exact_mod_cast hk) (add_le_add ?_ le_rfl)
    unfold hValueO
    exact post_term_leO tg initial model parameter data w Fail m hw (excess_props b0) hparse hfail budget s Ms L d
      hprep out hout r hr (fun _ => False) (fun _ _ _ h => h) n hk

end SignPointMainO

end leanSphincs.Security.ForsPotential
