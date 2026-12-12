module

public import LeanSphincs.Proof.LargeBudget.HeavyPotential
public import LeanSphincs.Proof.Own.HeavyTerm
public import LeanSphincs.Proof.Own.PayInv
public import LeanSphincs.Proof.Own.SignCount

@[expose] public section

/-! The survival-weighted one-coin FORS potential with one heavy message, at the adversary's own count. The
potential and its invariants read a level `y`, the number of paid hash queries still allowed; the interpreter
budget is arbitrary. A paid query takes one unit of the level, a signing call keeps it. The payments are a
payment functional (`GoodHW`), that of the game of an adversary being `payAdv` at a rate that pays at least
the survival weight at the digest blocks. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  leanSphincs.Base.Domination leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-! ### A new pair -/

section NewPairH

variable {parameter : PublicParameter} {data : PublicData} {Qtot : ℕ} (w b0 : ℝ≥0∞)
  (Fail : Finset (Fin (2 ^ subtreeHeight)))

theorem coreH_newPair (hw : w ≤ 1) {s : State} {P : List Pair} {Ms : List Message}
    (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) {y : ℕ} (L : QueryLog SigningSpec)
    (hT : TotalInvOwn parameter data Qtot L s (y + 1)) {p : Pair}
    (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (hrate : MsgLive L p.1 → ¬Heavy parameter data Qtot s p.1 → Rate parameter data w s p.1)
    (d : Multiset View) (n k : ℕ) :
    pairE (fun u => coreH parameter data Qtot w b0 Fail (withPair parameter data s p u)
      (addPair P p u) (addMsg Ms p.1) L d n k) ≤
      coreH parameter data Qtot w b0 Fail s P Ms L d n (k + 1) + b0 := by
  set Ms' := addMsg Ms p.1 with hMs'
  set φ := failMass Fail with hφ
  have hpP := not_mem_of_fresh hP hp0
  set Wp : View → ℝ≥0∞ := fun v => termH parameter data Qtot w s Ms L (· = p) (witnessFn v) d n k with hWp
  set H := hValueH parameter data Qtot w b0 s Ms L d n (k + 1) with hH
  set S := (P.map (candH parameter data Qtot w Fail s Ms L d n (k + 1))).sum with hS
  have h2 : ∀ q ∈ P, pairE (fun u => candH parameter data Qtot w Fail (withPair parameter data s p u) Ms' L d n k q) ≤
      candH parameter data Qtot w Fail s Ms L d n (k + 1) q := by
    intro q hq
    have hqp : q ≠ p := fun h => hpP (h ▸ hq)
    have hv : ∀ u, pview parameter data (withPair parameter data s p u) q = pview parameter data s q :=
      fun u => pview_withPair_other s p q hqp u
    unfold candH candValueH
    simp only [hv]
    split_ifs
    · simp only [pairE_const, le_refl]
    · exact termH_newPair hw (witness_props _) hM L hT p hp0 _ hrate d n k
    · simp only [pairE_const, le_refl]
  have hnew : ∀ u, Landed (blockIndex (u firstCall)) →
      candH parameter data Qtot w Fail (withPair parameter data s p u) Ms' L d n k p ≤
        (if (viewOf u).1 ∈ Fail then 1 else 0) + Wp (viewOf u) := by
    intro u hl
    unfold candH candValueH
    rw [pview_withPair_self]
    by_cases hu : Unsigned L p
    · rw [ite_eq_left hu]
      by_cases hF : (viewOf u).1 ∈ Fail
      · rw [ite_eq_left hF, ite_eq_left hF]
        exact le_self_add
      · rw [ite_eq_right hF, ite_eq_right hF, zero_add]
        exact termH_stop (witness_props _) hM L hT p hp0 (· = p) rfl u hl d n k
    · rw [ite_eq_right hu]
      exact bot_le
  have hpoint : ∀ u, coreH parameter data Qtot w b0 Fail (withPair parameter data s p u)
      (addPair P p u) Ms' L d n k ≤
      ((if Landed (blockIndex (u firstCall)) then (fun v : View => (if v.1 ∈ Fail then 1 else 0) + Wp v) (viewOf u)
          else 0) +
        (P.map fun q => candH parameter data Qtot w Fail (withPair parameter data s p u) Ms' L d n k q).sum) +
      k * (hValueH parameter data Qtot w b0 (withPair parameter data s p u) Ms' L d n k + φ) + n * φ := by
    intro u
    unfold coreH
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    unfold addPair
    by_cases hl : Landed (blockIndex (u firstCall))
    · rw [ite_eq_left hl, ite_eq_left hl, List.map_cons, List.sum_cons]
      exact add_le_add (hnew u hl) le_rfl
    · rw [ite_eq_right hl, ite_eq_right hl, zero_add]
  refine le_trans (pairE_mono hpoint) ?_
  simp only [pairE_add, pairE_const_mul, pairE_const, pairE_list_sum]
  have h1 : pairE (fun u => if Landed (blockIndex (u firstCall)) then
      (fun v : View => (if v.1 ∈ Fail then 1 else 0) + Wp v) (viewOf u) else 0) =
      landing * (φ + freshAvg Finset.univ Wp) := by
    rw [pairE_landed (fun v => (if v.1 ∈ Fail then 1 else 0) + Wp v) 0, mul_zero, add_zero, freshAvg_add]
    rfl
  have h3 : pairE (fun u => hValueH parameter data Qtot w b0 (withPair parameter data s p u) Ms' L d n k) ≤ H :=
    termH_newPair hw (excess_props b0) hM L hT p hp0 _ hrate d n k
  have hfresh : landing * freshAvg Finset.univ Wp ≤ b0 + H := by
    refine le_trans (fresh_forecastH hw b0 s Ms L (· = p) d n k) (add_le_add le_rfl ?_)
    refine le_trans (termH_excl_mono (excess_props b0) s Ms L (fun _ h => False.elim h) d n k) ?_
    exact hValueH_mono w b0 hw s Ms L d n (Nat.le_succ k)
  have hφ1 : landing * φ ≤ φ := mul_le_of_le_one_left' landing_le_one
  have hSle : (P.map fun q => pairE fun u => candH parameter data Qtot w Fail (withPair parameter data s p u) Ms' L d n k q).sum ≤
      S := List.sum_le_sum fun q hq => h2 q hq
  rw [h1]
  unfold coreH
  calc landing * (φ + freshAvg Finset.univ Wp) +
        (P.map fun q => pairE fun u => candH parameter data Qtot w Fail (withPair parameter data s p u) Ms' L d n k q).sum +
        k * (pairE (fun u => hValueH parameter data Qtot w b0 (withPair parameter data s p u) Ms' L d n k) + φ) + n * φ
      ≤ φ + (b0 + H) + S + k * (H + φ) + n * φ := by
        rw [mul_add]
        gcongr
    _ = S + ((k : ℝ≥0∞) + 1) * (H + φ) + n * φ + b0 := by ring
    _ = _ := by push_cast; ring

end NewPairH

/-! ### Signing a message for the first time, weighted -/

section SignExpectHW

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  {parameter : PublicParameter} {data : PublicData} {Qtot : ℕ} {w : ℝ≥0∞} {m : Message} {s : State} {n : ℕ}
  {d : Multiset View} {f : Multiset View → ℝ≥0∞}

theorem term_expectHW (hparse : ∀ ρ call, model.Plain (GraphView.pblk parameter data m ρ call))
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none)
    (hinv : PairInv parameter data m s) (hf : MonoFin f)
    {Ms : List Message} (hM : MInv parameter data s Ms) {L : QueryLog SigningSpec} {yT : ℕ}
    (hT : TotalInvOwn parameter data Qtot L s yT) (hm : MsgLive L m) (excl : Pair → Prop) (budget k : ℕ) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (weight tg initial out.2 *
          creations Finset.univ landing (fun J => upperH parameter data Qtot w m s n d f L Ms excl out J) k []) ≤
      weight tg initial s * termH parameter data Qtot w s Ms L excl f d (n + 1) k := by
  rw [← termH_addMsg hM L excl m f d (n + 1) k]
  unfold termH
  simp only [← mul_assoc]
  rw [creations_tsum, ← creations_const_mul]
  refine creations_mono (fun J => ?_) k []
  simp only [mul_assoc]
  have hperm : (live L (addMsg Ms m)).Perm (m :: restMsgs m L Ms) := live_perm hm hM.nodup
  have hlv : ∀ m' ∈ live L (addMsg Ms m), MsgLive L m' := fun m' hm' => (mem_live.1 hm').2
  have hrestl : ∀ m' ∈ restMsgs m L Ms, MsgLive L m' := fun m' hm' =>
    hlv m' (hperm.mem_iff.2 (List.mem_cons_of_mem _ hm'))
  have hrestne : ∀ m' ∈ restMsgs m L Ms, m' ≠ m := by
    intro m' hm'
    unfold restMsgs at hm'
    simpa using (List.mem_filter.1 hm').2
  have hX : Monotone' (restH parameter data Qtot w m s n f L Ms excl J) := valH_mono hf.1 s excl _ _ n J
  by_cases hH : Heavy parameter data Qtot s m
  ·
    have hnoneR : heavyMsg parameter data Qtot s (restMsgs m L Ms) = none :=
      heavyMsg_eq_none.2 fun m' hm' hh => hrestne m' hm' (heavy_unique hT (hrestl m' hm') hm hh hH)
    have hlightR : lightMsgs parameter data Qtot s (restMsgs m L Ms) = restMsgs m L Ms := lightMsgs_of_none hnoneR
    have hsomeV : heavyMsg parameter data Qtot s (live L (addMsg Ms m)) = some m :=
      (heavyMsg_eq_some_iff hT hlv).2 ⟨hperm.mem_iff.2 (List.mem_cons_self ..), hH⟩
    have hlightV : (lightMsgs parameter data Qtot s (live L (addMsg Ms m))).Perm (restMsgs m L Ms) := by
      have h1 := hperm.filter (fun m' => decide (¬Heavy parameter data Qtot s m'))
      rw [List.filter_cons, ite_eq_right (by simpa using hH)] at h1
      rw [← hlightR]
      exact h1
    refine le_trans (sign_termSW tg initial model parameter data m hparse hkind hX s hinv d excl budget)
      (mul_le_mul' le_rfl (le_of_eq ?_))
    have hL : sgnM parameter data s excl m (restH parameter data Qtot w m s n f L Ms excl J) d =
        sgnM parameter data s excl m
          (grpAll parameter data s excl (restMsgs m L Ms) (virtualOnce Finset.univ w f (n + 1) J)) d := by
      unfold restH
      rw [hnoneR, hlightR]
      rfl
    have hR : baseH parameter data Qtot w s (addMsg Ms m) L excl f d (n + 1) J =
        sgnM parameter data s excl m
          (grpAll parameter data s excl (restMsgs m L Ms) (virtualOnce Finset.univ w f (n + 1) J)) d := by
      unfold baseH
      rw [hsomeV, valH_perm_msgs s excl hlightV, valH_heavy_eq]
    rw [hL, hR]
  ·
    have hhv : heavyMsg parameter data Qtot s (live L (addMsg Ms m)) =
        heavyMsg parameter data Qtot s (restMsgs m L Ms) := by
      cases hR : heavyMsg parameter data Qtot s (restMsgs m L Ms) with
      | none =>
          refine heavyMsg_eq_none.2 fun m' hm' => ?_
          rcases List.mem_cons.1 (hperm.mem_iff.1 hm') with h | h
          · rw [h]; exact hH
          · exact heavyMsg_eq_none.1 hR m' h
      | some h =>
          exact (heavyMsg_eq_some_iff hT hlv).2
            ⟨hperm.mem_iff.2 (List.mem_cons_of_mem _ (heavyMsg_some hR).1), (heavyMsg_some hR).2⟩
    have hlightV : (lightMsgs parameter data Qtot s (live L (addMsg Ms m))).Perm
        (m :: lightMsgs parameter data Qtot s (restMsgs m L Ms)) := by
      have h1 := hperm.filter (fun m' => decide (¬Heavy parameter data Qtot s m'))
      rw [List.filter_cons, ite_eq_left (by simpa using hH)] at h1
      exact h1
    refine le_trans (upper_expectW tg initial model parameter data m hparse hkind hX s hinv d excl budget)
      (mul_le_mul' le_rfl (le_of_eq ?_))
    have hR : baseH parameter data Qtot w s (addMsg Ms m) L excl f d (n + 1) J =
        grpM parameter data s excl m (valH parameter data w s excl
          (lightMsgs parameter data Qtot s (restMsgs m L Ms))
          (heavyMsg parameter data Qtot s (restMsgs m L Ms)) f (n + 1) J) d := by
      unfold baseH
      rw [hhv, valH_perm_msgs s excl hlightV]
      rfl
    rw [hR]
    unfold grpM
    exact grp_congr _ _ (fun e => (valH_succ excl _ _ J e).symm) d

end SignExpectHW

/-! ### The potential after signing a message for the first time -/

section SignPointHW

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ) (w b0 : ℝ≥0∞)
  (Fail : Finset (Fin (2 ^ subtreeHeight))) (m : Message)

/-- The potential after a signing call, read at any level `k' ≤ k`, for every interpreter budget. -/
theorem sign_pointH (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (budget : ℕ) (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (R : List Coordinate) (hprep : Prepared initial s) (hP : PInv parameter data s P)
    (hM : MInv parameter data s Ms) (hD : DInv R d)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) (hr : out.1.1 = some r) {k' k : ℕ} (hk : k' ≤ k) :
    (if Realized tg initial out.2 ∨ signatureLimit < (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length then 0
      else coreH parameter data Qtot w b0 Fail out.2 (newPairs parameter data m s out.2 ++ P) (addMsg Ms m)
        (L ++ [⟨m, r⟩]) (discAfter parameter data m s d out)
        (signatureLimit - (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length) k') ≤
      if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
      else canonH parameter data Qtot w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) k out := by
  obtain ⟨_, hP', _, _, _, hview⟩ := sign_paramsS tg initial model Fail (Fintype.card Randomness + budget)
    hparse hfail budget s P Ms d R hprep hP hM hD (countInv_card parameter data s budget) out hout r hr
  have hext := interp_extends tg initial model _ budget s out hout
  have hpost := source_post tg initial model parameter data m (fun ρ => hparse (m, ρ)) Fail hfail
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
  unfold coreH canonH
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
      unfold candH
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
    unfold candH
    by_cases hU' : Unsigned (L ++ [⟨m, r⟩] : QueryLog SigningSpec) q
    · have hU := unsigned_of_append hU'
      rw [ite_eq_left hU', ite_eq_left hU, hview q hq]
      split_ifs with hF
      · exact le_rfl
      · unfold candValueH
        rw [hview q hq]
        refine post_term_leH tg initial model parameter data Qtot w Fail m hw (witness_props _) hparse hfail budget
          s Ms L d hprep out hout r hr (· = q) (fun sig hsig _ heq => ?_) n hk
        subst hsig
        exact not_unsigned_signed (m := m) (L := L) (by rw [heq]; exact hU')
    · rw [ite_eq_right hU']
      exact bot_le
  ·
    refine mul_le_mul' (by exact_mod_cast hk) (add_le_add ?_ le_rfl)
    unfold hValueH
    exact post_term_leH tg initial model parameter data Qtot w Fail m hw (excess_props b0) hparse hfail budget
      s Ms L d hprep out hout r hr (fun _ => False) (fun _ _ _ h => h) n hk

/-- The signing step in expectation at the level `y`, weighted, with one heavy message, for every interpreter
budget. -/
theorem sign_expectHW (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (budget y : ℕ) (s : State) (P : List Pair) (hP : PInv parameter data s P) (Ms : List Message)
    (L : QueryLog SigningSpec) (hm : MsgLive L m) (d : Multiset View) (hM : MInv parameter data s Ms)
    {yT : ℕ} (hT : TotalInvOwn parameter data Qtot L s yT) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (weight tg initial out.2 * (if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
          else canonH parameter data Qtot w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) y out)) ≤
      weight tg initial s * (if Realized tg initial s ∨ signatureLimit < L.length then 0
        else coreH parameter data Qtot w b0 Fail s P Ms L d (signatureLimit - L.length) y) := by
  by_cases hcase : Realized tg initial s ∨ signatureLimit ≤ L.length
  · simp only [ite_eq_left hcase, mul_zero, tsum_zero]
    exact bot_le
  simp only [ite_eq_right hcase]
  have hcase' : ¬Realized tg initial s ∧ L.length < signatureLimit := by push Not at hcase; exact hcase
  have hlen := hcase'.2
  rw [ite_eq_right (by rintro (h | h); exact hcase'.1 h; omega)]
  set n := signatureLimit - (L.length + 1) with hn
  have hn1 : signatureLimit - L.length = n + 1 := by omega
  rw [hn1]
  have hparse' : ∀ ρ call, model.Plain (GraphView.pblk parameter data m ρ call) :=
    fun ρ => hparse (m, ρ)
  have hkind' : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none :=
    fun ρ => hkind (m, ρ)
  have hinv : PairInv parameter data m s := pairInv_of_pinv hP m
  have hconst := fun c => interp_weight_constW tg initial model (s := s)
    (signCostSource parameter data m) budget c
  have hFN : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (weight tg initial out.2 * freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out) ≤
      weight tg initial s * failMass Fail :=
    fresh_expectW tg initial model parameter data m hparse' hkind' s hinv _ budget
  have hTm : ∀ q ∈ P, ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (weight tg initial out.2 * (if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1 else
        creations Finset.univ landing (fun J => upperH parameter data Qtot w m s n d (witnessFn (pview parameter data s q))
          L Ms (· = q) out J) y []) else 0)) ≤
      weight tg initial s * candH parameter data Qtot w Fail s Ms L d (n + 1) y q := by
    intro q _
    unfold candH
    split_ifs
    · exact hconst 1
    · unfold candValueH
      exact term_expectHW tg initial model hparse' hkind' hinv (witness_props _) hM hT hm _ budget y
    · exact hconst 0
  have hH : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (weight tg initial out.2 * creations Finset.univ landing (fun J => upperH parameter data Qtot w m s n d (excess b0)
        L Ms (fun _ => False) out J) y []) ≤
      weight tg initial s * hValueH parameter data Qtot w b0 s Ms L d (n + 1) y := by
    unfold hValueH
    exact term_expectHW tg initial model hparse' hkind' hinv (excess_props b0) hM hT hm _ budget y
  have hLS : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (weight tg initial out.2 * (P.map fun q => if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1
        else creations Finset.univ landing (fun J => upperH parameter data Qtot w m s n d
          (witnessFn (pview parameter data s q)) L Ms (· = q) out J) y [])
        else 0).sum) ≤
      weight tg initial s * (P.map (candH parameter data Qtot w Fail s Ms L d (n + 1) y)).sum := by
    simp only [← mul_assoc]
    rw [tsum_list_sum, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun q hq => by simpa only [mul_assoc] using hTm q hq
  have hHC : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (weight tg initial out.2 * ((y : ℝ≥0∞) * (creations Finset.univ landing
        (fun J => upperH parameter data Qtot w m s n d (excess b0) L Ms (fun _ => False) out J) y [] +
          failMass Fail))) ≤
      weight tg initial s * ((y : ℝ≥0∞) * (hValueH parameter data Qtot w b0 s Ms L d (n + 1) y +
        failMass Fail)) := by
    have hpt : ∀ out : Run HashInput Coordinate (Option Signature) × State,
        Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * ((y : ℝ≥0∞) * (creations Finset.univ landing
            (fun J => upperH parameter data Qtot w m s n d (excess b0) L Ms (fun _ => False) out J) y [] +
              failMass Fail))) =
        (y : ℝ≥0∞) * (Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * creations Finset.univ landing
            (fun J => upperH parameter data Qtot w m s n d (excess b0) L Ms (fun _ => False) out J) y [])) +
        (y : ℝ≥0∞) * (Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * failMass Fail)) := by
      intro out
      ring
    simp only [hpt, tsum_add, ENNReal.tsum_mul_left]
    calc _ ≤ (y : ℝ≥0∞) * (weight tg initial s * hValueH parameter data Qtot w b0 s Ms L d (n + 1) y) +
          (y : ℝ≥0∞) * (weight tg initial s * failMass Fail) :=
          add_le_add (mul_le_mul' le_rfl hH) (mul_le_mul' le_rfl (hconst _))
      _ = _ := by ring
  have hsplit : ∀ out : Run HashInput Coordinate (Option Signature) × State,
      Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (weight tg initial out.2 * canonH parameter data Qtot w b0 Fail m s P Ms L d n y out) =
      Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out) +
        Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * (P.map fun q => if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1
            else creations Finset.univ landing (fun J => upperH parameter data Qtot w m s n d
              (witnessFn (pview parameter data s q)) L Ms (· = q) out J) y [])
            else 0).sum) +
        Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * ((y : ℝ≥0∞) * (creations Finset.univ landing
            (fun J => upperH parameter data Qtot w m s n d (excess b0) L Ms (fun _ => False) out J) y [] +
              failMass Fail))) +
        Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * ((n : ℝ≥0∞) * failMass Fail)) := by
    intro out
    unfold canonH
    ring
  simp only [hsplit, tsum_add]
  calc _ ≤ weight tg initial s * failMass Fail +
        weight tg initial s * (P.map (candH parameter data Qtot w Fail s Ms L d (n + 1) y)).sum +
        weight tg initial s * ((y : ℝ≥0∞) * (hValueH parameter data Qtot w b0 s Ms L d (n + 1) y +
          failMass Fail)) + weight tg initial s * ((n : ℝ≥0∞) * failMass Fail) :=
        add_le_add (add_le_add (add_le_add hFN hLS) hHC) (hconst _)
    _ = _ := by
        unfold coreH
        push_cast
        ring

end SignPointHW

/-! ### Weighted paid programs at a level -/

section GoodHW

variable (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ) (w b0 : ℝ≥0∞)
  (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- A program whose final value, weighted by the final survival weight, is paid at the level `y` by the weighted
potential with one heavy message and the weighted baseline payments `E`, for every interpreter budget. -/
def GoodHW (L : QueryLog SigningSpec) (prog : OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E : PayFn) :
    Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate),
    Prepared initial s → PInv parameter data s P → MInv parameter data s Ms → DInv R d →
      TotalInvOwn parameter data Qtot L s y →
      ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
        weight tg initial s * potH parameter data Qtot w b0 Fail tg initial Lmax s P Ms L d y +
          b0 * E budget s

/-- A private draw keeps the level. -/
theorem goodHW_draw (L : QueryLog SigningSpec) (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E : Fin (draw + 1) → PayFn)
    (h : ∀ v, GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L (next v) y (E v)) :
    GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L
      (liftM (CostSpec.query (.inl (.inl draw))) >>= next) y (payDraw draw E) := by
  intro budget s P Ms d R hprep hP hM hD hT
  rw [interp_draw, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        (weight tg initial s * potH parameter data Qtot w b0 Fail tg initial Lmax s P Ms L d y +
          b0 * E v budget s) :=
        tsum_le_tsum fun v => mul_le_mul_right (h v budget s P Ms d R hprep hP hM hD hT) _
    _ ≤ _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
        refine add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) (le_of_eq ?_)
        simp only [payDraw, mul_left_comm _ b0, ENNReal.tsum_mul_left]

theorem new_pair_coreH (hw : w ≤ 1) (L : QueryLog SigningSpec)
    (y : ℕ) (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View)
    (hP : PInv parameter data s P) (hM : MInv parameter data s Ms)
    (hT : TotalInvOwn parameter data Qtot L s (y + 1)) (p : Pair)
    (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (hrate : MsgLive L p.1 → ¬Heavy parameter data Qtot s p.1 → Rate parameter data w s p.1) :
    pairE (fun u => potH parameter data Qtot w b0 Fail tg initial Lmax (withPair parameter data s p u)
        (addPair P p u) (addMsg Ms p.1) L d y) ≤
      potH parameter data Qtot w b0 Fail tg initial Lmax s P Ms L d (y + 1) +
        b0 * (if Realized tg initial s then 0 else 1) := by
  set n := signatureLimit - L.length with hn
  set ℓ := (livePairs L P).length with hℓ
  have hlam : pairE (fun u => lam Lmax (livePairs L (addPair P p u)).length y) ≤
      lam Lmax ℓ (y + 1) := by
    by_cases hlive : MsgLive L p.1
    · have hl : ∀ u : DigestCall → HashOutput,
          lam Lmax (livePairs L (addPair P p u)).length y =
          if Landed (blockIndex (u firstCall)) then lam Lmax (ℓ + 1) y
          else lam Lmax ℓ y := by
        intro u
        unfold addPair livePairs
        split_ifs with hl
        · rw [List.filter_cons, ite_eq_left (by simpa using hlive), List.length_cons]
          rfl
        · rfl
      simp only [hl]
      exact le_of_eq (lam_newPair Lmax ℓ y)
    · have hl : ∀ u : DigestCall → HashOutput,
          lam Lmax (livePairs L (addPair P p u)).length y =
            lam Lmax ℓ y := by
        intro u
        unfold addPair livePairs
        split_ifs with hl
        · rw [List.filter_cons, ite_eq_right (by simpa using hlive)]
          rfl
        · rfl
      simp only [hl, pairE_const]
      exact lam_mono le_rfl (Nat.le_succ _)
  unfold potH
  rw [pairE_add, add_right_comm]
  refine add_le_add ?_ hlam
  by_cases hr : Realized tg initial s ∨ signatureLimit < L.length
  · refine le_of_eq_of_le (?_ : _ = (⊥ : ℝ≥0∞)) bot_le
    unfold pairE
    refine tsum_eq_zero_iff.2 fun u => ?_
    have hr' : Realized tg initial (withPair parameter data s p u) ∨ signatureLimit < L.length :=
      hr.imp (realized_of_extends tg initial (extends_withPair hP hp0 u)) id
    simp only [ite_eq_left hr', mul_zero]
  · have hreal : ¬Realized tg initial s := fun h' => hr (Or.inl h')
    rw [ite_eq_right hreal, mul_one, ite_eq_right hr]
    refine le_trans ?_ (coreH_newPair w b0 Fail hw hP hM L hT hp0 hrate d n y)
    refine pairE_mono fun u => ?_
    split_ifs
    · exact bot_le
    · exact le_rfl

/-- A paid query that creates a pair, from the level `y + 1`: `budget` is the interpreter budget left. -/
theorem new_pair_boundHW (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot / 2 ≤ Cmax)
    (L : QueryLog SigningSpec)
    (next : HashOutput → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E : HashOutput → PayFn)
    (hE : ∀ v, PayInv tg (E v))
    (h : ∀ v, GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L (next v) y (E v))
    (budget : ℕ) (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View)
    (R : List Coordinate) (hprep : Prepared initial s) (hP : PInv parameter data s P)
    (hM : MInv parameter data s Ms) (hD : DInv R d)
    (hT : TotalInvOwn parameter data Qtot L s (y + 1)) (p : Pair) (c : DigestCall)
    (hp0 : s.cache (pblk parameter data p firstCall) = none) :
    ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        ∑' out, Pr{let x ← interp tg initial model (next v) budget (s.store (pblk parameter data p c) v)}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      weight tg initial s * potH parameter data Qtot w b0 Fail tg initial Lmax s P Ms L d (y + 1) +
        b0 * (weight tg initial s +
          ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
            E v budget (s.store (pblk parameter data p c) v)) := by
  set ℓ := (livePairs L P).length with hℓ
  have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
  have hwall : ∀ u : DigestCall → HashOutput,
      weight tg initial (withPair parameter data s p u) = weight tg initial s := fun u =>
    weight_storeAllW tg initial (pblk parameter data p) u s (hkind p)
  have hpairE : ∀ F : (DigestCall → HashOutput) → ℝ≥0∞,
      pairE F = ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ * ∑ u, F u := by
    intro F
    unfold pairE
    rw [tsum_uniform_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hFmono : ∀ (out : Run HashInput Coordinate HiddenBridge.Outcome × State) (i : DigestCall)
      (v : HashOutput), out.2.cache (pblk parameter data p i) = none →
      weight tg initial out.2 * finalValue parameter data tg initial R out ≤
        weight tg initial (out.2.store (pblk parameter data p i) v) *
          finalValue parameter data tg initial R (out.1, out.2.store (pblk parameter data p i) v) := by
    intro out i v hc
    rw [weight_store_untargetedW tg initial out.2 _ v (hkind p i)]
    refine mul_le_mul_right ?_ _
    have hgrow := (extends_store out.2 (pblk parameter data p i) v hc).1
    unfold finalValue
    cases out.1.1 with
    | none => exact le_rfl
    | some outcome =>
        simp only [Option.elim]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨forsCover_mono parameter data.root outcome _ hgrow h1.1, fun hreal =>
            h1.2 ((realized_store_untargeted tg initial out.2 _ v (hkind p i)).1 hreal)⟩ h2
        · exact bot_le
        · exact le_rfl
  have hpre : ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        ∑' out, Pr{let x ← interp tg initial model (next v) budget (s.store (pblk parameter data p c) v)}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      pairE (fun u => ∑' out, Pr{let x ← interp tg initial model (next (u c)) budget (withPair parameter data s p u)}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out)) := by
    rw [hpairE]
    exact interp_presample_newF tg initial model (pblk parameter data p)
      (pblk_call_injective parameter data p) (hkind p) c next budget s hfresh _ hFmono
  have hcount : pairE (fun u => E (u c) budget (withPair parameter data s p u)) =
      ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        E v budget (s.store (pblk parameter data p c) v) :=
    payInv_newPair tg hkind E hE budget s p c hfresh
  by_cases hcap : 1 ≤ lam Lmax ℓ (y + 1)
  · -- more landed pairs than the cap: the cap term pays everything
    calc _ ≤ ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] * weight tg initial s :=
          tsum_le_tsum fun v => mul_le_mul_right
            ((finalW_le parameter data tg initial model (next v) budget _ R).trans
              (weight_store_untargetedW tg initial s _ v (hkind p c)).le) _
      _ ≤ weight tg initial s := by
          rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
      _ ≤ weight tg initial s * lam Lmax ℓ (y + 1) := le_mul_of_one_le_right' hcap
      _ ≤ _ := by
          unfold potH
          exact le_trans (mul_le_mul' le_rfl le_add_self) le_self_add
  have hlen : ℓ ≤ Lmax := by
    by_contra hlt
    exact hcap (one_le_lam (by omega) (y + 1))
  have hrate : MsgLive L p.1 → ¬Heavy parameter data Qtot s p.1 → Rate parameter data w s p.1 :=
    fun hlive hnh => rate_of_fair hfair s p.1 (le_trans (cachedCount_le_of_not_heavy hnh) hQ)
      (le_trans (landedCount_le hP L hlive) hlen)
  have hone : ∀ u, ∑' out, Pr{let x ← interp tg initial model (next (u c)) budget (withPair parameter data s p u)}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      weight tg initial s * potH parameter data Qtot w b0 Fail tg initial Lmax (withPair parameter data s p u)
          (addPair P p u) (addMsg Ms p.1) L d y +
        b0 * E (u c) budget (withPair parameter data s p u) := fun u => by
    have := h (u c) budget _ _ _ d R
      (fun x v hx => (extends_withPair hP hp0 u).1 x v (hprep x v hx)) (pinv_withPair hP hp0 u)
      (minv_withPair hM p u) hD (totalInvOwn_withPair hT p hp0 u)
    rwa [hwall u] at this
  refine le_trans (le_trans hpre (pairE_mono hone)) ?_
  rw [pairE_add, pairE_const_mul, pairE_const_mul, hcount, mul_add, ← add_assoc]
  refine add_le_add ?_ le_rfl
  calc weight tg initial s * pairE (fun u => potH parameter data Qtot w b0 Fail tg initial Lmax
          (withPair parameter data s p u) (addPair P p u) (addMsg Ms p.1) L d y)
      ≤ weight tg initial s * (potH parameter data Qtot w b0 Fail tg initial Lmax s P Ms L d (y + 1) +
          b0 * (if Realized tg initial s then 0 else 1)) :=
        mul_le_mul_right (new_pair_coreH parameter data Qtot w b0 Fail Lmax tg initial hfair.le_one L y
          s P Ms d hP hM hT p hp0 hrate) _
    _ ≤ _ := by
        rw [mul_add]
        refine add_le_add le_rfl ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        split_ifs <;> simp

/-- A paid query takes the level from `y + 1` to `y`: it pays `pay`, at least the survival weight at a digest
block; the payments of the rest are not changed by answers fixed in advance. -/
theorem goodHW_ordinary (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot / 2 ≤ Cmax) (L : QueryLog SigningSpec) (x : HashInput)
    (next : HashOutput → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (pay : State → ℝ≥0∞)
    (hpay : ∀ p call, x = pblk parameter data p call → ∀ s, weight tg initial s ≤ pay s)
    (E : HashOutput → PayFn) (hE : ∀ v, PayInv tg (E v))
    (h : ∀ v, GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L (next v) y (E v)) :
    GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L
      (liftM (CostSpec.query (.inl (.inr (.inl x)))) >>= next) (y + 1) (payQuery model pay x E) := by
  intro budget s P Ms d R hprep hP hM hD hT
  by_cases hb : 1 ≤ budget
  swap
  · rw [interp_ordinary, ite_eq_right hb, OracleComp.tsum_prEvent_pure_mul, finalValue_abort, mul_zero]
    exact bot_le
  have hpayq : payQuery model pay x E budget s =
      pay s + ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] * E r.1 (budget - 1) r.2 :=
    ite_eq_left hb
  rw [finalValueW_ordinary parameter data tg initial model R x next budget hb s, hpayq]
  by_cases hnew : ∃ (p : Pair) (call : DigestCall), x = pblk parameter data p call ∧
      s.cache (pblk parameter data p firstCall) = none
  · obtain ⟨p, c, rfl, hp0⟩ := hnew
    have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
    rw [ordinaryStep_plain _ _ _ _ (hparse p c)]
    rw [readOutside_fresh _ s (hfresh c), OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
    refine le_trans (new_pair_boundHW parameter data Qtot w b0 Fail Lmax tg initial model hkind hfair hQ L next
      y E hE h (budget - 1) s P Ms d R hprep hP hM hD hT p c hp0) ?_
    exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (hpay p c rfl s) le_rfl))
  · have hmean : ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] * weight tg initial r.2 ≤ weight tg initial s := by
      have := meanWeight_costStep_leW tg initial model (.inl (.inr (.inl x))) s
      rwa [costStep_ordinary] at this
    calc _ ≤ ∑' r, (Pr{let y ← ordinaryStep model x s.known s}[y = r] *
            (weight tg initial r.2 * potH parameter data Qtot w b0 Fail tg initial Lmax s P Ms L d (y + 1)) +
          Pr{let y ← ordinaryStep model x s.known s}[y = r] * (b0 * E r.1 (budget - 1) r.2)) := by
          refine tsum_le_tsum fun r => ?_
          rw [← mul_add]
          by_cases hr : r ∈ support (ordinaryStep model x s.known s)
          · refine mul_le_mul_right ?_ _
            have hext := ordinaryStep_extends model x s r hr
            have hblocks := same_blocks (parameter := parameter) (data := data) hext
              (ordinaryStep_cache_ne model x s r hr) hnew
            obtain ⟨hP', -⟩ := same_items parameter data hext (ordinaryStep_cache_ne model x s r hr) hnew hP
            have hland : ∀ q, LandedIn parameter data s q → ∀ call,
                r.2.cache (pblk parameter data q call) = s.cache (pblk parameter data q call) :=
              fun q hq call => landed_blocks hext hP hq call
            refine le_trans (h r.1 (budget - 1) r.2 P Ms d R
              (fun i o hi => hext.1 i o (hprep i o hi)) hP' (minv_blocks hblocks hM) hD
              (totalInvOwn_blocks hblocks (totalInvOwn_mono (Nat.le_succ y) hT))) (add_le_add ?_ le_rfl)
            exact mul_le_mul_right
              (potH_grow w b0 Fail tg initial hfair.le_one Lmax hext hblocks hland
                (fun q hq => (hP.mem q).1 hq) Ms L d (Nat.le_succ y)) _
          · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
      _ ≤ _ := by
          rw [tsum_add]
          refine add_le_add ?_ ?_
          · calc _ = (∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] * weight tg initial r.2) *
                  potH parameter data Qtot w b0 Fail tg initial Lmax s P Ms L d (y + 1) := by
                  rw [← ENNReal.tsum_mul_right]
                  exact tsum_congr fun r => by ring
              _ ≤ _ := mul_le_mul_left hmean _
          · refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl le_add_self)
            simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

/-- The end of the game pays nothing. -/
theorem goodHW_pure (hw : w ≤ 1) (L : QueryLog SigningSpec) (forgery : SignedMessage) (verified : Bool) (y : ℕ) :
    GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L (pure (forgery, L, verified)) y
      (fun _ _ => 0) := by
  intro budget s P Ms d R hprep hP hM hD hT
  rw [mul_zero, add_zero, interp_pure, OracleComp.tsum_prEvent_pure_mul]
  refine mul_le_mul_right ?_ _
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
          by rwa [Concrete.digestIndex_truncate] at hland⟩
      have hqP := (hP.mem q).2 hlanded
      have hv : pview parameter data s q = Lifetime.localDigestView (truncateMessageDigest a) := by
        simp only [pview, h0, Option.elim, viewOf]
      unfold potH
      rw [ite_eq_right (by
        rintro (h | h)
        · exact hreal h
        · exact absurd hvalid (by simp [SigningTranscript.Valid]; omega))]
      refine le_trans ?_ le_self_add
      unfold coreH
      refine le_trans ?_ (le_trans (List.le_sum_of_mem (List.mem_map_of_mem hqP)) (le_self_add.trans le_self_add))
      unfold candH
      rw [ite_eq_left (show Unsigned L q from hunsigned)]
      split_ifs
      · exact le_rfl
      · unfold candValueH
        calc (1 : ℝ≥0∞) ≤ witnessFn (pview parameter data s q) d := by
              unfold witnessFn
              rw [hv]
              exact witness_pos_of_covered hD _ hcovered
          _ ≤ _ := base_le_termH hw (witness_props _) s Ms L _ d _ _

/-- A lifted hash computation of at most `n` queries, all paid at the rate `wr`, from a level `y ≥ n`; the
rest is good at every level. -/
theorem goodHW_liftHash (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot / 2 ≤ Cmax) (wr : PayRate) (hwr : RateInv tg wr)
    (hge : ∀ z s p call, weight tg initial s ≤ wr z s (pblk parameter data p call))
    (L : QueryLog SigningSpec) {α : Type}
    (computation : OracleComp HashSpec α)
    (next : α → OracleComp CostSpec HiddenBridge.Outcome) (E : α → ℕ → PayFn)
    (hE : ∀ a y, PayInv tg (E a y))
    (h : ∀ a y, GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L (next a) y (E a y)) :
    ∀ (n y : ℕ), HashBound computation n → n ≤ y →
      GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L
        ((liftM computation : OracleComp CostSpec α) >>= next) y (payHash model wr computation E y) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro n y _ _
      simpa only [liftM_pure, pure_bind, payHash_pure] using h value y
  | query_bind query rest ih =>
      intro n y hn hy
      obtain ⟨hn1, hrest⟩ := (hashBound_query_bind query rest n).1 hn
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      rw [liftM_bind, bind_assoc, payHash_query_bind]
      simp only [Nat.add_sub_cancel]
      exact goodHW_ordinary parameter data Qtot w b0 Fail Lmax tg initial model hparse hkind hfair hQ L
        query _ y' _ (fun p call _ s => by rw [‹query = _›]; exact hge y' s p call) _
        (fun v => payInv_payHash tg model wr hwr (rest v) E hE y')
        fun v => ih v (n - 1) y' (hrest v) (by omega)

/-- A signing call keeps the level: the signer pays nothing. -/
theorem goodHW_sign (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (m : Message) (L : QueryLog SigningSpec) (hm : MsgLive L m)
    (next : Option Signature → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (E : Option Signature → PayFn)
    (h : ∀ r, GoodHW parameter data Qtot w b0 Fail Lmax tg initial model (L ++ [⟨m, r⟩]) (next r) y (E r)) :
    GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L (signCostSource parameter data m >>= next) y
      (paySign tg initial model parameter data m E) := by
  intro budget s P Ms d R hprep hP hM hD hT
  set sign := signCostSource parameter data m with hsign
  set ℓ := (livePairs L P).length with hℓ
  set cont : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    o1.1.1.elim 0 fun r => E r (budget - traceCost o1.1.2.2.1) o1.2 with hcont
  set canonR : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
    else canonH parameter data Qtot w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) y o1 with hcanonR
  have hpoint : ∀ o1 ∈ support (interp tg initial model sign budget s),
      ∑' out, Pr{let x ← interpThen tg initial model next budget o1}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
        weight tg initial o1.2 * (canonR o1 + lam Lmax ℓ y) + b0 * cont o1 := by
    intro o1 ho1
    cases hres : o1.1.1 with
    | none =>
        rw [interpThen_none tg initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        have h0 : finalValue parameter data tg initial R ((none, o1.1.2.1, o1.1.2.2.1, o1.1.2.2.2), o1.2) = 0 := rfl
        rw [h0, mul_zero]
        exact bot_le
    | some r =>
        rw [interpThen_some tg initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        obtain ⟨hprep', hP', hM', hD', _, _⟩ := sign_paramsS tg initial model Fail
          (Fintype.card Randomness + budget) hparse (hfail m)
          budget s P Ms d R hprep hP hM hD (countInv_card parameter data s budget) o1 ho1 r hres
        have hT' : TotalInvOwn parameter data Qtot (L ++ [⟨m, r⟩]) o1.2 y :=
          totalInvOwn_sign tg initial model hT budget o1 ho1 r
        have hIH := h r (budget - traceCost o1.1.2.2.1) o1.2 _ _ _ _ hprep' hP' hM' hD' hT'
        have hpot := sign_pointH tg initial model parameter data Qtot w b0 Fail m hparse (hfail m) hw
          budget s P Ms L d R hprep hP hM hD o1 ho1 r hres (le_refl y)
        have hlam : lam Lmax (livePairs (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P)).length y ≤
            lam Lmax ℓ y := by
          refine lam_mono ?_ le_rfl
          unfold livePairs
          rw [List.filter_append]
          have hnew : (newPairs parameter data m s o1.2).filter
              (fun q => decide (MsgLive (L ++ [⟨m, r⟩]) q.1)) = [] := by
            refine List.filter_eq_nil_iff.2 fun q hq => ?_
            obtain ⟨hqm, _, _⟩ := (mem_newPairs parameter data m s).1 hq
            simp only [decide_eq_true_eq, msgLive_append, not_and, not_not]
            exact fun _ => hqm
          rw [hnew, List.nil_append]
          refine (List.Sublist.length_le ?_)
          refine List.monotone_filter_right _ fun q hq => ?_
          simp only [decide_eq_true_eq, msgLive_append] at hq ⊢
          exact hq.1
        have heq : ∀ o2 : Run HashInput Coordinate HiddenBridge.Outcome × State,
            finalValue parameter data tg initial R
              ((o2.1.1, o1.1.2.1 ++ o2.1.2.1, o1.1.2.2.1 ++ o2.1.2.2.1, o1.1.2.2.2 ++ o2.1.2.2.2), o2.2) =
            finalValue parameter data tg initial (R ++ o1.1.2.1) o2 := by
          intro o2
          unfold finalValue
          simp only [List.append_assoc]
        simp only [heq]
        refine le_trans hIH (add_le_add (mul_le_mul' le_rfl ?_) ?_)
        · unfold potH
          exact add_le_add hpot hlam
        · simp only [hcont, hres, Option.elim, le_refl]
  have hflag : ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * cont o1 =
      paySign tg initial model parameter data m E budget s := rfl
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] *
        (weight tg initial o1.2 * (canonR o1 + lam Lmax ℓ y) + b0 * cont o1) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support (interp tg initial model sign budget s)
        · exact mul_le_mul_right (hpoint o1 ho1) _
        · rw [prEvent_eq_zero_of_not_mem_support _ ho1, zero_mul, zero_mul]
    _ = ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * (weight tg initial o1.2 * canonR o1) +
          ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * (weight tg initial o1.2 * lam Lmax ℓ y) +
          b0 * ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * cont o1 := by
        simp only [mul_add, tsum_add, mul_left_comm _ b0, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        unfold potH
        rw [mul_add, hflag]
        exact add_le_add (add_le_add
          (sign_expectHW tg initial model parameter data Qtot w b0 Fail m hparse hkind budget y s P hP Ms L hm d hM hT)
          (interp_weight_constW tg initial model (s := s) sign budget _)) le_rfl

/-- The final verification of at most `n` queries, from a level `y ≥ n`. -/
theorem goodHW_finish (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot / 2 ≤ Cmax) (wr : PayRate) (hwr : RateInv tg wr)
    (hge : ∀ z s p call, weight tg initial s ≤ wr z s (pblk parameter data p call))
    (L : QueryLog SigningSpec) (forgery : SignedMessage) (n y : ℕ)
    (hn : HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature) n)
    (hy : n ≤ y) :
    GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L (finishGame parameter data L forgery) y
      (payHash model wr (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature)
        (fun _ _ _ _ => 0) y) := by
  unfold finishGame
  exact goodHW_liftHash parameter data Qtot w b0 Fail Lmax tg initial model hparse hkind hfair hQ wr hwr hge L _ _
    (fun _ _ _ _ => 0) (fun _ _ => payInv_zero tg)
    (fun v y' => goodHW_pure parameter data Qtot w b0 Fail Lmax tg initial model hfair.le_one L forgery v y')
    n y hn hy

/-- The potential with one heavy message pays, at the adversary's own count, any adversary that never repeats a
message: `M` itself makes at most `a` hash queries, the verification at most `nv`, the level is at least
`a + nv`, and the payments are those of the game of `M` at a rate that pays at least the survival weight at the
digest blocks. -/
theorem goodHW_advProg (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot / 2 ≤ Cmax) (wr : PayRate) (hwr : RateInv tg wr)
    (hge : ∀ z s p call, weight tg initial s ≤ wr z s (pblk parameter data p call))
    (nv : ℕ) (hverify : ∀ forgery : SignedMessage,
      HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature) nv) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (L : QueryLog SigningSpec) (a y : ℕ),
      NoRepeat M (L.map Sigma.fst) → OwnBound M a → a + nv ≤ y →
        GoodHW parameter data Qtot w b0 Fail Lmax tg initial model L (advProg parameter data M L) y
          (payAdv tg initial model wr parameter data
            (fun forgery : SignedMessage => Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
              forgery.message forgery.signature) M y) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L a y _ _ hy
      rw [advProg_pure, payAdv_pure]
      exact goodHW_finish parameter data Qtot w b0 Fail Lmax tg initial model hparse hkind hfair hQ wr hwr hge L
        forgery nv y (hverify forgery) (by omega)
  | query_bind input next ih =>
      intro L a y hnr hown hy
      rcases input with (draw | bytes) | message
      · rw [advProg_draw, payAdv_draw]
        exact goodHW_draw parameter data Qtot w b0 Fail Lmax tg initial model L draw _ y _
          fun v => ih v L a y (hnr v) ((ownBound_draw draw next a).1 hown v) hy
      · rw [advProg_hash, payAdv_hash]
        obtain ⟨ha, hrest⟩ := (ownBound_hash bytes next a).1 hown
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        exact goodHW_ordinary parameter data Qtot w b0 Fail Lmax tg initial model hparse hkind hfair hQ
          L bytes _ y' _ (fun p call hx s => by rw [hx]; exact hge y' s p call) _
          (fun v => payInv_payAdv tg initial model wr hwr parameter data _ (next v) y')
          fun v => ih v L (a - 1) y' (hnr v) (hrest v) (by omega)
      · rw [advProg_sign, payAdv_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : MsgLive L message := by
          intro entry he heq
          exact hnot (heq ▸ List.mem_map_of_mem he)
        refine goodHW_sign parameter data Qtot w b0 Fail Lmax tg initial model hparse hkind hfail hfair.le_one
          message L hm _ y _ fun r => ih r _ a y ?_ ((ownBound_sign message next a).1 hown r) hy
        rw [List.map_append]
        exact hrest r

end GoodHW

end leanSphincs.Security.ForsPotential
