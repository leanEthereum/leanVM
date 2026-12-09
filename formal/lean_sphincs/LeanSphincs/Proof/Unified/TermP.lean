module

public import LeanSphincs.Proof.Unified.GroupsP
public import LeanSphincs.Proof.Own.Weighted

@[expose] public section

/-! `P`-indexed one-coin forecast operator `termP` and its exact transitions:
  - `termP_start`: reduces to `creations (virtualOnce (F []))` (identical to `StartValue.lean`),
  - `one_sub_hit_le_termP`: `(1 - digestAttemptLimit / 2^D) ≤ termP` when a covered unsigned pair is in `P`,
  - `termP_newPair`: fresh digest query advances `F_r → F_next` via `probe_step_P` up to `landing * w * herr`,
  - `loop_bound_W_base`: generalized scan bound for ANY weight function `W : State → ℝ≥0∞` that is
    preserved by untargeted digest stores and supermartingale on `finishCostSource` (covers both
    `weight tg initial` and `coreWeight K · F_arm`!),
  - `sign_expectP_W`: signing call `signCostSource m` satisfies the exact `termP` transition under `W`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Unified

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner ForsPotential
  leanSphincs.Base.Domination leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### `termBaseP` and `termP` -/

section TermPDefs

variable (parameter : PublicParameter) (data : PublicData) (w : ℝ≥0∞)

noncomputable def termBaseP (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (F : List PV → Multiset View → ℝ≥0∞) (P : List PV) (d : Multiset View) (n : ℕ) (I : List View) : ℝ≥0∞ :=
  grpAllP parameter data s (live L Ms) (fun P' e => virtualOnce Finset.univ w (F P') n I e) P d

noncomputable def termP (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (F : List PV → Multiset View → ℝ≥0∞) (P : List PV) (d : Multiset View) (n k : ℕ) : ℝ≥0∞ :=
  creations Finset.univ landing (termBaseP parameter data w s Ms L F P d n) k []

noncomputable def addPairPV (P : List PV) (p : Pair) (u : DigestCall → HashOutput) : List PV :=
  if Landed (blockIndex (u firstCall)) then (p, viewOf u) :: P else P

/-- Unsigned landed pairs paired with their cached views. -/
noncomputable def livePV (s : State) (L : QueryLog SigningSpec) (P : List Pair) : List PV :=
  (P.filter fun q => decide (Unsigned L q)).map fun q => (q, pview parameter data s q)

/-- Whether any unsigned landed pair has its index in `Fail`. -/
def HasFailPV (Fail : Finset (Fin (2 ^ subtreeHeight))) (P : List PV) : Prop :=
  ∃ pv ∈ P, pv.2.1 ∈ Fail

end TermPDefs

section TermPBasic

variable {parameter : PublicParameter} {data : PublicData} {w : ℝ≥0∞}

theorem grpAllP_congr (s : State) (Ms : List Message) {F G : List PV → Multiset View → ℝ≥0∞}
    (h : ∀ P d, F P d = G P d) (P : List PV) (d : Multiset View) :
    grpAllP parameter data s Ms F P d = grpAllP parameter data s Ms G P d :=
  le_antisymm (grpAllP_le_of_le s (fun P' e => (h P' e).le) Ms P d)
    (grpAllP_le_of_le s (fun P' e => (h P' e).ge) Ms P d)

theorem grpP_cons_of_ne (s : State) (m : Message) (p : Pair) (v : View) (hm : m ≠ p.1)
    {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F) (P : List PV) (d : Multiset View) :
    grpP parameter data s m F ((p, v) :: P) d =
      grpP parameter data s m (fun P' e => F ((p, v) :: P') e) P d := by
  unfold grpP
  congr 1
  refine gv_congr_item _ _ _ (fun ρ _ => ?_) _
  have hne : p ≠ (m, ρ) := fun h => hm (congrArg Prod.fst h).symm
  have heq := erasePair_cons_ne P p (m, ρ) v hne
  exact le_antisymm (hF.monoP (fun x hx => (heq x).1 hx) _) (hF.monoP (fun x hx => (heq x).2 hx) _)

theorem grpAllP_cons_of_not_mem (s : State) (p : Pair) (v : View)
    {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F) :
    ∀ (Ms : List Message), p.1 ∉ Ms → ∀ (P : List PV) (d : Multiset View),
      grpAllP parameter data s Ms F ((p, v) :: P) d =
        grpAllP parameter data s Ms (fun P' e => F ((p, v) :: P') e) P d
  | [], _, _, _ => rfl
  | m :: Ms, hnm, P, d => by
      have hm : m ≠ p.1 := fun h => hnm (h ▸ List.mem_cons_self ..)
      have hnm' : p.1 ∉ Ms := fun h => hnm (List.mem_cons_of_mem _ h)
      simp only [grpAllP]
      rw [grpP_cons_of_ne s m p v hm (grpAllP_monoP s hF Ms)]
      exact grpP_congr s m (grpAllP_cons_of_not_mem s p v hF Ms hnm') P d

theorem mem_livePV {s : State} {L : QueryLog SigningSpec} {P : List Pair} {x : PV} :
    x ∈ livePV parameter data s L P ↔ x.1 ∈ P ∧ Unsigned L x.1 ∧ x.2 = pview parameter data s x.1 := by
  unfold livePV
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨hq, hu⟩, rfl⟩
    exact ⟨hq, hu, rfl⟩
  · rintro ⟨hq, hu, hv⟩
    refine ⟨x.1, ⟨hq, hu⟩, ?_⟩
    exact Prod.ext rfl hv.symm

theorem livePV_addPair_fresh {s : State} {L : QueryLog SigningSpec} {P : List Pair}
    (hP : PInv parameter data s P) {p : Pair} (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (hu : Unsigned L p) (u : DigestCall → HashOutput) :
    livePV parameter data (withPair parameter data s p u) L (addPair P p u) =
      addPairPV (livePV parameter data s L P) p u := by
  have hp_not : p ∉ P := fun h => by
    obtain ⟨u0, h0, _⟩ := (hP.mem p).1 h
    rw [hp0] at h0; cases h0
  have hview_old : ∀ q ∈ P, pview parameter data (withPair parameter data s p u) q = pview parameter data s q :=
    fun q hq => pview_withPair_other s p q (fun h => hp_not (h ▸ hq)) u
  unfold livePV addPair addPairPV
  by_cases hl : Landed (blockIndex (u firstCall))
  · rw [ite_eq_left hl, ite_eq_left hl, List.filter_cons, ite_eq_left (by simpa using hu),
      List.map_cons, pview_withPair_self]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [hview_old q (List.mem_filter.1 hq).1]
  · rw [ite_eq_right hl, ite_eq_right hl]
    refine List.map_congr_left fun q hq => ?_
    rw [hview_old q (List.mem_filter.1 hq).1]

theorem virtualOnce_monoP (hw : w ≤ 1) {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F)
    (n : ℕ) (I : List View) :
    MonoP (fun P' e => virtualOnce Finset.univ w (F P') n I e) where
  monoP := fun {_ _} hsub e => virtualOnce_mono_base (fun d => hF.monoP hsub d) n I e
  monoD := fun P' => virtualOnce_mono (hF.monoD P') n I
  le_one := fun P' e => by
    calc virtualOnce Finset.univ w (F P') n I e
        ≤ virtualOnce Finset.univ w (fun _ => 1) n I e :=
          virtualOnce_mono_base (fun d => hF.le_one P' d) n I e
      _ = 1 := virtualOnce_const Finset.univ_nonempty hw 1 n I e

theorem termP_le_of_le (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    {F G : List PV → Multiset View → ℝ≥0∞} (h : ∀ P d, F P d ≤ G P d)
    (P : List PV) (d : Multiset View) (n k : ℕ) :
    termP parameter data w s Ms L F P d n k ≤ termP parameter data w s Ms L G P d n k :=
  creations_mono (fun I => grpAllP_le_of_le s (fun P' e => virtualOnce_mono_base (fun e' => h P' e') n I e) _ P d) k []

theorem termP_congr (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    {F G : List PV → Multiset View → ℝ≥0∞} (h : ∀ P d, F P d = G P d)
    (P : List PV) (d : Multiset View) (n k : ℕ) :
    termP parameter data w s Ms L F P d n k = termP parameter data w s Ms L G P d n k :=
  le_antisymm (termP_le_of_le s Ms L (fun P' e => (h P' e).le) P d n k)
    (termP_le_of_le s Ms L (fun P' e => (h P' e).ge) P d n k)

theorem termP_const (hw : w ≤ 1) (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (c : ℝ≥0∞) (P : List PV) (d : Multiset View) (n k : ℕ) :
    termP parameter data w s Ms L (fun _ _ => c) P d n k = c := by
  unfold termP termBaseP
  have h1 : ∀ I, grpAllP parameter data s (live L Ms)
      (fun P' e => virtualOnce Finset.univ w (fun _ => c) n I e) P d = c := fun I => by
    simp only [virtualOnce_const Finset.univ_nonempty hw]
    exact grpAllP_const s c _ P d
  simp only [h1]
  exact creations_const Finset.univ_nonempty ForsPrice.landing_le_one c k []

theorem termP_le_one (hw : w ≤ 1) (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    {F : List PV → Multiset View → ℝ≥0∞} (hF : ∀ P d, F P d ≤ 1)
    (P : List PV) (d : Multiset View) (n k : ℕ) :
    termP parameter data w s Ms L F P d n k ≤ 1 := by
  calc termP parameter data w s Ms L F P d n k
      ≤ termP parameter data w s Ms L (fun _ _ => 1) P d n k := termP_le_of_le s Ms L hF P d n k
    _ = 1 := termP_const hw s Ms L 1 P d n k

theorem termP_add (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (F G : List PV → Multiset View → ℝ≥0∞) (P : List PV) (d : Multiset View) (n k : ℕ) :
    termP parameter data w s Ms L (fun P' e => F P' e + G P' e) P d n k =
      termP parameter data w s Ms L F P d n k + termP parameter data w s Ms L G P d n k := by
  unfold termP termBaseP
  have h1 : ∀ I, grpAllP parameter data s (live L Ms)
      (fun P' e => virtualOnce Finset.univ w (fun e' => F P' e' + G P' e') n I e) P d =
      grpAllP parameter data s (live L Ms) (fun P' e => virtualOnce Finset.univ w (F P') n I e) P d +
      grpAllP parameter data s (live L Ms) (fun P' e => virtualOnce Finset.univ w (G P') n I e) P d := fun I => by
    simp only [virtualOnce_add Finset.univ_nonempty]
    exact grpAllP_add s _ _ _ P d
  simp only [h1]
  exact creations_add _ _ k []

theorem termP_const_mul (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (c : ℝ≥0∞) (F : List PV → Multiset View → ℝ≥0∞) (P : List PV) (d : Multiset View) (n k : ℕ) :
    termP parameter data w s Ms L (fun P' e => c * F P' e) P d n k =
      c * termP parameter data w s Ms L F P d n k := by
  unfold termP termBaseP
  have h1 : ∀ I, grpAllP parameter data s (live L Ms)
      (fun P' e => virtualOnce Finset.univ w (fun e' => c * F P' e') n I e) P d =
      c * grpAllP parameter data s (live L Ms) (fun P' e => virtualOnce Finset.univ w (F P') n I e) P d := fun I => by
    simp only [virtualOnce_const_mul]
    exact grpAllP_const_mul s c _ _ P d
  simp only [h1]
  exact creations_const_mul c _ k []

theorem termP_mono_k (hw : w ≤ 1) {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F)
    (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (P : List PV) (d : Multiset View) (n : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    termP parameter data w s Ms L F P d n k ≤ termP parameter data w s Ms L F P d n k' :=
  creations_mono_count Finset.univ_nonempty ForsPrice.landing_le_one
    (fun v I => grpAllP_le_of_le s (fun P' e => virtualOnce_le_consM hw (hF.monoD P') n I v e) _ P d)
    (fun _ _ h => grpAllP_congr s (live L Ms) (fun _ e => virtualOnce_perm n h e) P d) hk []

theorem termP_of_indep (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (G : Multiset View → ℝ≥0∞) (P : List PV) (d : Multiset View) (n k : ℕ) :
    termP parameter data w s Ms L (fun _ e => G e) P d n k =
      termO parameter data w s Ms L (fun _ => False) G d n k := by
  unfold termP termBaseP termO termBase
  congr 1; funext I
  exact grpAllP_of_indep s _ _ P d

/-- At the start (`Ms = []`, `P = []`, `L = []`, `d = 0`), `termP` equals the standard `startValue`
over `Multiset View`! -/
theorem termP_start (s : State) (F : List PV → Multiset View → ℝ≥0∞) (n k : ℕ) :
    termP parameter data w s [] [] F [] 0 n k =
      creations Finset.univ landing (fun I => virtualOnce Finset.univ w (F []) n I 0) k [] :=
  rfl

theorem termP_addMsg {s : State} {Ms : List Message} (hM : MInv parameter data s Ms)
    (L : QueryLog SigningSpec) (m : Message) (F : List PV → Multiset View → ℝ≥0∞)
    (P : List PV) (d : Multiset View) (n k : ℕ) :
    termP parameter data w s (addMsg Ms m) L F P d n k = termP parameter data w s Ms L F P d n k := by
  unfold termP termBaseP
  congr 1; funext I
  exact grpAllP_addMsg hM L m _ P d

theorem termP_congr_state {s s' : State}
    (hbl : ∀ q : Pair, s'.cache (blk parameter data q.1 q.2) = s.cache (blk parameter data q.1 q.2))
    (hland : ∀ q : Pair, LandedIn parameter data s q → ∀ call,
      s'.cache (pblk parameter data q call) = s.cache (pblk parameter data q call))
    (Ms : List Message) (L : QueryLog SigningSpec) (F : List PV → Multiset View → ℝ≥0∞)
    (P : List PV) (d : Multiset View) (n k : ℕ) :
    termP parameter data w s' Ms L F P d n k = termP parameter data w s Ms L F P d n k := by
  unfold termP termBaseP
  congr 1; funext I
  exact grpAllP_congr_state hbl hland _ _ P d

/-- Complement identity: if `F + S = 1` pointwise, then `termP F + termP S = 1`! -/
theorem termP_add_compl (hw : w ≤ 1) (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    {F S : List PV → Multiset View → ℝ≥0∞} (h : ∀ P' e, F P' e + S P' e = 1)
    (P : List PV) (d : Multiset View) (n k : ℕ) :
    termP parameter data w s Ms L F P d n k + termP parameter data w s Ms L S P d n k = 1 := by
  rw [← termP_add, termP_congr s Ms L h, termP_const hw]

end TermPBasic

/-! ### Completion lower bound for `termP` -/

section TermPCompletion

variable {parameter : PublicParameter} {data : PublicData} {w : ℝ≥0∞}

theorem one_sub_hit_le_termP (hw : w ≤ 1) (s : State) (Ms : List Message) (hMs : Ms.Nodup)
    (L : QueryLog SigningSpec) (q : Pair) (v : View)
    {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F) {P : List PV} (hq : (q, v) ∈ P)
    (d : Multiset View) (h1 : ∀ P' e, (q, v) ∈ P' → d ≤ e → 1 ≤ F P' e) (n k : ℕ) :
    1 - (digestAttemptLimit : ℝ≥0∞) / (Fintype.card Randomness : ℝ≥0∞) ≤
      termP parameter data w s Ms L F P d n k := by
  unfold termP termBaseP
  rw [← creations_const (U := (Finset.univ : Finset View)) Finset.univ_nonempty ForsPrice.landing_le_one
    (1 - (digestAttemptLimit : ℝ≥0∞) / (Fintype.card Randomness : ℝ≥0∞)) k []]
  refine creations_mono (fun I => ?_) k []
  refine one_sub_hit_le_grpAllP s q v (virtualOnce_monoP hw hF n I) (d := d)
    (fun P' e hq' he => ?_) (live L Ms) (live_nodup L hMs) hq le_rfl
  exact (h1 P' e hq' he).trans (base_le_virtualOnceM Finset.univ_nonempty hw (hF.monoD P') n I e)

end TermPCompletion

/-! ### New-pair step for `termP` -/

section TermPNewPair

variable {parameter : PublicParameter} {data : PublicData} {w : ℝ≥0∞}

theorem grpAllP_probe (hw : w ≤ 1) (s : State) (p : Pair)
    (hp0 : s.cache (pblk parameter data p firstCall) = none)
    {P : List PV} (hpP : ∀ x ∈ P, x.1 ≠ p)
    {F_r F_next : List PV → Multiset View → ℝ≥0∞} (hFr : MonoP F_r) (hFn : MonoP F_next)
    (herr : Multiset View → ℝ≥0∞)
    (hH1 : ∀ P' e, F_r P' e ≤ F_next P' e)
    (hH2 : ∀ P' e, landing * (freshAvg Finset.univ fun v => F_r ((p, v) :: P') e) + (1 - landing) * F_r P' e ≤ F_next P' e)
    (hH3 : ∀ P' e, landing * ((freshAvg Finset.univ fun v => F_r ((p, v) :: P') e) - F_r P' e) ≤ herr e)
    (Ms : List Message) (hMs : Ms.Nodup) (hp : p.1 ∈ Ms)
    (hrate : Rate parameter data w s p.1) (n : ℕ) (I : List View) (d : Multiset View) :
    pairE (fun u => grpAllP parameter data (withPair parameter data s p u) Ms
        (fun P' e => virtualOnce Finset.univ w (F_r P') n I e) (addPairPV P p u) d) ≤
      (1 - landing) * grpAllP parameter data s Ms
          (fun P' e => virtualOnce Finset.univ w (F_next P') n I e) P d +
        landing * freshAvg Finset.univ (fun v => grpAllP parameter data s Ms
          (fun P' e => virtualOnce Finset.univ w (F_next P') n (v :: I) e) P d) +
        landing * w * grpAllP parameter data s Ms
          (fun _ e => virtualOnce Finset.univ w herr n I e) P d := by
  set Ms' := Ms.erase p.1 with hMs'
  have hperm : Ms.Perm (p.1 :: Ms') := List.perm_cons_erase hp
  have hnot : p.1 ∉ Ms' := fun h => (List.Nodup.mem_erase_iff hMs).1 h |>.1 rfl
  set Xr : List PV → Multiset View → ℝ≥0∞ :=
    grpAllP parameter data s Ms' (fun P' e => virtualOnce Finset.univ w (F_r P') n I e) with hXr
  set Xn : List PV → Multiset View → ℝ≥0∞ :=
    grpAllP parameter data s Ms' (fun P' e => virtualOnce Finset.univ w (F_next P') n I e) with hXn
  set Xerr : Multiset View → ℝ≥0∞ :=
    grpAll parameter data s (fun _ => False) Ms' (virtualOnce Finset.univ w herr n I) with hXerr
  have hXr_mono : MonoP Xr := grpAllP_monoP s (virtualOnce_monoP hw hFr n I) Ms'
  have hleft : ∀ u, grpAllP parameter data (withPair parameter data s p u) Ms
      (fun P' e => virtualOnce Finset.univ w (F_r P') n I e) (addPairPV P p u) d =
      grpP parameter data (withPair parameter data s p u) p.1 Xr (addPairPV P p u) d := by
    intro u
    rw [grpAllP_perm _ (virtualOnce_monoP hw hFr n I) hperm _ d]
    simp only [grpAllP]
    exact grpP_congr _ p.1 (fun P' e => grpAllP_withPair_other s p u _ Ms' hnot P' e) _ d
  simp_rw [hleft]
  have havg : ∀ P' e, freshAvg Finset.univ (fun v => Xr ((p, v) :: P') e) =
      grpAllP parameter data s Ms' (fun P'' e'' =>
        virtualOnce Finset.univ w (fun d' => freshAvg Finset.univ fun v => F_r ((p, v) :: P'') d') n I e'') P' e := by
    intro P' e
    have hcons : ∀ v, Xr ((p, v) :: P') e =
        grpAllP parameter data s Ms' (fun P'' e'' => virtualOnce Finset.univ w (F_r ((p, v) :: P'')) n I e'') P' e :=
      fun v => grpAllP_cons_of_not_mem s p v (virtualOnce_monoP hw hFr n I) Ms' hnot P' e
    simp_rw [hcons]
    rw [← grpAllP_freshAvg s Finset.univ _ Ms' P' e]
    refine grpAllP_congr s Ms' (fun P'' e'' => ?_) P' e
    exact (virtualOnce_freshAvg Finset.univ_nonempty Finset.univ (fun v d' => F_r ((p, v) :: P'') d') n I e'').symm
  have h1 : ∀ P' e, Xr P' e ≤ Xn P' e := fun P' e =>
    grpAllP_le_of_le s (fun P'' e'' => virtualOnce_mono_base (fun d' => hH1 P'' d') n I e'') Ms' P' e
  have h2 : ∀ P' e, landing * (freshAvg Finset.univ fun v => Xr ((p, v) :: P') e) + (1 - landing) * Xr P' e ≤
      Xn P' e := fun P' e => by
    rw [havg P' e, ← grpAllP_const_mul, ← grpAllP_const_mul, ← grpAllP_add]
    refine grpAllP_le_of_le s (fun P'' e'' => ?_) Ms' P' e
    rw [← virtualOnce_const_mul, ← virtualOnce_const_mul, ← virtualOnce_add Finset.univ_nonempty]
    exact virtualOnce_mono_base (fun d' => hH2 P'' d') n I e''
  have h3 : ∀ P' e, landing * ((freshAvg Finset.univ fun v => Xr ((p, v) :: P') e) - Xr P' e) ≤ Xerr e := fun P' e => by
    have hle_sum : landing * freshAvg Finset.univ (fun v => Xr ((p, v) :: P') e) ≤
        landing * Xr P' e + Xerr e := by
      rw [havg P' e, ← grpAllP_const_mul]
      dsimp only [Xr, Xerr]
      rw [← grpAllP_of_indep s (virtualOnce Finset.univ w herr n I) Ms' P' e,
        ← grpAllP_const_mul, ← grpAllP_add]
      refine grpAllP_le_of_le s (fun P'' e'' => ?_) Ms' P' e
      rw [← virtualOnce_const_mul, ← virtualOnce_const_mul, ← virtualOnce_add Finset.univ_nonempty]
      refine virtualOnce_mono_base (fun d' => ?_) n I e''
      have h3' := hH3 P'' d'
      have hge : F_r P'' d' ≤ freshAvg Finset.univ (fun v => F_r ((p, v) :: P'') d') := by
        calc F_r P'' d' = freshAvg Finset.univ (fun _ : View => F_r P'' d') :=
              (freshAvg_const _ Finset.univ_nonempty _).symm
          _ ≤ _ := freshAvg_mono _ fun v _ => hFr.monoP (fun x hx => List.mem_cons_of_mem _ hx) d'
      calc landing * freshAvg Finset.univ (fun v => F_r ((p, v) :: P'') d')
          = landing * (F_r P'' d' + (freshAvg Finset.univ (fun v => F_r ((p, v) :: P'') d') - F_r P'' d')) := by
              rw [add_tsub_cancel_of_le hge]
        _ = landing * F_r P'' d' + landing * (freshAvg Finset.univ (fun v => F_r ((p, v) :: P'') d') - F_r P'' d') :=
              mul_add _ _ _
        _ ≤ landing * F_r P'' d' + herr d' := add_le_add le_rfl h3'
    have hmul_sub : landing * ((freshAvg Finset.univ fun v => Xr ((p, v) :: P') e) - Xr P' e) =
        landing * freshAvg Finset.univ (fun v => Xr ((p, v) :: P') e) - landing * Xr P' e :=
      ENNReal.mul_sub fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top ForsPrice.landing_le_one
    rw [hmul_sub]
    exact tsub_le_iff_left.2 hle_sum
  have hprobe := probe_step_P s p hp0 hpP hXr_mono Xerr h1 h2 h3 w hw hrate d
  refine hprobe.trans (le_of_eq ?_)
  rw [grpP_add, grpP_add, grpP_const_mul, grpP_const_mul, grpP_const_mul]
  have hR1 : grpP parameter data s p.1 Xn P d =
      grpAllP parameter data s Ms (fun P' e => virtualOnce Finset.univ w (F_next P') n I e) P d := by
    rw [grpAllP_perm s (virtualOnce_monoP hw hFn n I) hperm P d]; rfl
  have hXv : ∀ (v : View) (P' : List PV) (e : Multiset View),
      grpAllP parameter data s Ms' (fun P'' e'' => virtualOnce Finset.univ w (F_next P'') n (v :: I) e'') P' e =
      w * Xn P' (e + {v}) + (1 - w) * Xn P' e := fun v P' e => by
    have hcoin : ∀ P'' e'', virtualOnce Finset.univ w (F_next P'') n (v :: I) e'' =
        w * virtualOnce Finset.univ w (F_next P'') n I (e'' + {v}) +
        (1 - w) * virtualOnce Finset.univ w (F_next P'') n I e'' := fun _ _ => rfl
    rw [grpAllP_congr s Ms' hcoin, grpAllP_add, grpAllP_const_mul, grpAllP_const_mul, grpAllP_shift]
  have hR2 : grpP parameter data s p.1
        (fun P' e => freshAvg Finset.univ fun v => w * Xn P' (e + {v}) + (1 - w) * Xn P' e) P d =
      freshAvg Finset.univ fun v => grpAllP parameter data s Ms
        (fun P' e => virtualOnce Finset.univ w (F_next P') n (v :: I) e) P d := by
    have h1' := grpAllP_freshAvg (parameter := parameter) (data := data) s Finset.univ
      (fun v P' e => w * Xn P' (e + {v}) + (1 - w) * Xn P' e) [p.1] P d
    simp only [grpAllP] at h1'
    rw [h1']
    refine congrArg (freshAvg Finset.univ) (funext fun v => ?_)
    rw [grpAllP_perm s (virtualOnce_monoP hw hFn n (v :: I)) hperm P d]
    simp only [grpAllP]
    exact grpP_congr s p.1 (fun P' e => (hXv v P' e).symm) P d
  have hR3 : grpP parameter data s p.1 (fun _ e => Xerr e) P d =
      grpAllP parameter data s Ms (fun _ e => virtualOnce Finset.univ w herr n I e) P d := by
    rw [grpP_of_indep]
    change grpAll parameter data s (fun _ => False) (p.1 :: Ms') (virtualOnce Finset.univ w herr n I) d = _
    rw [← grpAll_perm s (fun _ => False) _ hperm d]
    exact (grpAllP_of_indep s _ Ms P d).symm
  rw [hR1, hR2, hR3]

/-- New-pair step for `termP`: works whether `p.1` is live (`MsgLive L p.1`, using `grpAllP_probe`)
or already signed (`¬MsgLive L p.1`, with zero `herr` loss!). -/
theorem termP_newPair (hw : w ≤ 1) {s : State} {Ms : List Message} (hM : MInv parameter data s Ms)
    (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none)
    {P : List PV} (hpP : ∀ x ∈ P, x.1 ≠ p)
    {F_r F_next : List PV → Multiset View → ℝ≥0∞} (hFr : MonoP F_r) (hFn : MonoP F_next)
    (herr : Multiset View → ℝ≥0∞)
    (hH1 : ∀ P' e, F_r P' e ≤ F_next P' e)
    (hH2 : ∀ P' e, landing * (freshAvg Finset.univ fun v => F_r ((p, v) :: P') e) + (1 - landing) * F_r P' e ≤ F_next P' e)
    (hH3 : ∀ P' e, landing * ((freshAvg Finset.univ fun v => F_r ((p, v) :: P') e) - F_r P' e) ≤ herr e)
    (L : QueryLog SigningSpec) (hrate : MsgLive L p.1 → Rate parameter data w s p.1)
    (d : Multiset View) (n k : ℕ) :
    pairE (fun u => termP parameter data w (withPair parameter data s p u) (addMsg Ms p.1) L F_r
        (addPairPV P p u) d n k) ≤
      termP parameter data w s Ms L F_next P d n (k + 1) +
        landing * w * termO parameter data w s Ms L (fun _ => False) herr d n k := by
  rw [← termP_addMsg hM L p.1 F_next P d n (k + 1), ← termO_addMsg hM L (fun _ => False) p.1 herr d n k]
  set Ms' := addMsg Ms p.1 with hMs'
  have hnd : (live L Ms').Nodup := live_nodup L (addMsg_nodup hM.nodup _)
  by_cases hlive : MsgLive L p.1
  · have hmem : p.1 ∈ live L Ms' := mem_live.2 ⟨mem_addMsg_self _ _, hlive⟩
    unfold termP termO pairE
    rw [creations_tsum, ← creations_one, ← creations_const_mul, ← creations_add]
    refine creations_mono (fun I => ?_) k []
    unfold termBaseP termBase
    have hpr := grpAllP_probe hw s p hp0 hpP hFr hFn herr hH1 hH2 hH3 (live L Ms') hnd hmem (hrate hlive) n I d
    rwa [grpAllP_of_indep s _ (live L Ms') P d] at hpr
  · have hnot : p.1 ∉ live L Ms' := fun h => hlive (mem_live.1 h).2
    have hsame : ∀ u, termP parameter data w (withPair parameter data s p u) Ms' L F_r (addPairPV P p u) d n k =
        if Landed (blockIndex (u firstCall)) then
          termP parameter data w s Ms' L F_r ((p, viewOf u) :: P) d n k
        else
          termP parameter data w s Ms' L F_r P d n k := fun u => by
      unfold termP termBaseP addPairPV
      split_ifs <;> (congr 1; funext I; exact grpAllP_withPair_other s p u _ (live L Ms') hnot _ d)
    simp_rw [hsame]
    rw [pairE_landed (fun v => termP parameter data w s Ms' L F_r ((p, v) :: P) d n k)]
    refine le_trans ?_ (le_self_add.trans (add_le_add (termP_mono_k hw hFn s Ms' L P d n (Nat.le_succ k)) le_rfl))
    unfold termP termBaseP
    rw [← creations_freshAvg, ← creations_const_mul, ← creations_const_mul, ← creations_add]
    refine creations_mono (fun I => ?_) k []
    have hcons : ∀ v, grpAllP parameter data s (live L Ms')
        (fun P' e => virtualOnce Finset.univ w (F_r P') n I e) ((p, v) :: P) d =
        grpAllP parameter data s (live L Ms')
          (fun P' e => virtualOnce Finset.univ w (F_r ((p, v) :: P')) n I e) P d :=
      fun v => grpAllP_cons_of_not_mem s p v (virtualOnce_monoP hw hFr n I) (live L Ms') hnot P d
    simp_rw [hcons]
    rw [← grpAllP_freshAvg s Finset.univ _ (live L Ms') P d, ← grpAllP_const_mul, ← grpAllP_const_mul, ← grpAllP_add]
    refine grpAllP_le_of_le s (fun P' e => ?_) (live L Ms') P d
    rw [← virtualOnce_freshAvg Finset.univ_nonempty, ← virtualOnce_const_mul, ← virtualOnce_const_mul,
      ← virtualOnce_add Finset.univ_nonempty]
    exact virtualOnce_mono_base (fun d' => hH2 P' d') n I e

end TermPNewPair

/-! ### Generalized weighted scan bound for arbitrary weight `W : State → ℝ≥0∞` -/

section WeightedScanGen

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (message : Message)
  (W : State → ℝ≥0∞)

theorem storeAll_W (hW_store : ∀ (s : State) (ρ : Randomness) (call : DigestCall) (u : HashOutput),
    W (s.store (GraphView.pblk parameter data message ρ call) u) = W s)
    (ρ : Randomness) :
    ∀ {n : ℕ} (x : Fin n → DigestCall) (u : Fin n → HashOutput) (state : State),
      W (storeAll (fun i => GraphView.pblk parameter data message ρ (x i)) u state) = W state
  | 0, _, _, _ => rfl
  | _ + 1, x, u, state => by
      rw [storeAll_succ]
      change W (storeAll (fun i => GraphView.pblk parameter data message ρ (Fin.tail x i)) (Fin.tail u) _) = W state
      rw [storeAll_W hW_store ρ (Fin.tail x) (Fin.tail u), hW_store]

theorem interp_presample_fresh_W (x : HashInput) (hk : tg.kind x = .none)
    (hWx : ∀ (s : State) (u : HashOutput), W (s.store x u) = W s)
    {α : Type} (computation : OracleComp CostSpec α) (budget : ℕ) (state : State)
    (hx : state.cache x = none) (V : Run HashInput Coordinate α × State → ℝ≥0∞)
    (hV : ∀ out (y : HashInput) (v : HashOutput), out.2.cache y = none → V out ≤ V (out.1, out.2.store y v)) :
    ∑' out, Pr{let z ← interp tg initial model computation budget state}[z = out] * (W out.2 * V out) ≤
      (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * ∑ v, ∑' out,
        Pr{let z ← interp tg initial model computation budget (state.store x v)}[z = out] * (W out.2 * V out) := by
  refine le_trans (interp_presample_le tg initial model x hk computation budget state
    (fun out => W out.2 * V out) fun out s hs => ?_) ?_
  · cases hc : out.2.cache x with
    | some w =>
        rw [presample_cached x out.2 w hc, support_pure, Set.mem_singleton_iff] at hs
        rw [hs]
    | none =>
        rw [presample_fresh x out.2 hc, support_map] at hs
        obtain ⟨v, _, rfl⟩ := hs
        simp only [hWx out.2 v]
        exact mul_le_mul_right (hV out x v hc) _
  · rw [presample_fresh x state hx, OracleComp.tsum_prEvent_map_mul, tsum_uniform_eq]

theorem interp_presampleAll_W {α : Type} (computation : OracleComp CostSpec α) (budget : ℕ)
    (V : Run HashInput Coordinate α × State → ℝ≥0∞)
    (hV : ∀ out (y : HashInput) (v : HashOutput), out.2.cache y = none → V out ≤ V (out.1, out.2.store y v)) :
    ∀ {n : ℕ} (x : Fin n → HashInput), Function.Injective x → (∀ i, tg.kind (x i) = .none) →
      (∀ i (s : State) (u : HashOutput), W (s.store (x i) u) = W s) →
      ∀ state : State, (∀ i, state.cache (x i) = none) →
        ∑' out, Pr{let z ← interp tg initial model computation budget state}[z = out] * (W out.2 * V out) ≤
          ((Fintype.card HashOutput : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → HashOutput,
            ∑' out, Pr{let z ← interp tg initial model computation budget (storeAll x u state)}[z = out] * (W out.2 * V out)
  | 0, x, _, _, _, state, _ => by
      simp only [pow_zero, inv_one, one_mul]
      rw [Fintype.sum_unique]; rfl
  | n + 1, x, hx, hk, hWx, state, hfresh => by
      have hxt : Function.Injective (Fin.tail x) := fun a b e => Fin.succ_injective _ (hx e)
      refine le_trans (interp_presample_fresh_W tg initial model W (x 0) (hk 0) (hWx 0) computation budget state
        (hfresh 0) V hV) ?_
      have hrest : ∀ v, ∑' out, Pr{let z ← interp tg initial model computation budget (state.store (x 0) v)}[z = out] *
          (W out.2 * V out) ≤
          ((Fintype.card HashOutput : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → HashOutput, ∑' out,
            Pr{let z ← interp tg initial model computation budget (storeAll (Fin.tail x) w (state.store (x 0) v))}[z = out] *
              (W out.2 * V out) := fun v =>
        interp_presampleAll_W computation budget V hV (Fin.tail x) hxt (fun i => hk i.succ) (fun i => hWx i.succ) _ fun i => by
          show (state.store (x 0) v).cache (x i.succ) = none
          rw [store_cache_ne state (x 0) _ (fun e => Fin.succ_ne_zero i (hx e))]
          exact hfresh i.succ
      calc (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * ∑ v, ∑' out,
              Pr{let z ← interp tg initial model computation budget (state.store (x 0) v)}[z = out] * (W out.2 * V out)
          ≤ (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card HashOutput : ℝ≥0∞) ^ n)⁻¹ *
              ∑ w : Fin n → HashOutput, ∑' out, Pr{let z ← (interp tg initial model computation budget
                (storeAll (Fin.tail x) w (state.store (x 0) v)))}[z = out] * (W out.2 * V out)) := by
              gcongr with v; exact hrest v
        _ = ((Fintype.card HashOutput : ℝ≥0∞) ^ (n + 1))⁻¹ * ∑ v, ∑ w : Fin n → HashOutput,
              ∑' out, Pr{let z ← interp tg initial model computation budget (storeAll x (Fin.cons v w) state)}[z = out] *
                (W out.2 * V out) := by
              rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
                (Or.inl (ENNReal.natCast_ne_top _))]
              rfl
        _ = _ := by
              refine congrArg (((Fintype.card HashOutput : ℝ≥0∞) ^ (n + 1))⁻¹ * ·) ?_
              rw [← Fintype.sum_prod_type']
              exact Fintype.sum_equiv (Fin.consEquiv fun _ => HashOutput) _ _ fun _ => rfl

theorem interp_presample_new_W {α : Type} {n : ℕ} (x : Fin n → HashInput) (hx : Function.Injective x)
    (hk : ∀ i, tg.kind (x i) = .none) (hWx : ∀ i (s : State) (u : HashOutput), W (s.store (x i) u) = W s)
    (c : Fin n) (next : HashOutput → OracleComp CostSpec α) (budget : ℕ) (state : State)
    (hfresh : ∀ i, state.cache (x i) = none) (V : Run HashInput Coordinate α × State → ℝ≥0∞)
    (hV : ∀ out (y : HashInput) (v : HashOutput), out.2.cache y = none → V out ≤ V (out.1, out.2.store y v)) :
    ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
        ∑' out, Pr{let z ← interp tg initial model (next v) budget (state.store (x c) v)}[z = out] * (W out.2 * V out) ≤
      ((Fintype.card HashOutput : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → HashOutput,
        ∑' out, Pr{let z ← interp tg initial model (next (u c)) budget (storeAll x u state)}[z = out] * (W out.2 * V out) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  set σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 c with hσ
  set x' : Fin (m + 1) → HashInput := x ∘ σ with hx'
  have hx'inj : Function.Injective x' := hx.comp σ.injective
  have hx'0 : x' 0 = x c := by simp [hx', hσ]
  have hxt : Function.Injective (Fin.tail x') := fun a b e => Fin.succ_injective _ (hx'inj e)
  have hrest : ∀ v, ∑' out, Pr{let z ← interp tg initial model (next v) budget (state.store (x c) v)}[z = out] *
      (W out.2 * V out) ≤
      ((Fintype.card HashOutput : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → HashOutput, ∑' out,
        Pr{let z ← interp tg initial model (next v) budget (storeAll x' (Fin.cons v w) state)}[z = out] *
          (W out.2 * V out) := fun v => by
    rw [← hx'0]
    exact interp_presampleAll_W tg initial model W (next v) budget V hV (Fin.tail x') hxt
      (fun i => hk _) (fun i => hWx _) _ fun i => by
        show (state.store (x' 0) v).cache (x' i.succ) = none
        rw [store_cache_ne state (x' 0) _ (fun e => Fin.succ_ne_zero i (hx'inj e))]
        exact hfresh _
  rw [tsum_uniform_eq]
  calc (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * ∑ v, ∑' out,
          Pr{let z ← interp tg initial model (next v) budget (state.store (x c) v)}[z = out] * (W out.2 * V out)
      ≤ (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card HashOutput : ℝ≥0∞) ^ m)⁻¹ *
          ∑ w : Fin m → HashOutput, ∑' out, Pr{let z ← (interp tg initial model (next v) budget
            (storeAll x' (Fin.cons v w) state))}[z = out] * (W out.2 * V out)) := by
          gcongr with v; exact hrest v
    _ = ((Fintype.card HashOutput : ℝ≥0∞) ^ (m + 1))⁻¹ * ∑ u' : Fin (m + 1) → HashOutput,
          ∑' out, Pr{let z ← interp tg initial model (next (u' 0)) budget (storeAll x' u' state)}[z = out] *
            (W out.2 * V out) := by
          rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
            (Or.inl (ENNReal.natCast_ne_top _))]
          refine congrArg _ ?_
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (Fin.consEquiv fun _ => HashOutput) _ _ fun _ => rfl
    _ = _ := by
          refine congrArg (((Fintype.card HashOutput : ℝ≥0∞) ^ (m + 1))⁻¹ * ·) ?_
          refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl HashOutput)) _ _ fun u' => ?_
          have hu : (σ.arrowCongr (Equiv.refl HashOutput)) u' ∘ σ = u' := by
            funext i; simp [Equiv.arrowCongr_apply, hσ, Equiv.swap_apply_self]
          conv_lhs => rw [← hu]
          rw [storeAll_perm x hx _ σ state]
          congr 3

theorem trial_bound_W_base
    (hparse : ∀ ρ call, model.Plain (GraphView.pblk parameter data message ρ call))
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data message ρ call) = .none)
    (hW_store : ∀ (s : State) (ρ : Randomness) (call : DigestCall) (u : HashOutput),
      W (s.store (GraphView.pblk parameter data message ρ call) u) = W s)
    (hW_fin : ∀ (ρ : Randomness) (b : ℕ) (s : State), Prepared initial s →
      ∑' out, Pr{let z ← interp tg initial model (finishCostSource parameter data message ρ) b s}[z = out] * W out.2 ≤
        W s)
    (reference : State) (ρ : Randomness)
    (gf : View → ℝ≥0∞) (gp : Randomness → View → ℝ≥0∞)
    (V : Option (Option Signature) → State → ℝ≥0∞)
    (hVabort : ∀ s', V none s' = 0)
    (hVstore : ∀ r (s' : State) (y : HashInput) (v : HashOutput), s'.cache y = none → V r s' ≤ V r (s'.store y v))
    (hVfin : ∀ (s' : State) (u : DigestCall → HashOutput) (b : ℕ),
      Prepared initial s' → Landed (blockIndex (u firstCall)) →
      (reference.cache (blk parameter data message ρ) = none ∨
        reference.cache (blk parameter data message ρ) = some (u firstCall)) →
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (GraphView.pblk parameter data message ρ call) = some (u call)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        V out.1.1 out.2 ≤ (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
          (pairWeight parameter data message reference gf gp ρ) else 0))
    (bound : ℝ≥0∞) (state : State) (hprep : Prepared initial state)
    (hrel : Related parameter data message reference state)
    (hinv : PairInv parameter data message state)
    (hpair : ∀ call, state.cache (GraphView.pblk parameter data message ρ call) =
      reference.cache (GraphView.pblk parameter data message ρ call))
    (cont : OracleComp CostSpec (Option Signature))
    (hih : ∀ s', Prepared initial s' → Related parameter data message reference s' → PairInv parameter data message s' →
      (∀ x, (∀ call, x ≠ GraphView.pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
        ∑' out, Pr{let z ← interp tg initial model cont b s'}[z = out] * (W out.2 * V out.1.1 out.2) ≤
          W s' * bound)
    (budget : ℕ) :
    ∑' out, Pr{let z ← (interp tg initial model
        (liftM (CostSpec.query (.inl (.inr (.inl (blk parameter data message ρ))))) >>= fun first =>
          if Landed (blockIndex first) then finishCostSource parameter data message ρ
          else cont) budget state)}[z = out] * (W out.2 * V out.1.1 out.2) ≤
      W state * (state.cache (blk parameter data message ρ)).elim
        (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
          (if Landed (blockIndex (u firstCall)) then gf (viewOf u) else bound))
        (fun u0 => if Landed (blockIndex u0) then poolValue parameter data message reference gp ρ
          else bound) := by
  have hfinish : ∀ (s' : State) (u : DigestCall → HashOutput) (b : ℕ),
      Prepared initial s' → Landed (blockIndex (u firstCall)) →
      (reference.cache (blk parameter data message ρ) = none ∨
        reference.cache (blk parameter data message ρ) = some (u firstCall)) →
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (GraphView.pblk parameter data message ρ call) = some (u call)) →
      ∑' out, Pr{let z ← interp tg initial model (finishCostSource parameter data message ρ) b s'}[z = out] *
          (W out.2 * V out.1.1 out.2) ≤
        W s' * pairWeight parameter data message reference gf gp ρ u := by
    intro s' u b hprep' hl' href' hrel' hs'
    calc _ ≤ ∑' out, Pr{let z ← interp tg initial model (finishCostSource parameter data message ρ) b s'}[z = out] *
              (W out.2 * pairWeight parameter data message reference gf gp ρ u) := by
            refine tsum_le_tsum fun out => ?_
            by_cases hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s')
            · refine mul_le_mul_right (mul_le_mul_right ?_ _) _
              have hpc : pcache parameter data message out.2 ρ = some u :=
                allSome_of_eq _ _ fun call =>
                  (interp_extends tg initial model _ b s' out hout).1 _ _ (hs' call)
              refine (hVfin s' u b hprep' hl' href' hrel' hs' out hout).trans ?_
              rw [hpc]; split_ifs <;> simp
            · rw [prEvent_eq_zero_of_not_mem_support _ hout, zero_mul, zero_mul]
      _ = (∑' out, Pr{let z ← interp tg initial model (finishCostSource parameter data message ρ) b s'}[z = out] *
            W out.2) * pairWeight parameter data message reference gf gp ρ u := by
            rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
      _ ≤ _ := mul_le_mul_left (hW_fin ρ b s' hprep') _
  rw [interp_ordinary]
  split_ifs with h1
  · rw [ordinaryStep_plain _ _ _ _ (hparse ρ firstCall)]
    rw [OracleComp.tsum_prEvent_bind_mul]
    simp only [OracleComp.tsum_prEvent_map_mul]
    cases hc : state.cache (blk parameter data message ρ) with
    | some u0 =>
        rw [readOutside_cached _ state u0 hc, OracleComp.tsum_prEvent_pure_mul]
        simp only [Option.elim]
        by_cases hl : Landed (blockIndex u0)
        · rw [ite_eq_left hl, ite_eq_left hl]
          obtain ⟨u, hu, hucall⟩ := pcache_of_isSome parameter data message state ρ ((hinv ρ).2 u0 hc hl)
          have hu0 : u firstCall = u0 := Option.some_inj.1 ((hucall firstCall).symm.trans hc)
          have href : reference.cache (blk parameter data message ρ) = some u0 := by rw [← hpair firstCall]; exact hc
          have hpcsame : pcache parameter data message reference ρ = pcache parameter data message state ρ := by
            unfold pcache; exact congrArg _ (funext fun call => (hpair call).symm)
          have hpv : poolValue parameter data message reference gp ρ = gp ρ (viewOf u) := by
            unfold poolValue; rw [hpcsame.trans hu]; simp only [Option.elim, hu0]; rw [ite_eq_left hl]
          have hpw : pairWeight parameter data message reference gf gp ρ u = gp ρ (viewOf u) := by
            unfold pairWeight; rw [ite_eq_right (by rw [href]; simp)]
          rw [hpv, ← hpw]
          exact hfinish state u _ hprep (hu0.symm ▸ hl) (Or.inr (hu0.symm ▸ href)) (fun ρ' _ => hrel ρ') hucall
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact hih state hprep hrel hinv (fun _ _ => rfl) _
    | none =>
        have hfresh : ∀ call, state.cache (GraphView.pblk parameter data message ρ call) = none := (hinv ρ).1 hc
        have href : reference.cache (blk parameter data message ρ) = none := by rw [← hpair firstCall]; exact hc
        rw [readOutside_fresh _ state hc, OracleComp.tsum_prEvent_map_mul]
        simp only [Option.elim]
        refine le_trans (interp_presample_new_W tg initial model W (GraphView.pblk parameter data message ρ)
          (GraphView.pblk_injective parameter data message ρ) (hkind ρ) (fun call s u => hW_store s ρ call u) firstCall
          (fun first => if Landed (blockIndex first) then finishCostSource parameter data message ρ else cont)
          (budget - 1) state hfresh (fun out => V out.1.1 out.2) (fun out y v hy => hVstore out.1.1 out.2 y v hy)) ?_
        have hcard : (Fintype.card (DigestCall → HashOutput) : ℝ≥0∞) =
            (Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        have hrhs : W state *
            (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
              (if Landed (blockIndex (u firstCall)) then gf (viewOf u) else bound)) =
            ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ *
              ∑ u : DigestCall → HashOutput, W state *
                (if Landed (blockIndex (u firstCall)) then gf (viewOf u) else bound) := by
          rw [tsum_uniform_eq, hcard, mul_left_comm, Finset.mul_sum]
        rw [hrhs]
        refine mul_le_mul_right (Finset.sum_le_sum fun u _ => ?_) _
        have hW_all : W (storeAll (GraphView.pblk parameter data message ρ) u state) = W state :=
          storeAll_W parameter data message W hW_store ρ id u state
        have hprep_all : Prepared initial (storeAll (GraphView.pblk parameter data message ρ) u state) := by
          intro x v hx
          have hne : ∀ call, x ≠ GraphView.pblk parameter data message ρ call := fun call heq => by
            have := hprep x v hx
            rw [heq, hfresh call] at this; cases this
          rw [storeAll_cache_other _ _ _ _ fun call => Ne.symm (hne call)]
          exact hprep x v hx
        rw [← hW_all]
        by_cases hl : Landed (blockIndex (u firstCall))
        · rw [ite_eq_left hl, ite_eq_left hl]
          have hall : ∀ call, (storeAll (GraphView.pblk parameter data message ρ) u state).cache
              (GraphView.pblk parameter data message ρ call) = some (u call) :=
            fun call => storeAll_cache_self _ (GraphView.pblk_injective parameter data message ρ) u state call
          have hpw : pairWeight parameter data message reference gf gp ρ u = gf (viewOf u) := by
            unfold pairWeight; rw [ite_eq_left href, ite_eq_left hl]
          rw [← hpw]
          exact hfinish _ u _ hprep_all hl (Or.inl href) (relatedOff_storeAll parameter data message reference state hrel ρ u) hall
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact hih _ hprep_all (related_storeAll parameter data message reference state hrel ρ hc u hl)
            (pairInv_storeAll parameter data message state hinv ρ u hl)
            (fun x hx => storeAll_cache_other _ _ _ _ fun call => Ne.symm (hx call)) _
  · rw [OracleComp.tsum_prEvent_pure_mul, hVabort, mul_zero]; exact zero_le

/-- Generalized weighted scan bound with arbitrary timeout payoff `base : ℝ≥0∞` (no subtraction needed!)
and arbitrary weight function `W : State → ℝ≥0∞`. -/
theorem loop_bound_W_base
    (hparse : ∀ ρ call, model.Plain (GraphView.pblk parameter data message ρ call))
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data message ρ call) = .none)
    (hW_store : ∀ (s : State) (ρ : Randomness) (call : DigestCall) (u : HashOutput),
      W (s.store (GraphView.pblk parameter data message ρ call) u) = W s)
    (hW_fin : ∀ (ρ : Randomness) (b : ℕ) (s : State), Prepared initial s →
      ∑' out, Pr{let z ← interp tg initial model (finishCostSource parameter data message ρ) b s}[z = out] * W out.2 ≤
        W s)
    (reference : State)
    (gf : View → ℝ≥0∞) (gp : Randomness → View → ℝ≥0∞) (base : ℝ≥0∞)
    (V : Option (Option Signature) → State → ℝ≥0∞)
    (hVabort : ∀ s', V none s' = 0)
    (hVstore : ∀ r (s' : State) (y : HashInput) (v : HashOutput), s'.cache y = none → V r s' ≤ V r (s'.store y v))
    (hVnone : ∀ s' : State, Related parameter data message reference s' → V (some none) s' ≤ base)
    (hVfin : ∀ (ρ : Randomness) (s' : State) (u : DigestCall → HashOutput) (b : ℕ),
      Prepared initial s' → Landed (blockIndex (u firstCall)) →
      (reference.cache (blk parameter data message ρ) = none ∨
        reference.cache (blk parameter data message ρ) = some (u firstCall)) →
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (GraphView.pblk parameter data message ρ call) = some (u call)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        V out.1.1 out.2 ≤ (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
          (pairWeight parameter data message reference gf gp ρ) else 0)) :
    ∀ attempts, attempts ≤ 2 ^ digestBits → ∀ budget state ρ, Prepared initial state →
      Related parameter data message reference state →
      PairInv parameter data message state →
      (∀ i, i < attempts → ∀ call,
        state.cache (GraphView.pblk parameter data message ((nextRand ^ i) ρ) call) =
        reference.cache (GraphView.pblk parameter data message ((nextRand ^ i) ρ) call)) →
      ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data message attempts ρ) budget state}[x = out] *
          (W out.2 * V out.1.1 out.2) ≤
        W state * walk nextRand ForsPrice.landing (stOf parameter data message reference)
          (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) base attempts ρ := by
  intro attempts
  induction attempts with
  | zero =>
      intro _ budget state ρ _ hrel _ _
      change ∑' out, Pr{let x ← interp tg initial model (pure none) budget state}[x = out] *
        (W out.2 * V out.1.1 out.2) ≤ _
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
      exact mul_le_mul_right (hVnone state hrel) _
  | succ attempts ih =>
      intro hA budget state ρ hprep hrel hinv hahead
      rw [signCostSourceLoop_succ]
      have hnext : ∀ s', Prepared initial s' → Related parameter data message reference s' → PairInv parameter data message s' →
          (∀ x, (∀ call, x ≠ GraphView.pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
          ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data message attempts (nextRand ρ)) b s'}[x = out] *
            (W out.2 * V out.1.1 out.2) ≤
          W s' * walk nextRand ForsPrice.landing (stOf parameter data message reference)
            (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) base attempts
            (nextRand ρ) := by
        intro s' hprep' hrel' hinv' hsame b
        refine ih (Nat.le_of_succ_le hA) b s' (nextRand ρ) hprep' hrel' hinv' fun i hi call => ?_
        have hpow : (nextRand ^ i) (nextRand ρ) = (nextRand ^ (i + 1)) ρ := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        rw [hpow, hsame _ fun call' => GraphView.pblk_ne_of_ne parameter data message
          (nextRand_pow_ne ρ (i + 1) (Nat.succ_pos i) (by omega)) call call']
        exact hahead (i + 1) (Nat.succ_lt_succ hi) call
      refine le_trans (trial_bound_W_base tg initial model parameter data message W hparse hkind hW_store hW_fin
        reference ρ gf gp V hVabort hVstore (hVfin ρ) _ state hprep hrel hinv (hahead 0 (Nat.succ_pos attempts)) _ hnext budget)
        (mul_le_mul_right ?_ _)
      have h0 : state.cache (blk parameter data message ρ) = reference.cache (blk parameter data message ρ) :=
        hahead 0 (Nat.succ_pos attempts) firstCall
      rw [h0]
      cases hc : reference.cache (blk parameter data message ρ) with
      | none =>
          have hst : stOf parameter data message reference ρ = .fresh := by simp [stOf, hc]
          rw [walk_succ_fresh _ _ _ _ hst]
          simp only [Option.elim]
          exact trials_sum_le gf _
      | some u0 =>
          simp only [Option.elim]
          by_cases hl : Landed (blockIndex u0)
          · have hst : stOf parameter data message reference ρ = .hit := by simp [stOf, hc, hl]
            rw [walk_succ_hit _ _ _ _ hst, ite_eq_left hl]
          · have hst : stOf parameter data message reference ρ = .miss := by simp [stOf, hc, hl]
            rw [walk_succ_miss _ _ _ _ hst, ite_eq_right hl]

/-- Direct upper bound for `signCostSource` into `grpP` with `+1` fresh slot plus `failMass Fail`,
for ANY weight `W` and ANY monotone `H : List PV → Multiset View → ℝ≥0∞` (no subtraction!). -/
theorem sign_grpP_expect_W
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (hparse : ∀ ρ call, model.Plain (GraphView.pblk parameter data message ρ call))
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data message ρ call) = .none)
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data message ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hW_store : ∀ (s : State) (ρ : Randomness) (call : DigestCall) (u : HashOutput),
      W (s.store (GraphView.pblk parameter data message ρ call) u) = W s)
    (hW_fin : ∀ (ρ : Randomness) (b : ℕ) (s : State), Prepared initial s →
      ∑' out, Pr{let z ← interp tg initial model (finishCostSource parameter data message ρ) b s}[z = out] * W out.2 ≤
        W s)
    {H : List PV → Multiset View → ℝ≥0∞} (hH : MonoP H)
    (s : State) (hprep : Prepared initial s) (hinv : PairInv parameter data message s)
    (P : List PV) (d : Multiset View)
    (hnoFail : ∀ ρ, LandedIn parameter data s (message, ρ) → (pview parameter data s (message, ρ)).1 ∉ Fail)
    (budget : ℕ) :
    let gf : View → ℝ≥0∞ := fun v => if v.1 ∈ Fail then 1 else H P (d + {v})
    let gp : Randomness → View → ℝ≥0∞ := fun ρ v => H (erasePair P (message, ρ)) (d + {v})
    let base : ℝ≥0∞ := H P d
    let V : Option (Option Signature) → State → ℝ≥0∞ := fun r s' =>
      match r with
      | none => 0
      | some none =>
          if ∃ ρ, (pcache parameter data message s' ρ).elim False
              (fun u => Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail)
          then 1 else base
      | some (some sig) =>
          freshNewWeight parameter data message s gf ((some (some sig), [], [], []), s') +
            outWeight parameter data message s 0 gp ((some (some sig), [], [], []), s')
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data message) budget s}[x = out] *
        (W out.2 * V out.1.1 out.2) ≤
      W s * (grpP parameter data s message (fun P' e => freshAvg Finset.univ fun v => H P' (e + {v})) P d +
        failMass Fail) := by
  intro gf gp base V
  have hbase_le1 : base ≤ 1 := hH.le_one P d
  have hVstore : ∀ r (s' : State) (y : HashInput) (v : HashOutput), s'.cache y = none → V r s' ≤ V r (s'.store y v) := by
    intro r s' y v hy
    rcases r with _ | (_ | sig)
    · exact le_rfl
    · simp only [V]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        obtain ⟨ρ, hρ⟩ := h1
        cases hpc : pcache parameter data message s' ρ with
        | none => rw [hpc] at hρ; exact False.elim hρ
        | some u =>
            rw [hpc] at hρ
            refine ⟨ρ, ?_⟩
            rw [pcache_store parameter data message hy ρ hpc]
            exact hρ
      · exact hbase_le1
      · exact le_rfl
    · exact comb_store parameter data message s gf gp (some (some sig)) s' y v hy
  have hVnone : ∀ s' : State, Related parameter data message s s' → V (some none) s' ≤ base := by
    intro s' hrel
    simp only [V]
    split_ifs with h1
    · exfalso
      obtain ⟨ρ, hρ⟩ := h1
      cases hpc : pcache parameter data message s' ρ with
      | none => rw [hpc] at hρ; exact False.elim hρ
      | some u =>
          rw [hpc] at hρ
          have hfirst := pcache_some parameter data message hpc firstCall
          rcases hrel ρ with hsame | ⟨_, u0, hu', hnl⟩
          · have hs0 : s.cache (blk parameter data message ρ) = some (u firstCall) := hsame.symm.trans hfirst
            have hli : LandedIn parameter data s (message, ρ) := ⟨u firstCall, hs0, hρ.1⟩
            obtain ⟨us, hus, hus_call⟩ := pcache_of_isSome parameter data message s ρ ((hinv ρ).2 _ hs0 hρ.1)
            have hueq : us = u := funext fun call => by
              have h1' := hus_call call
              have h2' := pcache_some parameter data message hpc call
              rw [digestCall_eq_first call] at h1' h2' ⊢
              exact Option.some_inj.1 (h1'.symm.trans (hs0.trans hfirst.symm |>.trans h2'))
            have hv : pview parameter data s (message, ρ) = viewOf u := by
              rw [pview_of_pcache (q := (message, ρ)) hus, hueq]
            exact hnoFail ρ hli (hv ▸ hρ.2)
          · have hwu : u firstCall = u0 := Option.some_inj.1 (hfirst.symm.trans hu')
            exact hnl (hwu ▸ hρ.1)
    · exact le_rfl
  have hVfin : ∀ (ρ : Randomness) (s' : State) (u : DigestCall → HashOutput) (b : ℕ),
      Prepared initial s' → Landed (blockIndex (u firstCall)) →
      (s.cache (blk parameter data message ρ) = none ∨
        s.cache (blk parameter data message ρ) = some (u firstCall)) →
      RelatedOff parameter data message s s' ρ →
      (∀ call, s'.cache (GraphView.pblk parameter data message ρ call) = some (u call)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        V out.1.1 out.2 ≤ (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
          (pairWeight parameter data message s gf gp ρ) else 0) := by
    intro ρ s' u b hprep' hl' href' hoff hs0 out hout
    have hcb := comb_fin tg initial model parameter data message s gf gp ρ s' u b hoff hs0 out hout
    have hpc : pcache parameter data message out.2 ρ = some u :=
      allSome_of_eq _ _ fun call => (interp_extends tg initial model _ b s' out hout).1 _ _ (hs0 call)
    cases hr : out.1.1 with
    | none => simp [V]
    | some opt =>
        cases opt with
        | none =>
            obtain ⟨u', _, hpc', _, _, _, hfl⟩ :=
              finish_post tg initial model parameter data message hparse Fail hfail ρ b s' hprep' out hout none hr
            have hu' : u' = u := Option.some_inj.1 (hpc'.symm.trans hpc)
            have hfailU : (viewOf u).1 ∈ Fail := hu' ▸ (hfl rfl).2
            simp only [Option.isSome_some, ite_true, hpc, Option.elim]
            unfold pairWeight
            rcases href' with hnone | hsome
            · rw [ite_eq_left hnone, ite_eq_left hl']
              simp only [gf, ite_eq_left hfailU]
              simp only [V]; split_ifs <;> [exact le_rfl; exact hbase_le1]
            · exfalso
              have hli : LandedIn parameter data s (message, ρ) := ⟨u firstCall, hsome, hl'⟩
              obtain ⟨us, hus, hus_call⟩ := pcache_of_isSome parameter data message s ρ ((hinv ρ).2 _ hsome hl')
              have hueq : us = u := funext fun call => by
                have h1' := hus_call call
                rw [digestCall_eq_first call] at h1' ⊢
                exact Option.some_inj.1 (h1'.symm.trans hsome)
              have hv : pview parameter data s (message, ρ) = viewOf u := by
                rw [pview_of_pcache (q := (message, ρ)) hus, hueq]
              exact hnoFail ρ hli (hv ▸ hfailU)
        | some sig =>
            rw [hr] at hcb
            exact hcb
  unfold signCostSource
  rw [interp_liftProb_bind, OracleComp.tsum_prEvent_bind_mul]
  set c := (Fintype.card Randomness : ℝ≥0∞)⁻¹ with hc
  have hpr : ∀ ρ, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = ρ] = c := fun ρ => by
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp only [hpr]
  rw [ENNReal.tsum_mul_left, tsum_fintype]
  calc c * ∑ start : Randomness, ∑' out,
        Pr{let x ← interp tg initial model (signCostSourceLoop parameter data message digestAttemptLimit start) budget s}[x = out] *
          (W out.2 * V out.1.1 out.2)
      ≤ c * ∑ start : Randomness, W s * walk nextRand ForsPrice.landing (stOf parameter data message s)
          (poolValue parameter data message s gp) (freshAvg Finset.univ gf) base digestAttemptLimit start := by
        refine mul_le_mul_right (Finset.sum_le_sum fun start _ => ?_) c
        exact loop_bound_W_base tg initial model parameter data message W hparse hkind hW_store hW_fin s gf gp base V
          (fun _ => rfl) hVstore hVnone hVfin digestAttemptLimit digestAttemptLimit_le budget s start hprep
          (fun _ => Or.inl rfl) hinv (fun _ _ _ => rfl)
    _ = W s * (c * ∑ start : Randomness, walk nextRand ForsPrice.landing (stOf parameter data message s)
          (poolValue parameter data message s gp) (freshAvg Finset.univ gf) base digestAttemptLimit start) := by
        rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ W s * (grpP parameter data s message (fun P' e => freshAvg Finset.univ fun v => H P' (e + {v})) P d +
          failMass Fail) := by
        refine mul_le_mul_right ?_ (W s)
        have hgf_le : freshAvg Finset.univ gf ≤ freshAvg Finset.univ (fun v => H P (d + {v})) + failMass Fail := by
          unfold failMass
          rw [← freshAvg_add]
          refine freshAvg_mono _ fun v _ => ?_
          dsimp only [gf]
          split_ifs <;> [exact le_add_self; exact le_self_add]
        have hbase_le : base ≤ freshAvg Finset.univ (fun v => H P (d + {v})) := by
          calc base = freshAvg Finset.univ (fun _ : View => H P d) := (freshAvg_const _ Finset.univ_nonempty _).symm
            _ ≤ _ := freshAvg_mono _ fun v _ => hH.monoD P _ _ (Multiset.le_add_right _ _)
        have hcard : c * (Fintype.card Randomness : ℝ≥0∞) = 1 :=
          ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
        have hfm : failMass Fail = c * ∑ start : Randomness, walk nextRand ForsPrice.landing
            (stOf parameter data message s) (fun _ => failMass Fail) (failMass Fail) (failMass Fail)
            digestAttemptLimit start := by
          simp only [walk_const ForsPrice.landing_le_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, hcard, one_mul]
        rw [hfm]
        unfold grpP gv
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine mul_le_mul_right (Finset.sum_le_sum fun start _ => ?_) c
        rw [← walk_add]
        refine walk_mono _ (fun ρ => ?_) ?_ ?_ digestAttemptLimit start
        · refine le_trans ?_ le_self_add
          unfold poolValue
          cases hpc : pcache parameter data message s ρ with
          | none => simp only [Option.elim]; exact bot_le
          | some u =>
              simp only [Option.elim]
              split_ifs with hl
              · have hv : pview parameter data s (message, ρ) = viewOf u := pview_of_pcache (q := (message, ρ)) hpc
                rw [hv]
                calc gp ρ (viewOf u) = freshAvg Finset.univ (fun _ : View => H (erasePair P (message, ρ)) (d + {viewOf u})) :=
                      (freshAvg_const _ Finset.univ_nonempty _).symm
                  _ ≤ _ := freshAvg_mono _ fun v _ => hH.monoD _ _ _ (Multiset.le_add_right _ _)
              · exact bot_le
        · refine hgf_le.trans (add_le_add ?_ le_rfl)
          split_ifs
          · exact le_rfl
          · calc freshAvg Finset.univ (fun v => H P (d + {v}))
                = freshAvg Finset.univ (fun _ : View => freshAvg Finset.univ fun v => H P (d + {v})) :=
                  (freshAvg_const _ Finset.univ_nonempty _).symm
              _ ≤ _ := freshAvg_mono _ fun v' _ => freshAvg_mono _ fun v _ =>
                  hH.monoD P _ _ (add_le_add (Multiset.le_add_right _ _) le_rfl)
        · exact hbase_le.trans le_self_add

/-- Complete signing-call bound for `termP` under arbitrary weight `W`! -/
theorem sign_expectP_W
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    {w : ℝ≥0∞} (hw : w ≤ 1)
    (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data message ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hW_store : ∀ (s : State) (ρ : Randomness) (call : DigestCall) (u : HashOutput),
      W (s.store (GraphView.pblk parameter data message ρ call) u) = W s)
    (hW_fin : ∀ (ρ : Randomness) (b : ℕ) (s : State), Prepared initial s →
      ∑' out, Pr{let z ← interp tg initial model (finishCostSource parameter data message ρ) b s}[z = out] * W out.2 ≤
        W s)
    {F : List PV → Multiset View → ℝ≥0∞} (hF : MonoP F)
    (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (hprep : Prepared initial s) (hP : PInv parameter data s P) (hM : MInv parameter data s Ms)
    (hm : MsgLive L message) (hnoFail : ¬HasFailPV Fail (livePV parameter data s L P))
    (n k budget : ℕ) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data message) budget s}[x = out] *
        (W out.2 * out.1.1.elim 0 fun r =>
          if HasFailPV Fail (livePV parameter data out.2 (L ++ [⟨message, r⟩])
              (newPairs parameter data message s out.2 ++ P))
          then 1
          else termP parameter data w out.2 (addMsg Ms message) (L ++ [⟨message, r⟩]) F
            (livePV parameter data out.2 (L ++ [⟨message, r⟩]) (newPairs parameter data message s out.2 ++ P))
            (discAfter parameter data message s d out) n k) ≤
      W s * (termP parameter data w s Ms L F (livePV parameter data s L P) d (n + 1) k + failMass Fail) := by
  set Ppv := livePV parameter data s L P with hPpv
  set rest := restMsgs message L Ms with hrest
  have hparse' : ∀ ρ call, model.Plain (GraphView.pblk parameter data message ρ call) :=
    fun ρ call => hparse (message, ρ) call
  have hkind' : ∀ ρ call, tg.kind (GraphView.pblk parameter data message ρ call) = .none :=
    fun ρ call => hkind (message, ρ) call
  have hinv : PairInv parameter data message s := pairInv_of_pinv hP message
  have hnoFailM : ∀ ρ, LandedIn parameter data s (message, ρ) →
      (pview parameter data s (message, ρ)).1 ∉ Fail := fun ρ hli hfl => by
    apply hnoFail
    refine ⟨((message, ρ), pview parameter data s (message, ρ)), ?_, hfl⟩
    refine mem_livePV.2 ⟨(hP.mem _).2 hli, ?_, rfl⟩
    intro entry hentry sig _ hEq
    exact hm entry hentry hEq.1
  -- For each future list `J`, define `H_J := grpAllP s rest (virtualOnce F n J)` and its `V_J`
  set HJ : List View → List PV → Multiset View → ℝ≥0∞ := fun J =>
    grpAllP parameter data s rest (fun P' e => virtualOnce Finset.univ w (F P') n J e)
  have hHJ_mono : ∀ J, MonoP (HJ J) := fun J => grpAllP_monoP s (virtualOnce_monoP hw hF n J) rest
  set VJ : List View → Option (Option Signature) → State → ℝ≥0∞ := fun J r s' =>
    let gf : View → ℝ≥0∞ := fun v => if v.1 ∈ Fail then 1 else HJ J Ppv (d + {v})
    let gp : Randomness → View → ℝ≥0∞ := fun ρ v => HJ J (erasePair Ppv (message, ρ)) (d + {v})
    let base : ℝ≥0∞ := HJ J Ppv d
    match r with
    | none => 0
    | some none =>
        if ∃ ρ, (pcache parameter data message s' ρ).elim False
            (fun u => Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail)
        then 1 else base
    | some (some sig) =>
        freshNewWeight parameter data message s gf ((some (some sig), [], [], []), s') +
          outWeight parameter data message s 0 gp ((some (some sig), [], [], []), s')
  -- Pointwise domination for every `out ∈ support`:
  have hpt : ∀ out ∈ support (interp tg initial model (signCostSource parameter data message) budget s),
      out.1.1.elim 0 (fun r =>
        if HasFailPV Fail (livePV parameter data out.2 (L ++ [⟨message, r⟩])
            (newPairs parameter data message s out.2 ++ P))
        then 1
        else termP parameter data w out.2 (addMsg Ms message) (L ++ [⟨message, r⟩]) F
          (livePV parameter data out.2 (L ++ [⟨message, r⟩]) (newPairs parameter data message s out.2 ++ P))
          (discAfter parameter data message s d out) n k) ≤
      creations Finset.univ landing (fun J => VJ J out.1.1 out.2) k [] := by
    intro out hout
    cases hr : out.1.1 with
    | none => exact bot_le
    | some r =>
        simp only [Option.elim]
        have hpost := source_post tg initial model parameter data message hparse' Fail hfail budget s hprep out hout r hr
        have hshape := sign_shape parameter data Fail message hpost out rfl hr
        have hother := other_message_keptS tg initial model budget s out hout
        have hgrow : ∀ (q : Pair) (call : DigestCall) (u : HashOutput),
            s.cache (pblk parameter data q call) = some u →
            out.2.cache (pblk parameter data q call) = some u :=
          fun q call u h => (interp_extends tg initial model _ budget s out hout).1 _ u h
        have hview : ∀ q ∈ P, pview parameter data out.2 q = pview parameter data s q := fun q hq => by
          refine pview_congr parameter data fun call => ?_
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hP.all q ((hP.mem q).1 hq) call)
          rw [hv]; exact hgrow q call v hv
        have hgrp_eq : ∀ J P' e, grpAllP parameter data out.2 rest
              (fun P'' e'' => virtualOnce Finset.univ w (F P'') n J e'') P' e = HJ J P' e := fun J P' e => by
          have hbl : ∀ m' ∈ rest, ∀ ρ call,
              out.2.cache (pblk parameter data (m', ρ) call) = s.cache (pblk parameter data (m', ρ) call) :=
            fun m' hm' ρ call => hother (m', ρ) (by simp [rest, restMsgs] at hm'; exact hm'.2) call
          dsimp only [HJ]
          suffices hgen : ∀ (Ms' : List Message),
              (∀ m' ∈ Ms', ∀ ρ call,
                out.2.cache (pblk parameter data (m', ρ) call) = s.cache (pblk parameter data (m', ρ) call)) →
              ∀ P' e, grpAllP parameter data out.2 Ms'
                (fun P'' e'' => virtualOnce Finset.univ w (F P'') n J e'') P' e =
              grpAllP parameter data s Ms'
                (fun P'' e'' => virtualOnce Finset.univ w (F P'') n J e'') P' e from
            hgen rest hbl P' e
          intro Ms'
          induction Ms' with
          | nil => intro _ _ _; rfl
          | cons m' ms' ih =>
              intro hbl' P'' e''
              simp only [grpAllP]
              have hm' := hbl' m' (List.mem_cons_self ..)
              rw [grpP_congr_state (fun ρ => hm' ρ firstCall) (fun ρ _ call => hm' ρ call)]
              exact grpP_congr s m' (ih (fun m'' hm'' => hbl' m'' (List.mem_cons_of_mem _ hm''))) P'' e''
        have hlive_eq : live (L ++ [⟨message, r⟩]) (addMsg Ms message) = rest := live_after L r Ms
        have hterm_eq : ∀ P' e, termP parameter data w out.2 (addMsg Ms message) (L ++ [⟨message, r⟩]) F P' e n k =
            creations Finset.univ landing (fun J => HJ J P' e) k [] := fun P' e => by
          unfold termP termBaseP
          rw [hlive_eq]
          congr 1; funext J; exact hgrp_eq J P' e
        -- Helper: any `q ∈ P` with `Unsigned L q` and `(q.1 ≠ message ∨ ...)` keeps its view and `∉ Fail`!
        have hP_noFail : ∀ q ∈ P, Unsigned L q → (pview parameter data s q).1 ∉ Fail := fun q hq hu hfl =>
          hnoFail ⟨(q, pview parameter data s q), mem_livePV.2 ⟨hq, hu, rfl⟩, hfl⟩
        rcases hpost with ⟨hrn, _, hrel⟩ | ⟨ρ, u, ⟨h0, hl, hs0r, hothers⟩, _, hsig, hfl⟩
        · -- Case 1: all attempts missed (`r = none`, `newRand = ∅`, `poolDisc = 0`, `discAfter = d`)
          subst hrn
          have hnew : newRand parameter data message s out.2 = ∅ := newRand_eq_empty parameter data message hrel
          have hnp : newPairs parameter data message s out.2 = [] := by unfold newPairs; rw [hnew]; simp
          have hdisc : discAfter parameter data message s d out = d := by
            unfold discAfter poolDisc
            rw [hnp, hr]; simp
          have hPeq : ∀ x, x ∈ livePV parameter data out.2 (L ++ [⟨message, none⟩])
              (newPairs parameter data message s out.2 ++ P) ↔ x ∈ Ppv := fun x => by
            rw [hnp, List.nil_append, mem_livePV, mem_livePV]
            have hu : Unsigned (L ++ [⟨message, none⟩]) x.1 ↔ Unsigned L x.1 := by
              unfold Unsigned
              simp only [List.mem_append, List.mem_singleton]
              constructor
              · intro h e he; exact h e (Or.inl he)
              · rintro h e (he | rfl) sig hsig
                · exact h e he sig hsig
                · cases hsig
            constructor
            · rintro ⟨hq, hu', hv⟩; exact ⟨hq, hu.1 hu', hv.trans (hview _ hq)⟩
            · rintro ⟨hq, hu', hv⟩; exact ⟨hq, hu.2 hu', hv.trans (hview _ hq).symm⟩
          have hnf : ¬HasFailPV Fail (livePV parameter data out.2 (L ++ [⟨message, none⟩])
              (newPairs parameter data message s out.2 ++ P)) := fun ⟨x, hx, hfx⟩ => hnoFail ⟨x, (hPeq x).1 hx, hfx⟩
          rw [ite_eq_right hnf, hdisc, hterm_eq]
          refine creations_mono (fun J => ?_) k []
          have hHJeq : HJ J (livePV parameter data out.2 (L ++ [⟨message, none⟩])
              (newPairs parameter data message s out.2 ++ P)) d = HJ J Ppv d :=
            le_antisymm ((hHJ_mono J).monoP (fun x hx => (hPeq x).1 hx) d)
              ((hHJ_mono J).monoP (fun x hx => (hPeq x).2 hx) d)
          rw [hHJeq]
          simp only [VJ]
          split_ifs
          · exact (hHJ_mono J).le_one Ppv d
          · exact le_rfl
        · rcases hs0r with hs0 | hs0
          · -- Case 2: fresh pair `(message, ρ)` landed (`newPairs = [(message, ρ)]`)
            have hnew : newRand parameter data message s out.2 = {ρ} :=
              newRand_eq_single parameter data message hothers hs0
                ⟨u firstCall, cached_of_pcache (p := (message, ρ)) parameter data h0 firstCall, hl⟩
            have hv : pview parameter data out.2 (message, ρ) = viewOf u := pview_of_pcache (q := (message, ρ)) h0
            have hnp : newPairs parameter data message s out.2 = [(message, ρ)] := by
              unfold newPairs; rw [hnew, Finset.toList_singleton]; rfl
            rcases r with _ | sig
            · -- `r = none`, so `(viewOf u).1 ∈ Fail`!
              have hfu : (viewOf u).1 ∈ Fail := (hfl rfl).2 hs0
              have h1 : (if HasFailPV Fail (livePV parameter data out.2 (L ++ [⟨message, none⟩])
                  (newPairs parameter data message s out.2 ++ P)) then (1 : ℝ≥0∞)
                else termP parameter data w out.2 (addMsg Ms message) (L ++ [⟨message, none⟩]) F
                  (livePV parameter data out.2 (L ++ [⟨message, none⟩]) (newPairs parameter data message s out.2 ++ P))
                  (discAfter parameter data message s d out) n k) ≤ 1 := by
                split_ifs
                · exact le_rfl
                · exact termP_le_one hw _ _ _ (fun _ _ => hF.le_one _ _) _ _ _ _
              refine h1.trans ?_
              rw [← creations_const (U := (Finset.univ : Finset View)) Finset.univ_nonempty ForsPrice.landing_le_one 1 k []]
              refine creations_mono (fun J => ?_) k []
              simp only [VJ]
              rw [ite_eq_left ⟨ρ, by rw [h0]; exact ⟨hl, hfu⟩⟩]
            · -- `r = some sig`, `sig.randomness = ρ`, `discAfter = d + {viewOf u}`
              have hsr : sig.randomness = ρ := hsig sig rfl
              have hdisc : discAfter parameter data message s d out = d + {viewOf u} := by
                unfold discAfter poolDisc
                rw [hnp, hr]
                simp only [Option.elim]
                rw [hsr, hs0]
                simp [hv]
              have hPeq : ∀ x, x ∈ livePV parameter data out.2 (L ++ [⟨message, some sig⟩])
                  (newPairs parameter data message s out.2 ++ P) ↔ x ∈ Ppv := fun x => by
                rw [hnp, List.singleton_append, mem_livePV, mem_livePV, List.mem_cons]
                constructor
                · rintro ⟨heq | hq, hu', hv'⟩
                  · exfalso
                    exact hu' ⟨message, some sig⟩ (List.mem_append_right _ (List.mem_singleton_self _)) sig rfl
                      ⟨(congrArg Prod.fst heq).symm, hsr.trans (congrArg Prod.snd heq).symm⟩
                  · exact ⟨hq, unsigned_of_append hu', hv'.trans (hview _ hq)⟩
                · rintro ⟨hq, hu', hv'⟩
                  have hne : x.1 ≠ (message, ρ) := fun heq => by
                    obtain ⟨u0, h0', _⟩ := (hP.mem x.1).1 hq
                    rw [heq] at h0'; rw [hs0] at h0'; cases h0'
                  refine ⟨Or.inr hq, ?_, hv'.trans (hview _ hq).symm⟩
                  intro entry hentry sig' hsig' hEq
                  rcases List.mem_append.1 hentry with he | he
                  · exact hu' entry he sig' hsig' hEq
                  · rw [List.mem_singleton] at he; subst he
                    cases hsig'
                    exact hne (Prod.ext hEq.1.symm (hEq.2.symm.trans hsr))
              have hnf : ¬HasFailPV Fail (livePV parameter data out.2 (L ++ [⟨message, some sig⟩])
                  (newPairs parameter data message s out.2 ++ P)) := fun ⟨x, hx, hfx⟩ => hnoFail ⟨x, (hPeq x).1 hx, hfx⟩
              rw [ite_eq_right hnf, hdisc, hterm_eq]
              refine creations_mono (fun J => ?_) k []
              have hHJeq : HJ J (livePV parameter data out.2 (L ++ [⟨message, some sig⟩])
                  (newPairs parameter data message s out.2 ++ P)) (d + {viewOf u}) = HJ J Ppv (d + {viewOf u}) :=
                le_antisymm ((hHJ_mono J).monoP (fun x hx => (hPeq x).1 hx) _)
                  ((hHJ_mono J).monoP (fun x hx => (hPeq x).2 hx) _)
              rw [hHJeq]
              simp only [VJ]
              refine le_trans ?_ le_self_add
              have hge := freshNewWeight_ge (m := message) (s := s) (out := ((some (some sig), [], [], []), out.2))
                rfl hs0 h0 hl (fun v => if v.1 ∈ Fail then 1 else HJ J Ppv (d + {v}))
              refine le_trans ?_ hge
              split_ifs
              · exact (hHJ_mono J).le_one _ _
              · exact le_rfl
          · -- Case 3: cached hit `(message, ρ)` (`newPairs = []`)
            have hrel_all : Related parameter data message s out.2 := fun ρ' => by
              by_cases hρ' : ρ' = ρ
              · rw [hρ']
                exact Or.inl ((cached_of_pcache (p := (message, ρ)) parameter data h0 firstCall).trans hs0.symm)
              · exact hothers ρ' hρ'
            have hnew : newRand parameter data message s out.2 = ∅ := newRand_eq_empty parameter data message hrel_all
            have hnp : newPairs parameter data message s out.2 = [] := by unfold newPairs; rw [hnew]; simp
            rcases r with _ | sig
            · -- `r = none`: `discAfter = d`, `livePV = Ppv`, bounded by `base ≤ VJ (some none)`!
              have hdisc : discAfter parameter data message s d out = d := by
                unfold discAfter poolDisc; rw [hnp, hr]; simp
              have hPeq : ∀ x, x ∈ livePV parameter data out.2 (L ++ [⟨message, none⟩])
                  (newPairs parameter data message s out.2 ++ P) ↔ x ∈ Ppv := fun x => by
                rw [hnp, List.nil_append, mem_livePV, mem_livePV]
                have hu : Unsigned (L ++ [⟨message, none⟩]) x.1 ↔ Unsigned L x.1 := by
                  unfold Unsigned; simp only [List.mem_append, List.mem_singleton]
                  constructor
                  · intro h e he; exact h e (Or.inl he)
                  · rintro h e (he | rfl) sig' hsig'
                    · exact h e he sig' hsig'
                    · cases hsig'
                constructor
                · rintro ⟨hq, hu', hv'⟩; exact ⟨hq, hu.1 hu', hv'.trans (hview _ hq)⟩
                · rintro ⟨hq, hu', hv'⟩; exact ⟨hq, hu.2 hu', hv'.trans (hview _ hq).symm⟩
              have hnf : ¬HasFailPV Fail (livePV parameter data out.2 (L ++ [⟨message, none⟩])
                  (newPairs parameter data message s out.2 ++ P)) := fun ⟨x, hx, hfx⟩ => hnoFail ⟨x, (hPeq x).1 hx, hfx⟩
              rw [ite_eq_right hnf, hdisc, hterm_eq]
              refine creations_mono (fun J => ?_) k []
              have hHJeq : HJ J (livePV parameter data out.2 (L ++ [⟨message, none⟩])
                  (newPairs parameter data message s out.2 ++ P)) d = HJ J Ppv d :=
                le_antisymm ((hHJ_mono J).monoP (fun x hx => (hPeq x).1 hx) d)
                  ((hHJ_mono J).monoP (fun x hx => (hPeq x).2 hx) d)
              rw [hHJeq]
              simp only [VJ]
              split_ifs
              · exact (hHJ_mono J).le_one Ppv d
              · exact le_rfl
            · have hsr : sig.randomness = ρ := hsig sig rfl
              have hdisc : discAfter parameter data message s d out = d + {viewOf u} := by
                unfold discAfter poolDisc
                rw [hnp, hr]
                simp only [Option.elim]
                rw [hsr, hs0]
                simp [pview_of_pcache (q := (message, ρ)) h0]
              have hPeq : ∀ x, x ∈ livePV parameter data out.2 (L ++ [⟨message, some sig⟩])
                  (newPairs parameter data message s out.2 ++ P) ↔ x ∈ erasePair Ppv (message, ρ) := fun x => by
                rw [hnp, List.nil_append, mem_livePV, mem_erasePair_iff, mem_livePV]
                constructor
                · rintro ⟨hq, hu', hv'⟩
                  refine ⟨⟨hq, unsigned_of_append hu', hv'.trans (hview _ hq)⟩, fun heq => ?_⟩
                  exact hu' ⟨message, some sig⟩ (List.mem_append_right _ (List.mem_singleton_self _)) sig rfl
                    ⟨(congrArg Prod.fst heq).symm, hsr.trans (congrArg Prod.snd heq).symm⟩
                · rintro ⟨⟨hq, hu', hv'⟩, hne⟩
                  refine ⟨hq, ?_, hv'.trans (hview _ hq).symm⟩
                  intro entry hentry sig' hsig' hEq
                  rcases List.mem_append.1 hentry with he | he
                  · exact hu' entry he sig' hsig' hEq
                  · rw [List.mem_singleton] at he; subst he; cases hsig'
                    exact hne (Prod.ext hEq.1.symm (hEq.2.symm.trans hsr))
              have hnf : ¬HasFailPV Fail (livePV parameter data out.2 (L ++ [⟨message, some sig⟩])
                  (newPairs parameter data message s out.2 ++ P)) :=
                fun ⟨x, hx, hfx⟩ => hnoFail ⟨x, (mem_erasePair_iff.1 ((hPeq x).1 hx)).1, hfx⟩
              rw [ite_eq_right hnf, hdisc, hterm_eq]
              refine creations_mono (fun J => ?_) k []
              have hHJeq : HJ J (livePV parameter data out.2 (L ++ [⟨message, some sig⟩])
                  (newPairs parameter data message s out.2 ++ P)) (d + {viewOf u}) =
                  HJ J (erasePair Ppv (message, ρ)) (d + {viewOf u}) :=
                le_antisymm ((hHJ_mono J).monoP (fun x hx => (hPeq x).1 hx) _)
                  ((hHJ_mono J).monoP (fun x hx => (hPeq x).2 hx) _)
              rw [hHJeq]
              simp only [VJ]
              refine le_trans ?_ le_add_self
              unfold outWeight
              simp only
              rw [hsr, h0]
              simp only [Option.elim, pairWeight]
              rw [hs0]; simp
  -- Now integrate `hpt` over `signCostSource` and apply `sign_grpP_expect_W` inside `creations`!
  calc ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data message) budget s}[x = out] *
        (W out.2 * out.1.1.elim 0 fun r =>
          if HasFailPV Fail (livePV parameter data out.2 (L ++ [⟨message, r⟩])
              (newPairs parameter data message s out.2 ++ P))
          then 1
          else termP parameter data w out.2 (addMsg Ms message) (L ++ [⟨message, r⟩]) F
            (livePV parameter data out.2 (L ++ [⟨message, r⟩]) (newPairs parameter data message s out.2 ++ P))
            (discAfter parameter data message s d out) n k)
      ≤ ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data message) budget s}[x = out] *
          (W out.2 * creations Finset.univ landing (fun J => VJ J out.1.1 out.2) k []) := by
        refine tsum_le_tsum fun out => ?_
        by_cases hout : out ∈ support (interp tg initial model (signCostSource parameter data message) budget s)
        · exact mul_le_mul_right (mul_le_mul_right (hpt out hout) _) _
        · rw [prEvent_eq_zero_of_not_mem_support _ hout, zero_mul, zero_mul]
    _ = creations Finset.univ landing (fun J => ∑' out,
          Pr{let x ← interp tg initial model (signCostSource parameter data message) budget s}[x = out] *
            (W out.2 * VJ J out.1.1 out.2)) k [] := by
        simp only [← mul_assoc]
        rw [creations_tsum]
    _ ≤ creations Finset.univ landing (fun J => W s *
          (grpP parameter data s message (fun P' e => freshAvg Finset.univ fun v => HJ J P' (e + {v})) Ppv d +
            failMass Fail)) k [] :=
        creations_mono (fun J => sign_grpP_expect_W tg initial model parameter data message W Fail hparse' hkind'
          hfail hW_store hW_fin (hHJ_mono J) s hprep hinv Ppv d hnoFailM budget) k []
    _ = W s * (creations Finset.univ landing (fun J =>
          grpP parameter data s message (fun P' e => freshAvg Finset.univ fun v => HJ J P' (e + {v})) Ppv d) k [] +
          failMass Fail) := by
        rw [creations_const_mul, creations_add, creations_const Finset.univ_nonempty ForsPrice.landing_le_one]
    _ = W s * (termP parameter data w s Ms L F Ppv d (n + 1) k + failMass Fail) := by
        refine congrArg (fun x => W s * (x + failMass Fail)) ?_
        rw [← termP_addMsg hM L message F Ppv d (n + 1) k]
        unfold termP termBaseP
        refine congrArg (fun g => creations Finset.univ landing g k []) (funext fun J => ?_)
        rw [grpAllP_perm s (virtualOnce_monoP hw hF (n + 1) J) (live_perm hm hM.nodup) Ppv d]
        simp only [grpAllP]
        refine grpP_congr s message (fun P' e => ?_) Ppv d
        dsimp only [HJ]
        rw [grpAllP_congr s rest (fun P'' e'' => virtualOnce_succ_nil J e''), grpAllP_freshAvg]
        refine congrArg (freshAvg Finset.univ) (funext fun v => ?_)
        exact (grpAllP_shift s _ {v} rest P' e).symm

end WeightedScanGen

end leanSphincs.Security.Unified
