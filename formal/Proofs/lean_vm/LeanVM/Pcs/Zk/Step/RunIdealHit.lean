module

public import LeanVM.Pcs.Zk.Step.RunIdealSteps
public import LeanVM.Pcs.Zk.Step.RefuseBound

/-!
# No edge holds the first round message

`hit_le_proved`, step S4 of the run against the ideal opening (`RunIdealSteps.lean`'s `hit_le`):
the masks drawn, the run of the strategy of the honest table has an edge of the simulator that
holds the first round message's constant coefficient at the opening's first challenge (`Hit`)
with probability at most `hitErr N Q₂`.

* **The moves of the environment in the two random oracles** (`gameEnv_run`), their costs in
  entries of the states (`plantMove_cost`, `announceMove_cost`, `sampleMove_cost`) and the size
  they leave (`sized_gameEnv`).
* **The histories before the opening** (`PreOpen`): no move of the script, at most `zkAttempts`
  answers to `plant` and one to `announce`. The masks give a first coefficient on such
  histories only (`preOpen_of_firstCoeff`).
* The bound, by `Common.Interactive.prEvent_any_le_potential`: the guesses are the edges after
  the first challenge, each a hit with probability `1 / |E|` (`firstCoeffHit_le`), and they are
  at most the size of the states then.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Zk.Calls (HashCost blocks cost_bind cost_pure)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The moves of the environment -/

/-- **A move of the environment is the run of the game's move in the two random oracles.** -/
theorem gameEnv_run (choice : ZeroKnowledgeChoice) (q : GMove choice.n) (st : GState choice.n) :
    (gameEnv plainBase choice q).run st =
      (fun r ↦ (r.1.1.1, (r.1.1.2, (r.1.2, r.2)))) <$>
        runS ((gameMove choice q).run st.1) st.2.1 st.2.2 := by
  rw [gameEnv, inRomS_run, inRom_run, Functor.map_map]

/-- **A move of cost at most `M` takes states of size `N` to states of size `N + M`.** -/
theorem sized_gameEnv {choice : ZeroKnowledgeChoice} (q : GMove choice.n) (st : GState choice.n)
    {N M : Nat} (hc : Common.QueryCostAtMost ((gameMove choice q).run st.1) callCost M)
    (hs : Sized N st.2.1 st.2.2) :
    ∀ z ∈ support ((gameEnv plainBase choice q).run st), Sized (N + M) z.2.2.1 z.2.2.2 := by
  intro z hz
  rw [gameEnv_run, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact sized_of_mem_support_runS _ hc hs r hr

/-- The costs of the game's oracles in entries of the states: a call of the tree hash and a call
of `π` cost one. -/
theorem hashCost_callCost : HashCost callCost lazyOps.hash lazyOps.perm where
  hash data := (Common.isWeightBound_query (spec := LSpec) callCost (.inl (.inr (.inl data)))).mono
    (by simp [callCost, blocks])
  perm x := Common.isWeightBound_query (spec := LSpec) callCost (.inl (.inr (.inr (.forward x))))

/-- A planted tree of `2^height` leaves costs at most `2^height` entries. -/
theorem plantLevels_callCost (height : Nat) :
    Common.QueryCostAtMost (plantLevels lazyOps height) callCost (2 ^ height) := by
  unfold plantLevels
  refine cost_bind (a := 2 ^ height * 0) (b := 2 ^ height) ?_
    (fun leaves ↦ cost_bind (Calls.levelsH_cost hashCost_callCost _ _)
      (fun _ ↦ cost_pure _ 0) le_rfl) (by omega)
  have h := Calls.arrayMapM_cost (w := callCost) (fun _ ↦ lazyOps.lift
    (Rpm.liftCoins uniformDigest)) 0 (Array.range (2 ^ height)) fun _ _ ↦ lift_liftCoins_cost _
  rw [Array.size_range] at h
  exact h

/-- **`plant` costs at most `plantCost`** on an admitted layout. -/
theorem plantMove_cost {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) (g : GameState choice.n) :
    Common.QueryCostAtMost ((gameMove choice .plant).run g) callCost plantCost := by
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hvalid
  have hh : zkHeight choice.n choice.logInvRate = choice.n - 4 + choice.logInvRate := by
    simp only [zkHeight, zkLevels, hl, Option.getD_some, List.head?_cons, Option.map_some]
    exact levelHeight_first hvalid hl
  obtain ⟨⟨-, h2, -, h4⟩, -⟩ := hvalid
  dsimp only at h2 h4
  unfold LeanPcs.maxVariables at h2
  have hn : choice.n + 2 ≤ 32 := h2
  have hp : 2 ^ zkHeight choice.n choice.logInvRate ≤ 2 ^ 30 := by
    rw [hh]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [gameMove_plant_run]
  refine cost_bind (a := 2 ^ 30 + 64) (b := 0) ?_ (fun _ ↦ cost_pure _ 0)
    (by unfold plantCost; norm_num)
  unfold plantStep
  refine cost_bind (a := 2 ^ 30) (b := 64) ((plantLevels_callCost _).mono hp) (fun levels ↦ ?_)
    le_rfl
  refine cost_bind (a := 32) (b := 32)
    ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ ?_) le_rfl
  exact cost_bind (a := 32) (b := 0)
    ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ cost_pure _ 0) le_rfl

/-- **`announce` costs at most the distinguisher's calls and `openCost`** on an admitted
layout. -/
theorem announceMove_cost {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {Q₂ : Nat}
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂)
    (o : E) (g : GameState choice.n) :
    Common.QueryCostAtMost ((gameMove choice (.announce o)).run g) callCost (Q₂ + openCost) := by
  obtain ⟨⟨-, h2, -, -⟩, -⟩ := hvalid
  dsimp only at h2
  unfold LeanPcs.maxVariables at h2
  have hn : choice.n + 2 ≤ 32 := h2
  rw [gameMove_announce_run]
  refine cost_bind (hcalls _) (fun pd ↦ ?_) le_rfl
  split_ifs
  · refine cost_bind (a := 40) (b := 0) ?_ (fun _ ↦ cost_pure _ 0) (by unfold openCost; norm_num)
    unfold openStep
    refine cost_bind (a := 32) (b := 8)
      ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ ?_) le_rfl
    refine cost_bind (a := 8) (b := 0) ((Calls.claimSeedWith_cost hashCost_callCost _ _ _).mono ?_)
      (fun _ ↦ cost_pure _ 0) le_rfl
    have hb : blocks (90 + 24 * (choice.n + 2)) ≤ blocks 858 :=
      Calls.blocks_mono (by omega)
    have h858 : blocks 858 = 7 := by decide
    show blocks (90 + 24 * (choice.n + 2)) + 1 ≤ 8
    omega
  · exact cost_pure _ _

/-- **The script's `sample` costs at most one entry.** -/
theorem sampleMove_cost (choice : ZeroKnowledgeChoice) (g : GameState choice.n) :
    Common.QueryCostAtMost ((gameMove choice (.iop .sample)).run g) callCost 1 := by
  show Common.QueryCostAtMost ((fun y ↦ _) <$>
    (driveLazy lazyOps proverFuel (fun _ ↦ (0, [])) .sample).run g.driver) callCost 1
  rw [map_eq_bind_pure_comp]
  refine cost_bind (a := 1) (b := 0) ?_ (fun _ ↦ cost_pure _ 0) le_rfl
  simp only [driveLazy, StateT.run]
  split
  · exact cost_bind (a := 1) (b := 0) (Calls.squeeze_cost hashCost_callCost _)
      (fun _ ↦ cost_pure _ 0) le_rfl
  · exact cost_pure _ _

/-! ## The histories before the opening -/

/-- Whether an entry of a history is an answer to `plant`. -/
def isPlant {n : Nat} (x : (q : GMove n) × q.Answer) : Bool :=
  match x.1 with
  | .plant => true
  | _ => false

/-- Whether an entry of a history is an answer to `announce`. -/
def isAnnounce {n : Nat} (x : (q : GMove n) × q.Answer) : Bool :=
  match x.1 with
  | .announce _ => true
  | _ => false

/-- Whether an entry of a history is a move of the script. -/
def isIop {n : Nat} (x : (q : GMove n) × q.Answer) : Bool :=
  match x.1 with
  | .iop _ => true
  | _ => false

/-- **A history before the opening**: no move of the script, at most `zkAttempts` answers to
`plant`, at most one to `announce`. -/
def PreOpen {n : Nat} (τ : GHistory n) : Prop :=
  τ.countP isIop = 0 ∧ τ.countP isPlant ≤ zkAttempts ∧ τ.countP isAnnounce ≤ 1

/-- The entries of a kind in a history with one more. -/
theorem countP_snoc {α : Type} (p : α → Bool) (l : List α) (x : α) :
    (l ++ [x]).countP p = l.countP p + if p x then 1 else 0 := by
  rw [List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]

/-- A history is before the opening if one that extends it is. -/
theorem PreOpen.of_snoc {n : Nat} {τ : GHistory n} {x : (q : GMove n) × q.Answer}
    (h : PreOpen (τ ++ [x])) : PreOpen τ := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [countP_snoc] at h1 h2 h3
  exact ⟨by omega, by omega, by omega⟩

/-- **The masks give a first coefficient only on a history of answers to `plant`, as many as
the masks at most, and one to `announce`.** -/
theorem counts_of_firstCoeff {n : Nat} (data : Vector K (2 ^ n)) (ε g : E) :
    ∀ (l : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n), firstCoeff data l τ ε = some g →
      τ.countP isIop = 0 ∧ τ.countP isPlant ≤ l.length ∧ τ.countP isAnnounce ≤ 1
  | [], τ, h => by
    rw [firstCoeff] at h
    exact nomatch h
  | m :: rest, [], h => by
    rw [firstCoeff] at h
    exact nomatch h
  | m :: rest, ⟨.announce o, r⟩ :: τ, h => by
    rw [firstCoeff] at h
    exact nomatch h
  | m :: rest, ⟨.iop mv, r⟩ :: τ, h => by
    rw [firstCoeff] at h
    exact nomatch h
  | m :: rest, ⟨.plant, z⟩ :: τ, h => by
    rw [firstCoeff_cons_plant] at h
    by_cases hacc : (z.2.all fun x ↦ !inK x) = true
    · rw [ite_eq_left hacc] at h
      by_cases hshape : ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
          τ = [⟨.announce o, some (p, v, z')⟩]
      · obtain ⟨o, p, v, z', rfl⟩ := hshape
        refine ⟨rfl, ?_, le_of_eq rfl⟩
        show 1 ≤ rest.length + 1
        omega
      · rw [openingCoeff_eq_none data m ε fun o p v z' e ↦ hshape ⟨o, p, v, z', e⟩] at h
        exact nomatch h
    · rw [ite_eq_right hacc] at h
      obtain ⟨h1, h2, h3⟩ := counts_of_firstCoeff data ε g rest τ h
      refine ⟨?_, ?_, ?_⟩
      · rw [List.countP_cons]
        exact h1
      · rw [List.countP_cons, List.length_cons]
        exact Nat.add_le_add h2 le_rfl
      · rw [List.countP_cons]
        exact h3

/-! ## The bound -/

/-- The size of the states after a history before the opening, from states of size `N`. -/
def sizeAfter {n : Nat} (N Q₂ : Nat) (τ : GHistory n) : Nat :=
  N + τ.countP isPlant * plantCost + τ.countP isAnnounce * (Q₂ + openCost)

open Classical in
/-- **No edge holds the first round message at the opening's first challenge**, the masks drawn:
from states of size `N`, for a distinguisher that chooses its point in at most `Q₂` calls, the
run of the strategy of the honest table has a step with `Hit` with probability at most
`hitErr N Q₂`. -/
theorem hit_le_proved {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N Q₂ : Nat} (s : RomSim) (c : RomCache)
    (hs : Sized3 N s c)
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂) :
    Pr{let b ← masksLaw (choice.n + 2) >>= fun l ↦
        (fun y ↦ Rpm.Free.Trace.Any (Hit choice.data l) (GameState.start choice.n, (s, c)) y.1) <$>
          (gameStrategy (realPick choice.n choice.data) choice.logInvRate l).runTrace
            (gameEnv plainBase choice) (GameState.start choice.n, (s, c))}[b] ≤
      ENNReal.ofReal (hitErr N Q₂) := by
  have h := Common.Interactive.prEvent_any_le_potential (masksLaw (choice.n + 2))
    (fun l ↦ gameStrategy (realPick choice.n choice.data) choice.logInvRate l)
    (gameEnv plainBase choice) (fun l ↦ Hit choice.data l)
    (fun τ q _ r st' ↦ if PreOpen τ ∧ (sampleOf q r).isSome = true then
      (st'.2.1.edges.length : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞)⁻¹ else 0)
    (fun τ st ↦ if PreOpen τ then
      (if Sized (sizeAfter N Q₂ τ) st.2.1 st.2.2 then ENNReal.ofReal (hitErr N Q₂) else ⊤) else 0)
    (fun τ q st r st' ↦ ?_) (fun τ q st z hz ↦ ?_) (GameState.start choice.n, (s, c))
  · refine h.trans (le_of_eq ?_)
    have h0 : PreOpen ([] : GHistory choice.n) := ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
    have hs0 : Sized (sizeAfter N Q₂ ([] : GHistory choice.n)) s c := by
      simpa [sizeAfter] using hs.1
    simp only [h0, hs0, ↓reduceIte]
  · -- a guess hits with probability `1 / |E|`
    by_cases hcond : PreOpen τ ∧ (sampleOf q r).isSome = true
    · rw [ite_eq_left hcond]
      obtain ⟨ε, hε⟩ := Option.isSome_iff_exists.mp hcond.2
      refine (prEvent_mono _ _ (fun l ↦ ∃ guess ∈ st'.2.1.edges.map (fun e ↦ (ε, headOf e.1)),
        (gameStrategy (realPick choice.n choice.data) choice.logInvRate l).Reaches τ q ∧
          FirstCoeffHit choice.data l τ q guess) fun l hl ↦ ?_).trans ?_
      · obtain ⟨hr, ε', hε', e, he, hfc⟩ := hl
        obtain rfl : ε' = ε := Option.some.inj (hε'.symm.trans hε)
        exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, hr, hfc⟩
      · refine (Common.Interactive.prEvent_exists_mem_list_le _ _ _ fun guess _ ↦
          firstCoeffHit_le hvalid choice.data τ q guess).trans (le_of_eq ?_)
        rw [List.length_map, mul_assoc]
    · rw [ite_eq_right hcond, zero_mul]
      refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun l hl hh ↦ hcond ?_)
      obtain ⟨-, ε, hε, e, -, -, -, -, hfc⟩ := hh
      obtain ⟨h1, h2, h3⟩ := counts_of_firstCoeff choice.data ε _ l τ hfc
      rw [length_of_mem_support_masksLaw hl] at h2
      exact ⟨⟨h1, h2, h3⟩, by rw [hε]; rfl⟩
  · -- the potential pays the guesses
    by_cases hpre : PreOpen τ
    swap
    · have hpre' : ¬PreOpen (τ ++ [⟨q, z.1⟩]) := fun h ↦ hpre h.of_snoc
      simp only [hpre, hpre', false_and, ↓reduceIte, add_zero, le_refl]
    by_cases hsz : Sized (sizeAfter N Q₂ τ) st.2.1 st.2.2
    swap
    · simp only [hpre, hsz, ↓reduceIte, le_top]
    simp only [hpre, hsz, ↓reduceIte, true_and]
    obtain ⟨hp1, hp2, hp3⟩ := hpre
    cases q with
    | plant =>
      have hnone : (sampleOf (GMove.plant (n := choice.n)) z.1).isSome = false := rfl
      rw [ite_eq_right (by rw [hnone]; simp), zero_add]
      split_ifs with h1 h2
      · exact le_rfl
      · refine absurd ?_ h2
        have := sized_gameEnv .plant st (plantMove_cost hvalid st.1) hsz z hz
        have e : sizeAfter N Q₂ (τ ++ [⟨GMove.plant, z.1⟩]) = sizeAfter N Q₂ τ + plantCost := by
          simp only [sizeAfter, countP_snoc]
          have e1 : isPlant (⟨GMove.plant, z.1⟩ : (q : GMove choice.n) × q.Answer) = true := rfl
          have e2 : isAnnounce (⟨GMove.plant, z.1⟩ : (q : GMove choice.n) × q.Answer) = false :=
            rfl
          simp only [e1, e2, ↓reduceIte, Bool.false_eq_true, Nat.add_mul, one_mul, add_zero]
          omega
        rw [e]
        exact this
      · exact zero_le
    | announce o =>
      have hnone : (sampleOf (GMove.announce (n := choice.n) o) z.1).isSome = false := rfl
      rw [ite_eq_right (by rw [hnone]; simp), zero_add]
      split_ifs with h1 h2
      · exact le_rfl
      · refine absurd ?_ h2
        have := sized_gameEnv (.announce o) st (announceMove_cost hvalid hcalls o st.1) hsz z hz
        have e : sizeAfter N Q₂ (τ ++ [⟨GMove.announce o, z.1⟩]) =
            sizeAfter N Q₂ τ + (Q₂ + openCost) := by
          simp only [sizeAfter, countP_snoc]
          have e1 : isPlant (⟨GMove.announce o, z.1⟩ : (q : GMove choice.n) × q.Answer) = false :=
            rfl
          have e2 : isAnnounce (⟨GMove.announce o, z.1⟩ : (q : GMove choice.n) × q.Answer) =
              true := rfl
          simp only [e1, e2, ↓reduceIte, Bool.false_eq_true, Nat.add_mul, one_mul, add_zero]
          omega
        rw [e]
        exact this
      · exact zero_le
    | iop mv =>
      have hpost : ¬PreOpen (τ ++ [⟨GMove.iop mv, z.1⟩]) := by
        rintro ⟨h, -, -⟩
        rw [countP_snoc] at h
        have e1 : isIop (⟨GMove.iop mv, z.1⟩ : (q : GMove choice.n) × q.Answer) = true := rfl
        rw [e1] at h
        simp at h
      rw [ite_eq_right hpost, add_zero]
      split_ifs with hsome
      · -- the first challenge: the edges are at most the size
        cases mv with
        | sample =>
          have hsz' := sized_gameEnv (.iop .sample) st (sampleMove_cost choice st.1) hsz z hz
          have hedges : z.2.2.1.edges.length ≤ N + Q₂ + 2 ^ 34 := by
            refine hsz'.1.trans ?_
            have hz2 : zkAttempts = 2 := rfl
            simp only [sizeAfter, plantCost, openCost]
            rw [hz2] at hp2
            have a1 := Nat.mul_le_mul_right (2 ^ 32) hp2
            have a2 := Nat.mul_le_mul_right (Q₂ + 2 ^ 10) hp3
            omega
          rw [E.card, ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
          refine (ENNReal.div_le_div_right (Nat.cast_le.mpr hedges) _).trans (le_of_eq ?_)
          rw [natCast_div_two_pow, hitErr]
          exact congrArg ENNReal.ofReal (by push_cast; ring)
        | send x => exact absurd hsome (by simp [sampleOf])
        | grind => exact absurd hsome (by simp [sampleOf])
        | commit shown => exact absurd hsome (by simp [sampleOf])
        | query => exact absurd hsome (by simp [sampleOf])
        | rows opened => exact absurd hsome (by simp [sampleOf])
      · exact zero_le

end LeanPcs.Zk

end
