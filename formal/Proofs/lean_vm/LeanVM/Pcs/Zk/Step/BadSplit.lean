module

public import LeanVM.Pcs.Zk.Step.FixedAnswer

/-!
# The bad histories, in two parts

A bad history of the game (`GBad`) is one with a mismatch (`Mismatch`: an answer to `plant` or to
`announce` that the environment does not give, but for a coincidence of the simulated
permutation), or one whose opening no good challenges complete.

* `coinsOf`: the challenges of level `0` of a history, and `Completes`: challenges that complete
  them after the first fold challenge in `K`. `goodStop`: some good challenges complete them.
* `OpenedIn`: the challenges of the opening of a history are in a set.
* `everBad_gBad`: a history that turns bad has a mismatch or an opening whose challenges no good
  challenges complete. Both are read on the whole history: a mismatch stays, and challenges that
  complete a history complete its prefixes (`Within.of_prefix`).
* `FoldInK`, `opened_of_foldInK`: an opening with a fold challenge of level `0` in `K` has its
  own challenges with a fold challenge in `K`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-! ## The two parts -/

/-- **A mismatch in a history of the game** on `data`. An answer to `plant` gives two different
out-of-domain points, or a point that has not `n + 2` coordinates. Or an answer to `announce`
claims a value that is not the data's at the point, or gives an out-of-domain point that is not
the first of an accepted answer to `plant`. -/
def Mismatch {n : Nat} (data : Vector K (2 ^ n)) (history : GHistory n) : Prop :=
  (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
    (z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) ∨
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ history ∧
      (v ≠ evalWords data p.toList ∨
        ∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
          (z.2.all fun x ↦ !inK x) = true ∧ z.1 ≠ z')

/-! ## Prefixes -/

/-- The script's moves of a prefix of a history are a prefix of its script's moves. -/
theorem iopPart_prefix {n : Nat} {τ' τ : GHistory n} (h : τ' <+: τ) :
    iopPart τ' <+: iopPart τ := by
  obtain ⟨t, rfl⟩ := h
  rw [iopPart, iopPart, List.filterMap_append]
  exact List.prefix_append _ _

/-- A mismatch of a prefix of a history is one of the history. -/
theorem Mismatch.of_prefix {n : Nat} {data : Vector K (2 ^ n)} {τ' τ : GHistory n}
    (hp : τ' <+: τ) (h : Mismatch data τ') : Mismatch data τ := by
  rcases h with ⟨z, hz, h⟩ | ⟨o, p, v, z', hmem, h | ⟨z, hz, h⟩⟩
  · exact .inl ⟨z, hp.subset hz, h⟩
  · exact .inr ⟨o, p, v, z', hp.subset hmem, .inl h⟩
  · exact .inr ⟨o, p, v, z', hp.subset hmem, .inr ⟨z, hp.subset hz, h⟩⟩

/-- **The challenges of level `0` of a history**: its first challenge, its next six, and the
positions of its openings of the committed matrix `0`. -/
def coinsOf (history : History) : Level0Coins where
  epsilon := (challengesOf history).headD 0
  alphas := ((challengesOf history).drop 1).take Whir.initialFold
  queries := history.flatMap fun
    | ⟨.query, opening⟩ =>
      if (show Nat × List Nat from opening).1 = 0 then (show Nat × List Nat from opening).2 else []
    | _ => []

/-- **A history is within its own challenges.** -/
theorem within_coinsOf (history : History) : Within (coinsOf history) history := by
  refine ⟨fun c hc ↦ ?_, fun j c hj hc _ ↦ ?_, fun ps hmem x hx ↦ ?_⟩
  · show c = (challengesOf history).headD 0
    cases hl : challengesOf history with
    | nil => rw [hl] at hc; exact absurd hc (by simp)
    | cons a t =>
      rw [hl] at hc
      simpa using hc.symm
  · show (((challengesOf history).drop 1).take Whir.initialFold)[j]? = some c
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop, Nat.add_comm]
    exact hc
  · show x ∈ history.flatMap _
    exact List.mem_flatMap.mpr ⟨_, hmem, by simpa using hx⟩

/-- **The challenges `coins` complete the challenges `c` of a history after its first fold
challenge in `K`**: the same batching challenge and positions, and each fold challenge of `c`
that is outside `K`, with those before it. -/
def Completes (c coins : Level0Coins) : Prop :=
  coins.epsilon = c.epsilon ∧ coins.queries = c.queries ∧
    ∀ (j : Nat) (x : E), c.alphas[j]? = some x →
      (∀ i ≤ j, ∀ x' : E, c.alphas[i]? = some x' → inK x' = false) → coins.alphas[j]? = some x

/-- Challenges complete themselves. -/
theorem Completes.refl (c : Level0Coins) : Completes c c := ⟨rfl, rfl, fun _ _ h _ ↦ h⟩

/-- **A history is within the challenges that complete its own**, up to its first fold challenge
in `K`. -/
theorem within_of_completes {history : History} {coins : Level0Coins}
    (h : Completes (coinsOf history) coins) : Within coins history := by
  obtain ⟨hε, hq, hα⟩ := h
  have hw := within_coinsOf history
  have key : ∀ j c, j < Whir.initialFold →
      ((challengesOf history)[j + 1]? = some c ↔ (coinsOf history).alphas[j]? = some c) :=
    fun j c hj ↦ by
      show _ ↔ (((challengesOf history).drop 1).take Whir.initialFold)[j]? = some c
      rw [List.getElem?_take_of_lt hj, List.getElem?_drop, Nat.add_comm]
  refine ⟨fun c hc ↦ (hw.1 c hc).trans hε.symm, fun j c hj hc hK ↦ ?_, fun ps hmem x hx ↦ ?_⟩
  · exact hα j c ((key j c hj).mp hc) fun i hi x' hx' ↦
      hK i hi x' ((key i x' (by omega)).mpr hx')
  · rw [hq]
    exact hw.2.2 ps hmem x hx

/-- **Some good challenges complete the challenges `c` of a history.** -/
def goodStop (n logInvRate : Nat) (p : Vector E n) (z : List E) (c : Level0Coins) : Prop :=
  ∃ coins, Completes c coins ∧ good n logInvRate p z coins

/-- Good challenges are good as challenges of a history. -/
theorem good.goodStop {n logInvRate : Nat} {p : Vector E n} {z : List E} {c : Level0Coins}
    (h : good n logInvRate p z c) : goodStop n logInvRate p z c :=
  ⟨c, Completes.refl c, h⟩

/-- **The challenges of the opening of a history are in `B`**: an answer to `announce` gives a
point `p` and an out-of-domain point `z'`, and the challenges of level `0` of the script's moves
of the history (`coinsOf`) are in `B p z'`. -/
def OpenedIn {n : Nat} (B : Vector E n → List E → Level0Coins → Prop) (history : GHistory n) :
    Prop :=
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ history ∧
      B p z' (coinsOf (iopPart history))

/-- **A history of the stopped game that turns bad** has a mismatch, or an opening whose
challenges no good ones complete. -/
theorem everBad_gBad {n logInvRate : Nat} {data : Vector K (2 ^ n)} {τ : GHistory n}
    (h : Rpm.Free.EverBad (GBad logInvRate data) τ) :
    Mismatch data τ ∨ OpenedIn (fun p z' c ↦ ¬goodStop n logInvRate p z' c) τ := by
  obtain ⟨τ', hp, hbad⟩ := h
  rcases hbad with h | ⟨o, p, v, z', hmem, h | h | h⟩
  · exact .inl (Mismatch.of_prefix hp (.inl h))
  · exact .inl (Mismatch.of_prefix hp (.inr ⟨o, p, v, z', hmem, .inl h⟩))
  · exact .inl (Mismatch.of_prefix hp (.inr ⟨o, p, v, z', hmem, .inr h⟩))
  · refine .inr ⟨o, p, v, z', hp.subset hmem, fun ⟨coins, hc, hg⟩ ↦ h ⟨coins, hg, ?_⟩⟩
    exact (within_of_completes hc).of_prefix (iopPart_prefix hp)

/-! ## A fold challenge in `K` -/

/-- **A fold challenge of level `0` of a history of the script's moves is in `K`**: one of the
six challenges after the first. -/
def FoldInK (history : History) : Prop :=
  ∃ (j : Nat) (c : E), j < Whir.initialFold ∧ (challengesOf history)[j + 1]? = some c ∧
    inK c = true

/-- **An opening with a fold challenge of level `0` in `K`** has its own challenges with a fold
challenge in `K`. -/
theorem opened_of_foldInK {n : Nat} {τ : GHistory n} {o : E} {p : Vector E n} {v : E}
    {z' : List E} (hmem : (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ)
    (h : FoldInK (iopPart τ)) :
    OpenedIn (fun _ _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) τ := by
  obtain ⟨j, c, hj, hc, hK⟩ := h
  have hα : (coinsOf (iopPart τ)).alphas[j]? = some c := by
    show (((challengesOf (iopPart τ)).drop 1).take Whir.initialFold)[j]? = some c
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop, Nat.add_comm]
    exact hc
  exact ⟨o, p, v, z', hmem, c, List.mem_of_getElem? hα, hK⟩

/-- A history of the script's moves with a fold challenge of level `0` in `K` is not empty. -/
theorem FoldInK.ne_nil {history : History} (h : FoldInK history) : history ≠ [] := by
  rintro rfl
  obtain ⟨j, c, -, hc, -⟩ := h
  exact absurd hc (by simp [challengesOf])

/-! ## The histories of the strategy -/

/-- **The run with its trace follows its transcript**: every trace and result the run can give
are a transcript that the computation follows to that result. -/
theorem follows_of_mem_support_runTrace {Q σ α : Type} {A : Q → Type}
    (env : (q : Q) → StateT σ ProbComp (A q)) :
    ∀ (c : Rpm.Free Q A α) (s : σ) (y : Rpm.Free.Trace Q A σ × α),
      y ∈ support (c.runTrace env s) → c.Follows y.1.transcript y.2 := by
  intro c
  induction c with
  | pure a =>
    intro s y hy
    rw [Rpm.Free.runTrace_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Rpm.Free.follows_pure_iff.mpr ⟨rfl, rfl⟩
  | query q k ih =>
    intro s y hy
    rw [Rpm.Free.runTrace_query] at hy
    simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image, exists_prop] at hy
    obtain ⟨z, -, y', hy', rfl⟩ := hy
    exact Rpm.Free.follows_query_cons_self_iff.mpr (ih z.1 z.2 y' hy')

/-- **A history of the strategy with a move of the script has an opening**: the script's moves
come after an answer to `announce` that gives a point. -/
theorem announce_mem_of_follows {n : Nat} (pick : Pick n) (logInvRate : Nat) :
    ∀ (masks : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n) (a : Unit),
      (gameStrategy pick logInvRate masks).Follows τ a → iopPart τ ≠ [] →
        ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
          (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ
  | [], τ, a, hf, hne => by
    rw [gameStrategy] at hf
    obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hf
    exact absurd rfl hne
  | m :: rest, τ, a, hf, hne => by
    rw [gameStrategy] at hf
    cases τ with
    | nil => exact absurd hf Rpm.Free.not_follows_query_nil
    | cons y τ' =>
      obtain ⟨z, rfl, hz⟩ := Rpm.Free.after_query_cons_iff.mp hf
      rw [iopPart_cons_plant] at hne
      by_cases hacc : (z.2.all fun x ↦ !inK x) = true
      · have hz' : (attemptMoves pick logInvRate m z.1).Follows τ' a := by
          simp only [hacc, ↓reduceIte] at hz
          exact hz
        rw [attemptMoves] at hz'
        cases τ' with
        | nil => exact absurd hz' Rpm.Free.not_follows_query_nil
        | cons y' τ'' =>
          obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hz'
          rw [iopPart_cons_announce] at hne
          rcases r with _ | ⟨p, v, z'⟩
          · rw [openingMoves] at hr
            obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hr
            exact absurd rfl hne
          · exact ⟨_, p, v, z', List.mem_cons_of_mem _ List.mem_cons_self⟩
      · have hz' : (gameStrategy pick logInvRate rest).Follows τ' a := by
          simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hz
          exact hz
        obtain ⟨o, p, v, z', hmem⟩ := announce_mem_of_follows pick logInvRate rest τ' a hz' hne
        exact ⟨o, p, v, z', List.mem_cons_of_mem _ hmem⟩

end LeanPcs.Zk

end
