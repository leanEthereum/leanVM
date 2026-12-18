module

public import LeanVM.Pcs.Zk.Step.M1Env

/-!
# `M1` is a guess that hits a hidden leaf, or a bad history

`m1On_hits`: on the support of the strategy's run over `quietBase` and of the end of the game, if
the last log has `M1On` for some leaves and at most `N` queries of `H`, then one of four holds.

* A query of `H` of the first log, made before the masks are drawn, is one of the leaves.
* A step of the run makes a query of `H` that hits (`leafHit`): it is one of the leaves, and the
  history before the step, which is not bad, and the move do not send it for the tree of level
  `0`.
* The end of the game makes such a query, after the whole history.
* The history turns bad (`LeafBad`).

The queries of each kind are cut at `N`, which loses none when the last log has at most `N`.
-/

@[expose] public section

namespace Rpm.Free

open OracleComp

variable {Q : Type} {A : Q → Type} {α σ : Type}

/-- **A step of the run satisfies `H`, or the run keeps `J`.** If from a state with `J` every step
the environment can take satisfies `H` or keeps `J`, then every trace of the run from a state with
`J` has a step that satisfies `H` or ends in a state with `J`. -/
theorem any_or_inv_of_mem_support (env : (q : Q) → StateT σ ProbComp (A q))
    (J : Transcript Q A → σ → Prop) (H : Transcript Q A → (q : Q) → σ → A q → σ → Prop)
    (hstep : ∀ τ q s, J τ s → ∀ z ∈ support ((env q).run s),
      H τ q s z.1 z.2 ∨ J (τ ++ [⟨q, z.1⟩]) z.2)
    (c : Free Q A α) (s : σ) (hs : J [] s) :
    ∀ y ∈ support (c.runTrace env s),
      Trace.Any H s y.1 ∨ J (Trace.transcript y.1) (Trace.finalState s y.1) := by
  induction c generalizing J H s with
  | pure a =>
    intro y hy
    rw [runTrace_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact .inr hs
  | query q k ih =>
    intro y hy
    rw [runTrace_query, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rw [support_map, Set.mem_image] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    rcases hstep [] q s hs z hz with h | h
    · exact .inl (.inl h)
    · rcases ih z.1 (fun τ ↦ J (⟨q, z.1⟩ :: τ)) (fun τ ↦ H (⟨q, z.1⟩ :: τ))
        (fun τ q' s' hJ z' hz' ↦ hstep (⟨q, z.1⟩ :: τ) q' s' hJ z' hz') z.2 h y' hy' with h' | h'
      · exact .inl (.inr h')
      · exact .inr h'

end Rpm.Free

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## Logs -/

theorem hashedOf_append (a b : List LazyEvent) : hashedOf (a ++ b) = hashedOf a ++ hashedOf b :=
  List.filterMap_append

theorem mem_hashedOf {g : Bytes} {w : List LazyEvent} :
    g ∈ hashedOf w ↔ LazyEvent.hashed g ∈ w := by
  induction w with
  | nil => simp [hashedOf]
  | cons e t ih =>
    have h : hashedOf (e :: t) = hashedOf [e] ++ hashedOf t := hashedOf_append [e] t
    rw [h, List.mem_append, ih, List.mem_cons]
    cases e <;> simp [hashedOf]

/-- **`M1On` on a log with more events**, appended by a step that makes queries of `H` only or
programs points only, and with no `M1On` before: one of the queries of `H` of the step is one of
the leaves, and no event of the log opens it. -/
theorem m1On_append {leaves : List Bytes} {log w : List LazyEvent}
    (hM : M1On leaves (log ++ w)) (hnot : ¬M1On leaves log) (hw : AllHashed w ∨ AllOpened w) :
    ∃ g, g ∈ hashedOf w ∧ g ∈ leaves ∧ LazyEvent.opened g ∉ log ++ w := by
  obtain ⟨g, before, after, hlog, hopen, hg⟩ := hM
  rcases List.append_eq_append_iff.mp hlog with ⟨a', rfl, hw'⟩ | ⟨c', hlog', hc'⟩
  · have hmem : LazyEvent.hashed g ∈ w := by rw [hw']; simp
    have hall : AllHashed w := by
      rcases hw with h | h
      · exact h
      · obtain ⟨d, hd⟩ := h _ hmem
        exact nomatch hd
    refine ⟨g, mem_hashedOf.mpr hmem, hg, fun hmem' ↦ ?_⟩
    rcases List.mem_append.mp hmem' with h | h
    · exact hopen (List.mem_append_left _ h)
    · obtain ⟨d, hd⟩ := hall _ h
      exact nomatch hd
  · rcases c' with _ | ⟨e, c''⟩
    · rw [List.append_nil] at hlog'
      subst hlog'
      have hw' : w = LazyEvent.hashed g :: after := by simpa using hc'.symm
      have hmem : LazyEvent.hashed g ∈ w := by rw [hw']; simp
      have hall : AllHashed w := by
        rcases hw with h | h
        · exact h
        · obtain ⟨d, hd⟩ := h _ hmem
          exact nomatch hd
      refine ⟨g, mem_hashedOf.mpr hmem, hg, fun hmem' ↦ ?_⟩
      rcases List.mem_append.mp hmem' with h | h
      · exact hopen h
      · obtain ⟨d, hd⟩ := hall _ h
        exact nomatch hd
    · obtain ⟨rfl, -⟩ := List.cons.inj hc'
      exact absurd ⟨g, before, c'', hlog', hopen, hg⟩ hnot

/-! ## The hits -/

/-- **The queries of `H` that a step appends to the log**, cut so that the log holds at most `N`
with them. -/
def stepGuesses {n : Nat} (N : Nat) (s s' : GameState n × (RomSim × QState)) : List Bytes :=
  (hashedOf ((logOf s').drop (logOf s).length)).take (N - (hashedOf (logOf s)).length)

/-- **A guess hits**, for given leaves, after a history and a move: the history is not bad, the
guess is one of the leaves, and the history and the move do not send it for the tree of level
`0`. -/
def leafHit {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (leaves : List Bytes)
    (τ : GHistory n) (q : GMove n) (g : Bytes) : Prop :=
  ¬LeafBad logInvRate data τ ∧ g ∈ leaves ∧ ¬SentRowAt τ q g

/-- **A guess hits at the end**, after a whole history: the history is not bad, the guess is one
of the leaves, and the history does not send it for the tree of level `0`. -/
def leafHitEnd {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (leaves : List Bytes)
    (τ : GHistory n) (g : Bytes) : Prop :=
  ¬LeafBad logInvRate data τ ∧ g ∈ leaves ∧ ¬SentRow τ g

/-- **The queries of `H` that the end of the game appends to the log**, at most `N` of them. -/
def endGuesses {n : Nat} (N : Nat) (s : GameState n × (RomSim × QState))
    (out : Bool × (RomSim × QState)) : List Bytes :=
  (hashedOf (out.2.2.2.drop (logOf s).length)).take N

/-- **What the run keeps until a guess hits**: `EnvInv`, and no `M1On` in the log if it has at
most `N` queries of `H`. -/
def M1Inv {n : Nat} (N : Nat) (leaves : List Bytes) (τ : GHistory n)
    (s : GameState n × (RomSim × QState)) : Prop :=
  EnvInv τ s ∧ ((hashedOf (logOf s)).length ≤ N → ¬M1On leaves (logOf s))

/-- **A step keeps `M1Inv`, unless the history is bad or a guess of the step hits.** -/
theorem m1Inv_step (choice : ZeroKnowledgeChoice) (N : Nat) (leaves : List Bytes)
    (τ : GHistory choice.n) (q : GMove choice.n) (s : GameState choice.n × (RomSim × QState))
    (h : M1Inv N leaves τ s) :
    ∀ z ∈ support ((gameEnv quietBase choice q).run s),
      (LeafBad choice.logInvRate choice.data τ ∨ ∃ g ∈ stepGuesses N s z.2,
        leafHit choice.logInvRate choice.data leaves τ q g) ∨
      M1Inv N leaves (τ ++ [⟨q, z.1⟩]) z.2 := by
  intro z hz
  obtain ⟨hinv, w, hw, hkind⟩ := envInv_step choice τ q s h.1 z hz
  by_cases hbad : LeafBad choice.logInvRate choice.data τ
  · exact .inl (.inl hbad)
  by_cases hhit : ∃ g ∈ stepGuesses N s z.2, leafHit choice.logInvRate choice.data leaves τ q g
  · exact .inl (.inr hhit)
  refine .inr ⟨hinv, fun hcount hM ↦ ?_⟩
  rw [hw, hashedOf_append, List.length_append] at hcount
  rw [hw] at hM
  obtain ⟨g, hgw, hg, hopen⟩ := m1On_append hM (h.2 (by omega)) hkind
  refine hhit ⟨g, ?_, hbad, hg, fun hsent ↦ hopen ?_⟩
  · rw [stepGuesses, hw, List.drop_left, List.take_of_length_le (by omega)]
    exact hgw
  · rw [← hw]
    exact hinv.1 g ((sentRow_concat_iff τ q z.1 g).mpr hsent)

/-- **`M1On` after the end of the game is a guess of the end that hits, or a bad history**, from
a state with `M1Inv`. -/
theorem m1Inv_end (choice : ZeroKnowledgeChoice) (N : Nat) (leaves : List Bytes)
    (τ : GHistory choice.n) (s : GameState choice.n × (RomSim × QState))
    (h : M1Inv N leaves τ s) (out : Bool × (RomSim × QState))
    (hout : out ∈ support (gamePost quietBase choice ((), s))) (hM : M1On leaves out.2.2.2)
    (hN : (hashedOf out.2.2.2).length ≤ N) :
    LeafBad choice.logInvRate choice.data τ ∨
      ∃ g ∈ endGuesses N s out, leafHitEnd choice.logInvRate choice.data leaves τ g := by
  obtain ⟨w, hw, hall⟩ := gamePost_log choice ((), s) out hout
  have hw' : out.2.2.2 = logOf s ++ w := hw
  by_cases hbad : LeafBad choice.logInvRate choice.data τ
  · exact .inl hbad
  rw [hw', hashedOf_append, List.length_append] at hN
  rw [hw'] at hM
  obtain ⟨g, hgw, hg, hopen⟩ := m1On_append hM (h.2 (by omega)) (.inl hall)
  refine .inr ⟨g, ?_, hbad, hg, fun hsent ↦ hopen (List.mem_append_left _ (h.1.1 g hsent))⟩
  rw [endGuesses, hw', List.drop_left, List.take_of_length_le (by omega)]
  exact hgw

/-- A step of a trace satisfies one of two predicates exactly when a step satisfies the first or
a step satisfies the second. -/
theorem any_or_iff {Q σ : Type} {A : Q → Type}
    {H₁ H₂ : Rpm.Free.Transcript Q A → (q : Q) → σ → A q → σ → Prop} {s : σ}
    {T : Trace Q A σ} :
    Trace.Any (fun τ q s r s' ↦ H₁ τ q s r s' ∨ H₂ τ q s r s') s T ↔
      Trace.Any H₁ s T ∨ Trace.Any H₂ s T := by
  simp only [Trace.any_iff_exists]
  constructor
  · rintro ⟨T₁, x, T₂, hT, h | h⟩
    · exact .inl ⟨T₁, x, T₂, hT, h⟩
    · exact .inr ⟨T₁, x, T₂, hT, h⟩
  · rintro (⟨T₁, x, T₂, hT, h⟩ | ⟨T₁, x, T₂, hT, h⟩)
    · exact ⟨T₁, x, T₂, hT, .inl h⟩
    · exact ⟨T₁, x, T₂, hT, .inr h⟩

/-- A step of a trace whose history before it is bad makes the history of the trace turn bad. -/
theorem everBad_of_any {Q σ : Type} {A : Q → Type} {bad : Rpm.Free.Transcript Q A → Prop} {s : σ}
    {T : Trace Q A σ} (h : Trace.Any (fun τ _ _ _ _ ↦ bad τ) s T) :
    Rpm.Free.EverBad bad (Trace.transcript T) := by
  obtain ⟨T₁, x, T₂, hT, hbad⟩ := Trace.any_iff_exists.mp h
  subst hT
  refine ⟨Trace.transcript T₁, ?_, hbad⟩
  simp only [Trace.transcript, List.map_append]
  exact List.prefix_append _ _

/-- **`M1On` is a guess that hits a hidden leaf, or a bad history.** On the support of a run over
`quietBase` and of the end of the game, if the last log has `M1On` for some leaves and at most `N`
queries of `H`: a query of `H` of the first log is one of the leaves, or a guess of a step hits,
or a guess of the end hits, or the history turns bad. -/
theorem m1On_hits (choice : ZeroKnowledgeChoice) (N : Nat) (leaves : List Bytes)
    (s₀ : GameState choice.n × (RomSim × QState))
    (c : Rpm.Free (GMove choice.n) GMove.Answer Unit)
    (y : Trace (GMove choice.n) GMove.Answer (GameState choice.n × (RomSim × QState)) × Unit)
    (hy : y ∈ support (c.runTrace (gameEnv quietBase choice) s₀))
    (out : Bool × (RomSim × QState))
    (hout : out ∈ support (gamePost quietBase choice ((), Trace.finalState s₀ y.1)))
    (hM : M1On leaves out.2.2.2) (hN : (hashedOf out.2.2.2).length ≤ N) :
    (∃ g ∈ (hashedOf (logOf s₀)).take N, g ∈ leaves) ∨
      Trace.Any (fun τ q s _ s' ↦ ∃ g ∈ stepGuesses N s s',
        leafHit choice.logInvRate choice.data leaves τ q g) s₀ y.1 ∨
      (∃ g ∈ endGuesses N (Trace.finalState s₀ y.1) out,
        leafHitEnd choice.logInvRate choice.data leaves (Trace.transcript y.1) g) ∨
      Rpm.Free.EverBad (LeafBad choice.logInvRate choice.data) (Trace.transcript y.1) := by
  by_cases h0 : (hashedOf (logOf s₀)).length ≤ N → ¬M1On leaves (logOf s₀)
  · rcases Rpm.Free.any_or_inv_of_mem_support (gameEnv quietBase choice) (M1Inv N leaves)
      (fun τ q s _ s' ↦ LeafBad choice.logInvRate choice.data τ ∨ ∃ g ∈ stepGuesses N s s',
        leafHit choice.logInvRate choice.data leaves τ q g)
      (m1Inv_step choice N leaves) c s₀ ⟨envInv_nil s₀, h0⟩ y hy with h | h
    · rcases any_or_iff.mp h with h | h
      · exact .inr (.inr (.inr (everBad_of_any h)))
      · exact .inr (.inl h)
    · rcases m1Inv_end choice N leaves _ _ h out hout hM hN with h | h
      · exact .inr (.inr (.inr ⟨_, List.prefix_refl _, h⟩))
      · exact .inr (.inr (.inl h))
  · rw [Classical.not_imp, not_not] at h0
    obtain ⟨hlen, g, before, after, hlog, -, hg⟩ := h0
    refine .inl ⟨g, ?_, hg⟩
    rw [List.take_of_length_le hlen]
    exact mem_hashedOf.mpr (by rw [hlog]; simp)

end LeanPcs.Zk

end
