module

public import LeanVM.Privacy.Native.Chains

/-!
# Fresh programmed calls

Proposition N.3.5 of `doc/zk/recursion/paper/10-native.md`: on a record where the good events
hold, every programmed call (a duplex step at main position at least four) asks an input the
record does not hold, so the programmed world and the memoized world agree on it.

The good events are predicates of the labelled record (Definition N.3.3):

* `Cap` and `Dig` (`Chains.lean`): distinct inputs have distinct nonzero capacities and distinct
  digests;
* `Sep seed`: no recorded block at position at least four of a padded hash belongs to a message
  whose first block is the seed block, the first block of every attempt's duplex string. For the
  honest prover this is the paper's `Sep` with F3 and F4: the messages of at least four blocks
  are the IV's and the first tree's leaves, whose first blocks begin with `c_TAG` and
  `(0, 0, 0, row[0])`, and the seed block begins with the IV;
* `RootChains`: the fourth call of every attempt holds, through `rootOf`, the root of its first
  tree, the top of a digest path (`DigestPath`, the leftmost Merkle path, each node's digest read
  from its parent's string by `left`) of `d` strings ending at the attempt's leaf at position
  zero (`leaf a`), N.1.8;
* `Leaf0 leaf A`: the attempts in `A` have distinct leaves at position zero.

Under `Cap` and `Dig` two digest paths with the same top and length are equal
(`digestPath_unique`), which carries the equality of two attempts' roots down to their leaves.
`fresh_of_good` is the proposition for a record that fits its labels (`Chained`), given that the
call is new among the earlier duplex steps of its own attempt (`OwnFresh`). The labelled querier
of a structured querier with distinct candidates (`SQ.Cands`) gives `OwnFresh` by construction
(`SQ.toL_ownFresh`), so `SQ.toL_fresh` states the proposition for every programmed call it
asks. That the specification's prover satisfies `RootChains`, starts every attempt at the seed
block and has distinct candidates, and that the good events are likely, are later stages.
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Semantics LeanVM.Protocol

/-! ## Digest paths -/

section Paths

variable {σ : List (KeccakState × KeccakState)}

/-- **A digest path** (N.3.5, the leftmost path of a Merkle tree), top first: every string is
evaluated, the digest of the first one's output is `r`, and the digest of each next one's output
is what `left` reads from the string before it. -/
def DigestPath (σ : List (KeccakState × KeccakState)) (left : List Block → Digest256) :
    List (List Block) → Digest256 → Prop
  | [], _ => True
  | c :: cs, r => c ≠ [] ∧ Done σ c ∧ digestOf (outAt σ c) = r ∧ DigestPath σ left cs (left c)

/-- An evaluated nonempty string: the record holds its input, which it answers with the
string's output, and its proper prefixes are evaluated. -/
theorem done_pair {c : List Block} (hne : c ≠ []) (hd : Done σ c) :
    (inAt σ c, outAt σ c) ∈ σ ∧ Eval σ c := by
  match c, hne, hd with
  | b :: t, _, hd => exact ⟨look_mem (done_iff.mp hd).1, (done_iff.mp hd).2⟩

/-- **Digest paths are unique** under `Cap` and `Dig`: two of the same length with the same top
digest are equal. Equal digests come from equal inputs (`Dig`), equal inputs from equal strings
(`unique_chains`), and equal strings give the next digests. -/
theorem digestPath_unique {left : List Block → Digest256} (hc : Cap σ) (hd : Dig σ) :
    ∀ {p p' : List (List Block)} {r : Digest256}, DigestPath σ left p r →
      DigestPath σ left p' r → p.length = p'.length → p = p'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, hl => absurd hl (by simp)
  | _ :: _, [], _, _, _, hl => absurd hl (by simp)
  | c :: cs, c' :: cs', _, ⟨hne, hdn, hdig, hp⟩, ⟨hne', hdn', hdig', hp'⟩, hl => by
    obtain ⟨hm, he⟩ := done_pair hne hdn
    obtain ⟨hm', he'⟩ := done_pair hne' hdn'
    have hin : inAt σ c = inAt σ c' := by
      by_contra hne''
      exact hd _ hm _ hm' hne'' (hdig.trans hdig'.symm)
    obtain rfl := unique_chains hc hne hne' he he' hin
    rw [digestPath_unique hc hd hp hp' (by simpa using hl)]

end Paths

/-! ## Good events -/

/-- **First-block separation** (Definition N.3.3 `Sep`, with F3 and F4): no recorded block at
position at least four of a padded hash belongs to a message whose first block is `seed`. -/
def Sep (seed : Block) (ρ : List (Label × KeccakState × KeccakState)) : Prop :=
  ∀ e ∈ ρ, ∀ m j, e.1 = .blk m j → 4 ≤ j → (blocks m).head? ≠ some seed

/-- **`Leaf0`** (Definition N.3.3): the attempts of `A` have distinct leaves at position zero. -/
def Leaf0 (leaf : Nat → List Block) (A : Set Nat) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → leaf a ≠ leaf a'

/-- **The root chain of attempt `a`** at its duplex string `s` (N.1.8): the input of its fourth
main call, at the length-four prefix of `s`, holds through `rootOf` the top of a digest path of
`d` strings whose last is `leaf a`, the string of its first tree's leaf at position zero. -/
def RootChain (left : List Block → Digest256) (rootOf : KeccakState → Digest256) (d : Nat)
    (leaf : Nat → List Block) (σ : List (KeccakState × KeccakState)) (a : Nat)
    (s : List Block) : Prop :=
  ∃ p, p.length = d ∧ p.getLast? = some (leaf a) ∧
    DigestPath σ left p (rootOf (inAt σ (s.drop (s.length - 4))))

/-- **The root chains of a call and of the recorded duplex steps** (N.1.8): attempt `a` at the
string `s`, and every recorded duplex step at main position at least four, belong to attempts
of `A` and have their root chains in the record. -/
def RootChains (left : List Block → Digest256) (rootOf : KeccakState → Digest256) (d : Nat)
    (leaf : Nat → List Block) (A : Set Nat) (ρ : List (Label × KeccakState × KeccakState))
    (a : Nat) (s : List Block) : Prop :=
  (a ∈ A ∧ RootChain left rootOf d leaf (pairsOf ρ) a s) ∧
    ∀ e ∈ ρ, ∀ a' c' s', e.1 = .main a' c' s' → 4 ≤ s'.length →
      a' ∈ A ∧ RootChain left rootOf d leaf (pairsOf ρ) a' s'

/-- **A new string within its attempt**: no recorded duplex step of attempt `a` has the
string `s`. -/
def OwnFresh (ρ : List (Label × KeccakState × KeccakState)) (a : Nat) (s : List Block) : Prop :=
  ∀ e ∈ ρ, ∀ c' s', e.1 = .main a c' s' → s' ≠ s

/-! ## Freshness -/

/-- **Freshness** (Proposition N.3.5). On a labelled record that fits its labels, a duplex step
of attempt `a` at main position at least four, whose input `x` is that of its string `s`
beginning with the seed block and new within its attempt, asks an input the record does not
hold, when `Cap`, `Dig`, `Sep`, `Leaf0` and the root chains hold. -/
theorem fresh_of_good {seed : Block} {left : List Block → Digest256}
    {rootOf : KeccakState → Digest256} {d : Nat} {leaf : Nat → List Block} {A : Set Nat}
    {ρ : List (Label × KeccakState × KeccakState)} {a : Nat} {s : List Block} {x : KeccakState}
    (hρ : Chained ρ) (hx : Fits (pairsOf ρ) s x) (h4 : 4 ≤ s.length)
    (hseed : s.getLast? = some seed) (hown : OwnFresh ρ a s) (hcap : Cap (pairsOf ρ))
    (hdig : Dig (pairsOf ρ)) (hsep : Sep seed ρ) (hleaf : Leaf0 leaf A)
    (hroot : RootChains left rootOf d leaf A ρ a s) : x ∉ (pairsOf ρ).map Prod.fst := by
  intro hmem
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hmem
  obtain ⟨⟨ℓ', x', y'⟩, he, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hne, hev, hin⟩ := hρ _ he
  obtain ⟨hne', hev', hxs⟩ := hx
  -- by unique chains the recorded call has the same string
  have hstr : ℓ'.str = s :=
    unique_chains hcap hne hne' hev hev' (hin.symm.trans (hpx.trans hxs))
  cases ℓ' with
  | blk m j =>
    -- a hash block: its message would start with the seed block
    have hlen : 4 ≤ min j (blocks m).length := by
      simpa [Label.str, ← hstr, List.length_take] using h4
    have hj : 4 ≤ j := le_trans hlen (min_le_left _ _)
    have hhead : (blocks m).head? = some seed := by
      have h := hseed
      rw [← hstr, Label.str, List.getLast?_reverse, List.head?_take] at h
      simpa [show j ≠ 0 by omega] using h
    exact hsep _ he m j rfl hj hhead
  | main a' c' s' =>
    simp only [Label.str] at hstr
    subst hstr
    by_cases ha : a' = a
    · -- an earlier step of the same attempt
      subst ha
      exact hown _ he c' s' rfl rfl
    · -- a step of another attempt: the roots, hence the leaves at position zero, agree
      obtain ⟨⟨hA, p₁, hl₁, hlast₁, hp₁⟩, hall⟩ := hroot
      obtain ⟨hA', p₂, hl₂, hlast₂, hp₂⟩ := hall _ he a' c' s' rfl h4
      obtain rfl := digestPath_unique hcap hdig hp₂ hp₁ (hl₂.trans hl₁.symm)
      exact hleaf a' hA' a hA ha (Option.some.inj (hlast₂.symm.trans hlast₁))

/-! ## The labelled querier's programmed calls -/

section Interpretation

variable {β : Type}

/-- The recorded duplex steps of attempt `a` come before the call at the state `y` of string
`s`: a shorter string, or a failed candidate at `y` whose rate is in `rs`. -/
def Prior (a : Nat) (y : KeccakState) (s : List Block) (rs : List Rate)
    (ρ : List (Label × KeccakState × KeccakState)) : Prop :=
  ∀ e ∈ ρ, ∀ c' s', e.1 = .main a c' s' →
    s'.length ≤ s.length ∨ ∃ r ∈ rs, s' = duplexBlock r y :: s

/-- A record whose new entries are hash blocks keeps the recorded duplex steps prior. -/
theorem Prior.of_blk {a : Nat} {y : KeccakState} {s : List Block} {rs : List Rate}
    {ρ₀ ρ : List (Label × KeccakState × KeccakState)} (h : Prior a y s rs ρ₀)
    (hρ : ∀ e ∈ ρ, e ∈ ρ₀ ∨ ∃ m j, e.1 = .blk m j) : Prior a y s rs ρ := by
  intro e he c' s' hl
  rcases hρ e he with he | ⟨m, j, hb⟩
  · exact h e he c' s' hl
  · exact absurd (hb.symm.trans hl) (by simp)

namespace SQ

/-- From a state whose recorded duplex steps of attempt `a` are prior, with distinct
candidates, the labelled querier asks hash blocks and duplex steps of attempt `a` whose strings
are new within the attempt. -/
theorem toLAt_ownFresh (a : Nat) (q : SQ β) :
    ∀ (y : KeccakState) (s : List Block) (c : Nat) (rs : List Rate)
      (ρ₀ : List (Label × KeccakState × KeccakState)), q.Cands rs → Prior a y s rs ρ₀ →
      ∀ ℓ x ρ, (q.toLAt a y s c).Reach ρ₀ ℓ x ρ →
        (∃ m j, ℓ = .blk m j) ∨ ∃ c' s', ℓ = .main a c' s' ∧ OwnFresh ρ a s' := by
  induction q with
  | done b => intro _ _ _ _ _ _ _ _ _ _ h; cases h
  | hash m k ih =>
    intro y s c rs ρ₀ hq hpr ℓ x ρ h
    rcases LQuerier.Reach.bind_cases h with h | ⟨d, ρ₁, he, h⟩
    · exact Or.inl (absorbQ_reach_blk m 0 (blocks m) zeroState h)
    · exact ih d y s c rs ρ₁ (hq d) (hpr.of_blk (absorbQ_ends m 0 (blocks m) zeroState he))
        ℓ x ρ h
  | duplex r adv k ih =>
    intro y s c rs ρ₀ hq hpr ℓ x ρ h
    obtain ⟨hr, hk⟩ := hq
    -- the earlier entries of attempt `a` stay prior after this step, whatever it records
    have hadv : ∀ z, Prior a z (duplexBlock r y :: s) [] ρ₀ := fun z e he c' s' hl ↦ by
      rcases hpr e he c' s' hl with h | ⟨r', _, rfl⟩
      · exact Or.inl (by simp only [List.length_cons]; omega)
      · exact Or.inl (by simp)
    have hstay : Prior a y s (r :: rs) ρ₀ := fun e he c' s' hl ↦ by
      rcases hpr e he c' s' hl with h | ⟨r', hr', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', h⟩
    cases h with
    | now =>
      refine Or.inr ⟨c, _, rfl, fun e he c' s' hl hs ↦ ?_⟩
      rcases hpr e he c' s' hl with h | ⟨r', hr', rfl⟩
      · rw [hs, List.length_cons] at h
        omega
      · exact hr (duplexBlock_inj (List.cons.inj hs).1 ▸ hr')
    | old p hp h =>
      revert h
      cases hz : adv p.2 <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] <;> intro h
      · exact ih p.2 y s (c + 1) (r :: rs) ρ₀ (by simpa [hz] using hk p.2) hstay ℓ x ρ h
      · exact ih p.2 p.2 _ 0 [] ρ₀ (by simpa [hz] using hk p.2) (hadv p.2) ℓ x ρ h
    | new z hp h =>
      revert h
      cases hz : adv z <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] <;> intro h
      · refine ih z y s (c + 1) (r :: rs) _ (by simpa [hz] using hk z) ?_ ℓ x ρ h
        intro e he c' s' hl
        rcases List.mem_cons.mp he with rfl | he
        · cases hl
          exact Or.inr ⟨r, List.mem_cons_self .., rfl⟩
        · exact hstay e he c' s' hl
      · refine ih z z _ 0 [] _ (by simpa [hz] using hk z) ?_ ℓ x ρ h
        intro e he c' s' hl
        rcases List.mem_cons.mp he with rfl | he
        · cases hl
          exact Or.inl le_rfl
        · exact hadv z e he c' s' hl

/-- **Own freshness** (N.1.7): with distinct candidates, the labelled querier of attempt `a`,
walked from a record with no duplex step of attempt `a`, asks hash blocks and duplex steps of
attempt `a` whose strings are new within the attempt. -/
theorem toL_ownFresh (a : Nat) (q : SQ β) (hq : q.Cands [])
    {ρ₀ ρ : List (Label × KeccakState × KeccakState)} {ℓ : Label} {x : KeccakState}
    (h0 : ∀ e ∈ ρ₀, ∀ c s, e.1 ≠ .main a c s) (h : (q.toL a).Reach ρ₀ ℓ x ρ) :
    (∃ m j, ℓ = .blk m j) ∨ ∃ c' s', ℓ = .main a c' s' ∧ OwnFresh ρ a s' :=
  toLAt_ownFresh a q zeroState [] 0 [] ρ₀ hq (fun e he c s hl ↦ absurd hl (h0 e he c s)) ℓ x ρ h

/-- **Every programmed call of the labelled querier is fresh** (Proposition N.3.5). Let `q`
have distinct candidates, and walk the labelled querier of attempt `a` from a chained record
with no duplex step of attempt `a`. At a programmed call whose string begins with the seed
block, if `Cap`, `Dig`, `Sep`, `Leaf0` and the root chains hold of the record, the record does
not hold its input. -/
theorem toL_fresh (a : Nat) (q : SQ β) (hq : q.Cands []) {seed : Block}
    {left : List Block → Digest256} {rootOf : KeccakState → Digest256} {d : Nat}
    {leaf : Nat → List Block} {A : Set Nat} {ρ₀ ρ : List (Label × KeccakState × KeccakState)}
    {ℓ : Label} {x : KeccakState} (hρ₀ : Chained ρ₀) (h0 : ∀ e ∈ ρ₀, ∀ c s, e.1 ≠ .main a c s)
    (h : (q.toL a).Reach ρ₀ ℓ x ρ) (hP : ℓ.programmed = true)
    (hseed : ℓ.str.getLast? = some seed) (hcap : Cap (pairsOf ρ)) (hdig : Dig (pairsOf ρ))
    (hsep : Sep seed ρ) (hleaf : Leaf0 leaf A)
    (hroot : RootChains left rootOf d leaf A ρ a ℓ.str) : x ∉ (pairsOf ρ).map Prod.fst := by
  rcases toL_ownFresh a q hq h0 h with ⟨m, j, rfl⟩ | ⟨c', s', rfl, hown⟩
  · exact absurd hP (by simp [Label.programmed])
  · have h4 : 4 ≤ s'.length := by simpa [Label.programmed] using hP
    exact fresh_of_good (toL_chained a q hρ₀ h) (toL_fits a q _ _ _ _ h) h4 hseed hown hcap
      hdig hsep hleaf hroot

end SQ

end Interpretation

end LeanVM.Privacy
