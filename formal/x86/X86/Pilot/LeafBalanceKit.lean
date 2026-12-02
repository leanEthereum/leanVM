module

public import X86.Pilot.LeafBalanceCuts
public import X86.Pilot.StackOpenSpec

/-!
# `prove_balance`: the transcript at the cuts

`ContO` through the model's program: the entry's (`ContO.init`, from the precondition's run), a prefix run (`bind`),
the end (`done`); and the model's unfoldings each step moves along: the roots' sends before the layers, a layer's
start and end, a round, a boundary tree, the bytecode share.
-/

namespace X86.Pilot.LeafBalanceKit

open X86 X86.Model X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceCuts
open X86.Pilot.StackOpenSpec (Runs.det Runs.bind Runs.bind_of)

@[expose] public section

/-! ## `ContO` -/

/-- **The entry's**: a program with a run continues itself. -/
theorem ContO.init {whole : Mv Out} {s0 : PS} (h : ∃ r s', Runs whole s0 r s') : ContO whole s0 whole s0 :=
  ⟨h, fun _ _ h => h⟩

/-- **Through a prefix**: if the rest is `P` then `f`, and `P` runs from `σ` to `σ'` with result `a`, the cut after
it continues `f a`. -/
theorem ContO.bind {whole : Mv Out} {s0 : PS} {α : Type} {P : Mv α} {f : α → Mv Out} {σ σ' : PS} {a : α}
    (hc : ContO whole s0 (P.bind f) σ) (hp : Runs P σ a σ') : ContO whole s0 (f a) σ' := by
  obtain ⟨⟨r, s', hs'⟩, hall⟩ := hc
  obtain ⟨a1, s1, h1, h2⟩ := Runs.bind hs'
  obtain ⟨rfl, rfl⟩ := Runs.det hp h1
  exact ⟨⟨r, s', h2⟩, fun r s'' h => hall r s'' (Runs.bind_of hp h)⟩

/-- A prefix of the rest has a run. -/
theorem ContO.prefix {whole : Mv Out} {s0 : PS} {α : Type} {P : Mv α} {f : α → Mv Out} {σ : PS}
    (hc : ContO whole s0 (P.bind f) σ) : ∃ a σ', Runs P σ a σ' := by
  obtain ⟨⟨r, s', hs'⟩, _⟩ := hc
  obtain ⟨a, s1, h1, _⟩ := Runs.bind hs'
  exact ⟨a, s1, h1⟩

/-- A rest equal to another. -/
theorem ContO.congr {whole : Mv Out} {s0 : PS} {P Q : Mv Out} {σ : PS} (hc : ContO whole s0 P σ) (h : P = Q) :
    ContO whole s0 Q σ := h ▸ hc

/-- **The end**: the rest returned `r`, the state is one of `whole`'s ends with result `r`. -/
theorem ContO.done {whole : Mv Out} {s0 : PS} {r : Out} {σ : PS} (hc : ContO whole s0 (.ret r) σ) :
    Runs whole s0 r σ := hc.2 r σ .ret

/-- An assertion that has a run holds. -/
theorem assertM_true {b : Bool} {σ σ' : PS} {u : Unit} (h : Runs (assertM b) σ u σ') : b = true := by
  cases b with
  | true => rfl
  | false =>
    simp only [assertM, stuck, Bool.false_eq_true, ↓reduceIte] at h
    cases h with
    | grindN _ hb64 _ _ _ => exact absurd hb64 (by decide)

/-- A true assertion runs, changing nothing. -/
theorem assertM_run {σ : PS} : Runs (assertM true) σ () σ := .ret

/-- A sample leaves the pending count, or empties it. -/
theorem sample_n {s s' : PS} {c : V} (h : Runs Mv.sampleE s c s') : s'.t.n = s.t.n ∨ s'.t.n = 0 := by
  cases h with
  | sampleHeld hg h => cases h; exact .inl rfl
  | sampleNew hg h => cases h; exact .inr rfl

/-! ## The model's unfoldings -/

/-- `bind` is associative. -/
theorem bind_assoc {α β γ : Type} (P : Mv α) (f : α → Mv β) (g : β → Mv γ) :
    (P.bind f).bind g = P.bind fun a => (f a).bind g := by
  induction P with
  | ret a => rfl
  | send x k ih => simp only [Mv.bind, ih]
  | sample k ih => simp only [Mv.bind, ih]
  | grind b k ih => simp only [Mv.bind, ih]
  | grindS b k ih => simp only [Mv.bind, ih]
  | hint ps k ih => simp only [Mv.bind, ih]

/-- `claim_boundary` at a tree before the last three: the tree, then the rest. -/
theorem bdryFrom_lt (C : LeafBalanceModel.Callees) (I : In) (al : List V) (be : V) (zeta : List V) {t : Nat}
    (ht : t < 3) (cl : List LeafBalanceModel.Claim) :
    bdryFrom C I al be zeta t cl = (treeM I.cms zeta (layoutOf (I.tr 0)).mu (I.tr t) cl).bind
      (bdryFrom C I al be zeta (t + 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, 3 - t = n + 1 := ⟨2 - t, by omega⟩
  have hn' : 3 - (t + 1) = n := by omega
  show _ = (treeM I.cms zeta (layoutOf (I.tr 0)).mu (I.tr t) cl).bind fun c => bdryFrom C I al be zeta (t + 1) c
  simp only [bdryFrom, hn, hn', treesM, bind_assoc]

/-- `claim_boundary` past the last tree: the bytecode share, then the result. -/
theorem bdryFrom_three (C : LeafBalanceModel.Callees) (I : In) (al : List V) (be : V) (zeta : List V)
    (cl : List LeafBalanceModel.Claim) :
    bdryFrom C I al be zeta 3 cl = (shareM C I.pubs zeta al).bind fun _ => .ret ⟨cl, zeta, al, be⟩ := by
  simp only [bdryFrom, Nat.sub_self, treesM, Mv.bind]

/-- The layers' loop with push's levels left: a layer, then the loop on the levels popped. -/
theorem gkrM_layer (mu n : Nat) (point : List V) (ls : List (List (List V × Ones))) (hne : ls.getD 0 [] ≠ []) :
    gkrM mu (n + 1) point ls = (layerM (stepOf mu point) point (popL ls)).bind fun p =>
      gkrM mu n p (ls.map List.dropLast) := by
  have : (ls.getD 0 []).isEmpty = false := by cases h : ls.getD 0 [] <;> simp_all
  simp only [gkrM, this, stepOf]
  rfl

/-- The layers' loop with push's levels used up: `ζ` is the point. -/
theorem gkrM_done (mu n : Nat) (point : List V) (ls : List (List (List V × Ones))) (he : ls.getD 0 [] = []) :
    gkrM mu n point ls = .ret point := by
  cases n <;> simp only [gkrM, he, List.isEmpty_nil, ↓reduceIte]

/-- A round before the last: its moves, then the next round. -/
theorem roundsM_step (point : List V) (lam : V) (n j : Nat) (r : Option V) (L : LSt) (chi : List V)
    (hj : j < point.length) :
    roundsM point lam (n + 1) j r L chi = (Mv.sendAll (coeffsOf lam (passAll L r (eqOf point j)).2)).bind fun _ =>
      (Mv.grindE 0).bind fun _ => Mv.sampleE.bind fun x =>
        roundsM point lam n (j + 1) (some x) (passAll L r (eqOf point j)).1 (chi ++ [x]) := by
  have : j ≠ point.length := by omega
  simp only [roundsM, this, ↓reduceIte]

/-- The last pass: the challenges and the rows folded to one. -/
theorem roundsM_last (point : List V) (lam : V) (n : Nat) (r : Option V) (L : LSt) (chi : List V) :
    roundsM point lam n point.length r L chi = .ret (chi, (passAll L r (eqOf point point.length)).1) := by
  cases n <;> simp [roundsM]

/-! ## The cuts' transcript moves -/

/-- `stuck` has no run. -/
theorem stuck_noRun {α β : Type} {a : α} {f : α → Mv β} {σ σ' : PS} {b : β} :
    ¬Runs ((stuck a).bind f) σ b σ' := by
  intro h
  cases h with
  | grindN _ hb64 _ _ _ => exact absurd hb64 (by decide)

/-- A rest whose head is an assertion: it holds. -/
theorem ContO.assert {whole : Mv Out} {s0 : PS} {b : Bool} {f : Unit → Mv Out} {σ : PS}
    (hc : ContO whole s0 ((assertM b).bind f) σ) : b = true := by
  obtain ⟨u, σ', h⟩ := ContO.prefix hc
  exact assertM_true h

/-- A rest whose head is a true assertion: the rest after it. -/
theorem ContO.assert_rest {whole : Mv Out} {s0 : PS} {b : Bool} {f : Unit → Mv Out} {σ : PS}
    (hc : ContO whole s0 ((assertM b).bind f) σ) : ContO whole s0 (f ()) σ := by
  have hb := ContO.assert hc
  subst hb
  exact ContO.bind hc assertM_run

/-- **The roots' facts** at the cuts before the layers: every tree's leaves nonempty and within `2^mu`, push's and
pull's roots equal. -/
theorem afterLeaves_facts {C : LeafBalanceModel.Callees} {I : In} {al : List V} {be : V} {whole : Mv Out}
    {s0 σ : PS}
    (hc : ContO whole s0 (afterLeaves C I al be) σ) :
    ((List.range 3).all fun t => decide ((leavesT I al be t).1 ≠ [] ∧
      (leavesT I al be t).1.length ≤ 2 ^ muP I al be)) = true ∧ rootT I al be 0 = rootT I al be 1 := by
  have h := ContO.assert (f := fun _ => _) hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- **A layer's start**: from the layers' loop with push's levels left, past the grind (nothing) and `λ`'s sample,
the first round. -/
theorem cg_cs {whole : Mv Out} {s0 σ σ' : PS} {mu n : Nat} {point : List V} {ls : List (List (List V × Ones))}
    {bd : List V → Mv Out} {lam : V} (hne : ls.getD 0 [] ≠ [])
    (hc : ContO whole s0 ((gkrM mu n point ls).bind bd) σ)
    (hs : Runs Mv.sampleE σ lam σ') :
    ∃ n', ContO whole s0 (((roundsM point lam (point.length + 1 - 0) 0 none (popL ls) []).bind
      (layerFin (stepOf mu point))).bind fun p => (gkrM mu n' p (ls.map List.dropLast)).bind bd) σ' := by
  cases n with
  | zero =>
    have : (ls.getD 0 []).isEmpty = false := by cases h : ls.getD 0 [] <;> simp_all
    obtain ⟨⟨r, s', h⟩, _⟩ := hc
    simp only [gkrM, this] at h
    exact absurd h stuck_noRun
  | succ n' =>
    refine ⟨n', ?_⟩
    rw [gkrM_layer mu n' point ls hne] at hc
    simp only [layerM, bind_assoc] at hc
    have h1 := ContO.bind (a := ()) (σ' := σ) hc (.grind0 .ret)
    have h2 := ContO.bind h1 hs
    rw [bind_assoc]
    exact h2

/-- **A round before the last**: past the coefficients' sends, the grind (nothing) and the challenge `x`, the next
round. -/
theorem cs_step {whole : Mv Out} {s0 σ σ1 σ2 : PS} {point : List V} {lam : V} {j : Nat} {r : Option V} {L : LSt}
    {chi : List V} {k : List V × LSt → Mv Out} {x : V} (hj : j < point.length)
    (hc : ContO whole s0 ((roundsM point lam (point.length + 1 - j) j r L chi).bind k) σ)
    (h1 : Runs (Mv.sendAll (coeffsOf lam (passAll L r (eqOf point j)).2)) σ () σ1)
    (h2 : Runs Mv.sampleE σ1 x σ2) :
    ContO whole s0 ((roundsM point lam (point.length + 1 - (j + 1)) (j + 1) (some x) (passAll L r (eqOf point j)).1
      (chi ++ [x])).bind k) σ2 := by
  have hf : point.length + 1 - j = (point.length + 1 - (j + 1)) + 1 := by omega
  rw [hf, roundsM_step _ _ _ _ _ _ _ hj] at hc
  simp only [bind_assoc] at hc
  have h3 := ContO.bind hc h1
  have h4 := ContO.bind (a := ()) (σ' := σ1) h3 (.grind0 .ret)
  have h5 := ContO.bind h4 h2
  exact h5

/-- **The last pass**: the layer's end with the challenges and the rows folded to one. -/
theorem cs_last {whole : Mv Out} {s0 σ : PS} {point : List V} {lam : V} {r : Option V} {L : LSt} {chi : List V}
    {k : List V × LSt → Mv Out}
    (hc : ContO whole s0 ((roundsM point lam (point.length + 1 - point.length) point.length r L chi).bind k) σ) :
    ContO whole s0 (k (chi, (passAll L r (eqOf point point.length)).1)) σ := by
  rw [roundsM_last] at hc
  exact hc

/-- **A boundary tree** before the last: the tree's blocks, then the rest. -/
theorem cb_tree {C : LeafBalanceModel.Callees} {I : In} {al : List V} {be : V} {zeta : List V} {t : Nat}
    {cl : List LeafBalanceModel.Claim} {whole : Mv Out} {s0 σ : PS} (ht : t < 3)
    (hc : ContO whole s0 (bdryFrom C I al be zeta t cl) σ) :
    ContO whole s0 ((treeM I.cms zeta (layoutOf (I.tr 0)).mu (I.tr t) cl).bind (bdryFrom C I al be zeta (t + 1))) σ :=
  ContO.congr hc (bdryFrom_lt C I al be zeta ht cl)

end

end X86.Pilot.LeafBalanceKit
