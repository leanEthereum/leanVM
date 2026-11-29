/-
  Aggregation.Guest.Local.Walk

  The local soundness walk over a core body's statement tree: from each statement's transfer of
  the run (where the run goes from the statement's position, and what holds there), the body's
  core semantics.
-/

module

public import Aggregation.Guest.Local.Pos
public import Aggregation.Guest.CoreLemmas

/-!
# The block walk

The window walk (`Check.walk_sound`) follows the run along the executor's segments. The local walk
follows it along the core body's positions (`Pos.lean`): the run is somewhere, at each position
`q` of a block of context `c` with the statements `ss` left, described by a predicate `R c q ss`
the soundness proof chooses (the
run at the position's code offset, the offsets it passed holding, the steps left). Every
statement says, in `StmtOk`, how the run gets from its position to the next:

* an atom does not move the run, and holds once the run reaches the
  block's deadline `e` (the block's end, or the next cut of the body), or the block finishes by a
  return (`Fin c`): the instructions it rests on are on the block's path, which the run passes
  before it leaves the block;
* an `ite` takes the arm its condition selects, a `match` the arm its selector selects (`Pick`),
  and every arm's end leads to the statement's join (`ArmsJoin`, over the statement's arms'
  contexts);
* a call, a dispatch and a conditional call hold their call relation and go on at `q + 1`; a
  conditional call ending a loop (a tail call) may instead finish the block with an empty return,
  when a `ret []` follows it;
* a `ret` hands its words to `kret` and finishes the block.

`walkL` then gives the block's `Stmt.HoldsList` under any continuation `N` the run's arrival at the
deadline gives, and that the run arrives there or the block finishes, an arm finishing its
statement's block (`ArmsJoin`). The proof is the statement tree's induction, as
`Check.walk_sound`'s, without books, segments or pending atoms: the deadline replaces the pending
list, the predicate `R` the segments.
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- The contexts of the arms `bs` of the branch at `t`, starting at position `a`. -/
def armCtxs (t : ℕ) : ℕ → List (List Stmt) → List Ctx
  | _, [] => []
  | a, b :: bs => ⟨a + sizeL b, t, a⟩ :: armCtxs t (a + sizeL b) bs

section Defs

variable (CR : CallRel) (rd : Reader) (σ : Val) (kret : List E → Prop) (R : Ctx → ℕ → List Stmt → Prop)
  (Fin : Ctx → Prop)

/-- The run is at the start of the arm the selector `x` picks among the arms `bs` (the first
numbered `j`, starting at position `a`) of the `match` at position `t`. -/
def Pick (t : ℕ) (x : V) : ℕ → ℕ → List (List Stmt) → Prop
  | _, _, [] => False
  | j, a, b :: bs => (σ x = ofK (addressOfIndex j) ∧ R ⟨a + sizeL b, t, a⟩ a b) ∨ Pick t x (j + 1) (a + sizeL b) bs

/-- Every arm of a branch statement (its contexts `cs`) ends at the join `j` of the block `c`, or
finishes it. -/
def ArmsJoin (c : Ctx) (cs : List Ctx) (j : ℕ) (rest : List Stmt) : Prop :=
  ∀ c' ∈ cs, (R c' c'.e [] → R c j rest) ∧ (Fin c' → Fin c)

/-- **A statement's transfer**, at position `q` of a block of context `c` whose atoms' deadline
is `e`, `rest` the statements after it in the block. -/
def StmtOk (c : Ctx) (e q : ℕ) (rest : List Stmt) : Stmt → Prop
  | .atom a => (R c q (.atom a :: rest) → R c (q + 1) rest) ∧ (R c e [] ∨ Fin c → a.Holds rd σ)
  | .ite x z n =>
    (R c q (.ite x z n :: rest) → IsInK (σ x) ∧ (σ x = 0 → R ⟨q + 1 + sizeL z, q, q + 1⟩ (q + 1) z) ∧
      (σ x ≠ 0 → R ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ (q + 1 + sizeL z) n)) ∧
      ArmsJoin R Fin c [⟨q + 1 + sizeL z, q, q + 1⟩, ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩]
        (q + 1 + sizeL z + sizeL n) rest
  | .match_ x arms => (R c q (.match_ x arms :: rest) → Pick σ R q x 0 (q + 1) arms) ∧
      ArmsJoin R Fin c (armCtxs q (q + 1) arms) (q + 1 + sizeA arms) rest
  | .call f args rets => R c q (.call f args rets :: rest) → CR f (args.map σ) (rets.map σ) ∧ R c (q + 1) rest
  | .dispatch x fs args rets => R c q (.dispatch x fs args rets :: rest) →
      (∃ (j : ℕ) (_ : j < fs.length), σ x = ofK (addressOfIndex j) ∧ CR fs[j] (args.map σ) (rets.map σ)) ∧
        R c (q + 1) rest
  | .callIf x f args => R c q (.callIf x f args :: rest) → IsInK (σ x) ∧ (σ x ≠ 0 → CR f (args.map σ) []) ∧
      (R c (q + 1) rest ∨ ((∃ rest', rest = .ret [] :: rest') ∧ Fin c ∧ kret []))
  | .ret vs => R c q (.ret vs :: rest) → kret (vs.map σ) ∧ Fin c

mutual
/-- Every statement of the block `ss` at position `q` (context `c`, deadline `e`) and of its arms
transfers the run. -/
def AllOkL (c : Ctx) (e : ℕ) : ℕ → List Stmt → Prop
  | _, [] => True
  | q, s :: ss => StmtOk CR rd σ kret R Fin c e q ss s ∧ AllOkS q s ∧ AllOkL c e (q + size s) ss

/-- The arms of the statement `s` at position `q`, each its own deadline. -/
def AllOkS : ℕ → Stmt → Prop
  | q, .ite _ z n => AllOkL ⟨q + 1 + sizeL z, q, q + 1⟩ (q + 1 + sizeL z) (q + 1) z ∧
      AllOkL ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ (q + 1 + sizeL z + sizeL n) (q + 1 + sizeL z) n
  | q, .match_ _ arms => AllOkA (q) (q + 1) arms
  | _, .atom _ => True
  | _, .call .. => True
  | _, .callIf .. => True
  | _, .dispatch .. => True
  | _, .ret _ => True

/-- The arms `bs` of the branch at `t`, starting at position `a`. -/
def AllOkA (t : ℕ) : ℕ → List (List Stmt) → Prop
  | _, [] => True
  | a, b :: bs => AllOkL ⟨a + sizeL b, t, a⟩ (a + sizeL b) a b ∧ AllOkA t (a + sizeL b) bs
end

/-- **What the walk of a block from position `q` gives**: under any continuation `N` the run's
arrival at the deadline `e` gives, the block's semantics, and the run arrives at `e` or the block
finishes. -/
def WalkClaim (ss : List Stmt) : Prop :=
  ∀ (c : Ctx) (q e : ℕ), q + sizeL ss = e → AllOkL CR rd σ kret R Fin c e q ss → ∀ N : Prop, R c q ss →
    (R c e [] → N) → Stmt.HoldsList CR rd σ ss N kret ∧ (R c e [] ∨ Fin c)

end Defs

theorem armCtxs_pos {t a : ℕ} (ha : 0 < a) : ∀ {bs : List (List Stmt)}, ∀ c ∈ armCtxs t a bs, 0 < c.a := by
  intro bs
  induction bs generalizing a with
  | nil => intro c hc; nomatch hc
  | cons b bs ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact ih (by omega) c hc

section Walk

variable {CR : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {R : Ctx → ℕ → List Stmt → Prop}
  {Fin : Ctx → Prop}

/-- The arm the selector picks: its walk, the arms' semantics, and the run at the arm's end or the
arm finished. -/
theorem wk_pick {t : ℕ} {x : V} {N : Prop} :
    ∀ (bs : List (List Stmt)) (j a : ℕ), (∀ c' ∈ armCtxs t a bs, R c' c'.e [] → N) →
      (∀ b ∈ bs, WalkClaim CR rd σ kret R Fin b) → AllOkA CR rd σ kret R Fin t a bs → Pick σ R t x j a bs →
      Stmt.HoldsArms CR rd σ x j bs N kret ∧ ∃ c' ∈ armCtxs t a bs, R c' c'.e [] ∨ Fin c'
  | [], _, _, _, _, _, h => h.elim
  | b :: bs, j, a, hN, hW, hA, hP => by
    obtain ⟨hAb, hAbs⟩ := hA
    rcases hP with ⟨hx, hR⟩ | hP
    · obtain ⟨hl, hr⟩ := hW b List.mem_cons_self ⟨a + sizeL b, t, a⟩ a (a + sizeL b) rfl hAb N hR
        (hN _ List.mem_cons_self)
      exact ⟨.inl ⟨hx, hl⟩, _, List.mem_cons_self, hr⟩
    · obtain ⟨hl, c', hc', hr⟩ := wk_pick bs (j + 1) (a + sizeL b) (fun c' h ↦ hN c' (List.mem_cons_of_mem _ h))
        (fun b' hb' ↦ hW b' (List.mem_cons_of_mem _ hb')) hAbs hP
      exact ⟨.inr hl, c', List.mem_cons_of_mem _ hc', hr⟩

theorem wk_nil : WalkClaim CR rd σ kret R Fin [] := by
  intro c q e he _ N hR hN
  simp only [sizeL, Nat.add_zero] at he
  subst he
  exact ⟨hN hR, .inl hR⟩

theorem wk_atom (a : Atom) {ss : List Stmt} (ih : WalkClaim CR rd σ kret R Fin ss) :
    WalkClaim CR rd σ kret R Fin (.atom a :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨⟨hmove, hholds⟩, -, hA⟩ := hA
  simp only [sizeL, size] at he
  obtain ⟨hl, hr⟩ := ih c (q + 1) e (by omega) hA N (hmove hR) hN
  exact ⟨⟨hholds hr, hl⟩, hr⟩

theorem wk_ite (x : V) {z n ss : List Stmt} (ihz : WalkClaim CR rd σ kret R Fin z)
    (ihn : WalkClaim CR rd σ kret R Fin n) (ih : WalkClaim CR rd σ kret R Fin ss) :
    WalkClaim CR rd σ kret R Fin (.ite x z n :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨⟨hgo, hjoin⟩, ⟨hAz, hAn⟩, hA⟩ := hA
  simp only [sizeL, size] at he
  set j := q + 1 + sizeL z + sizeL n with hj
  have hjs : q + size (.ite x z n) = j := by simp only [size]; omega
  rw [hjs] at hA
  have rest : R c j ss → Stmt.HoldsList CR rd σ ss N kret ∧ (R c e [] ∨ Fin c) :=
    fun h ↦ ih c j e (by omega) hA N h hN
  obtain ⟨hK, hz, hn⟩ := hgo hR
  -- an arm walked to its end, then the rest from the join
  have arm : ∀ (b : List Stmt) (cb : Ctx) (a : ℕ), WalkClaim CR rd σ kret R Fin b →
      (R cb cb.e [] → R c j ss) → (Fin cb → Fin c) →
      a + sizeL b = cb.e → AllOkL CR rd σ kret R Fin cb cb.e a b → R cb a b →
      Stmt.HoldsList CR rd σ b (Stmt.HoldsList CR rd σ ss N kret) kret ∧ (R c e [] ∨ Fin c) := by
    intro b cb a ihb hj hf hae hAb hRb
    obtain ⟨hl, hr⟩ := ihb cb a cb.e hae hAb _ hRb fun h ↦ (rest (hj h)).1
    exact ⟨hl, hr.elim (fun h ↦ (rest (hj h)).2) fun h ↦ .inr (hf h)⟩
  have hz' := hjoin _ List.mem_cons_self
  have hn' := hjoin _ (List.mem_cons_of_mem _ List.mem_cons_self)
  by_cases h0 : σ x = 0
  · obtain ⟨hl, hr⟩ := arm z _ (q + 1) ihz hz'.1 hz'.2 rfl hAz (hz h0)
    exact ⟨⟨hK, fun _ ↦ hl, fun h ↦ absurd h0 h⟩, hr⟩
  · obtain ⟨hl, hr⟩ := arm n _ (q + 1 + sizeL z) ihn hn'.1 hn'.2 (by simp; omega) hAn (hn h0)
    exact ⟨⟨hK, fun h ↦ absurd h h0, fun _ ↦ hl⟩, hr⟩

theorem wk_match (x : V) {arms : List (List Stmt)} {ss : List Stmt}
    (iha : ∀ b ∈ arms, WalkClaim CR rd σ kret R Fin b) (ih : WalkClaim CR rd σ kret R Fin ss) :
    WalkClaim CR rd σ kret R Fin (.match_ x arms :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨⟨hgo, hjoin⟩, hAa, hA⟩ := hA
  simp only [sizeL, size] at he
  have hjs : q + size (.match_ x arms) = q + 1 + sizeA arms := by simp only [size]; omega
  rw [hjs] at hA
  have rest : R c (q + 1 + sizeA arms) ss → Stmt.HoldsList CR rd σ ss N kret ∧ (R c e [] ∨ Fin c) :=
    fun h ↦ ih c _ e (by omega) hA N h hN
  obtain ⟨hl, c', hc', hr⟩ := wk_pick (N := Stmt.HoldsList CR rd σ ss N kret) arms 0 (q + 1)
    (fun c' hc' h ↦ (rest ((hjoin c' hc').1 h)).1) iha hAa (hgo hR)
  exact ⟨hl, hr.elim (fun h ↦ (rest ((hjoin c' hc').1 h)).2) fun h ↦ .inr ((hjoin c' hc').2 h)⟩

theorem wk_call (f : FnId) (args rets : List V) {ss : List Stmt} (ih : WalkClaim CR rd σ kret R Fin ss) :
    WalkClaim CR rd σ kret R Fin (.call f args rets :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨hgo, -, hA⟩ := hA
  simp only [sizeL, size] at he
  obtain ⟨hc, hR'⟩ := hgo hR
  obtain ⟨hl, hr⟩ := ih c (q + 1) e (by omega) hA N hR' hN
  exact ⟨⟨hc, hl⟩, hr⟩

theorem wk_dispatch (x : V) (fs : List FnId) (args rets : List V) {ss : List Stmt}
    (ih : WalkClaim CR rd σ kret R Fin ss) : WalkClaim CR rd σ kret R Fin (.dispatch x fs args rets :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨hgo, -, hA⟩ := hA
  simp only [sizeL, size] at he
  obtain ⟨hc, hR'⟩ := hgo hR
  obtain ⟨hl, hr⟩ := ih c (q + 1) e (by omega) hA N hR' hN
  exact ⟨⟨hc, hl⟩, hr⟩

theorem wk_callIf (x : V) (f : FnId) (args : List V) {ss : List Stmt} (ih : WalkClaim CR rd σ kret R Fin ss) :
    WalkClaim CR rd σ kret R Fin (.callIf x f args :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨hgo, -, hA⟩ := hA
  simp only [sizeL, size] at he
  obtain ⟨hK, hc, hnext | ⟨⟨rest', rfl⟩, hF, hk⟩⟩ := hgo hR
  · obtain ⟨hl, hr⟩ := ih c (q + 1) e (by omega) hA N hnext hN
    exact ⟨⟨hK, hc, hl⟩, hr⟩
  · exact ⟨⟨hK, hc, hk⟩, .inr hF⟩

theorem wk_ret (vs : List V) (ss : List Stmt) : WalkClaim CR rd σ kret R Fin (.ret vs :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨hk, hF⟩ := hA.1 hR
  exact ⟨hk, .inr hF⟩

mutual
/-- **The walk of a block.** -/
theorem walkL : ∀ ss : List Stmt, WalkClaim CR rd σ kret R Fin ss
  | [] => wk_nil
  | .atom a :: ss => wk_atom a (walkL ss)
  | .ite x z n :: ss => wk_ite x (walkL z) (walkL n) (walkL ss)
  | .match_ x arms :: ss => wk_match x (walkA arms) (walkL ss)
  | .call f args rets :: ss => wk_call f args rets (walkL ss)
  | .dispatch x fs args rets :: ss => wk_dispatch x fs args rets (walkL ss)
  | .callIf x f args :: ss => wk_callIf x f args (walkL ss)
  | .ret vs :: ss => wk_ret vs ss

/-- The walk of each arm. -/
theorem walkA :
    ∀ arms : List (List Stmt), ∀ b ∈ arms, WalkClaim CR rd σ kret R Fin b
  | [] => fun _ h ↦ absurd h List.not_mem_nil
  | b :: bs => fun b' h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ walkL b) (fun h ↦ walkA bs b' h)
end

end Walk

/-! ## Statement-wise facts

`EachL P` says `P c e q rest s` of every statement `s` of a block and of its arms, at its position
`q`, in its block's context `c` with deadline `e`, `rest` the statements after it: `AllOkL` is
`EachL` of the statements' transfers (`allOkL_of_each`). Facts read off positions (`AtL`) give
one (`eachL_of_at`), and two give their conjunction (`eachL_and`).
-/

section Each

variable (P : Ctx → ℕ → ℕ → List Stmt → Stmt → Prop)

mutual
/-- `P` holds of every statement of the block `ss` at position `q` (context `c`, deadline `e`),
given the statements after it, and of its arms'. -/
def EachL (c : Ctx) (e : ℕ) : ℕ → List Stmt → Prop
  | _, [] => True
  | q, s :: ss => P c e q ss s ∧ EachS q s ∧ EachL c e (q + size s) ss

/-- `P` of the arms of the statement `s` at position `q`, each its own deadline. -/
def EachS : ℕ → Stmt → Prop
  | q, .ite _ z n => EachL ⟨q + 1 + sizeL z, q, q + 1⟩ (q + 1 + sizeL z) (q + 1) z ∧
      EachL ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ (q + 1 + sizeL z + sizeL n) (q + 1 + sizeL z) n
  | q, .match_ _ arms => EachA q (q + 1) arms
  | _, .atom _ => True
  | _, .call .. => True
  | _, .callIf .. => True
  | _, .dispatch .. => True
  | _, .ret _ => True

/-- `P` of the arms `bs` of the branch at `t`, starting at position `a`. -/
def EachA (t : ℕ) : ℕ → List (List Stmt) → Prop
  | _, [] => True
  | a, b :: bs => EachL ⟨a + sizeL b, t, a⟩ (a + sizeL b) a b ∧ EachA t (a + sizeL b) bs
end

end Each

section EachLemmas

variable {P Q : Ctx → ℕ → ℕ → List Stmt → Stmt → Prop}

mutual
theorem eachL_imp (h : ∀ c e q rest s, P c e q rest s → Q c e q rest s) :
    ∀ {c : Ctx} {e q : ℕ} {ss : List Stmt}, EachL P c e q ss → EachL Q c e q ss
  | _, _, _, [], _ => trivial
  | _, _, _, _ :: _, ⟨h1, h2, h3⟩ => ⟨h _ _ _ _ _ h1, eachS_imp h h2, eachL_imp h h3⟩

theorem eachS_imp (h : ∀ c e q rest s, P c e q rest s → Q c e q rest s) :
    ∀ {q : ℕ} {s : Stmt}, EachS P q s → EachS Q q s
  | _, .ite .., ⟨h1, h2⟩ => ⟨eachL_imp h h1, eachL_imp h h2⟩
  | _, .match_ .., h1 => eachA_imp h h1
  | _, .atom _, _ => trivial
  | _, .call .., _ => trivial
  | _, .callIf .., _ => trivial
  | _, .dispatch .., _ => trivial
  | _, .ret _, _ => trivial

theorem eachA_imp (h : ∀ c e q rest s, P c e q rest s → Q c e q rest s) :
    ∀ {t a : ℕ} {bs : List (List Stmt)}, EachA P t a bs → EachA Q t a bs
  | _, _, [], _ => trivial
  | _, _, _ :: _, ⟨h1, h2⟩ => ⟨eachL_imp h h1, eachA_imp h h2⟩
end

mutual
theorem eachL_and : ∀ {c : Ctx} {e q : ℕ} {ss : List Stmt}, EachL P c e q ss → EachL Q c e q ss →
    EachL (fun c e q rest s ↦ P c e q rest s ∧ Q c e q rest s) c e q ss
  | _, _, _, [], _, _ => trivial
  | _, _, _, _ :: _, ⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩ => ⟨⟨h1, g1⟩, eachS_and h2 g2, eachL_and h3 g3⟩

theorem eachS_and : ∀ {q : ℕ} {s : Stmt}, EachS P q s → EachS Q q s →
    EachS (fun c e q rest s ↦ P c e q rest s ∧ Q c e q rest s) q s
  | _, .ite .., ⟨h1, h2⟩, ⟨g1, g2⟩ => ⟨eachL_and h1 g1, eachL_and h2 g2⟩
  | _, .match_ .., h1, g1 => eachA_and h1 g1
  | _, .atom _, _, _ => trivial
  | _, .call .., _, _ => trivial
  | _, .callIf .., _, _ => trivial
  | _, .dispatch .., _, _ => trivial
  | _, .ret _, _, _ => trivial

theorem eachA_and : ∀ {t a : ℕ} {bs : List (List Stmt)}, EachA P t a bs → EachA Q t a bs →
    EachA (fun c e q rest s ↦ P c e q rest s ∧ Q c e q rest s) t a bs
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, ⟨h1, h2⟩, ⟨g1, g2⟩ => ⟨eachL_and h1 g1, eachA_and h2 g2⟩
end

variable {F : Ctx → ℕ → List Stmt → Stmt → Prop}

mutual
/-- **Facts by position**, statement-wise: from each position's statement, the statements after it in
its block at their positions, and where they end (its context's end, or the top-level list's). -/
theorem eachL_of_at : ∀ {c : Ctx} {e p : ℕ} {ss : List Stmt}, c.a ≤ p →
    (∀ q s c' rest, AtL c p ss q s c' →
      (∀ k (hk : k < rest.length), AtL c p ss (q + size s + sizeL (rest.take k)) rest[k] c') →
      ((c.a < c'.a ∧ q + size s + sizeL rest = c'.e) ∨ (c' = c ∧ q + size s + sizeL rest = p + sizeL ss)) →
        F c' q rest s) →
    EachL (fun c' _ q rest s ↦ F c' q rest s) c e p ss
  | _, _, _, [], _, _ => trivial
  | c, _, p, s :: ss, hca, h => ⟨h p s c ss (.head c p s ss) (fun k hk ↦ .tail (atL_take ss c (p + size s) k hk))
        (.inr ⟨rfl, by simp only [sizeL]; omega⟩),
      eachS_of_at fun q s' c' rest h1 h2 h3 ↦ h q s' c' rest (.inside h1) (fun k hk ↦ .inside (h2 k hk))
        (.inl ⟨by have := atS_ctx h1; omega, h3⟩),
      eachL_of_at (by omega) fun q s' c' rest h1 h2 h3 ↦ h q s' c' rest (.tail h1) (fun k hk ↦ .tail (h2 k hk))
        (h3.imp_right fun ⟨e1, e2⟩ ↦ ⟨e1, by simp only [sizeL]; omega⟩)⟩

theorem eachS_of_at : ∀ {p : ℕ} {s : Stmt},
    (∀ q s' c' rest, AtS p s q s' c' →
      (∀ k (hk : k < rest.length), AtS p s (q + size s' + sizeL (rest.take k)) rest[k] c') →
      q + size s' + sizeL rest = c'.e → F c' q rest s') →
    EachS (fun c' _ q rest s ↦ F c' q rest s) p s
  | _, .ite .., h => ⟨eachL_of_at le_rfl fun q s' c' rest h1 h2 h3 ↦ h q s' c' rest (.zero h1)
        (fun k hk ↦ .zero (h2 k hk)) (h3.elim (·.2) fun ⟨e1, e2⟩ ↦ by subst e1; exact e2),
      eachL_of_at le_rfl fun q s' c' rest h1 h2 h3 ↦ h q s' c' rest (.nonzero h1) (fun k hk ↦ .nonzero (h2 k hk))
        (h3.elim (·.2) fun ⟨e1, e2⟩ ↦ by subst e1; exact e2)⟩
  | _, .match_ .., h => eachA_of_at fun q s' c' rest h1 h2 h3 ↦ h q s' c' rest (.arm h1) (fun k hk ↦ .arm (h2 k hk)) h3
  | _, .atom _, _ => trivial
  | _, .call .., _ => trivial
  | _, .callIf .., _ => trivial
  | _, .dispatch .., _ => trivial
  | _, .ret _, _ => trivial

theorem eachA_of_at : ∀ {t a : ℕ} {bs : List (List Stmt)},
    (∀ q s c' rest, AtA t a bs q s c' →
      (∀ k (hk : k < rest.length), AtA t a bs (q + size s + sizeL (rest.take k)) rest[k] c') →
      q + size s + sizeL rest = c'.e → F c' q rest s) →
    EachA (fun c' _ q rest s ↦ F c' q rest s) t a bs
  | _, _, [], _ => trivial
  | _, _, _ :: _, h => ⟨eachL_of_at le_rfl fun q s c' rest h1 h2 h3 ↦ h q s c' rest (.here h1)
        (fun k hk ↦ .here (h2 k hk)) (h3.elim (·.2) fun ⟨e1, e2⟩ ↦ by subst e1; exact e2),
      eachA_of_at fun q s c' rest h1 h2 h3 ↦ h q s c' rest (.next h1) (fun k hk ↦ .next (h2 k hk)) h3⟩
end

variable {CR : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {R : Ctx → ℕ → List Stmt → Prop}
  {Fin : Ctx → Prop}

mutual
/-- **The transfers, statement-wise.** -/
theorem allOkL_of_each : ∀ {c : Ctx} {e q : ℕ} {ss : List Stmt},
    EachL (fun c e q rest s ↦ StmtOk CR rd σ kret R Fin c e q rest s) c e q ss → AllOkL CR rd σ kret R Fin c e q ss
  | _, _, _, [], _ => trivial
  | _, _, _, _ :: _, ⟨h1, h2, h3⟩ => ⟨h1, allOkS_of_each h2, allOkL_of_each h3⟩

theorem allOkS_of_each : ∀ {q : ℕ} {s : Stmt},
    EachS (fun c e q rest s ↦ StmtOk CR rd σ kret R Fin c e q rest s) q s → AllOkS CR rd σ kret R Fin q s
  | _, .ite .., ⟨h1, h2⟩ => ⟨allOkL_of_each h1, allOkL_of_each h2⟩
  | _, .match_ .., h1 => allOkA_of_each h1
  | _, .atom _, _ => trivial
  | _, .call .., _ => trivial
  | _, .callIf .., _ => trivial
  | _, .dispatch .., _ => trivial
  | _, .ret _, _ => trivial

theorem allOkA_of_each : ∀ {t a : ℕ} {bs : List (List Stmt)},
    EachA (fun c e q rest s ↦ StmtOk CR rd σ kret R Fin c e q rest s) t a bs → AllOkA CR rd σ kret R Fin t a bs
  | _, _, [], _ => trivial
  | _, _, _ :: _, ⟨h1, h2⟩ => ⟨allOkL_of_each h1, allOkA_of_each h2⟩
end

end EachLemmas

end

end LeanVM.Guest.Local
