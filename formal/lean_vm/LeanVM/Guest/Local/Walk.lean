/-
  LeanVM.Guest.Local.Walk

  The local soundness walk over a core body's statement tree: from each statement's transfer of
  the run (where the run goes from the statement's position, and what holds there), the body's
  core semantics.
-/

module

public import LeanVM.Guest.Local.Pos
public import LeanVM.Guest.CoreLemmas

/-!
# The block walk

The window walk (`Check.walk_sound`) follows the run along the executor's segments. The local walk
follows it along the core body's positions (`Pos.lean`): the run is somewhere, at each position
`q` of a block of context `c`, described by a predicate `R c q` the soundness proof chooses (the
run at the position's code offset, the offsets it passed holding, the steps left). Every
statement says, in `StmtOk`, how the run gets from its position to the next:

* an atom does not move the run (`R c q → R c (q + 1)`), and holds once the run reaches the
  block's deadline `e` (the block's end, or the next cut of the body), or the block finishes by a
  return (`Fin c`): the instructions it rests on are on the block's path, which the run passes
  before it leaves the block;
* an `ite` takes the arm its condition selects, a `match` the arm its selector selects (`Pick`),
  and every arm's end leads to the statement's join (`ArmsJoin`, any context whose branch is the
  statement's position);
* a call, a dispatch and a conditional call hold their call relation and go on at `q + 1`; a
  conditional call ending a loop (a tail call) may instead finish the block with an empty return,
  when a `ret []` follows it;
* a `ret` hands its words to `kret` and finishes the block.

`walkL` then gives the block's `Stmt.HoldsList` under any continuation `N` the run's arrival at the
deadline gives, and that the run arrives there or the block finishes; an arm never finishes
(`hFin`): a `ret` is a statement of the body. The proof is the statement tree's induction, as
`Check.walk_sound`'s, without books, segments or pending atoms: the deadline replaces the pending
list, the predicate `R` the segments.
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

section Defs

variable (CR : CallRel) (rd : Reader) (σ : Val) (kret : List E → Prop) (R : Ctx → ℕ → Prop)
  (Fin : Ctx → Prop)

/-- The run is at the start of the arm the selector `x` picks among the arms `bs` (the first
numbered `j`, starting at position `a`) of the `match` at position `t`. -/
def Pick (t : ℕ) (x : V) : ℕ → ℕ → List (List Stmt) → Prop
  | _, _, [] => False
  | j, a, b :: bs => (σ x = ofK (addressOfIndex j) ∧ R ⟨a + sizeL b, t, a⟩ a) ∨ Pick t x (j + 1) (a + sizeL b) bs

/-- Every arm of the statement at `q` (a context whose branch is `q`) ends at the join `j` of the
block `c`. -/
def ArmsJoin (c : Ctx) (q j : ℕ) : Prop := ∀ c' : Ctx, c'.t = q → q < c'.a → R c' c'.e → R c j

/-- **A statement's transfer**, at position `q` of a block of context `c` whose atoms' deadline
is `e`, `rest` the statements after it in the block. -/
def StmtOk (c : Ctx) (e q : ℕ) (rest : List Stmt) : Stmt → Prop
  | .atom a => (R c q → R c (q + 1)) ∧ (R c e ∨ Fin c → a.Holds rd σ)
  | .ite x z n =>
    (R c q → IsInK (σ x) ∧ (σ x = 0 → R ⟨q + 1 + sizeL z, q, q + 1⟩ (q + 1)) ∧
      (σ x ≠ 0 → R ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ (q + 1 + sizeL z))) ∧
      ArmsJoin R c q (q + 1 + sizeL z + sizeL n)
  | .match_ x arms => (R c q → Pick σ R q x 0 (q + 1) arms) ∧ ArmsJoin R c q (q + 1 + sizeA arms)
  | .call f args rets => R c q → CR f (args.map σ) (rets.map σ) ∧ R c (q + 1)
  | .dispatch x fs args rets => R c q →
      (∃ (j : ℕ) (_ : j < fs.length), σ x = ofK (addressOfIndex j) ∧ CR fs[j] (args.map σ) (rets.map σ)) ∧
        R c (q + 1)
  | .callIf x f args => R c q → IsInK (σ x) ∧ (σ x ≠ 0 → CR f (args.map σ) []) ∧
      (R c (q + 1) ∨ ((∃ rest', rest = .ret [] :: rest') ∧ Fin c ∧ kret []))
  | .ret vs => R c q → kret (vs.map σ) ∧ Fin c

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
  ∀ (c : Ctx) (q e : ℕ), q + sizeL ss = e → AllOkL CR rd σ kret R Fin c e q ss → ∀ N : Prop, R c q →
    (R c e → N) → Stmt.HoldsList CR rd σ ss N kret ∧ (R c e ∨ Fin c)

end Defs

section Walk

variable {CR : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {R : Ctx → ℕ → Prop}
  {Fin : Ctx → Prop}

/-- The arm the selector picks: its walk, the arms' semantics, and the run at the arm's end. -/
theorem wk_pick (hFin : ∀ c : Ctx, c.t < c.a → ¬ Fin c) {t : ℕ} {x : V} {N : Prop}
    (hN : ∀ c' : Ctx, c'.t = t → t < c'.a → R c' c'.e → N) :
    ∀ (bs : List (List Stmt)) (j a : ℕ), t < a → (∀ b ∈ bs, WalkClaim CR rd σ kret R Fin b) →
      AllOkA CR rd σ kret R Fin t a bs → Pick σ R t x j a bs →
      Stmt.HoldsArms CR rd σ x j bs N kret ∧ ∃ c' : Ctx, c'.t = t ∧ t < c'.a ∧ R c' c'.e
  | [], _, _, _, _, _, h => h.elim
  | b :: bs, j, a, hta, hW, hA, hP => by
    obtain ⟨hAb, hAbs⟩ := hA
    rcases hP with ⟨hx, hR⟩ | hP
    · obtain ⟨hl, hr⟩ := hW b List.mem_cons_self ⟨a + sizeL b, t, a⟩ a (a + sizeL b) rfl hAb N hR
        (hN _ rfl hta)
      have hr' : R ⟨a + sizeL b, t, a⟩ (a + sizeL b) := hr.resolve_right (hFin _ hta)
      exact ⟨.inl ⟨hx, hl⟩, _, rfl, hta, hr'⟩
    · obtain ⟨hl, hr⟩ := wk_pick hFin hN bs (j + 1) (a + sizeL b) (by omega)
        (fun b' hb' ↦ hW b' (List.mem_cons_of_mem _ hb')) hAbs hP
      exact ⟨.inr hl, hr⟩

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

theorem wk_ite (hFin : ∀ c : Ctx, c.t < c.a → ¬ Fin c) (x : V) {z n ss : List Stmt}
    (ihz : WalkClaim CR rd σ kret R Fin z) (ihn : WalkClaim CR rd σ kret R Fin n)
    (ih : WalkClaim CR rd σ kret R Fin ss) : WalkClaim CR rd σ kret R Fin (.ite x z n :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨⟨hgo, hjoin⟩, ⟨hAz, hAn⟩, hA⟩ := hA
  simp only [sizeL, size] at he
  set j := q + 1 + sizeL z + sizeL n with hj
  have hjs : q + size (.ite x z n) = j := by simp only [size]; omega
  rw [hjs] at hA
  have rest : R c j → Stmt.HoldsList CR rd σ ss N kret ∧ (R c e ∨ Fin c) :=
    fun h ↦ ih c j e (by omega) hA N h hN
  obtain ⟨hK, hz, hn⟩ := hgo hR
  -- an arm walked to its end, then the rest from the join
  have arm : ∀ (b : List Stmt) (cb : Ctx) (a : ℕ), WalkClaim CR rd σ kret R Fin b → cb.t = q → q < cb.a →
      a = cb.a → a + sizeL b = cb.e → AllOkL CR rd σ kret R Fin cb cb.e a b → R cb a →
      Stmt.HoldsList CR rd σ b (Stmt.HoldsList CR rd σ ss N kret) kret ∧ (R c e ∨ Fin c) := by
    intro b cb a ihb ht hta ha hae hAb hRb
    obtain ⟨hl, hr⟩ := ihb cb a cb.e hae hAb _ hRb fun h ↦ (rest (hjoin cb ht hta h)).1
    exact ⟨hl, (rest (hjoin cb ht hta (hr.resolve_right (hFin cb (by omega))))).2⟩
  by_cases h0 : σ x = 0
  · obtain ⟨hl, hr⟩ := arm z _ (q + 1) ihz rfl (by simp) rfl rfl hAz (hz h0)
    exact ⟨⟨hK, fun _ ↦ hl, fun h ↦ absurd h0 h⟩, hr⟩
  · obtain ⟨hl, hr⟩ := arm n _ (q + 1 + sizeL z) ihn rfl (by simp; omega) rfl (by simp; omega) hAn (hn h0)
    exact ⟨⟨hK, fun h ↦ absurd h h0, fun _ ↦ hl⟩, hr⟩

theorem wk_match (hFin : ∀ c : Ctx, c.t < c.a → ¬ Fin c) (x : V) {arms : List (List Stmt)} {ss : List Stmt}
    (iha : ∀ b ∈ arms, WalkClaim CR rd σ kret R Fin b) (ih : WalkClaim CR rd σ kret R Fin ss) :
    WalkClaim CR rd σ kret R Fin (.match_ x arms :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨⟨hgo, hjoin⟩, hAa, hA⟩ := hA
  simp only [sizeL, size] at he
  have hjs : q + size (.match_ x arms) = q + 1 + sizeA arms := by simp only [size]; omega
  rw [hjs] at hA
  have rest : R c (q + 1 + sizeA arms) → Stmt.HoldsList CR rd σ ss N kret ∧ (R c e ∨ Fin c) :=
    fun h ↦ ih c _ e (by omega) hA N h hN
  obtain ⟨hl, c', ht, hta, hr⟩ := wk_pick (N := Stmt.HoldsList CR rd σ ss N kret) hFin
    (fun c' ht hta h ↦ (rest (hjoin c' ht hta h)).1) arms 0 (q + 1) (by omega) iha hAa (hgo hR)
  exact ⟨hl, (rest (hjoin c' ht hta hr)).2⟩

theorem wk_call (f : String) (args rets : List V) {ss : List Stmt} (ih : WalkClaim CR rd σ kret R Fin ss) :
    WalkClaim CR rd σ kret R Fin (.call f args rets :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨hgo, -, hA⟩ := hA
  simp only [sizeL, size] at he
  obtain ⟨hc, hR'⟩ := hgo hR
  obtain ⟨hl, hr⟩ := ih c (q + 1) e (by omega) hA N hR' hN
  exact ⟨⟨hc, hl⟩, hr⟩

theorem wk_dispatch (x : V) (fs : List String) (args rets : List V) {ss : List Stmt}
    (ih : WalkClaim CR rd σ kret R Fin ss) : WalkClaim CR rd σ kret R Fin (.dispatch x fs args rets :: ss) := by
  intro c q e he hA N hR hN
  obtain ⟨hgo, -, hA⟩ := hA
  simp only [sizeL, size] at he
  obtain ⟨hc, hR'⟩ := hgo hR
  obtain ⟨hl, hr⟩ := ih c (q + 1) e (by omega) hA N hR' hN
  exact ⟨⟨hc, hl⟩, hr⟩

theorem wk_callIf (x : V) (f : String) (args : List V) {ss : List Stmt} (ih : WalkClaim CR rd σ kret R Fin ss) :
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
theorem walkL (hFin : ∀ c : Ctx, c.t < c.a → ¬ Fin c) : ∀ ss : List Stmt, WalkClaim CR rd σ kret R Fin ss
  | [] => wk_nil
  | .atom a :: ss => wk_atom a (walkL hFin ss)
  | .ite x z n :: ss => wk_ite hFin x (walkL hFin z) (walkL hFin n) (walkL hFin ss)
  | .match_ x arms :: ss => wk_match hFin x (walkA hFin arms) (walkL hFin ss)
  | .call f args rets :: ss => wk_call f args rets (walkL hFin ss)
  | .dispatch x fs args rets :: ss => wk_dispatch x fs args rets (walkL hFin ss)
  | .callIf x f args :: ss => wk_callIf x f args (walkL hFin ss)
  | .ret vs :: ss => wk_ret vs ss

/-- The walk of each arm. -/
theorem walkA (hFin : ∀ c : Ctx, c.t < c.a → ¬ Fin c) :
    ∀ arms : List (List Stmt), ∀ b ∈ arms, WalkClaim CR rd σ kret R Fin b
  | [] => fun _ h ↦ absurd h List.not_mem_nil
  | b :: bs => fun b' h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ walkL hFin b) (fun h ↦ walkA hFin bs b' h)
end

end Walk

end

end LeanVM.Guest.Local
