/-
  LeanVM.Compiler.Check.Complete.Fast.Steps

  The fast check's short cuts are steps of `checkC`.
-/

module

public import LeanVM.Compiler.Check.Complete.Fast.AtomF

/-!
# The short cuts take the steps of `checkC`

`Rel.stepN` and `Rel.stepD`: a short cut gives `z`, or goes on from a state related to one the step of `checkC` reaches.
An atom taken with its own instruction leaves the instructions after it as they are, where `checkC` has drained them
first: the two states drain to the same one.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

/-! ## The step of `checkC` -/

variable {e : Env} {s : CSt}

theorem byDef_hit {ps : List PStmt} {d : V} {hit : Nat → Def → Bool} {hd : Nat → LOp → Bool} {c : Nat}
    (hc : cellV e d = some c) (hd1 : canon d = true) (h : hitAt s c (hit c) = true) :
    byDef e s ps d hit hd = some (s.know d, ps) := by
  unfold byDef; simp only [hc, hd1, h, Bool.and_self, Bool.cond_true]

theorem offs_cell {v : V} {x : Nat} (hk : s.known v = true) (hp : e.P v = some (.cell x)) :
    offs e s v x = some 0 := by
  unfold offs; simp only [hk, hp, Nat.beq_refl, Bool.cond_true]

/-- The state after `joinVs` of one value, of which the step reads all but whether that value is known. -/
theorem join_one (e : Env) (s : CSt) (ss : List Stmt) (d : V) : ∃ s1, joinVs e ss [d] s = s1 ∧ s1.D = s.D ∧ s1.R = s.R ∧
    s1.know d = s.know d ∧ (∀ v, s.known v = true → s1.known v = true) := by
  refine ⟨_, rfl, ?_⟩
  rw [joinVs, joinVs]
  rcases joinV_eq e s ss d with h | h <;> rw [h]
  · exact ⟨rfl, rfl, rfl, fun _ h => h⟩
  · exact ⟨rfl, rfl, know_know s d, fun _ h => know_known h⟩

/-- A cell a statement has just defined keeps its definition in the drain after it, and the values known stay known. -/
theorem drain_def {c : Nat} {x : Def} (ps : List PStmt) :
    hitAt (drain e ((s.wr c).df c x) ps).1 c = fun p => p x := by
  have h := (drain_W e ((s.wr c).df c x) ps (c := c) (by simp [CSt.df, CSt.wr])).2
  funext p
  unfold hitAt
  rw [h]
  simp [CSt.df, NMap.get?_insert]

theorem drain_known {v : V} (ps : List PStmt) (h : s.known v = true) : (drain e s ps).1.known v = true := by
  unfold CSt.known at h ⊢; rw [drain_K]; exact h

/-- The step of a statement whose value is known by the instruction drained just before it. -/
theorem drain_step (s1 : CSt) (ps : List PStmt) (d : V) :
    drain e (s1.know d) ps = drain e ((drain e s1 ps).1.know d) (drain e s1 ps).2 := by
  rw [drain_know, drain_know, drain_drain]

end
end LeanVM.Compiler.CheckC

namespace LeanVM.Compiler.CheckC.Fast

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

variable {β : Type} {e : FEnv} {k : FSt → List PStmt → β} {z : β} {f : FSt} {s : CSt}

/-! ## What a short cut gives -/

/-- `r` is `z`, or `k` on a state and statements that satisfy `Q`. -/
def Out (k : FSt → List PStmt → β) (z : β) (Q : FSt → List PStmt → Prop) (r : β) : Prop :=
  r = z ∨ ∃ f1 ps1, r = k f1 ps1 ∧ Q f1 ps1

variable {Q : FSt → List PStmt → Prop}

theorem Out.no : Out k z Q z := Or.inl rfl
theorem Out.go {f1 : FSt} {ps1 : List PStmt} (h : Q f1 ps1) : Out k z Q (k f1 ps1) := Or.inr ⟨_, _, rfl, h⟩
theorem Out.ite {c : Bool} {t : β} (h : c = true → Out k z Q t) : Out k z Q (ife c t z) := by
  cases c
  · exact .no
  · exact h rfl
theorem Out.itn {c : Bool} {t : β} (h : c = false → Out k z Q t) : Out k z Q (ife c z t) := by
  cases c
  · exact h rfl
  · exact .no
theorem Out.ite2 {c : Bool} {t u : β} (h : c = true → Out k z Q t) (h1 : c = false → Out k z Q u) :
    Out k z Q (ife c t u) := by
  cases c
  · exact h1 rfl
  · exact h rfl
theorem Out.seq {n : Nat} {g : Nat → β} (h : Out k z Q (g n)) : Out k z Q (natSeqK n g) := by rw [natSeqK_eq]; exact h
theorem Out.imp {Q1 : FSt → List PStmt → Prop} {r : β} (hq : ∀ f ps, Q f ps → Q1 f ps) (h : Out k z Q r) :
    Out k z Q1 r :=
  Or.imp id (fun ⟨f1, ps1, h1, h2⟩ => ⟨f1, ps1, h1, hq _ _ h2⟩) h

/-- The code `y` is the place of `v`. -/
structure IsPl (P : PlaceTable) (v : V) (y : Nat) : Prop where
  canon : CheckC.canon v = true
  cell : y < 1048576 → P.places v = some (.cell y)
  shifted : 1048576 ≤ y → P.places v = some (.shifted (base y) (shift y))

theorem Out.pl {P : PlaceTable} {v : V} {g : Nat → Nat → β} (h : ∀ y, IsPl P v y → Out k z Q (g v.idx y)) :
    Out k z Q (Fast.pl P v z g) := by
  rcases pl_cases P v with ⟨-, h1⟩ | ⟨n, hn, hp, hc, h1⟩ | ⟨y, hy, hp, hc, h1⟩ <;> rw [h1]
  · exact .no
  · exact h n ⟨hc, fun _ => hp, fun h1 => absurd hn (Nat.not_lt.mpr h1)⟩
  · exact h y ⟨hc, fun h1 => absurd h1 (Nat.not_lt.mpr hy), fun _ => hp⟩

theorem cellV_of {v : V} {c : Nat} (h : e.P.places v = some (.cell c)) : CheckC.cellV e.env v = some c := by
  unfold CheckC.cellV; rw [show e.env.P = e.P.places from rfl, h]

theorem lor_lt {a b n : Nat} (h : Nat.lor a b < 2 ^ n) : a < 2 ^ n ∧ b < 2 ^ n :=
  ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩

theorem known_canon {v : V} (h : Rel f s) (hc : CheckC.canon v = true) (hk : bit f.K v.idx = true) :
    s.known v = true := by
  rw [← known_of h hc]; exact hk

/-- The atom `a` from `s0` and `ps0`, not drained, leads to `f1` and `ps1`: `checkC`'s step goes to a state that drains
as one related to `f1`, whatever block is after the atom. -/
def AtomN (e : FEnv) (a : Atom) (s0 : CSt) (ps0 : List PStmt) (f1 : FSt) (ps1 : List PStmt) : Prop :=
  ∃ s3, Rel f1 s3 ∧ ∀ ss, ∃ s2 ps2, CheckC.atomC e.env
    (CheckC.joinVs e.env ss (defsOf (.atom a)) (CheckC.drain e.env s0 ps0).1) (CheckC.drain e.env s0 ps0).2 a =
      some (s2, ps2) ∧
    CheckC.drain e.env s3 ps1 = CheckC.drain e.env s2 ps2

/-- The atom `a` from the drained `s` and `ps` leads to `f1` and `ps1`. -/
def AtomD (e : FEnv) (a : Atom) (s : CSt) (ps : List PStmt) (f1 : FSt) (ps1 : List PStmt) : Prop :=
  ∀ ss, ∃ s1, CheckC.atomC e.env (CheckC.joinVs e.env ss (defsOf (.atom a)) s) ps a = some (s1, ps1) ∧ Rel f1 s1

/-! ## With its own instruction -/

theorem eq2_iff {x y a b : Nat} (h : eq2 x y a b = true) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [eq2, ife_eq, Bool.cond_eq_ite] at h
  split at h
  · next h1 => exact Or.inl ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h⟩
  · split at h
    · next h1 => exact Or.inr ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h⟩
    · cases h

/-- What a sum or product short cut checked. -/
structure Bin (e : FEnv) (s : CSt) (d a b : V) (x y c : Nat) : Prop where
  ka : s.known a = true
  kb : s.known b = true
  cd : CheckC.canon d = true
  pd : e.P.places d = some (.cell c)
  ab : (e.P.places a = some (.cell x) ∧ e.P.places b = some (.cell y)) ∨
    (e.P.places a = some (.cell y) ∧ e.P.places b = some (.cell x))

theorem Bin.prod {d a b : V} {x y c : Nat} (h : Bin e s d a b x y c) {s1 : CSt}
    (hk : ∀ v, s.known v = true → s1.known v = true) : CheckC.prodIs e.env s1 a b x y 0 = true := by
  unfold CheckC.prodIs
  rcases h.ab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [offs_cell (e := e.env) (hk _ h.ka) h1, offs_cell (e := e.env) (hk _ h.kb) h2, sumIs]

theorem Bin.pair {d a b : V} {x y c : Nat} (h : Bin e s d a b x y c) {s1 : CSt}
    (hk : ∀ v, s.known v = true → s1.known v = true) : CheckC.pair e.env s1 a b x y = true := by
  unfold CheckC.pair CheckC.atCell
  rcases h.ab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [offs_cell (e := e.env) (hk _ h.ka) h1, offs_cell (e := e.env) (hk _ h.kb) h2]

theorem beq_t {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem binN_ok (h : Rel f s) {d a b : V} {x y c : Nat} {ps : List PStmt} {o : Def} :
    Out k z (fun f1 ps1 => ps1 = ps ∧ Rel f1 (((s.wr c).df c o).know d) ∧ Bin e s d a b x y c ∧
      (CheckC.fr e.env s c && (s.L.testBit x && s.L.testBit y)) = true) (binN e k z o f d a b x y c ps) := by
  have hr := ((h.wr c).df c o).know d
  obtain ⟨W, L, K, F, D, R, tb⟩ := f
  unfold binN
  refine Out.pl fun ya ha => ?_
  refine Out.pl fun yb hb => ?_
  refine Out.pl fun yd hd => ?_
  refine .ite fun h1 => .ite fun h2 => .ite fun h3 => .ite fun h4 => .itn fun h5 => .ite fun h6 => .ite fun h7 =>
    .ite fun h8 => .ite fun h9 => .go ⟨rfl, hr, ?_, ?_⟩
  all_goals
    have e1 := beq_t h1; subst e1
    obtain ⟨hx, h9⟩ := lor_lt (n := 20) (Nat.blt_eq.mp h9)
    obtain ⟨hy, hc⟩ := lor_lt h9
  · refine ⟨known_canon h ha.canon h3, known_canon h hb.canon h4, hd.canon, hd.cell hc, ?_⟩
    rcases eq2_iff h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha.cell hx, hb.cell hy⟩
    · exact Or.inr ⟨ha.cell hy, hb.cell hx⟩
  · rw [← bitL_eq h, ← bitL_eq h]
    unfold CheckC.fr
    rw [← bitW_eq h, h5]
    show (!false && Nat.blt yd e.size && (bit L x && bit L y)) = true
    rw [h6, h7, h8]; rfl

/-- `checkC`'s step where the instruction drained before the atom defines its cell. -/
theorem atomN_of {a : Atom} {d : V} {c : Nat} {x : Def} {ps0 ps : List PStmt} {f1 : FSt}
    (hd : defsOf (.atom a) = [d]) (hr : Rel f1 (((s.wr c).df c x).know d))
    (hdr : CheckC.drain e.env s ps0 = CheckC.drain e.env ((s.wr c).df c x) ps)
    (hs : ∀ s2 ps2, (∀ v, s.known v = true → s2.known v = true) → (CheckC.hitAt s2 c = fun p => p x) →
      CheckC.atomC e.env s2 ps2 a = some (s2.know d, ps2)) : AtomN e a s ps0 f1 ps := by
  refine ⟨_, hr, fun ss => ?_⟩
  have hh := drain_def (e := e.env) (s := s) (c := c) (x := x) ps
  have hk1 : ∀ v, s.known v = true → (CheckC.drain e.env ((s.wr c).df c x) ps).1.known v = true :=
    fun v hv => drain_known (s := (s.wr c).df c x) ps hv
  rw [hdr, hd]
  generalize (s.wr c).df c x = s1 at hh hk1 ⊢
  obtain ⟨s2, hj, hD, -, hK, hkn⟩ := join_one e.env (CheckC.drain e.env s1 ps).1 ss d
  refine ⟨_, _, ?_, drain_step s1 ps d⟩
  rw [hj, ← hK]
  refine hs _ _ (fun v hv => hkn v (hk1 v hv)) ?_
  unfold CheckC.hitAt at hh ⊢
  rw [hD, hh]

theorem mulN_ok (h : Rel f s) {d a b : V} {x y c : Nat} {hs : List LHint} {ps : List PStmt} :
    Out k z (AtomN e (.mul d a b) s (.op hs (.mul x y c) :: ps)) (binN e k z (.mul x y) f d a b x y c ps) := by
  refine (binN_ok h).imp fun f1 ps1 ⟨hps, h2, h3, h4⟩ => ?_
  subst hps
  refine atomN_of rfl h2 (by rw [CheckC.drain]; simp only [h4, Bool.cond_true]) fun s2 ps2 hk hh => ?_
  have hp : e.env.P d = some (.cell c) := h3.pd
  simp only [CheckC.atomC, hk a h3.ka, hk b h3.kb, Bool.cond_true, hp]
  exact byDef_hit (cellV_of h3.pd) h3.cd (by rw [hh]; exact h3.prod hk)

theorem addN_ok (h : Rel f s) {d a b : V} {x y c : Nat} {hs : List LHint} {ps : List PStmt} :
    Out k z (AtomN e (.add d a b) s (.op hs (.xor x y c) :: ps)) (binN e k z (.xor x y) f d a b x y c ps) := by
  refine (binN_ok h).imp fun f1 ps1 ⟨hps, h2, h3, h4⟩ => ?_
  subst hps
  refine atomN_of rfl h2 (by rw [CheckC.drain]; simp only [h4, Bool.cond_true]) fun s2 ps2 hk hh => ?_
  simp only [CheckC.atomC, hk a h3.ka, hk b h3.kb, Bool.and_self, Bool.cond_true]
  exact byDef_hit (cellV_of h3.pd) h3.cd (by rw [hh]; exact h3.pair hk)

theorem eqL_iff {l : Nat × Nat × Nat} {x y w : Nat} (h : eqL l x y w = true) : (x, y, w) = l := by
  obtain ⟨a, b, c⟩ := l
  simp only [eqL, band_eq, Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, Nat.eq_of_beq_eq_true h.2.2]

/-- A constant not in the cell by its definition. -/
theorem hit_const {l : Parameters.E} {x y w n : Nat} (hl : (x, y, w) = limbsOf l)
    (h : ¬ CheckC.isConst s n x y w = true) :
    CheckC.hitAt s n (fun x => match x with
      | .const x y z => decide ((x, y, z) = limbsOf l)
      | _ => false) = false := by
  unfold CheckC.isConst at h
  unfold CheckC.hitAt
  cases hq : s.D.get? n with
  | none => rfl
  | some q =>
    rw [hq] at h
    cases q with
    | const a b c =>
      refine decide_eq_false fun he => h ?_
      rw [← hl] at he
      cases he
      simp
    | _ => rfl

theorem fr_of (h : Rel f s) {c : Nat} (hw : bit f.W c = false) (hc : Nat.blt c e.size = true) :
    CheckC.fr e.env s c = true := by
  unfold CheckC.fr; rw [← bitW_eq h, hw]; show (!false && Nat.blt c e.size) = true; rw [hc]; rfl

theorem not_fr (h : Rel f s) {c : Nat} (hw : bit f.W c = true) : CheckC.fr e.env s c = false := by
  unfold CheckC.fr; rw [← bitW_eq h, hw]; rfl

theorem joinVs_known (ss : List Stmt) {d : V} (h : s.known d = true) : CheckC.joinVs e.env ss [d] s = s := by
  unfold CSt.known at h
  simp only [Bool.and_eq_true] at h
  rw [CheckC.joinVs, CheckC.joinVs, joinV_known ss h.2]

theorem constN_ok (h : Rel f s) {d : V} {l : Parameters.E} {x y w c : Nat} {hs : List LHint} {ps : List PStmt} :
    Out k z (AtomN e (.const d l) s (.op hs (.set c (.const x y w)) :: ps))
      (constN e k z f d (limbsOf l) x y w c ps) := by
  have hr := ((h.wr c).df c (.const x y w)).know d
  obtain ⟨W, L, K, F, D, R, tb⟩ := f
  unfold constN
  refine Out.pl fun yd hd => ?_
  refine .ite fun h1 => .ite fun h2 => .ite2 (fun h3 => .ite fun h4 => .ite fun h5 => .itn fun h6 => .go ?_)
    fun h3 => .ite fun h4 => .ite fun h5 => .go ?_
  rotate_left
  · have e1 := beq_t h1; subst e1
    have hl := eqL_iff h5
    have hc := cellV_of (e := e) (hd.cell (Nat.blt_eq.mp h2))
    exact atomN_of (c := yd) (x := .const x y w) rfl hr
      (by rw [CheckC.drain]; simp only [fr_of (e := e) h h3 h4, Bool.cond_true])
      fun s2 ps2 _ hh => byDef_hit hc hd.canon (by rw [hh]; exact decide_eq_true hl)
  · have e1 := beq_t h1; subst e1
    have hl := eqL_iff h5
    have hc := cellV_of (e := e) (hd.cell (Nat.blt_eq.mp h2))
    -- Known already: the instruction asserts it.
    have hk : s.known d = true := known_canon h hd.canon h4
    have hdr : CheckC.drain e.env s (.op hs (.set yd (.const x y w)) :: ps) =
        (s, .op hs (.set yd (.const x y w)) :: ps) := by
      rw [CheckC.drain]; simp only [not_fr h h3, Bool.cond_false]
    refine ⟨s, h, fun ss => ⟨s, ps, ?_, rfl⟩⟩
    rw [hdr]
    show CheckC.atomC e.env (CheckC.joinVs e.env ss [d] s) _ _ = _
    rw [joinVs_known ss hk]
    have hn := hit_const (s := s) (n := yd) hl (by rw [← isConst_eq h, h6]; exact Bool.false_ne_true)
    simp only [CheckC.atomC, CheckC.byDef, hc]
    generalize hg : CheckC.hitAt s yd _ = q
    obtain rfl : q = false := hg.symm.trans hn
    simp only [Bool.and_false, Bool.cond_false, hk, Bool.cond_true, Nat.beq_refl, hl, decide_true, Bool.and_self]

/-! ## Loads -/

theorem base_lt {y : Nat} (h : y < 1048576) : base y = y := by
  show y &&& (2 ^ 20 - 1) = y
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem ptr_ok {p : V} {y off : Nat} (hp : IsPl e.P p y) (hk : s.known p = true) :
    CheckC.ptr e.env s p off = some (base y, ife (Nat.blt y 1048576) off (Nat.add (shift y) off)) := by
  unfold CheckC.ptr
  simp only [hk, Bool.cond_true, show e.env.P = e.P.places from rfl]
  by_cases hy : y < 1048576
  · rw [hp.cell hy, Nat.blt_eq.mpr hy, base_lt hy]; rfl
  · rw [hp.shifted (Nat.not_lt.mp hy), Bool.eq_false_iff.mpr fun h => hy (Nat.blt_eq.mp h)]; rfl

theorem loadN_ok (h : Rel f s) {d p : V} {off x o c : Nat} {hs : List LHint} {ps : List PStmt} :
    Out k z (AtomN e (.load d p off) s (.op hs (.deref x o c .cell) :: ps)) (loadN e k z f d p off x o c ps) := by
  have hdr : CheckC.drain e.env s (.op hs (.deref x o c .cell) :: ps) = (s, .op hs (.deref x o c .cell) :: ps) := by
    simp [CheckC.drain]
  have hr := ((h.wr c).know d).ld c x o
  obtain ⟨W, L, K, F, D, R, tb⟩ := f
  unfold loadN
  refine Out.pl fun yp hp => ?_
  refine Out.pl fun yd hd => ?_
  refine .ite fun h1 => .ite fun h2 => .ite fun h3 => .ite fun h4 => .ite fun h5 =>
    .ite2 (fun h6 => .itn fun h7 => .go ?_)
      fun h6 => .itn fun h7 => .itn fun h8 => .itn fun h9 => .ite fun h10 => .go ?_
  rotate_left
  · have e1 := beq_t h1; subst e1
    have hpd := hd.cell (Nat.blt_eq.mp h3)
    have hc := cellV_of (e := e) hpd
    have hq := ptr_ok (s := s) (off := off) hp (known_canon h hp.canon h4)
    rw [beq_t h2, ← beq_t h5] at hq
    have hk : s.known d = false := by rw [← known_of h hd.canon]; exact h6
    refine ⟨((s.wr yd).know d).ld yd x o, hr, fun ss => ⟨_, ps, ?_, rfl⟩⟩
    rw [hdr]
    show CheckC.atomC e.env (CheckC.joinVs e.env ss [d] s) _ _ = _
    rw [CheckC.joinVs, CheckC.joinVs, joinV_fresh ss hc (by rw [← bitL_eq h]; exact h8)]
    rw [h.R] at h9
    have ha : CheckC.atCell e.env s d yd = false := by
      unfold CheckC.atCell CheckC.offs; simp only [hk, Bool.cond_false]
    simp only [CheckC.atomC, hq, CheckC.loadedAt, hc, h9, ha, Bool.and_false, Bool.cond_false, Nat.beq_refl,
      Bool.and_self, Bool.cond_true, hd.canon, fr_of (e := e) h h7 h10]
  · have e1 := beq_t h1; subst e1
    have hpd := hd.cell (Nat.blt_eq.mp h3)
    have hc := cellV_of (e := e) hpd
    have hq := ptr_ok (s := s) (off := off) hp (known_canon h hp.canon h4)
    rw [beq_t h2, ← beq_t h5] at hq
    have hk : s.known d = true := known_canon h hd.canon h6
    refine ⟨_, h.ld yd x o, fun ss => ⟨_, ps, ?_, rfl⟩⟩
    rw [hdr]
    show CheckC.atomC e.env (CheckC.joinVs e.env ss [d] s) _ _ = _
    rw [joinVs_known ss hk]
    rw [h.R] at h7
    have ha : CheckC.atCell e.env s d yd = true := by unfold CheckC.atCell; rw [offs_cell (e := e.env) hk hpd]; rfl
    simp only [CheckC.atomC, hq, CheckC.loadedAt, hc, h7, ha, Bool.and_false, Bool.cond_false, Nat.beq_refl,
      Bool.and_self, Bool.cond_true]

/-! ## Runs of new values -/

/-- The values are placed in the cells from `c` on. -/
def Run (e : FEnv) : List V → Nat → Prop
  | [], _ => True
  | v :: vs, c => IsPl e.P v c ∧ Run e vs (Nat.succ c)

/-- The cells of the values of the run not in `K`, and those values. -/
def newOf (K : Nat) : List V → Nat → Nat × Nat
  | [], _ => (0, 0)
  | v :: vs, c => bif K.testBit v.idx then newOf K vs (Nat.succ c)
    else ((newOf K vs (Nat.succ c)).1 ||| 1 <<< c, (newOf K vs (Nat.succ c)).2 ||| 1 <<< v.idx)

theorem outQ_ok {K : Nat} {g : Nat → Nat → Nat → β} : ∀ (vs : List V) (c M N : Nat),
    (∀ M1 N1, Run e vs c → M1 >>> 64 = M >>> 64 ||| (newOf (K >>> 64) vs c).1 →
      N1 >>> 64 = N >>> 64 ||| (newOf (K >>> 64) vs c).2 → Out k z Q (g (c + vs.length) M1 N1)) →
    Out k z Q (outQ z e.P K g vs c M N)
  | [], c, M, N, h => h M N trivial (by simp [newOf]) (by simp [newOf])
  | v :: vs, c, M, N, h => by
    rw [outQ]
    refine Out.pl fun y hy => ?_
    refine .ite fun h1 => ?_
    refine .seq ?_
    refine .ite2 (fun h2 => ?_) fun h2 => ?_
    rotate_left
    · refine .seq ?_
      refine .seq ?_
      have e1 := beq_t h1; subst e1
      rw [bit_eq] at h2
      refine outQ_ok vs (Nat.succ y) _ _ fun M1 N1 hr hM hN => ?_
      rw [show Nat.succ y + vs.length = y + (v :: vs).length by simp only [List.length_cons]; omega]
      refine h M1 N1 ⟨hy, hr⟩ ?_ ?_
      · rw [hM, newOf, h2, sh_ins]; simp only [Bool.cond_false]; rw [Nat.or_assoc, Nat.or_comm (1 <<< y)]
      · rw [hN, newOf, h2, sh_ins]; simp only [Bool.cond_false]; rw [Nat.or_assoc, Nat.or_comm (1 <<< v.idx)]
    · have e1 := beq_t h1; subst e1
      rw [bit_eq] at h2
      refine outQ_ok vs (Nat.succ y) _ _ fun M1 N1 hr hM hN => ?_
      rw [show Nat.succ y + vs.length = y + (v :: vs).length by simp only [List.length_cons]; omega]
      refine h M1 N1 ⟨hy, hr⟩ ?_ ?_
      · rw [hM, newOf, h2]; rfl
      · rw [hN, newOf, h2]; rfl

/-- What `runQ` checked of the run `vs` from `c` on. -/
structure Fresh (e : FEnv) (s : CSt) (vs : List V) (c : Nat) : Prop where
  run : Run e vs c
  W : s.W &&& (newOf s.K vs c).1 = 0
  L : s.L &&& (newOf s.K vs c).1 = 0
  size : c + vs.length ≤ e.size
  low : c + vs.length ≤ 1048576

theorem runQ_ok (h : Rel f s) {vs : List V} {c : Nat} {ps : List PStmt}
    (hq : ∀ f1, Fresh e s vs c → Rel f1 (s.run (newOf s.K vs c).1 (newOf s.K vs c).2) → Q f1 ps) :
    Out k z Q (runQ e k z f vs c ps) := by
  obtain ⟨W, L, K, F, D, R, tb⟩ := f
  refine outQ_ok vs c 0 0 fun M N hr hM hN => ?_
  refine .ite fun h1 => .ite fun h2 => .ite fun h3 => ?_
  refine .seq ?_
  refine .seq ?_
  refine .seq ?_
  refine .go ?_
  have hK : K >>> 64 = s.K := h.K
  rw [hK, show (0 : Nat) >>> 64 = 0 from rfl, Nat.zero_or] at hM hN
  rw [band_eq, dj_eq, dj_eq, Bool.and_eq_true, hM, show W >>> 64 = s.W from h.W, show L >>> 64 = s.L from h.L] at h1
  exact hq _ ⟨hr, beq_t h1.1, beq_t h1.2, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
    (h.sets (by rw [sh_un, hM, h.W]) (by rw [sh_un, hM, h.L]) (by rw [sh_un, hN, h.K]))

theorem and_or_bit {A B c : Nat} (h : A &&& (B ||| 1 <<< c) = 0) : A &&& B = 0 ∧ A.testBit c = false := by
  have hb : ∀ i, (A.testBit i && (B ||| 1 <<< c).testBit i) = false := fun i => by
    rw [← Nat.testBit_and, h, Nat.zero_testBit]
  constructor
  · refine Nat.eq_of_testBit_eq fun i => ?_
    have := hb i
    rw [testBit_or] at this
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases h1 : A.testBit i <;> cases h2 : B.testBit i <;> simp_all
  · have := hb c
    rw [testBit_or] at this
    simpa using this

/-- No value of the run is joined. -/
theorem joinVs_run (ss : List Stmt) : ∀ (vs : List V) (c : Nat), Run e vs c → c + vs.length ≤ 1048576 →
    s.L &&& (newOf s.K vs c).1 = 0 → CheckC.joinVs e.env ss vs s = s
  | [], _, _, _, _ => rfl
  | v :: vs, c, hr, hl, h => by
    simp only [List.length_cons] at hl
    rw [CheckC.joinVs]
    rw [newOf] at h
    cases hk : s.K.testBit v.idx <;> rw [hk] at h
    · obtain ⟨h1, h2⟩ := and_or_bit h
      rw [joinV_fresh ss (cellV_of (hr.1.cell (by omega))) h2]
      exact joinVs_run ss vs (Nat.succ c) hr.2 (by omega) h1
    · rw [joinV_known ss hk]
      exact joinVs_run ss vs (Nat.succ c) hr.2 (by omega) h

theorem outRun_run {K : Nat} : ∀ (vs : List V) (c : Nat), Run e vs c → c + vs.length ≤ e.size →
    c + vs.length ≤ 1048576 → CheckC.outRun e.env K vs c = some (newOf K vs c)
  | [], c, _, h, _ => by
    rw [CheckC.outRun, show Nat.ble c e.env.size = true from Nat.ble_eq_true_of_le h]; rfl
  | v :: vs, c, hr, h, h1 => by
    simp only [List.length_cons] at h h1
    rw [CheckC.outRun, cellV_of (hr.1.cell (by omega)), outRun_run vs (Nat.succ c) hr.2 (by omega) (by omega)]
    simp only [Nat.beq_refl, hr.1.canon, Bool.and_self, Bool.cond_true]
    rw [newOf]
    cases K.testBit v.idx <;> rfl

theorem atQ_ok (h : Rel f s) : ∀ (vs : List V) (cs : List Nat), atQ e f vs cs = true →
    CheckC.atCells e.env s vs cs = true
  | [], [], _ => rfl
  | [], _ :: _, h1 => by cases h1
  | _ :: _, [], h1 => by cases h1
  | v :: vs, c :: cs, h1 => by
    have h2 : Fast.pl e.P v false (fun i y => ife (bit f.K i) (ife (Nat.beq y c)
      (ife (Nat.blt c 1048576) (atQ e f vs cs) false) (ife (atCell e f v c) (atQ e f vs cs) false)) false) = true := h1
    rw [CheckC.atCells, Bool.and_eq_true]
    rcases pl_cases e.P v with ⟨-, hp⟩ | ⟨y, hy, hp, hc, hl⟩ | ⟨y, hy, hp, hc, hl⟩
    · rw [hp] at h2; cases h2
    all_goals
      rw [hl] at h2
      simp only [ife_eq, Bool.cond_eq_ite] at h2
      split at h2
      · next hk =>
        split at h2
        · next hy1 =>
          split at h2
          · next hc1 =>
            cases beq_t hy1
            have := Nat.blt_eq.mp hc1
            first
              | omega
              | (refine ⟨?_, atQ_ok h vs cs h2⟩
                 unfold CheckC.atCell; rw [offs_cell (e := e.env) (known_canon h hc hk) hp]; rfl)
          · cases h2
        · split at h2
          · next ha => rw [atCell_eq h] at ha; exact ⟨ha, atQ_ok h vs cs h2⟩
          · cases h2
      · cases h2

theorem keccakN_ok (h : Rel f s) {is os : List V} {g g1 : KeccakFlags} {m0 m1 m2 m3 t b8 cap out x0 x1 : Nat}
    {hs : List LHint} {ps : List PStmt} :
    Out k z (AtomN e (.keccak is os g) s (.op hs (.keccak m0 m1 m2 m3 t b8 cap out x0 x1 g1) :: ps))
      (ife (sameFlags g1 g) (ife (atQ e f is [m0, m1, m2, m3, t, Nat.add t 1, Nat.add t 2, Nat.add t 3, b8,
          cap, Nat.add cap 1, Nat.add cap 2, Nat.add cap 3, x0, Nat.add x0 1, x1, Nat.add x1 1])
        (runQ e k z f os out ps) z) z) := by
  refine .ite fun h1 => .ite fun h2 => runQ_ok h fun f1 hf hr => ⟨_, hr, fun ss => ⟨_, ps, ?_, rfl⟩⟩
  have hdr : CheckC.drain e.env s (.op hs (.keccak m0 m1 m2 m3 t b8 cap out x0 x1 g1) :: ps) =
      (s, .op hs (.keccak m0 m1 m2 m3 t b8 cap out x0 x1 g1) :: ps) := by simp [CheckC.drain]
  rw [hdr]
  show CheckC.atomC e.env (CheckC.joinVs e.env ss os s) _ _ = _
  rw [joinVs_run ss os out hf.run hf.low hf.L]
  simp only [CheckC.atomC, CheckC.ckKeccak, h1, atQ_ok h _ _ h2, outRun_run os out hf.run hf.size hf.low, hf.W,
    Nat.beq_refl, Bool.and_self, Bool.cond_true]

/-- **An atom with its own instruction.** -/
theorem Rel.stepN (h : Rel f s) (e : FEnv) (t : Stmt) (ps : List PStmt) (k : FSt → List PStmt → β) (z : β) :
    stepN e k z t f ps = z ∨ ∃ a f1 ps1, t = .atom a ∧ stepN e k z t f ps = k f1 ps1 ∧
      ∀ ss, ∃ s2 ps2 s3, CheckC.atomC e.env (CheckC.joinVs e.env ss (defsOf t) (CheckC.drain e.env s ps).1)
        (CheckC.drain e.env s ps).2 a = some (s2, ps2) ∧ Rel f1 s3 ∧
          CheckC.drain e.env s3 ps1 = CheckC.drain e.env s2 ps2 := by
  have key : ∀ a : Atom, t = .atom a → Out k z (AtomN e a s ps) (Fast.stepN e k z t f ps) →
      Fast.stepN e k z t f ps = z ∨ ∃ a f1 ps1, t = .atom a ∧ Fast.stepN e k z t f ps = k f1 ps1 ∧
      ∀ ss, ∃ s2 ps2 s3, CheckC.atomC e.env (CheckC.joinVs e.env ss (defsOf t) (CheckC.drain e.env s ps).1)
        (CheckC.drain e.env s ps).2 a = some (s2, ps2) ∧ Rel f1 s3 ∧
          CheckC.drain e.env s3 ps1 = CheckC.drain e.env s2 ps2 := by
    rintro a rfl (h1 | ⟨f1, ps1, h1, s3, h2, h3⟩)
    · exact Or.inl h1
    · refine Or.inr ⟨a, f1, ps1, rfl, h1, fun ss => ?_⟩
      obtain ⟨s2, ps2, h4, h5⟩ := h3 ss
      exact ⟨s2, ps2, s3, h4, h2, h5⟩
  cases t with
  | atom a =>
    refine key a rfl ?_
    rcases ps with _ | ⟨p, ps⟩
    · exact .no
    cases p with
    | op hs o =>
      cases a with
      | const d c => cases o with
        | set n v => cases v with
          | const x y w => exact constN_ok h
          | _ => exact .no
        | _ => exact .no
      | add d a b => cases o with
        | xor x y c => exact addN_ok h
        | _ => exact .no
      | mul d a b => cases o with
        | mul x y c => exact mulN_ok h
        | _ => exact .no
      | load d p off => cases o with
        | deref x o1 c m => cases m with
          | cell => exact loadN_ok h
          | _ => exact .no
        | _ => exact .no
      | keccak is os g => cases o with
        | keccak => exact keccakN_ok h
        | _ => exact .no
      | _ => exact .no
    | _ => exact .no
  | _ => exact Or.inl rfl

/-! ## After the drain -/

theorem D_of (h : Rel f s) {n : Nat} {o : Def} (hb : bit f.F n = true) (hc : IsCode f.tb (f.tb.at n) o) :
    s.D.get? n = some o := by
  rw [← h.D, dget_eq, hb]; exact hc _

/-- `checkC`'s step where the cell already has its definition. -/
theorem atomD_of {a : Atom} {d : V} {ps : List PStmt} {f1 : FSt} (hd : defsOf (.atom a) = [d]) (hr : Rel f1 (s.know d))
    (hs : ∀ s2, s2.D = s.D → s2.R = s.R → (∀ v, s.known v = true → s2.known v = true) →
      CheckC.atomC e.env s2 ps a = some (s2.know d, ps)) : AtomD e a s ps f1 ps := by
  intro ss
  obtain ⟨s2, hj, hD, hR, hK, hkn⟩ := join_one e.env s ss d
  refine ⟨s.know d, ?_, hr⟩
  rw [hd, hj, ← hK]
  exact hs s2 hD hR hkn

theorem hitAt_of {s2 : CSt} (hD : s2.D = s.D) {c : Nat} {o : Def} (h : s.D.get? c = some o) (p : Def → Bool) :
    CheckC.hitAt s2 c p = p o := by
  unfold CheckC.hitAt; rw [hD, h]

theorem Rel.know1 {W L K F : Nat} {D : NMap Def} {R : NMap (List (Nat × Nat))} {tb : Tabs}
    (h : Rel ⟨W, L, K, F, D, R, tb⟩ s) (d : V) : Rel ⟨W, L, ins K d.idx, F, D, R, tb⟩ (s.know d) :=
  h.sets h.W h.L (by rw [sh_ins]; exact congrArg (· ||| _) h.K)

theorem constQ_ok (h : Rel f s) {d : V} {l : Parameters.E} {ps : List PStmt} :
    Out k z (AtomD e (.const d l) s ps) (constQ e k z f ps d (limbsOf l)) := by
  unfold constQ
  refine Out.pl fun y hd => .ite fun h1 => .ite fun h2 => .go (atomD_of rfl (h.know d) fun s2 hD _ _ => ?_)
  refine byDef_hit (cellV_of (hd.cell (Nat.blt_eq.mp h1))) hd.canon ?_
  rw [isConst_eq h] at h2
  unfold CheckC.isConst at h2
  split at h2
  · next hc =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at h2
    rw [hitAt_of hD hc, h2.1, h2.2.1, h2.2.2]; exact decide_eq_true rfl
  · cases h2

theorem binQ_ok (h : Rel f s) {hit : Nat → Nat → Def → Bool} {d a b : V} {ps : List PStmt} {o : Nat → Nat → Def}
    {at1 : Atom} (hdf : defsOf (.atom at1) = [d]) (ho : ∀ {x y q}, hit x y q = true → q = o x y ∨ q = o y x)
    (hs : ∀ s2 x y c, Bin e s2 d a b x y c → CheckC.hitAt s2 c = (fun p => p (o x y)) →
      CheckC.atomC e.env s2 ps at1 = some (s2.know d, ps)) :
    Out k z (AtomD e at1 s ps) (binQ e k z hit f ps d a b) := by
  unfold binQ
  refine Out.pl fun ya ha => Out.pl fun yb hb => Out.pl fun y hd => ?_
  refine .ite fun h1 => .ite fun h2 => .ite fun h3 => .ite fun h4 =>
    .go (atomD_of hdf (h.know d) fun s2 hD _ hk => ?_)
  obtain ⟨hy, h3⟩ := lor_lt (n := 20) (Nat.blt_eq.mp h3)
  obtain ⟨hya, hyb⟩ := lor_lt h3
  have ka := hk a (known_canon h ha.canon h1)
  have kb := hk b (known_canon h hb.canon h2)
  rw [hitAt_eq h] at h4
  unfold CheckC.hitAt at h4
  split at h4
  · next hc =>
    rcases ho h4 with rfl | rfl
    · exact hs s2 ya yb y ⟨ka, kb, hd.canon, hd.cell hy, Or.inl ⟨ha.cell hya, hb.cell hyb⟩⟩ (funext (hitAt_of hD hc))
    · exact hs s2 yb ya y ⟨ka, kb, hd.canon, hd.cell hy, Or.inr ⟨ha.cell hya, hb.cell hyb⟩⟩ (funext (hitAt_of hD hc))
  · cases h4

theorem isMul_iff {x y : Nat} {q : Def} (h : isMul x y q = true) : q = .mul x y ∨ q = .mul y x := by
  unfold isMul at h
  split at h
  · rcases eq2_iff h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · cases h

theorem isXor_iff {x y : Nat} {q : Def} (h : isXor x y q = true) : q = .xor x y ∨ q = .xor y x := by
  unfold isXor at h
  split at h
  · rcases eq2_iff h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · cases h

theorem mulQ_ok (h : Rel f s) {d a b : V} {ps : List PStmt} :
    Out k z (AtomD e (.mul d a b) s ps) (binQ e k z isMul f ps d a b) := by
  refine binQ_ok h (o := .mul) rfl isMul_iff fun s2 x y c h3 hh => ?_
  have hp : e.env.P d = some (.cell c) := h3.pd
  simp only [CheckC.atomC, h3.ka, h3.kb, Bool.cond_true, hp]
  exact byDef_hit (cellV_of h3.pd) h3.cd (by rw [hh]; exact h3.prod fun _ h => h)

theorem addQ_ok (h : Rel f s) {d a b : V} {ps : List PStmt} :
    Out k z (AtomD e (.add d a b) s ps) (binQ e k z isXor f ps d a b) := by
  refine binQ_ok h (o := .xor) rfl isXor_iff fun s2 x y c h3 hh => ?_
  simp only [CheckC.atomC, h3.ka, h3.kb, Bool.and_self, Bool.cond_true]
  exact byDef_hit (cellV_of h3.pd) h3.cd (by rw [hh]; exact h3.pair fun _ h => h)

theorem loadQ_ok (h : Rel f s) {d p : V} {off : Nat} {ps : List PStmt} :
    Out k z (AtomD e (.load d p off) s ps) (loadQ e k z f ps d p off) := by
  unfold loadQ
  refine Out.pl fun yp hp => ?_
  refine Out.pl fun y hd => ?_
  refine .ite fun h1 => .ite fun h2 => .ite fun h3 => .go (atomD_of rfl (h.know d) fun s2 _ hR hk => ?_)
  rw [h.R] at h3
  have hl : CheckC.loadedAt e.env s2 d (base yp) (ife (Nat.blt yp 1048576) off (Nat.add (shift yp) off)) = true := by
    unfold CheckC.loadedAt CheckC.loaded
    rw [cellV_of (hd.cell (Nat.blt_eq.mp h2)), hR]; exact h3
  simp only [CheckC.atomC, ptr_ok (off := off) hp (hk p (known_canon h hp.canon h1)), hl, hd.canon, Bool.and_self,
    Bool.cond_true]

theorem code_mul {tb : Tabs} {x : Nat} (h : Nat.beq (Nat.land x 7) 0 = true) :
    IsCode tb x (.mul (Nat.land (Nat.shiftRight x 3) 1048575) (Nat.shiftRight (Nat.shiftRight x 3) 20)) := fun z => by
  simp only [ddef, natSeqK_eq, ife_eq, beq_t h]; rfl

theorem copyQ_ok (h : Rel f s) {d v : V} {ps : List PStmt} :
    Out k z (AtomD e (.copy d v) s ps) (copyQ e k z f ps d v) := by
  obtain ⟨W, L, K, F, D, R, tb⟩ := f
  unfold copyQ
  refine Out.pl fun ys hv => ?_
  refine Out.pl fun y hd => ?_
  refine .ite fun h1 => ?_
  refine .seq ?_
  refine .go (atomD_of rfl (h.know1 d) fun s2 hD _ hk => ?_)
  simp only [band_eq, bor_eq, natSeqK_eq, Bool.and_eq_true, Bool.or_eq_true, isOne_eq h] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  obtain ⟨hy, hys⟩ := lor_lt (n := 20) (Nat.blt_eq.mp h2)
  have kv := hk v (known_canon h hv.canon h1)
  have hc := cellV_of (hd.cell hy)
  have hat : ∀ x, x = ys → CheckC.atCell e.env s2 v x = true := by
    rintro x rfl
    unfold CheckC.atCell; rw [offs_cell (e := e.env) kv (hv.cell hys)]; rfl
  have hone : ∀ n, CheckC.isOne s2 n = CheckC.isOne s n := fun n => by unfold CheckC.isOne CheckC.isConst; rw [hD]
  simp only [CheckC.atomC, hc, hd.canon, Bool.true_and]
  cases ha : CheckC.atCell e.env s2 v y with
  | true => rfl
  | false =>
    rcases h3 with h3 | ⟨h3, h4, h5⟩
    · rw [hat y (beq_t h3)] at ha; cases ha
    simp only [kv, Bool.cond_true, Bool.cond_false]
    refine byDef_hit hc hd.canon ?_
    rw [hitAt_of hD (D_of h h3 (code_mul h4))]
    simp only [Bool.or_eq_true, Bool.and_eq_true, hone]
    exact h5.imp (fun h => ⟨hat _ (beq_t h.1), h.2⟩) fun h => ⟨hat _ (beq_t h.1), h.2⟩

/-! ## Hints -/

theorem newOf_ge {K : Nat} : ∀ (vs : List V) (c n : Nat), (newOf K vs c).1.testBit n = true → c ≤ n
  | [], _, n, h => by simp [newOf] at h
  | v :: vs, c, n, h => by
    rw [newOf] at h
    have ih := newOf_ge (K := K) vs (Nat.succ c) n
    cases hk : K.testBit v.idx <;> rw [hk] at h
    · simp only [Bool.cond_false, testBit_or, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · have := ih h; omega
      · omega
    · have := ih h; omega

theorem newOf_ins {K : Nat} (v : V) : ∀ (vs : List V) (c : Nat), (∀ w ∈ vs, w.idx ≠ v.idx) →
    newOf (K ||| 1 <<< v.idx) vs c = newOf K vs c
  | [], _, _ => rfl
  | w :: vs, c, h => by
    rw [newOf, newOf, newOf_ins v vs _ fun u hu => h u (List.mem_cons_of_mem _ hu), testBit_or,
      decide_eq_false (h w List.mem_cons_self), Bool.or_false]

/-- The values of the run after the cell `c` are not the one in `c`. -/
theorem Run.ne {v : V} {c : Nat} (hv : CheckC.canon v = true) (hp : e.P.places v = some (.cell c)) :
    ∀ (vs : List V) (n : Nat), Run e vs n → c < n → n + vs.length ≤ 1048576 → ∀ w ∈ vs, w.idx ≠ v.idx
  | [], _, _, _, _, _, hw => nomatch hw
  | u :: vs, n, hr, hn, hl, w, hw => by
    simp only [List.length_cons] at hl
    rcases List.mem_cons.mp hw with rfl | hw
    · intro hi
      have hwv : w = v := by
        have hw := hr.1.canon
        obtain ⟨_ | _, _ | _, i⟩ := v <;> obtain ⟨_ | _, _ | _, j⟩ := w <;>
          first | cases hv; done | cases hw; done | (cases hi; rfl)
      have h2 := hr.1.cell (by omega)
      rw [hwv, hp] at h2
      cases h2
      omega
    · exact Run.ne hv hp vs (Nat.succ n) hr.2 (by omega) (by omega) w hw

theorem needVs_run : ∀ (vs : List V) (c : Nat) (s : CSt), Run e vs c → s.W &&& (newOf s.K vs c).1 = 0 →
    c + vs.length ≤ e.size → c + vs.length ≤ 1048576 →
    CheckC.needVs e.env vs s = some (s.run (newOf s.K vs c).1 (newOf s.K vs c).2)
  | [], _, s, _, _, _, _ => by simp [CheckC.needVs, newOf, CSt.run]
  | v :: vs, c, s, hr, hW, hz, hl => by
    simp only [List.length_cons] at hz hl
    have hp := hr.1.cell (by omega)
    have hc := cellV_of (e := e) hp
    rw [newOf] at hW ⊢
    rw [CheckC.needVs]
    cases hk : s.K.testBit v.idx <;> rw [hk] at hW
    · obtain ⟨h1, h2⟩ := and_or_bit hW
      have hkv : s.known v = false := by unfold CSt.known; rw [hk, Bool.and_false]
      have hn : CheckC.needV e.env s v = some ((s.wr c).know v) := by
        unfold CheckC.needV CheckC.defV CheckC.kc CheckC.fr
        rw [hkv, hc]
        simp only [Bool.cond_false, Option.isSome_none, hr.1.canon, h2, Bool.not_false, Bool.true_and]
        rw [show Nat.blt c e.env.size = true from Nat.blt_eq.mpr (by show c < e.size; omega)]; rfl
      have hK : newOf ((s.wr c).know v).K vs (Nat.succ c) = newOf s.K vs (Nat.succ c) :=
        newOf_ins v vs _ (Run.ne hr.1.canon hp vs _ hr.2 (by omega) (by omega))
      have hW1 : ((s.wr c).know v).W &&& (newOf ((s.wr c).know v).K vs (Nat.succ c)).1 = 0 := by
        rw [hK]
        refine Nat.eq_of_testBit_eq fun i => ?_
        have h3 : (s.W &&& (newOf s.K vs (Nat.succ c)).1).testBit i = false := by rw [h1, Nat.zero_testBit]
        have h4 := newOf_ge (K := s.K) vs (Nat.succ c) i
        rw [Nat.testBit_and] at h3
        rw [Nat.testBit_and, Nat.zero_testBit, show ((s.wr c).know v).W = s.W ||| 1 <<< c from rfl, testBit_or]
        cases hm : (newOf s.K vs (Nat.succ c)).1.testBit i
        · simp
        · have := h4 hm
          rw [hm, Bool.and_true] at h3
          rw [h3, decide_eq_false (by omega)]; rfl
      rw [hn]
      show CheckC.needVs e.env vs ((s.wr c).know v) = _
      rw [needVs_run vs (Nat.succ c) _ hr.2 hW1 (by omega) (by omega), hK]
      simp only [CSt.run, CSt.wr, CSt.know, Bool.cond_false, Nat.or_assoc, Nat.or_comm (1 <<< _)]
    · have hn : CheckC.needV e.env s v = some s := by
        unfold CheckC.needV CheckC.kc CSt.known
        rw [hr.1.canon, hk, hc]; rfl
      rw [hn]
      exact needVs_run vs (Nat.succ c) s hr.2 hW (by omega) (by omega)

theorem hintQ_ok (h : Rel f s) {x : Hint} {ps : List PStmt} :
    Out k z (AtomD e (.hint x) s ps) (ife (allKnown f (hintIn x))
      (match hintOut x with
       | [] => k f ps
       | v :: vs => Fast.pl e.P v z fun _ y => runQ e k z f (v :: vs) y ps) z) := by
  refine .ite fun h1 => ?_
  rw [h.allKnown] at h1
  have key : ∀ s1, (∀ ss, CheckC.joinVs e.env ss (hintOut x) s = s) → CheckC.needVs e.env (hintOut x) s = some s1 →
      ∀ ss, CheckC.atomC e.env (CheckC.joinVs e.env ss (defsOf (.atom (.hint x))) s) ps (.hint x) = some (s1, ps) := by
    intro s1 hj hn ss
    show CheckC.atomC e.env (CheckC.joinVs e.env ss (hintOut x) s) ps _ = _
    rw [hj]
    simp only [CheckC.atomC, h1, Bool.cond_true, hn]
  generalize hintOut x = vs at key ⊢
  cases vs with
  | nil => exact .go fun ss => ⟨s, key s (fun _ => rfl) rfl ss, h⟩
  | cons v vs =>
    refine Out.pl fun y _ => runQ_ok h fun f1 hf hr => fun ss => ⟨_, key _ (fun ss => ?_) ?_ ss, hr⟩
    · exact joinVs_run ss _ y hf.run hf.low hf.L
    · exact needVs_run _ y s hf.run hf.W hf.size hf.low

theorem restQ_ok (h : Rel f s) {a : Atom} {ps : List PStmt} (hd : defsOf (.atom a) = []) :
    Out k z (fun f1 ps1 => ∀ ss, ∃ s2, CheckC.atomC e.env (CheckC.joinVs e.env ss (defsOf (.atom a)) s) ps a =
      some (s2, ps1) ∧ Rel f1 s2) (match atomC e f ps a with | some (st1, ps1) => k st1 ps1 | none => z) := by
  rw [hd]
  cases ha : atomC e f ps a with
  | none => exact .no
  | some r => exact .go fun _ => h.atomC ps a r.1 r.2 ha

/-- **An atom, the definable instructions before it drained.** -/
theorem Rel.stepD (h : Rel f s) (e : FEnv) (t : Stmt) (ps : List PStmt) (k : FSt → List PStmt → β) (z : β) :
    stepD e k z t f ps = z ∨ ∃ a f1 ps1, t = .atom a ∧ stepD e k z t f ps = k f1 ps1 ∧
      ∀ ss, ∃ s2, CheckC.atomC e.env (CheckC.joinVs e.env ss (defsOf t) s) ps a = some (s2, ps1) ∧ Rel f1 s2 := by
  have key : ∀ a : Atom, t = .atom a → Out k z (AtomD e a s ps) (Fast.stepD e k z t f ps) →
      Fast.stepD e k z t f ps = z ∨ ∃ a f1 ps1, t = .atom a ∧ Fast.stepD e k z t f ps = k f1 ps1 ∧
      ∀ ss, ∃ s2, CheckC.atomC e.env (CheckC.joinVs e.env ss (defsOf t) s) ps a = some (s2, ps1) ∧ Rel f1 s2 := by
    rintro a rfl (h1 | ⟨f1, ps1, h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨a, f1, ps1, rfl, h1, h2⟩
  cases t with
  | atom a =>
    refine key a rfl ?_
    cases a with
    | const d c => exact constQ_ok h
    | add d a b => exact addQ_ok h
    | mul d a b => exact mulQ_ok h
    | copy d s => exact copyQ_ok h
    | load d p off => exact loadQ_ok h
    | hint x => exact hintQ_ok h
    | keccak _ _ _ => exact .no
    | frameAddr _ _ => exact .no
    | _ => exact restQ_ok h rfl
  | _ => exact Or.inl rfl

end
end LeanVM.Compiler.CheckC.Fast
