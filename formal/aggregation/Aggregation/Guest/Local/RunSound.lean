/-
  Aggregation.Guest.Local.RunSound

  The local walk's run predicates for a compiled function: where the run of the machine is at
  each position of the core body, and when a block has finished; and each statement's transfer
  from the local check.
-/

module

public import Aggregation.Guest.Local.Seen
public import Aggregation.Guest.Local.Run
public import Aggregation.Guest.Local.Pass

/-!
# The run predicates

`Walk.lean` is generic over a run predicate `R c q ss` and a finishing predicate `Fin c`. Here
they are the machine's run through the compiled code (`RunR`, `FinR`), relative to a few offsets
the certificate fixes beside its layout (`Spots`): the offset each top-level segment ends at (its
next cut), the offset each arm's run lands at past its exit (its statement's join), and the
offset each block's atoms' witnesses lie before.

**At a position** `q` of a block of context `c`, statements `ss` left (`RunR i c q ss`, segment
`i`): the run is at an offset `o` of block `b` (`c` its context) with at most `Kb` steps left,
having passed what `Seen` says, and either goes straight on (`Straight`) to the anchor of the
next control statement of `ss` (`firstCtl`, atoms skipped), or, none left, has landed past the
block's exit (`Spots.land`).

**Finished** (`FinR i c`): the block holds a `ret` (`RetIn`), the run passed the block up to an
offset `f` it returned from, and none of the offsets after `f` its atoms may rest on is in the
block (`Clear`).

`ahead_go` turns an offset from which the block's run goes straight on to its next stop
(`Ahead`: the next anchor, or the block's exit `Exit`) into `RunR`, stepping through the exit.

**Transfers.** An atom's (`atom_ok`), a `ret`'s (`ret_ok`) and an `ite`'s (`ite_ok`, the arms'
landing and finishing through `join_ok`) come from the check of their position (`LCert.Chk`) and
what it does not check yet (their hypotheses beyond it, gathered per statement in `FnSound.lean`).
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Check

@[expose] public section

/-- The position of the first control statement of `ss` at `q`, atoms skipped. -/
def firstCtl : ℕ → List Stmt → Option ℕ
  | _, [] => none
  | q, .atom _ :: ss => firstCtl (q + 1) ss
  | q, _ :: _ => some q

/-- The offsets the run predicates are relative to: the body, its number of cuts `m`, the offset
segment `i`'s top-level run ends at (`cutPos (i + 1)`, its next cut), the offset an arm's run
lands at past its exit (`jn`), and the offset block `b`'s atoms' witnesses lie before in segment
`i` (`al i b`). -/
structure Spots where
  body : List Stmt
  m : ℕ
  cutPos : ℕ → ℕ
  jn : ℕ → ℕ
  al : ℕ → ℕ → ℕ

/-- Where the run of block `b` lands past its exit: the next cut for the body, the join for an arm. -/
def Spots.land (P : Spots) (i b : ℕ) : ℕ := if b = 0 then P.cutPos (i + 1) else P.jn b

/-- The anchor of the control statement at position `q`. -/
noncomputable def LCert.anchorAt (D : LCert) (q : ℕ) : ℕ := sAnchor (D.recAt q)

section Defs

variable (D : LCert) (code : List OffsetInstruction) (P : Spots)

/-- From `o`, block `b`'s run leaves by its exit: straight on to the next cut (the body, segment
`i`, a cut not at a chained `match`) or the join, or straight to an exit `JUMP` at `w` taken to the join (nodes `n0` to
`n2`), the jump a hop of the layout. -/
def Exit (i b o : ℕ) : Prop :=
  if b = 0 then i < P.m ∧ P.cutPos (i + 1) ≠ done ∧ o ≤ P.cutPos (i + 1) ∧ Straight D o (P.cutPos (i + 1))
  else (o ≤ P.jn b ∧ Straight D o (P.jn b)) ∨
    ∃ w n0 n1 n2, o ≤ w ∧ Straight D o w ∧ D.goesN w b (P.jn b) n0 n1 n2 = true ∧ Layout.Hop D.lay w (P.jn b)

/-- From `o`, block `b`'s run at position `q`, statements `ss` left, goes straight on to the next
control statement's anchor, not a chained `match`'s, or leaves the block. -/
def Ahead (i b q : ℕ) (ss : List Stmt) (o : ℕ) : Prop :=
  match firstCtl q ss with
  | some q' => sKind (D.recAt q') ≠ 7 ∧ o ≤ D.anchorAt q' ∧ Straight D o (D.anchorAt q')
  | none => Exit D P i b o

/-- Block `c` holds a `ret` of the body. -/
def RetIn (c : Ctx) : Prop :=
  ∃ q vs c', c.a ≤ q ∧ q < c.e ∧ AtL (bodyCtx P.body) 0 P.body q (.ret vs) c'

/-- None of the offsets after `f` block `b`'s atoms may rest on (segment `i`) is in the block. -/
def Clear (i b f : ℕ) : Prop :=
  ∀ w r, D.lay.InRun r w → f < w → w < P.al i b → ¬ D.lay.InRange (D.lay.run r).b (D.lay.blk b).cs

variable {κ : ℕ} (L : MemoryImage κ) (fp : K) (entry Kb : ℕ)

/-- **The run at a chain jump** into the chained `match` at `q` (record `y`): the `JUMP` at `o`,
taken, in this frame, through a cell the jump table at `sBase y` was read into by the selector
`fp[sD y] = g^e`, `e` below the arms' number `sCount y`; a hop of the layout to the `match`'s first
arm. -/
def ChainAt (q o : ℕ) : Prop :=
  ∃ b0 oc t of e0 e, D.anchorJump o b0 = some (oc, t, of) ∧ CellIs L fp oc (.gp e0) ∧ CellIs L fp of (.fpg 0) ∧
    CellIs L fp (sD (D.recAt q)) (.gp e) ∧ e < sCount (D.recAt q) ∧
    (∃ pv, L.read (fp * addressOfIndex (sD (D.recAt q))) = some pv ∧ IsInK pv ∧ ∃ v,
      L.read (fp * addressOfIndex t) = some v ∧ L.read (pv.limb 0 * addressOfIndex (sBase (D.recAt q))) = some v) ∧
    Layout.Hop D.lay o (D.lay.blk (sArm0 (D.recAt q))).cs

/-- Where the run of block `b` at position `q`, `ss` left, is: before the next anchor, straight on
to it; at a chain jump into the next control statement, a chained `match`; or landed past the
block, or, the body's at a cut at a chained `match` (offset `done`), at a chain jump into it, past
the block's atoms' witnesses. -/
def Stop (i b q : ℕ) (ss : List Stmt) (o : ℕ) : Prop :=
  match firstCtl q ss with
  | some q' => if sKind (D.recAt q') = 7 then ChainAt D L fp q' o
    else o ≤ D.anchorAt q' ∧ Straight D o (D.anchorAt q')
  | none => if b = 0 ∧ P.cutPos (i + 1) = done then
      i < P.m ∧ rCtl (D.recAt (q + sizeL ss)) = 1 ∧ sKind (D.recAt (q + sizeL ss)) = 7 ∧
        ChainAt D L fp (q + sizeL ss) o ∧ P.al i 0 ≤ o
    else o = P.land i b ∧ (b = 0 → i < P.m)

/-- The bounds after the calls before position `q` of the contexts holding it hold: each the
callee's post bounds on the call's cells (`LCert.pbAfter`). -/
def Posts (G : Glob) (C : Cert) (q : ℕ) : Prop :=
  ∀ q0 f args rets c0, AtL (bodyCtx P.body) 0 P.body q0 (.call f args rets) c0 → q0 < q → q < c0.e →
    BndHolds L fp (postBnd ((args ++ rets).map D.cellAt) ((G.restrict C.callees).sig (sD (D.recAt q0))).post)

/-- **The run at a position** of segment `i`, the bounds after the calls before it holding. -/
def RunR (G : Glob) (C : Cert) (i : ℕ) (c : Ctx) (q : ℕ) (ss : List Stmt) : Prop :=
  ∃ b o k, b < D.lay.nb ∧ (D.lay.blk b).ctx = c ∧ Seen D.lay (OffHolds L fp entry code) b o ∧ k ≤ Kb ∧
    SafeReached guestProgram L k ⟨addressOfIndex (entry + o), fp⟩ ∧ Stop D P L fp i b q ss o ∧ Posts D P L fp G C q

/-- **A block finished**: it holds a `ret`, and the run returned from an offset `f` of it, past
every offset of it its atoms may rest on. -/
def FinR (i : ℕ) (c : Ctx) : Prop :=
  RetIn P c ∧ ∃ b f, b < D.lay.nb ∧ (D.lay.blk b).ctx = c ∧ (D.lay.blk b).cs ≤ f ∧
    Seen D.lay (OffHolds L fp entry code) b (f + 1) ∧ Clear D P i b f

/-- What the walk's proofs assume of the function's code and certificate: the layout, the lanes,
the code fetched at `entry`, the entry the certificate's, the nodes checked against the facts `F`
(of a frame `fp` whose entry environment holds), the body's block at position `0`, and the paths'
straightness. -/
structure Base (F : Exec.Facts) : Prop where
  lay : D.lay.ok = true
  lanes : D.LanesSpec code
  fetch : Fetches guestProgram entry code
  entry : D.entry = entry
  pows : F.pows.Ok
  env : EnvHolds L fp (envOf F.env)
  fpOne : F.fpOne = true → fp = 1
  nodes : D.nodesOk F = true
  /-- The body's block starts the body (`RootOk`). -/
  rootSa : (D.lay.blk 0).sa = 0
  spine : ∀ o < D.lay.n, D.SpineAt o

end Defs

end

public section

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {D : LCert} {code : List OffsetInstruction} {entry Kb : ℕ}
  {P : Spots} {F : Exec.Facts}

/-- **A straight stretch** (`seen_straight`). -/
theorem Base.straight (B : Base D code L fp entry F) {b o z k : ℕ} (hz : o ≤ z) (hs : Straight D o z)
    (hS : Seen D.lay (OffHolds L fp entry code) b o)
    (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + o), fp⟩) :
    ∃ k', k' ≤ k ∧ Seen D.lay (OffHolds L fp entry code) b z ∧
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + z), fp⟩ :=
  seen_straight B.lay B.lanes B.pows B.env B.fpOne B.nodes B.fetch hz hs hS hk

theorem gp_ne_zero (e : ℕ) (fp : K) : (Sym.gp e).val fp ≠ 0 := fun h ↦
  gpow_ne_zero e (ofK_injective (h.trans ofK_zero.symm))

/-- **A taken jump to an offset of the function**: its condition a power of `g`, its target
`g^(entry + t)` in the frame. -/
theorem jump_next (hf : Fetches guestProgram entry code) {w k oc od of t e0 : ℕ}
    (hw : code[w]? = some (.jump oc od of)) (hc : CellIs L fp oc (.gp e0)) (hd : CellIs L fp od (.gp (entry + t)))
    (hfo : CellIs L fp of (.fpg 0)) (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + 1 ∧ OffHolds L fp entry code w ∧
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + t), fp⟩ := by
  obtain ⟨k', d, f, rfl, hh, hd', hf', -, -, hs⟩ := step_taken hf hw hc (gp_ne_zero e0 fp) hk
  have hr := regs_next hd hfo hd' hf'
  simp only [Exec.Kind.Regs] at hr
  exact ⟨k', rfl, hh, hr ▸ hs⟩

theorem goesN_spec {w b t n0 n1 n2 : ℕ} (h : D.goesN w b t n0 n1 n2 = true) :
    ∃ oc od of, D.anchorJump w b = some (oc, od, of) ∧ D.nonzeroBy n0 w oc = true ∧
      D.nodeIs n1 w od 1 (D.entry + t) = true ∧ D.nodeIs n2 w of 2 0 = true := by
  unfold LCert.goesN at h
  cases hj : D.anchorJump w b with
  | none => rw [hj] at h; exact absurd h Bool.false_ne_true
  | some j =>
    obtain ⟨oc, od, of⟩ := j
    rw [hj] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨oc, od, of, rfl, h.1.1, h.1.2, h.2⟩

theorem anchorJump_lt {x b : ℕ} {j : ℕ × ℕ × ℕ} (h : D.anchorJump x b = some j) : x < D.lay.n := by
  by_contra hx
  simp [LCert.anchorJump, Nat.blt_eq, hx] at h

theorem okThen_some {p : Bool} {r lo : ℕ} (h : LCert.okThen p r = some lo) : p = true ∧ r = lo := by
  cases p
  · cases h
  · exact ⟨rfl, Option.some.inj h⟩

/-- **A taken `goesN` jump** at an offset the run reached. -/
theorem goesN_go (B : Base D code L fp entry F) {w b t n0 n1 n2 k : ℕ} (h : D.goesN w b t n0 n1 n2 = true)
    (hP : PathHolds D.lay (OffHolds L fp entry code) w)
    (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + 1 ∧ OffHolds L fp entry code w ∧
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + t), fp⟩ := by
  obtain ⟨oc, od, of, hj, hc, hd, hfo⟩ := goesN_spec h
  have hx := anchorJump_lt hj
  have hwc : w < code.length := B.lanes.1 ▸ hx
  obtain ⟨hw, -⟩ := anchorJump_spec B.lanes hwc hj
  obtain ⟨e0, hc'⟩ := nonzeroBy_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hx hP hc
  have hd' := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hx hP hd
  have hf' := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hx hP hfo
  rw [B.entry] at hd'
  exact jump_next B.fetch hw hc' hd' hf' hk

/-- **From a place ahead, the run predicate**: the run goes straight on, through the block's exit
when no control statement is left. -/
theorem ahead_go (B : Base D code L fp entry F) {G : Glob} {C : Cert} {i b q o k : ℕ} {c : Ctx} {ss : List Stmt}
    (hb : b < D.lay.nb) (hc : (D.lay.blk b).ctx = c) (hS : Seen D.lay (OffHolds L fp entry code) b o) (hkb : k ≤ Kb)
    (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + o), fp⟩) (hA : Ahead D P i b q ss o)
    (hpo : Posts D P L fp G C q) :
    RunR D code P L fp entry Kb G C i c q ss := by
  unfold Ahead at hA
  cases hfc : firstCtl q ss with
  | some q' =>
    rw [hfc] at hA
    exact ⟨b, o, k, hb, hc, hS, hkb, hk, by unfold Stop; simp only [hfc, hA.1, ↓reduceIte]; exact hA.2, hpo⟩
  | none =>
    rw [hfc] at hA
    have stop : ∀ o', ¬ (b = 0 ∧ P.cutPos (i + 1) = done) → o' = P.land i b → (b = 0 → i < P.m) → ∀ k', k' ≤ k →
        Seen D.lay (OffHolds L fp entry code) b o' →
        SafeReached guestProgram L k' ⟨addressOfIndex (entry + o'), fp⟩ → RunR D code P L fp entry Kb G C i c q ss :=
      fun o' hd ho' hm k' hk' hS' hs' ↦ ⟨b, o', k', hb, hc, hS', by omega, hs', by
        unfold Stop; rw [hfc]; simp only [hd, ↓reduceIte]; exact ⟨ho', hm⟩, hpo⟩
    unfold Exit at hA
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte] at hA
      obtain ⟨hm, hd, hz, hs⟩ := hA
      obtain ⟨k', hk', hS', hs'⟩ := B.straight hz hs hS hk
      exact stop _ (fun h ↦ hd h.2) (by simp [Spots.land, hb0]) (fun _ ↦ hm) k' hk' hS' hs'
    · simp only [hb0, ↓reduceIte] at hA
      have hl : P.land i b = P.jn b := by simp [Spots.land, hb0]
      rcases hA with ⟨hz, hs⟩ | ⟨w, n0, n1, n2, hz, hs, hg, hh⟩
      · obtain ⟨k', hk', hS', hs'⟩ := B.straight hz hs hS hk
        exact stop _ (fun h ↦ hb0 h.1) hl.symm (fun h ↦ absurd h hb0) k' hk' hS' hs'
      · obtain ⟨k', hk', hS', hs'⟩ := B.straight hz hs hS hk
        obtain ⟨k'', rfl, hO, hs''⟩ := goesN_go B hg hS'.1 hs'
        exact stop _ (fun h ↦ hb0 h.1) hl.symm (fun h ↦ absurd h hb0) k'' (by omega)
          (hS'.hop B.lay hO hh) hs''


/-- **Past a block's statements**, other than the body's at a cut at a chained `match`, the run
landed past the block. -/
theorem stop_nil {i b q o : ℕ} (hd : b ≠ 0 ∨ P.cutPos (i + 1) ≠ done) (h : Stop D P L fp i b q [] o) :
    o = P.land i b ∧ (b = 0 → i < P.m) := by
  unfold Stop at h
  simp only [firstCtl] at h
  have : ¬ (b = 0 ∧ P.cutPos (i + 1) = done) := by rintro ⟨h1, h2⟩; exact hd.elim (· h1) (· h2)
  simpa only [this, ↓reduceIte] using h

/-- Past an atom, the run is where it was. -/
theorem stop_atom {i b q o : ℕ} {a : Core.Atom} {ss : List Stmt} (h : Stop D P L fp i b q (.atom a :: ss) o) :
    Stop D P L fp i b (q + 1) ss o := by
  unfold Stop at h ⊢
  simp only [firstCtl] at h
  have he : q + sizeL (Stmt.atom a :: ss) = q + 1 + sizeL ss := by simp only [sizeL, size]; omega
  rw [he] at h
  exact h

/-- **At a control statement other than a chained `match`**, the run is before its anchor, straight
on to it. -/
theorem stop_ctl {i b q o : ℕ} {s : Stmt} {ss : List Stmt} (hs : ∀ a, s ≠ .atom a) (hk : sKind (D.recAt q) ≠ 7)
    (h : Stop D P L fp i b q (s :: ss) o) : o ≤ D.anchorAt q ∧ Straight D o (D.anchorAt q) := by
  cases s with
  | atom a => exact absurd rfl (hs a)
  | _ => unfold Stop at h; simp only [firstCtl, hk, ↓reduceIte] at h; exact h

/-- **At a chained `match`**, the run is at a chain jump into it. -/
theorem stop_chain {i b q o : ℕ} {v : V} {arms : List (List Stmt)} {ss : List Stmt} (hk : sKind (D.recAt q) = 7)
    (h : Stop D P L fp i b q (.match_ v arms :: ss) o) : ChainAt D L fp q o := by
  unfold Stop at h; simp only [firstCtl, hk, ↓reduceIte] at h; exact h

/-- **At a chained `match` reached by a chain jump**, where the run is. -/
theorem stop_of_chain {i b q o : ℕ} {s : Stmt} {ss : List Stmt} (hs : ∀ a, s ≠ .atom a) (hk : sKind (D.recAt q) = 7)
    (h : ChainAt D L fp q o) : Stop D P L fp i b q (s :: ss) o := by
  cases s with
  | atom a => exact absurd rfl (hs a)
  | _ => unfold Stop; simp only [firstCtl, hk, ↓reduceIte]; exact h

/-- **The bounds after calls, further on**: from `q` to `q'`, past the calls before `q` of contexts
holding `q'`, every call from `q` on ending its context by `q'`. -/
theorem posts_mono {G : Glob} {C : Cert} {q q' : ℕ} (hpo : Posts D P L fp G C q) (hq : q ≤ q')
    (h : ∀ q0 f args rets c0, AtL (bodyCtx P.body) 0 P.body q0 (.call f args rets) c0 → q ≤ q0 → q0 < q' →
      c0.e ≤ q') : Posts D P L fp G C q' := by
  intro q0 f args rets c0 h0 h1 h2
  by_cases hlt : q0 < q
  · exact hpo q0 f args rets c0 h0 hlt (by omega)
  · exact absurd h2 (by have := h q0 f args rets c0 h0 (by omega) h1; omega)

/-- **The bounds after calls, inside or past a statement** `s` at `t` other than a call: from `q`
to `q'` within it, every position of it from `q` on before `q'` in a context ending by `q'`. -/
theorem posts_in {G : Glob} {C : Cert} {t q q' : ℕ} {s : Stmt} {c : Ctx} (hpo : Posts D P L fp G C q)
    (hat : AtL (bodyCtx P.body) 0 P.body t s c) (hns : ∀ f args rets, s ≠ .call f args rets) (htq : t ≤ q)
    (hq : q ≤ q') (hq' : q' ≤ t + size s) (hin : ∀ q0 s0 c0, AtS t s q0 s0 c0 → q ≤ q0 → q0 < q' → c0.e ≤ q') :
    Posts D P L fp G C q' := by
  refine posts_mono hpo hq fun q0 f args rets c0 h0 h1 h2 ↦ ?_
  rcases Nat.eq_or_lt_of_le (htq.trans h1) with rfl | hlt
  · exact absurd (atL_unique hat h0).1 (hns f args rets)
  · obtain ⟨s1, c1, hS⟩ := atS_exists t s q0 hlt (by omega)
    obtain ⟨rfl, rfl⟩ := atL_unique (atL_lift hat hS) h0
    exact hin _ _ _ hS h1 h2

/-- The bounds after calls past a statement other than a call. -/
theorem posts_succ {G : Glob} {C : Cert} {q : ℕ} {s : Stmt} {c : Ctx} (hpo : Posts D P L fp G C q)
    (hat : AtL (bodyCtx P.body) 0 P.body q s c) (hns : ∀ f args rets, s ≠ .call f args rets) :
    Posts D P L fp G C (q + 1) :=
  posts_in hpo hat hns le_rfl (Nat.le_succ q) (Nat.add_le_add_left (size_pos s) q)
    fun _ _ _ hS h1 h2 ↦ absurd (atS_range hS).1 (by omega)

theorem pbAt_eq (pb : List (ℕ × ℕ × ℕ)) (q : ℕ) : LCert.pbAt pb q = (pb.filter (q < ·.1)).map (·.2) := by
  induction pb with
  | nil => rfl
  | cons x xs ih =>
    change (bif Nat.blt q x.1 then x.2 :: LCert.pbAt xs q else LCert.pbAt xs q) = _
    rw [ih]
    by_cases h : q < x.1 <;> simp [h, Nat.blt_eq]

/-- **The bounds the walk keeps after calls hold** at `q` (`LCert.pbAt`), those of calls before it
whose contexts hold it. -/
theorem posts_pb {G : Glob} {C : Cert} {q : ℕ} (hpo : Posts D P L fp G C q) {pb : List (ℕ × ℕ × ℕ)}
    (hpb : D.PbFrom G C P.body q pb) : BndHolds L fp (LCert.pbAt pb q) := by
  rw [pbAt_eq]
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hx, hq⟩ := List.mem_filter.mp hx
  obtain ⟨q0, f, args, rets, c0, h0, h1, he, hm⟩ := hpb x hx
  exact hpo q0 f args rets c0 h0 h1 (by rw [← he]; simpa using hq) _ hm

/-- **The bounds the walk keeps after calls hold, later**: at `q'` past `q`, inside the context `c`
of the statement at `q`, those of calls before `q` whose contexts hold it. -/
theorem posts_pb_back {G : Glob} {C : Cert} {q q' : ℕ} {s : Stmt} {c : Ctx} (hpo : Posts D P L fp G C q')
    {pb : List (ℕ × ℕ × ℕ)} (hpb : D.PbFrom G C P.body q pb) (hat : AtL (bodyCtx P.body) 0 P.body q s c)
    (hq : q ≤ q') (hq' : q' < c.e) : BndHolds L fp (LCert.pbAt pb q) := by
  rw [pbAt_eq]
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hx, hlt⟩ := List.mem_filter.mp hx
  obtain ⟨q0, f, args, rets, c0, h0, h1, he, hm⟩ := hpb x hx
  have : q < c0.e := by rw [← he]; simpa using hlt
  have := atL_ctx_le (Nat.zero_le _) (by simp) h0 hat h1.le this
  exact hpo q0 f args rets c0 h0 (by omega) (by omega) _ hm

/-! ## Transfers from the check -/

/-- A position lies in its block's interval. -/
theorem at_in {body : List Stmt} {q : ℕ} {s : Stmt} {c : Ctx} (h : AtL (bodyCtx body) 0 body q s c) :
    c.a ≤ q ∧ q < c.e := by
  have hr := atL_range h
  rcases atL_ctx h with rfl | h'
  · simp only [bodyCtx]; omega
  · omega

/-- The block of a checked statement is the run's block of its context. -/
theorem blk_eq (hinj : CtxInj D) {st : LCert.St} (hg : D.Good st) {q : ℕ} {s : Stmt} {c : Ctx}
    (hat : AtL (bodyCtx P.body) 0 P.body q s c) (hc : st.c = c) {b : ℕ} (hb : b < D.lay.nb)
    (hcb : (D.lay.blk b).ctx = c) : b = st.b := by
  have hi := at_in hat
  have he : (D.lay.blk st.b).ctx = c := hg.ctx.trans hc
  refine (hinj st.b b hg.blk hb (he.trans hcb.symm) ?_).symm
  have := congrArg Ctx.a he
  have := congrArg Ctx.e he
  simp only [Block.ctx] at *
  omega

variable {G : Glob} {C : Cert} {CR : CallRel} {kret : List E → Prop}

/-- The cut facts of cut `i` (`Check.checkWins_run`'s `hknown`). -/
@[expose] def CutKn {κ : ℕ} (G : Glob) (L : MemoryImage κ) (fp : K) (C : Cert) (i : ℕ) : Prop :=
  MemKnown L fp (C.cutAt i).known ∧ MemIf L fp (C.cutAt i).knownIf ∧ SemHolds G L fp (C.cutAt i).sems

/-- **What the transfers of segment `i` read of the function**: the callees' contracts, the jump
table, the function's precondition's bounds and memory, and cut `i`'s facts. -/
structure SegEnv (G : Glob) (L : MemoryImage κ) (fp : K) (C : Cert) (i Kb : ℕ) (Prog : Program)
    (cert : FnId → Cert) (A : FnId → K → List E → List E → Prop) : Prop where
  callees : ∀ j, FunSpecLtReached guestProgram L Kb (G.sig j).entry (Pre G L j) (Post Prog G L cert A j)
  jt : JTHolds G L
  pre : BndHolds L fp C.pre
  mem : MemPre L fp C.mem
  kn : CutKn G L fp C i

variable {i : ℕ} {Prog : Program} {cert : FnId → Cert}
  {A : FnId → K → List E → List E → Prop}

theorem SegEnv.restrict (CE : SegEnv G L fp C i Kb Prog cert A) :
    ∀ j, FunSpecLtReached guestProgram L Kb ((G.restrict C.callees).sig j).entry (Pre (G.restrict C.callees) L j)
      (Post Prog (G.restrict C.callees) L cert A j) :=
  funSpec_restrict CE.callees

theorem SegEnv.memIf (CE : SegEnv G L fp C i Kb Prog cert A) : MemIf L fp (LCert.fxAt G C i).mem :=
  (memIf_of_pre CE.mem).append ((memIf_of_known CE.kn.1).append CE.kn.2.1)

/-- **An atom's transfer**: it does not move the run, and holds once the run is past its block or
the block returned, its witnesses before the block's atom limit `al`. -/
theorem atom_ok (B : Base D code L fp entry C.facts) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {i e q : ℕ} {c : Ctx} {rest : List Stmt} {a : Core.Atom}
    (hat : AtL (bodyCtx P.body) 0 P.body q (.atom a) c) (hchk : D.Chk G C q c (.atom a))
    (hob : D.atomOk C.facts (AtomRec.ofNat (D.recAt q)) (D.lay.blk (AtomRec.ofNat (D.recAt q)).blk).cs
      (P.al i (AtomRec.ofNat (D.recAt q)).blk) a = true)
    (hle : P.al i (AtomRec.ofNat (D.recAt q)).blk ≤ P.land i (AtomRec.ofNat (D.recAt q)).blk) :
    StmtOk CR L.read (valG L fp C) kret (RunR D code P L fp entry Kb G C i) (FinR D code P L fp entry i) c e q rest
      (.atom a) := by
  obtain ⟨st, hg, hsc, hsb, -⟩ := hchk
  set rb := (AtomRec.ofNat (D.recAt q)).blk
  have hB : BlockHolds D.lay (OffHolds L fp entry code) (D.lay.blk rb).cs (P.al i rb) →
      a.Holds L.read (valG L fp C) := fun hB ↦
    val_eq_valG hcells ▸ atomOk_holds_block B.lay B.lanes B.pows B.env B.fpOne B.nodes hB hob
  refine ⟨fun ⟨b, o, k, h1, h2, h3, h4, h5, h6, hpo⟩ ↦
    ⟨b, o, k, h1, h2, h3, h4, h5, stop_atom h6, posts_succ hpo hat fun _ _ _ ↦ Stmt.noConfusion⟩, fun h ↦ hB ?_⟩
  rcases h with ⟨b, o, k, hb, hcb, hS, -, -, hstop, -⟩ | ⟨-, b, f, hb, hcb, -, hS, hcl⟩
  · obtain rfl := (blk_eq hinj hg hat hsc hb hcb).trans hsb
    have hal : P.al i rb ≤ o := by
      unfold Stop at hstop
      simp only [firstCtl] at hstop
      split_ifs at hstop with hd
      · rw [hd.1]; exact hstop.2.2.2.2
      · rw [hstop.1]; exact hle
    exact (hS.2 _ (anc_self B.lay hb)).2.mono hal
  · obtain rfl := (blk_eq hinj hg hat hsc hb hcb).trans hsb
    intro w r hr hin hw
    by_cases hwf : w < f + 1
    · exact (hS.2 _ (anc_self B.lay hb)).2 w r hr hin hwf
    · exact absurd hin (hcl w r hr (by omega) hw)

/-- **What the walk gives a `ret`'s transfer**, at position `q` of context `c` in segment `i`: its
check in a state of the block, at cut `i`, the bounds it keeps after earlier calls, and its atoms'
limit within the block. -/
@[expose] def RetObl (D : LCert) (P : Spots) (G : Glob) (C : Cert) (i : ℕ) (c : Ctx) (q : ℕ) (vs : List V) : Prop :=
  ∃ st lo, D.Good st ∧ st.c = c ∧ st.b = sBlk (D.recAt q) ∧ st.ci = i ∧
    D.ctlOk G C st q (D.recAt q) (.ret vs) = some lo ∧ D.PbFrom G C P.body q st.pb ∧
    (sBlk (D.recAt q) = 0 ∨ P.al i (sBlk (D.recAt q)) ≤ (D.lay.blk (sBlk (D.recAt q))).ce)

/-- **A `ret`'s transfer**: the run goes straight to its anchor, the block's last offset, and
returns from it to the frame's return registers (`main`: halts), the return cells holding the
returned words and its bounds after holding on the facts its check names. -/
theorem ret_ok (B : Base D code L fp entry C.facts) (hκ : κ ≤ 32) (SE : SegEnv G L fp C i Kb Prog cert A)
    (hinj : CtxInj D) (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {nargs : ℕ} {main : Bool}
    (hhdr : D.nargs = nargs ∧ D.nret = C.nret ∧ D.main = main) {e q : ℕ} {c : Ctx} {rest : List Stmt}
    {vs : List V} (hat : AtL (bodyCtx P.body) 0 P.body q (.ret vs) c)
    (hk7 : sKind (D.recAt q) ≠ 7) (hob : RetObl D P G C i c q vs) :
    StmtOk CR L.read (valG L fp C) (RetW L fp C nargs main Kb) (RunR D code P L fp entry Kb G C i)
      (FinR D code P L fp entry i) c e q rest (.ret vs) := by
  intro ⟨b, o, k, hb, hcb, hS, hkb, hk, hstop, hpo⟩
  obtain ⟨st, lo, hg, hsc, hsb, hci, hok, hpb, hal⟩ := hob
  obtain rfl := blk_eq hinj hg hat hsc hb hcb
  have hstop' := stop_ctl (fun _ ↦ Stmt.noConfusion) hk7 hstop
  obtain ⟨k', hk', hSx, hkx⟩ := B.straight hstop'.1 hstop'.2 hS hk
  simp only [LCert.ctlOk, seqN_eq] at hok
  obtain ⟨hok, -⟩ := okThen_some hok
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨-, hce⟩, -⟩, hlen⟩, hrun⟩, hj⟩, hpc⟩ := hok
  split at hj
  case h_2 => exact absurd hj Bool.false_ne_true
  rename_i oc od of hjx
  have hxn := anchorJump_lt hjx
  -- the bounds after, on the facts the check names
  have hpost : BndHolds L fp C.post := by
    intro p hp
    cases hpe : C.post.isEmpty
    · rw [hpe, Bool.cond_false] at hpc
      cases hfx : D.factsAt (sAnchor (D.recAt q)) (sC (D.recAt q)) with
      | none => rw [hfx] at hpc; exact absurd hpc Bool.false_ne_true
      | some Bψ =>
        rw [hfx] at hpc
        obtain ⟨hB, hψ⟩ := factsAt_holds B.lay B.lanes B.pows B.env B.fpOne B.nodes hκ B.entry hxn hSx.1 hfx
        have := List.all_eq_true.mp hpc p hp
        rw [hci] at this
        exact boundOk_sound B.pows hψ SE.memIf hB (SE.pre.append (posts_pb hpo hpb)) this
    · exact absurd hp (by rw [List.isEmpty_iff.mp hpe]; exact List.not_mem_nil)
  obtain ⟨hw, rr, hrr, hrb⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
  obtain ⟨k'', c0, d, f0, rfl, hO, hc, hd, hf, -, -, -, hs⟩ := step_jump B.fetch hw hkx
  have hcs : (D.lay.blk st.b).cs ≤ D.anchorAt q := by
    have := (Layout.run_range B.lay hrr).1; rw [hrb] at this; exact this
  unfold RetW
  refine ⟨⟨?_, fun hm ↦ ?_, hpost⟩, ⟨_, vs, c, (at_in hat).1, (at_in hat).2, hat⟩, st.b, D.anchorAt q, hb, hcb,
    hcs, hSx.hop B.lay hO (hop_succ _), fun w r hr h1 h2 ↦ ?_⟩
  · have hr := LCert.runFrom_spec hrun
    apply List.ext_getElem (by simp [frameWords, hlen, hhdr.2.1])
    intro j h1 h2
    simp only [List.getElem_map, frameWords, List.getElem_range, valG]
    rw [← hcells, hr j (by simpa using h1), hhdr.1]
  · rw [hhdr.2.2, hm] at hj
    simp only [Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at hj
    obtain ⟨hnz, rfl, rfl⟩ := hj
    obtain ⟨e0, hc'⟩ := nonzeroBy_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnz
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    simp only [gp_ne_zero, ↓reduceIte] at hs
    exact ⟨k'', by omega, _, regs_ret (entry := entry) hd hf, hs⟩
  · have := hg.ce
    rw [← hsb] at hal
    change sAnchor (D.recAt q) < w at h1
    rcases hal with h0 | hal
    · -- the body's block ends the code: no run offset after its last
      have hY := B.lay
      have hf := Layout.run_facts hY hr.1
      have hr0 := Layout.anc_range hY _ 0 (Layout.nb_pos hY) (Layout.anc_root hY hf.2.2.1) hf.2.2.1
      rw [(Layout.root hY).2.2.2] at hr0
      have hgce := hg.ce
      rw [h0, (Layout.root hY).2.2.2] at hgce
      have := hr.2.2
      omega
    · omega


/-- The arms of a branch statement (block `b`, its arms' contexts `cs`, starting after `x`): every
block of an arm's context lands at `ρ` and is inside `b`; holding a `ret`, it starts at or after `x`
and leaves nothing of `b` its atoms may rest on after `x`, the block `c` then holding that `ret`. -/
@[expose] def ArmsOk (D : LCert) (P : Spots) (i : ℕ) (c : Ctx) (cs : List Ctx) (x b ρ : ℕ) : Prop :=
  ∀ b', b' < D.lay.nb → (D.lay.blk b').ctx ∈ cs → P.jn b' = ρ ∧ D.lay.Anc b b' ∧
    (RetIn P (D.lay.blk b').ctx → x ≤ (D.lay.blk b').cs ∧ Clear D P i b x ∧ RetIn P c)

/-- **The join of the statement at `q`**: an arm landed at the join `ρ`, the run goes on in the
statement's block `b` from there; an arm finished, the block finished. -/
theorem join_ok (B : Base D code L fp entry F) {G : Glob} {C : Cert} {i x b ρ t j : ℕ} {s : Stmt} {c : Ctx}
    {cs : List Ctx} {rest : List Stmt} (hat : AtL (bodyCtx P.body) 0 P.body t s c)
    (hns : ∀ f args rets, s ≠ .call f args rets) (hj : j = t + size s) (hcsj : ∀ c' ∈ cs, t < c'.a ∧ c'.a ≤ c'.e ∧ c'.e ≤ j)
    (hb : b < D.lay.nb) (hcb : (D.lay.blk b).ctx = c)
    (harms : ArmsOk D P i c cs x b ρ) (hA : Ahead D P i b j rest ρ) :
    ArmsJoin (RunR D code P L fp entry Kb G C i) (FinR D code P L fp entry i) c cs j rest := by
  intro c' hc'
  constructor
  · rintro ⟨b', o, k, hb', hcb', hS, hkb, hk, hstop, hpo⟩
    obtain ⟨hjn, hanc, -⟩ := harms b' hb' (hcb' ▸ hc')
    obtain ⟨h1, h1', h2⟩ := hcsj _ hc'
    have hb0 : b' ≠ 0 := by
      rintro rfl
      have : 0 < c'.a := by omega
      rw [← hcb'] at this
      have := B.rootSa
      simp only [Block.ctx] at *
      omega
    have : o = ρ := by rw [(stop_nil (.inl hb0) hstop).1, ← hjn]; simp [Spots.land, hb0]
    subst this
    exact ahead_go B hb hcb (hS.up B.lay hb hanc) hkb hk hA (posts_in hpo hat hns (by omega) h2 hj.le
      fun _ _ _ hS _ _ ↦ hj ▸ (atS_ctx hS).2.2.2.2)
  · rintro ⟨hret, b', f, hb', hcb', hcs', hS, hcl⟩
    obtain ⟨-, hanc, hfin⟩ := harms b' hb' (hcb' ▸ hc')
    obtain ⟨hx, hcl', hret'⟩ := hfin (hcb' ▸ hret)
    exact ⟨hret', b, f, hb, hcb, (Layout.anc_range B.lay b' b hb hanc hb').1.trans hcs', hS.up B.lay hb hanc,
      fun w r hr h1 h2 ↦ hcl' w r hr (by omega) h2⟩


/-- What an `ite`'s transfer needs beyond its check: its zero arm a block, both arms' contexts,
each arm's run ahead from its start, the block's run ahead from the join, and the arms. -/
@[expose] def IteObl (D : LCert) (P : Spots) (i : ℕ) (c : Ctx) (q : ℕ) (z n rest : List Stmt) :
    Prop :=
  let y := D.recAt q
  let bz := sArm0 y
  let bn := (D.lay.blk bz).hi
  bz < D.lay.nb ∧ (D.lay.blk bz).ctx = ⟨q + 1 + sizeL z, q, q + 1⟩ ∧
    (D.lay.blk bn).ctx = ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ ∧
    Ahead D P i bz (q + 1) z (D.lay.blk bz).cs ∧ Ahead D P i bn (q + 1 + sizeL z) n (D.lay.blk bn).cs ∧
    Ahead D P i (sBlk y) (q + 1 + sizeL z + sizeL n) rest (D.lay.blk bn).ce ∧
    ArmsOk D P i c [⟨q + 1 + sizeL z, q, q + 1⟩, ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩] (sAnchor y)
      (sBlk y) (D.lay.blk bn).ce

/-- **An `ite`'s transfer**: the run goes straight to its anchor, falls through into the zero arm
or jumps over it into the nonzero arm as its condition says, and an arm's landing or finish is the
block's. -/
theorem ite_ok (B : Base D code L fp entry C.facts) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {i e q : ℕ} {c : Ctx} {rest z n : List Stmt} {v : V}
    (hat : AtL (bodyCtx P.body) 0 P.body q (.ite v z n) c)
    (hk7 : sKind (D.recAt q) ≠ 7) (hchk : D.Chk G C q c (.ite v z n))
    (hob : IteObl D P i c q z n rest) :
    StmtOk CR L.read (valG L fp C) kret (RunR D code P L fp entry Kb G C i) (FinR D code P L fp entry i) c e q rest
      (.ite v z n) := by
  obtain ⟨st, lo, hg, hsc, hsb, hok, -⟩ := hchk
  obtain ⟨hbz, hcz, hcn, haz, han, hres, harms⟩ := hob
  simp only [LCert.ctlOk, seqN_eq] at hok
  obtain ⟨hok, -⟩ := okThen_some hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hbn⟩, hpz⟩, hpn⟩, -⟩, -⟩, -⟩, -⟩, hzcs⟩, hncs⟩, -⟩, hj⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  rw [← hsb] at hres harms
  split at hj
  case h_2 => exact absurd hj Bool.false_ne_true
  rename_i oc od of hjx
  simp only [Bool.and_eq_true, Nat.beq_eq] at hj
  obtain ⟨⟨hoc, hnd⟩, hnf⟩ := hj
  set x := sAnchor (D.recAt q) with hxdef
  set bz := sArm0 (D.recAt q)
  set bn := (D.lay.blk bz).hi
  have hxn := anchorJump_lt hjx
  obtain ⟨hw, -⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
  have hsz : q + size (.ite v z n) = q + 1 + sizeL z + sizeL n := by simp only [size]; omega
  have hns : ∀ f args rets, Stmt.ite v z n ≠ .call f args rets := fun _ _ _ ↦ Stmt.noConfusion
  refine ⟨fun hR ↦ ?_, join_ok B hat hns hsz.symm ?_ hg.blk (hg.ctx.trans hsc) harms hres⟩
  swap
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c' (rfl | rfl) <;> exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  obtain ⟨b, o, k, hb, hcb, hS, hkb, hk, hstop, hpo⟩ := hR
  obtain rfl := blk_eq hinj hg hat hsc hb hcb
  have hstop' := stop_ctl (fun _ ↦ Stmt.noConfusion) hk7 hstop
  obtain ⟨k', hk', hSx, hkx⟩ := B.straight hstop'.1 hstop'.2 hS hk
  obtain ⟨k'', c0, d, f0, rfl, hO, hc, hd, hf, hcK, -, -, hs⟩ := step_jump B.fetch hw hkx
  have hσ : valG L fp C v = c0 := by
    simp only [valG, ← hcells, ← hoc, wd, hc, Option.getD_some]
  refine ⟨hσ ▸ hcK, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hσ] at h0
    simp only [h0, ↓reduceIte] at hs
    have hS1 := hSx.hop B.lay hO (hop_succ x)
    have hSz : Seen D.lay (OffHolds L fp entry code) bz (D.lay.blk bz).cs := by
      refine Seen.enter B.lay hbz ?_
      rw [hpz, hzcs]; exact hS1
    exact ahead_go (k := k'') B hbz hcz hSz (by omega) (by rw [hzcs, ← Nat.add_assoc]; exact hs) haz
      (posts_succ hpo hat hns)
  · rw [hσ] at h0
    simp only [h0, ↓reduceIte] at hs
    have hd' := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnd
    have hf' := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnf
    rw [B.entry] at hd'
    have hr := regs_next hd' hf' hd hf
    simp only [Exec.Kind.Regs] at hr
    rw [hr] at hs
    have hhop : Layout.Hop D.lay x (D.lay.blk bn).cs := by
      by_cases hz : (D.lay.blk bz).cs < (D.lay.blk bz).ce
      · refine Layout.hopOk_hop B.lay (cs := [bz]) ?_
        simp only [Layout.hopOk, Layout.tiles, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
        refine ⟨by omega, ⟨⟨hbz, hzcs⟩, by omega⟩, hncs.symm⟩
      · have hbz0 : 0 < bz := Nat.pos_of_ne_zero fun h ↦ by
          have := congrArg Ctx.a hcz
          simp only [Block.ctx] at this
          rw [h, B.rootSa] at this
          omega
        have : (D.lay.blk bn).cs = x + 1 := by have := (Layout.blk_par B.lay hbz hbz0).2.2.2.2.1; omega
        rw [this]; exact hop_succ x
    have hSn : Seen D.lay (OffHolds L fp entry code) bn (D.lay.blk bn).cs := by
      refine Seen.enter B.lay hbn ?_
      rw [hpn]; exact hSx.hop B.lay hO hhop
    refine ahead_go (k := k'') B hbn hcn hSn (by omega) hs han (posts_in hpo hat hns le_rfl (by omega) (by omega)
      fun q0 s0 c0 hS _ h2 ↦ ?_)
    cases hS with
    | zero h => rcases atL_ctx h with rfl | h'; exacts [le_rfl, by omega]
    | nonzero h => have := atL_range h; omega


end

end LeanVM.Guest.Local
