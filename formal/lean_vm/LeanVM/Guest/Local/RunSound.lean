/-
  LeanVM.Guest.Local.RunSound

  The local walk's run predicates for a compiled function: where the run of the machine is at
  each position of the core body, and when a block has finished; and each statement's transfer
  from the local check.
-/

module

public import LeanVM.Guest.Local.Seen
public import LeanVM.Guest.Local.Run
public import LeanVM.Guest.Local.RecAt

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
`i`) or the join, or straight to an exit `JUMP` at `w` taken to the join (nodes `k` to `k + 2` of
record `y`) over the blocks `ts`. -/
def Exit (i b o : ℕ) : Prop :=
  if b = 0 then i < P.m ∧ o ≤ P.cutPos (i + 1) ∧ Straight code o (P.cutPos (i + 1))
  else (o ≤ P.jn b ∧ Straight code o (P.jn b)) ∨
    ∃ w y k ts, o ≤ w ∧ Straight code o w ∧ D.goesTo y w b (P.jn b) k = true ∧
      Layout.hopOk D.lay w (P.jn b) ts = true

/-- From `o`, block `b`'s run at position `q`, statements `ss` left, goes straight on to the next
control statement's anchor, or leaves the block. -/
def Ahead (i b q : ℕ) (ss : List Stmt) (o : ℕ) : Prop :=
  match firstCtl q ss with
  | some q' => o ≤ D.anchorAt q' ∧ Straight code o (D.anchorAt q')
  | none => Exit D code P i b o

/-- Where the run of block `b` at position `q`, `ss` left, is: before the next anchor, straight on
to it, or landed past the block. -/
def Stop (i b q : ℕ) (ss : List Stmt) (o : ℕ) : Prop :=
  match firstCtl q ss with
  | some q' => o ≤ D.anchorAt q' ∧ Straight code o (D.anchorAt q')
  | none => o = P.land i b ∧ (b = 0 → i < P.m)

/-- Block `c` holds a `ret` of the body. -/
def RetIn (c : Ctx) : Prop :=
  ∃ q vs c', c.a ≤ q ∧ q < c.e ∧ AtL (bodyCtx P.body) 0 P.body q (.ret vs) c'

/-- None of the offsets after `f` block `b`'s atoms may rest on (segment `i`) is in the block. -/
def Clear (i b f : ℕ) : Prop :=
  ∀ w r, D.lay.InRun r w → f < w → w < P.al i b → ¬ D.lay.InRange (D.lay.run r).b (D.lay.blk b).cs

variable {κ : ℕ} (L : MemoryImage κ) (fp : K) (entry Kb : ℕ)

/-- **The run at a position** of segment `i`. -/
def RunR (i : ℕ) (c : Ctx) (q : ℕ) (ss : List Stmt) : Prop :=
  ∃ b o k, b < D.lay.nb ∧ (D.lay.blk b).ctx = c ∧ Seen D.lay (OffHolds L fp entry code) b o ∧ k ≤ Kb ∧
    SafeReached guestProgram L k ⟨addressOfIndex (entry + o), fp⟩ ∧ Stop D code P i b q ss o

/-- **A block finished**: it holds a `ret`, and the run returned from an offset `f` of it, past
every offset of it its atoms may rest on. -/
def FinR (i : ℕ) (c : Ctx) : Prop :=
  RetIn P c ∧ ∃ b f, b < D.lay.nb ∧ (D.lay.blk b).ctx = c ∧ (D.lay.blk b).cs ≤ f ∧
    Seen D.lay (OffHolds L fp entry code) b (f + 1) ∧ Clear D P i b f

/-- What the walk's proofs assume of the function's code and certificate: the layout, the lanes,
the code fetched at `entry`, the entry the certificate's, and the nodes checked against the facts
`F` (of a frame `fp` whose entry environment holds). -/
structure Base (F : Exec.Facts) : Prop where
  lay : D.lay.ok = true
  lanes : D.LanesSpec code
  fetch : Fetches guestProgram entry code
  entry : D.entry = entry
  pows : F.pows.Ok
  env : EnvHolds L fp (envOf F.env)
  fpOne : F.fpOne = true → fp = 1
  nodes : D.nodesOk F = true

end Defs

end

public section

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {D : LCert} {code : List OffsetInstruction} {entry Kb : ℕ}
  {P : Spots} {F : Exec.Facts}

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

theorem goesTo_spec {y w b t k : ℕ} (h : D.goesTo y w b t k = true) :
    ∃ oc od of, D.anchorJump w b = some (oc, od, of) ∧ D.nonzeroBy (sNode y k) w oc = true ∧
      D.nodeIs (sNode y (k + 1)) w od 1 (D.entry + t) = true ∧ D.nodeIs (sNode y (k + 2)) w of 2 0 = true := by
  unfold LCert.goesTo at h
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

/-- **A taken `goesTo` jump** at an offset the run reached. -/
theorem goesTo_go (B : Base D code L fp entry F) {y w b t k0 k : ℕ} (h : D.goesTo y w b t k0 = true)
    (hP : PathHolds D.lay (OffHolds L fp entry code) w)
    (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + 1 ∧ OffHolds L fp entry code w ∧
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + t), fp⟩ := by
  obtain ⟨oc, od, of, hj, hc, hd, hfo⟩ := goesTo_spec h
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
theorem ahead_go (B : Base D code L fp entry F) {i b q o k : ℕ} {c : Ctx} {ss : List Stmt} (hb : b < D.lay.nb)
    (hc : (D.lay.blk b).ctx = c) (hS : Seen D.lay (OffHolds L fp entry code) b o) (hkb : k ≤ Kb)
    (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + o), fp⟩) (hA : Ahead D code P i b q ss o) :
    RunR D code P L fp entry Kb i c q ss := by
  unfold Ahead at hA
  cases hfc : firstCtl q ss with
  | some q' =>
    rw [hfc] at hA
    exact ⟨b, o, k, hb, hc, hS, hkb, hk, by unfold Stop; rw [hfc]; exact hA⟩
  | none =>
    rw [hfc] at hA
    have stop : ∀ o', o' = P.land i b → (b = 0 → i < P.m) → ∀ k', k' ≤ k →
        Seen D.lay (OffHolds L fp entry code) b o' →
        SafeReached guestProgram L k' ⟨addressOfIndex (entry + o'), fp⟩ → RunR D code P L fp entry Kb i c q ss :=
      fun o' ho' hm k' hk' hS' hs' ↦ ⟨b, o', k', hb, hc, hS', by omega, hs', by unfold Stop; rw [hfc]; exact ⟨ho', hm⟩⟩
    unfold Exit at hA
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte] at hA
      obtain ⟨hm, hz, hs⟩ := hA
      obtain ⟨k', hk', hS', hs'⟩ := seen_straight B.lay B.fetch hz hs hS hk
      exact stop _ (by simp [Spots.land, hb0]) (fun _ ↦ hm) k' hk' hS' hs'
    · simp only [hb0, ↓reduceIte] at hA
      have hl : P.land i b = P.jn b := by simp [Spots.land, hb0]
      rcases hA with ⟨hz, hs⟩ | ⟨w, y, k0, ts, hz, hs, hg, hh⟩
      · obtain ⟨k', hk', hS', hs'⟩ := seen_straight B.lay B.fetch hz hs hS hk
        exact stop _ hl.symm (fun h ↦ absurd h hb0) k' hk' hS' hs'
      · obtain ⟨k', hk', hS', hs'⟩ := seen_straight B.lay B.fetch hz hs hS hk
        obtain ⟨k'', rfl, hO, hs''⟩ := goesTo_go B hg hS'.1 hs'
        exact stop _ hl.symm (fun h ↦ absurd h hb0) k'' (by omega)
          (hS'.hop B.lay hO (Layout.hopOk_hop B.lay hh)) hs''

end

end LeanVM.Guest.Local
