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

**Transfers.** An atom's (`atom_ok`), a `ret`'s (`ret_ok`) and an `ite`'s (`ite_ok`, the arms'
landing and finishing through `join_ok`) come from the check of their position (`LCert.Chk`) and
what it does not check yet (`Obl`); a `match`'s, a call's, a dispatch's and a conditional call's
transfer is `Obl` itself until the check covers them. `localOk_run` assembles them through
`localOk_run_of` into `Check.checkWins_run`'s conclusion, the remaining assumptions gathered in
`LocalFacts`.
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
the code fetched at `entry`, the entry the certificate's, the nodes checked against the facts `F`
(of a frame `fp` whose entry environment holds), and the body's block at position `0`. -/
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


/-! ## Transfers from the check -/

/-- A position lies in its block's interval. -/
theorem at_in {body : List Stmt} {q : ℕ} {s : Stmt} {c : Ctx} (h : AtL (bodyCtx body) 0 body q s c) :
    c.a ≤ q ∧ q < c.e := by
  have hr := atL_range h
  rcases atL_ctx h with rfl | h'
  · simp only [bodyCtx]; omega
  · omega

/-- Distinct blocks holding statements have distinct contexts. -/
def CtxInj (D : LCert) : Prop :=
  ∀ b b', b < D.lay.nb → b' < D.lay.nb → (D.lay.blk b).ctx = (D.lay.blk b').ctx → (D.lay.blk b).sa < (D.lay.blk b).se →
    b = b'

/-- The block of a checked statement is the run's block of its context. -/
theorem blk_eq (hinj : CtxInj D) {st : LCert.St} (hg : D.Good st) {q : ℕ} {s : Stmt} {c : Ctx}
    (hat : AtL (bodyCtx P.body) 0 P.body q s c) (hc : st.c = c) {b : ℕ} (hb : b < D.lay.nb)
    (hcb : (D.lay.blk b).ctx = c) : b = st.b := by
  have hi := at_in hat
  have he : (D.lay.blk st.b).ctx = c := hg.2.1.trans hc
  refine (hinj st.b b hg.1 hb (he.trans hcb.symm) ?_).symm
  have := congrArg Ctx.a he
  have := congrArg Ctx.e he
  simp only [Block.ctx] at *
  omega

variable {C : Cert} {CR : CallRel} {kret : List E → Prop}

/-- **An atom's transfer**: it does not move the run, and holds once the run is past its block or
the block returned, its witnesses before the block's atom limit `al`. -/
theorem atom_ok (B : Base D code L fp entry C.facts) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {i e q : ℕ} {c : Ctx} {rest : List Stmt} {a : Core.Atom}
    (hat : AtL (bodyCtx P.body) 0 P.body q (.atom a) c) (hchk : D.Chk C.facts q c (.atom a))
    (hob : D.atomOk C.facts (AtomRec.ofNat (D.recAt q)) (D.lay.blk (AtomRec.ofNat (D.recAt q)).blk).cs
      (P.al i (AtomRec.ofNat (D.recAt q)).blk) a = true)
    (hle : P.al i (AtomRec.ofNat (D.recAt q)).blk ≤ P.land i (AtomRec.ofNat (D.recAt q)).blk)
    (hal : P.al i (AtomRec.ofNat (D.recAt q)).blk ≤ code.length) :
    StmtOk CR L.read (valG L fp C) kret (RunR D code P L fp entry Kb i) (FinR D code P L fp entry i) c e q rest
      (.atom a) := by
  obtain ⟨st, hg, hsc, hsb, -⟩ := hchk
  set rb := (AtomRec.ofNat (D.recAt q)).blk
  have hB : BlockHolds D.lay (OffHolds L fp entry code) (D.lay.blk rb).cs (P.al i rb) →
      a.Holds L.read (valG L fp C) := fun hB ↦
    val_eq_valG hcells ▸ atomOk_holds_block B.lay B.lanes B.pows B.env B.fpOne B.nodes hal hB hob
  refine ⟨fun h ↦ h, fun h ↦ hB ?_⟩
  rcases h with ⟨b, o, k, hb, hcb, hS, -, -, ho, -⟩ | ⟨-, b, f, hb, hcb, -, hS, hcl⟩
  · obtain rfl := (blk_eq hinj hg hat hsc hb hcb).trans hsb
    rw [← ho] at hle
    exact (hS.2 _ (anc_self B.lay hb)).2.mono hle
  · obtain rfl := (blk_eq hinj hg hat hsc hb hcb).trans hsb
    intro w r hr hin hw
    by_cases hwf : w < f + 1
    · exact (hS.2 _ (anc_self B.lay hb)).2 w r hr hin hwf
    · exact absurd hin (hcl w r hr (by omega) hw)

/-- **A `ret`'s transfer**: the run goes straight to its anchor, the block's last offset, and
returns from it to the frame's return registers (`main`: halts), the return cells holding the
returned words and the post bounds holding (`hpost`). -/
theorem ret_ok (B : Base D code L fp entry C.facts) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {nargs : ℕ} {main : Bool}
    (hhdr : D.nargs = nargs ∧ D.nret = C.nret ∧ D.main = main) {i e q : ℕ} {c : Ctx} {rest : List Stmt}
    {vs : List V} (hat : AtL (bodyCtx P.body) 0 P.body q (.ret vs) c) (hchk : D.Chk C.facts q c (.ret vs))
    (hal : P.al i (sBlk (D.recAt q)) ≤ (D.lay.blk (sBlk (D.recAt q))).ce)
    (hpost : PathHolds D.lay (OffHolds L fp entry code) (D.anchorAt q) → BndHolds L fp C.post) :
    StmtOk CR L.read (valG L fp C) (RetW L fp C nargs main Kb) (RunR D code P L fp entry Kb i)
      (FinR D code P L fp entry i) c e q rest (.ret vs) := by
  intro ⟨b, o, k, hb, hcb, hS, hkb, hk, hstop⟩
  obtain ⟨st, hg, hsc, hsb, hok⟩ := hchk
  obtain rfl := blk_eq hinj hg hat hsc hb hcb
  have hstop' : o ≤ D.anchorAt q ∧ Straight code o (D.anchorAt q) := hstop
  obtain ⟨k', hk', hSx, hkx⟩ := seen_straight B.lay B.fetch hstop'.1 hstop'.2 hS hk
  simp only [LCert.ctlOk, seqN_eq, Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨⟨⟨hce, hlen⟩, hrun⟩, hj⟩ := hok
  split at hj
  case h_2 => exact absurd hj Bool.false_ne_true
  rename_i oc od of hjx
  have hxn := anchorJump_lt hjx
  obtain ⟨hw, rr, hrr, hrb⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
  obtain ⟨k'', c0, d, f0, rfl, hO, hc, hd, hf, -, -, -, hs⟩ := step_jump B.fetch hw hkx
  have hcs : (D.lay.blk st.b).cs ≤ D.anchorAt q := by
    have := (Layout.run_range B.lay hrr).1; rw [hrb] at this; exact this
  unfold RetW
  refine ⟨⟨?_, fun hm ↦ ?_, hpost hSx.1⟩, ⟨_, vs, c, (at_in hat).1, (at_in hat).2, hat⟩, st.b, D.anchorAt q, hb, hcb,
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
  · have := hg.2.2.2
    rw [← hsb] at hal
    change sAnchor (D.recAt q) < w at h1
    omega


/-- The arms of the statement at `q` (anchor `x`, block `b`): every block whose branch is `q` lands
at `ρ`, is inside `b` after the anchor, and, holding a `ret`, leaves nothing of `b` its atoms may
rest on after the anchor, the block `c` then holding that `ret`. -/
def ArmsOk (D : LCert) (P : Spots) (i : ℕ) (c : Ctx) (q x b ρ : ℕ) : Prop :=
  ∀ b', b' < D.lay.nb → (D.lay.blk b').br = q → q < (D.lay.blk b').sa →
    P.jn b' = ρ ∧ D.lay.Anc b b' ∧ x < (D.lay.blk b').cs ∧ (RetIn P (D.lay.blk b').ctx → Clear D P i b x ∧ RetIn P c)

/-- **The join of the statement at `q`**: an arm landed at the join `ρ`, the run goes on in the
statement's block `b` from there; an arm finished, the block finished. -/
theorem join_ok (B : Base D code L fp entry F) {i q x b ρ j : ℕ} {c : Ctx} {rest : List Stmt}
    (hb : b < D.lay.nb) (hcb : (D.lay.blk b).ctx = c) (hcs : (D.lay.blk b).cs ≤ x)
    (harms : ArmsOk D P i c q x b ρ) (hA : Ahead D code P i b j rest ρ) :
    ArmsJoin (RunR D code P L fp entry Kb i) (FinR D code P L fp entry i) c q j rest := by
  intro c' ht ha
  constructor
  · rintro ⟨b', o, k, hb', hc', hS, hkb, hk, ho, -⟩
    have hbr : (D.lay.blk b').br = q := by rw [← ht, ← hc']; rfl
    have hsa : q < (D.lay.blk b').sa := by rw [← hc'] at ha; exact ha
    obtain ⟨hj, hanc, -, -⟩ := harms b' hb' hbr hsa
    have hb0 : b' ≠ 0 := by
      rintro rfl
      rw [B.rootSa] at hsa
      omega
    have : o = ρ := by rw [ho, ← hj]; simp [Spots.land, hb0]
    subst this
    exact ahead_go B hb hcb (hS.up B.lay hb hanc) hkb hk hA
  · rintro ⟨hret, b', f, hb', hc', hcs', hS, hcl⟩
    have hbr : (D.lay.blk b').br = q := by rw [← ht, ← hc']; rfl
    have hsa : q < (D.lay.blk b').sa := by rw [← hc'] at ha; exact ha
    obtain ⟨-, hanc, hx, hfin⟩ := harms b' hb' hbr hsa
    obtain ⟨hcl', hret'⟩ := hfin (hc' ▸ hret)
    exact ⟨hret', b, f, hb, hcb, by omega, hS.up B.lay hb hanc, fun w r hr h1 h2 ↦ hcl' w r hr (by omega) h2⟩


/-- What an `ite`'s transfer needs beyond its check: its zero arm a block, both arms' contexts,
each arm's run ahead from its start, the block's run ahead from the join, and the arms. -/
def IteObl (D : LCert) (code : List OffsetInstruction) (P : Spots) (i : ℕ) (c : Ctx) (q : ℕ) (z n rest : List Stmt) :
    Prop :=
  let y := D.recAt q
  let bz := sArm0 y
  let bn := (D.lay.blk bz).hi
  bz < D.lay.nb ∧ (D.lay.blk bz).ctx = ⟨q + 1 + sizeL z, q, q + 1⟩ ∧
    (D.lay.blk bn).ctx = ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ ∧
    Ahead D code P i bz (q + 1) z (D.lay.blk bz).cs ∧ Ahead D code P i bn (q + 1 + sizeL z) n (D.lay.blk bn).cs ∧
    Ahead D code P i (sBlk y) (q + 1 + sizeL z + sizeL n) rest (D.lay.blk bn).ce ∧
    ArmsOk D P i c q (sAnchor y) (sBlk y) (D.lay.blk bn).ce

/-- **An `ite`'s transfer**: the run goes straight to its anchor, falls through into the zero arm
or jumps over it into the nonzero arm as its condition says, and an arm's landing or finish is the
block's. -/
theorem ite_ok (B : Base D code L fp entry C.facts) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {i e q : ℕ} {c : Ctx} {rest z n : List Stmt} {v : V}
    (hat : AtL (bodyCtx P.body) 0 P.body q (.ite v z n) c) (hchk : D.Chk C.facts q c (.ite v z n))
    (hob : IteObl D code P i c q z n rest) :
    StmtOk CR L.read (valG L fp C) kret (RunR D code P L fp entry Kb i) (FinR D code P L fp entry i) c e q rest
      (.ite v z n) := by
  obtain ⟨st, hg, hsc, hsb, hok⟩ := hchk
  obtain ⟨hbz, hcz, hcn, haz, han, hres, harms⟩ := hob
  simp only [LCert.ctlOk, seqN_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbn, hpz⟩, hpn⟩, -⟩, -⟩, -⟩, -⟩, hzcs⟩, hncs⟩, -⟩, hj⟩, -⟩ := hok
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
  obtain ⟨hw, rr, hrr, hrb⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
  have hcsx : (D.lay.blk st.b).cs ≤ x := by
    have := (Layout.run_range B.lay hrr).1; rw [hrb] at this; exact this
  refine ⟨fun hR ↦ ?_, join_ok B hg.1 (hg.2.1.trans hsc) hcsx harms hres⟩
  obtain ⟨b, o, k, hb, hcb, hS, hkb, hk, hstop⟩ := hR
  obtain rfl := blk_eq hinj hg hat hsc hb hcb
  have hstop' : o ≤ D.anchorAt q ∧ Straight code o (D.anchorAt q) := hstop
  obtain ⟨k', hk', hSx, hkx⟩ := seen_straight B.lay B.fetch hstop'.1 hstop'.2 hS hk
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
    exact ahead_go (k := k'') B hbn hcn hSn (by omega) hs han


/-! ## The function's run -/

/-- **What a statement's transfer needs beyond its check**, at position `q` of segment `i`: an
atom's witnesses before its block's atom limit, at most the block's landing; an `ite`'s
`IteObl`; a `ret`'s atom limit within its block and the post bounds once its anchor is reached;
and, until the check covers them, a `match`'s, a call's, a dispatch's and a conditional call's
transfer itself. -/
def Obl (D : LCert) (code : List OffsetInstruction) (P : Spots) {κ : ℕ} (L : MemoryImage κ) (fp : K)
    (entry Kb : ℕ) (C : Cert) (CR : CallRel) (nargs : ℕ) (main : Bool) (i : ℕ) (c : Ctx) (e q : ℕ)
    (rest : List Stmt) : Stmt → Prop
  | .atom a =>
    D.atomOk C.facts (AtomRec.ofNat (D.recAt q)) (D.lay.blk (AtomRec.ofNat (D.recAt q)).blk).cs
        (P.al i (AtomRec.ofNat (D.recAt q)).blk) a = true ∧
      P.al i (AtomRec.ofNat (D.recAt q)).blk ≤ P.land i (AtomRec.ofNat (D.recAt q)).blk ∧
      P.al i (AtomRec.ofNat (D.recAt q)).blk ≤ code.length
  | .ite _ z n => IteObl D code P i c q z n rest
  | .ret _ => P.al i (sBlk (D.recAt q)) ≤ (D.lay.blk (sBlk (D.recAt q))).ce ∧
      (PathHolds D.lay (OffHolds L fp entry code) (D.anchorAt q) → BndHolds L fp C.post)
  | s => StmtOk CR L.read (valG L fp C) (RetW L fp C nargs main Kb) (RunR D code P L fp entry Kb i)
      (FinR D code P L fp entry i) c e q rest s

/-- **A statement's transfer** from its check and `Obl`. -/
theorem stmtOk_of (B : Base D code L fp entry C.facts) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {nargs : ℕ} {main : Bool}
    (hhdr : D.nargs = nargs ∧ D.nret = C.nret ∧ D.main = main) {i e q : ℕ} {c : Ctx} {rest : List Stmt}
    {s : Stmt} (hO : Obl D code P L fp entry Kb C CR nargs main i c e q rest s)
    (hat : AtL (bodyCtx P.body) 0 P.body q s c) (hchk : D.Chk C.facts q c s) :
    StmtOk CR L.read (valG L fp C) (RetW L fp C nargs main Kb) (RunR D code P L fp entry Kb i)
      (FinR D code P L fp entry i) c e q rest s := by
  cases s with
  | atom a => exact atom_ok B hinj hcells hat hchk hO.1 hO.2.1 hO.2.2
  | ite v z n => exact ite_ok B hinj hcells hat hchk hO
  | ret vs => exact ret_ok B hinj hcells hhdr hat hchk hO.1 hO.2
  | match_ => exact hO
  | call => exact hO
  | dispatch => exact hO
  | callIf => exact hO

theorem atL_appL {c c' : Ctx} {q : ℕ} {s : Stmt} {l2 : List Stmt} :
    ∀ {l1 : List Stmt} {p : ℕ}, AtL c p l1 q s c' → AtL c p (l1 ++ l2) q s c'
  | _ :: _, _, h => by
    cases h with
    | head => exact .head ..
    | inside h => exact .inside h
    | tail h => exact .tail (atL_appL h)

theorem atL_appR {c c' : Ctx} {q : ℕ} {s : Stmt} {l2 : List Stmt} :
    ∀ (l1 : List Stmt) {p : ℕ}, AtL c (p + sizeL l1) l2 q s c' → AtL c p (l1 ++ l2) q s c'
  | [], p, h => by simpa [sizeL] using h
  | s0 :: l1, p, h => by
    have e : p + size s0 + sizeL l1 = p + sizeL (s0 :: l1) := by simp only [sizeL]; omega
    exact .tail (atL_appR l1 (e ▸ h))

/-- A position of a segment is one of the body. -/
theorem atL_seg {body : List Stmt} {st : ℕ → ℕ} {m i q : ℕ} {s : Stmt} {c c' : Ctx}
    (h : AtL c (sizeL (body.take (st i))) (segOf body st m i) q s c') : AtL c 0 body q s c' := by
  have hb : AtL c (0 + sizeL (body.take (st i))) (body.drop (st i)) q s c' := by
    rw [Nat.zero_add]
    unfold segOf at h
    split_ifs at h
    · rw [← List.take_append_drop (st (i + 1) - st i) (body.drop (st i))]; exact atL_appL h
    · exact h
  rw [← List.take_append_drop (st i) body]
  exact atL_appR _ hb

/-- The cut facts of cut `i` (`Check.checkWins_run`'s `hknown`). -/
def CutKn {κ : ℕ} (G : Glob) (L : MemoryImage κ) (fp : K) (C : Cert) (i : ℕ) : Prop :=
  MemKnown L fp (C.cutAt i).known ∧ MemIf L fp (C.cutAt i).knownIf ∧ SemHolds G L fp (C.cutAt i).sems

/-- **What the local soundness proof still assumes** of a function beside `LocalOk` (each a check
to come, then a lemma): contexts naming one block, the cells `Cert.locs`' (`cellsOk`), the run
ahead at the body's start and at each cut, the cuts' starts in order, and each statement's
`Obl` once its cut's facts hold. -/
structure LocalFacts (D : LCert) (code : List OffsetInstruction) (P : Spots) {κ : ℕ} (G : Glob)
    (L : MemoryImage κ) (fp : K) (entry Kb : ℕ) (C : Cert) (CR : CallRel) (nargs : ℕ) (main : Bool) : Prop where
  inj : CtxInj D
  cells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0
  cuts : P.m = C.cuts.length
  mono : ∀ i < P.m, (C.cutAt i).start ≤ (C.cutAt (i + 1)).start
  start : Ahead D code P 0 0 0 (segOf P.body (fun i ↦ (C.cutAt i).start) P.m 0) 0
  hand : ∀ i < P.m, Ahead D code P (i + 1) 0 (sizeL (P.body.take (C.cutAt (i + 1)).start))
    (segOf P.body (fun i ↦ (C.cutAt i).start) P.m (i + 1)) (P.cutPos (i + 1))
  obl : ∀ i ≤ P.m, CutKn G L fp C i →
    EachL (Obl D code P L fp entry Kb C CR nargs main i) (bodyCtx P.body)
      (segEnd P.body (fun i ↦ (C.cutAt i).start) P.m i) (sizeL (P.body.take (C.cutAt i).start))
      (segOf P.body (fun i ↦ (C.cutAt i).start) P.m i)

section Fn

variable {G : Glob} {f : CompiledFunction} {cf : Fn} {cert : String → Cert} {A : String → K → List E → List E → Prop}
  {Prog : Program}

/-- The run's block of the body's context is the body's. -/
theorem blk_root (hinj : CtxInj D) {n : ℕ} (hn : 0 < n)
    (hroot : RootOk D n) {b : ℕ} (hb : b < D.lay.nb) (hc : (D.lay.blk b).ctx = ⟨n, 0, 0⟩) : b = 0 := by
  refine hinj b 0 hb hroot.1 (hc.trans hroot.2.symm) ?_
  have := congrArg Ctx.a hc
  have := congrArg Ctx.e hc
  simp only [Block.ctx] at *
  omega

/-- **A function's run from its local check**: `Check.checkWins_run`'s conclusion, from `LocalOk`'s
facts (`Base`, the header, the root, every position's check) and `LocalFacts`. -/
theorem localOk_run {main : Bool} {k : ℕ} (B : Base D f.code L fp f.entryPc C.facts)
    (hhdr : D.headerOk f cf C = true) (hroot : RootOk D (sizeL cf.body))
    (hchk : D.Chks C.facts (bodyCtx cf.body) 0 cf.body) (hP : P.body = cf.body)
    (LF : LocalFacts D f.code P G L fp f.entryPc k C (RL Prog L cert A) cf.params.length main)
    (hfind : Prog.find? cf.name = some cf) (hκ : κ ≤ 32) (hfp : C.facts.fpOne = true → fp = 1)
    (hcert : cert cf.name = C) (hsem : SemHolds G L fp C.sem)
    (hknown : ∀ i ≤ C.cuts.length, 0 < i → Stmt.HoldsList (RL Prog L cert A) L.read
      (valG L fp C) (cf.body.take (C.cutAt i).start) True (fun _ ↦ True) → CutKn G L fp C i)
    (hmain : main = C.facts.fpOne) (hsafe : SafeReached guestProgram L k ⟨addressOfIndex f.entryPc, fp⟩) :
    BodyHoldsAt Prog L cert A cf.name fp (frameWords L fp 2 cf.params.length)
        (frameWords L fp (2 + cf.params.length) C.nret) ∧ BndHolds L fp C.post ∧
      (main = false → ∃ k' < k, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L k' r) ∧
      InMem κ fp ∧ cf.params.map (valG L fp C) = frameWords L fp 2 cf.params.length ∧
      Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp C) cf.body False
        (fun rs ↦ rs = frameWords L fp (2 + cf.params.length) C.nret) := by
  obtain ⟨body, m, cutPos, jn, al⟩ := P
  dsimp only at hP
  subst hP
  have hm : m = C.cuts.length := LF.cuts
  subst hm
  set P : Spots := ⟨cf.body, C.cuts.length, cutPos, jn, al⟩
  simp only [LCert.headerOk, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hhdr
  obtain ⟨⟨⟨⟨⟨-, hna⟩, hnr⟩, hm⟩, hpar⟩, hends⟩ := hhdr
  have h3 : D.nargs = cf.params.length ∧ D.nret = C.nret ∧ D.main = main := ⟨hna, hnr, hm.trans hmain.symm⟩
  have hn : 0 < sizeL cf.body := by
    cases h : cf.body with
    | nil => rw [h] at hends; exact absurd hends (by decide)
    | cons s ss => simp only [sizeL]; have := size_pos s; omega
  have root0 : ∀ {b}, b < D.lay.nb → (D.lay.blk b).ctx = bodyCtx P.body → b = 0 :=
    fun hb hc ↦ blk_root LF.inj hn hroot hb hc
  refine localOk_run_of (G := G) (R := fun i ↦ RunR D f.code P L fp f.entryPc k i)
    (Fin := fun i ↦ FinR D f.code P L fp f.entryPc i) hfind hκ hfp hcert hsem hknown hmain
    (fun j hj ↦ ?_) LF.mono (fun i hi hkn ↦ ?_) (fun i hi hkn hR ↦ ?_) (fun hR ↦ ?_) ?_
  · have := LCert.runFrom_spec hpar j hj
    rw [← LF.cells, this]
  · have hE := eachL_and (LF.obl i hi hkn)
      (eachL_of_at (F := fun c' q s ↦ AtL (bodyCtx cf.body) 0 cf.body q s c' ∧ D.Chk C.facts q c' s)
        fun q s c' h ↦
          have h' := atL_seg (body := cf.body) (st := fun i ↦ (C.cutAt i).start) (m := C.cuts.length) (i := i) h
          ⟨h', hchk q s c' h'⟩)
    exact allOkL_of_each (eachL_imp (fun _ _ _ _ _ h ↦ stmtOk_of B LF.inj LF.cells h3 h.1 h.2.1 h.2.2) hE)
  · obtain ⟨b, o, k', hb, hcb, hS, hkb, hk, ho, -⟩ := hR
    obtain rfl := root0 hb hcb
    have : o = P.cutPos (i + 1) := by rw [ho]; simp [Spots.land]
    subst this
    exact ahead_go B hb hcb hS hkb hk (LF.hand i hi)
  · obtain ⟨b, o, k', hb, hcb, -, -, -, -, hlt⟩ := hR
    obtain rfl := root0 hb hcb
    exact lt_irrefl _ (hlt rfl)
  · refine ahead_go B (Layout.nb_pos B.lay) hroot.2 (Seen.root B.lay) le_rfl ?_ LF.start
    simpa using hsafe

end Fn

end

end LeanVM.Guest.Local
