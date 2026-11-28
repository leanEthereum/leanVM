/-
  LeanVM.Guest.Image.Walk

  The walk that ties a reader of records to the core IR: what it checks, and what it shows.
-/

module

public import LeanVM.Guest.Image.Rec
public import LeanVM.Guest.Local.FoldEnds

/-!
# The image's walk

A program's image puts each function's parameters' record at the function's position (`start`),
then a record per body position (`Local/Pos`'s pre-order positions, from `1`), then, after the last
function, the end record. `ImageOf rd P` says that the reader `rd` (global position to record)
reads that image: `ParamsOf`, `RecOf` and `EndOf` (`Rec.lean`) at every position.

The kernel checks it in the encoder's direction: a walk of the program's **pieces** (`pieces`: each
function's parameters, top-level statements and end, then the image's end) compares the records
`rd` reads with the core IR, field by field (`recOk`), never building a statement from a record.
The walk's cursor (`Cur`) holds the current function's position, its end (read from its parameters'
record, and checked at its end) and the next position in it; a top-level statement is walked by
`Local.foldS`, whose arm ends come from a list. `imageOf_run`: a walk of all the pieces from the
image's start shows `ImageOf`.

The walk is checked in slices of pieces, each its own kernel evaluation from a cursor and arm ends
the generator gives to the next slice's cursor with no ends left (`run_cut` joins two).
-/

namespace LeanVM.Guest.Image

open LeanVM.Guest.Core LeanVM.Guest.Local

@[expose] public section

/-- Function `j`'s position in the image of `P`: each function before it takes its parameters' record
and its body's positions. -/
def start (P : List Core.Fn) (j : ℕ) : ℕ := ((P.take j).map fun f ↦ 1 + sizeL f.body).sum

/-- **`rd` reads the image of program `P`.** -/
structure ImageOf (rd : ℕ → ℕ) (P : List Core.Fn) : Prop where
  /-- Each function's parameters' record, at its position, its context's end the function's end. -/
  params : ∀ j f, P[j]? = some f → ParamsOf (rd (start P j)) (start P j) f.params (1 + sizeL f.body)
  /-- Each body position's record. -/
  body : ∀ j f, P[j]? = some f → ∀ q s c, AtL ⟨1 + sizeL f.body, 0, 0⟩ 1 f.body q s c →
    RecOf (rd (start P j + q)) (start P j + q) s c
  /-- The end record, after the last function. -/
  stop : EndOf (rd (start P P.length)) (start P P.length)

/-- **`R` reads function `cf`'s image at position `g`**: `R q` is the record at local position `q`, the
parameters' at `0`, the body's from `1`. -/
structure FnOf (R : ℕ → ℕ) (g : ℕ) (cf : Core.Fn) : Prop where
  params : ParamsOf (R 0) g cf.params (1 + sizeL cf.body)
  body : ∀ q s c, AtL ⟨1 + sizeL cf.body, 0, 0⟩ 1 cf.body q s c → RecOf (R q) (g + q) s c

/-- **Function `j`'s image**, read from its position. -/
theorem ImageOf.fnOf {rd : ℕ → ℕ} {P : List Core.Fn} (h : ImageOf rd P) {j : ℕ} {f : Core.Fn} (hf : P[j]? = some f) :
    FnOf (fun q ↦ rd (start P j + q)) (start P j) f :=
  ⟨h.params j f hf, h.body j f hf⟩

/-! ## The walk -/

/-- A piece of the walk. -/
inductive Piece where
  /-- A function's parameters. -/
  | params (ps : List V)
  /-- A top-level statement of the current function. -/
  | top (s : Stmt)
  /-- The current function's end. -/
  | fin
  /-- The image's end. -/
  | stop

/-- The pieces of program `P`. -/
noncomputable def pieces (P : List Core.Fn) : List Piece :=
  List.rec (motive := fun _ ↦ List Piece) [.stop]
    (fun f _ rest ↦ .params f.params ::
      List.rec (motive := fun _ ↦ List Piece) (.fin :: rest) (fun s _ r ↦ .top s :: r) f.body) P

/-- The walk's cursor: the current function's position `b` and end `e`, and the next position `p`
in it. -/
structure Cur where
  b : ℕ
  e : ℕ
  p : ℕ

/-- The step at body position `q` of the function at `b`: its record is its statement's. -/
noncomputable def stepAt (rd : ℕ → ℕ) (b : ℕ) (_ : Unit) (q : ℕ) (s : Stmt) (c : Ctx) : Option Unit :=
  seqN (Nat.add b q) fun g ↦ bif recOk (rd g) g s c then some () else none

/-- A piece's step from cursor `u` with arm ends `es`. The cursor is taken apart first, so that the next
one's fields are values, not projections of the previous cursors' (which the kernel would walk back
through at every read). -/
noncomputable def pieceRun (rd : ℕ → ℕ) (x : Piece) (u : Cur) (es : List ℕ) : Option (Cur × List ℕ) :=
  Cur.casesOn (motive := fun _ ↦ Option (Cur × List ℕ)) u fun b e p ↦
  Piece.casesOn (motive := fun _ ↦ Option (Cur × List ℕ)) x
    (fun ps ↦ seqN (Nat.add b p) fun g ↦
      bif paramsOk (rd g) g ps then some (⟨g, bits (rd g) 25 20, 1⟩, es) else none)
    (fun s ↦ bindO (foldS (stepAt rd b) s ⟨e, 0, 0⟩ p () es) fun y ↦ some (⟨b, e, y.1⟩, y.2.2))
    (bif Nat.beq p e then some (⟨b, e, p⟩, es) else none)
    (seqN (Nat.add b p) fun g ↦ bif endOk (rd g) g then some (⟨g, 0, 0⟩, es) else none)

/-- **The walk of pieces `xs`** from cursor `u` with arm ends `es`. -/
noncomputable def run (rd : ℕ → ℕ) (xs : List Piece) (u : Cur) (es : List ℕ) : Option (Cur × List ℕ) :=
  List.rec (motive := fun _ ↦ Cur → List ℕ → Option (Cur × List ℕ)) (fun u es ↦ some (u, es))
    (fun x _ k u es ↦ bindO (pieceRun rd x u es) fun y ↦ k y.1 y.2) xs u es

/-- The walk of a slice reaches cursor `u'` with no arm end left. -/
noncomputable def runTo (rd : ℕ → ℕ) (xs : List Piece) (u : Cur) (es : List ℕ) (u' : Cur) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false
    (fun y ↦ Nat.beq y.1.b u'.b && Nat.beq y.1.e u'.e && Nat.beq y.1.p u'.p &&
      List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) y.2)
    (run rd xs u es)

/-! ## Joining slices -/

variable {rd : ℕ → ℕ}

theorem run_cons (x : Piece) (xs : List Piece) (u : Cur) (es : List ℕ) :
    run rd (x :: xs) u es = bindO (pieceRun rd x u es) fun y ↦ run rd xs y.1 y.2 := rfl

theorem run_append : ∀ (xs ys : List Piece) (u : Cur) (es : List ℕ),
    run rd (xs ++ ys) u es = bindO (run rd xs u es) fun y ↦ run rd ys y.1 y.2
  | [], _, _, _ => rfl
  | x :: xs, ys, u, es => by
    rw [List.cons_append, run_cons, run_cons]
    cases pieceRun rd x u es with
    | none => rfl
    | some y => exact run_append xs ys y.1 y.2

theorem pieceRun_ends {x : Piece} {u : Cur} {es : List ℕ} {y : Cur × List ℕ} (m : List ℕ)
    (h : pieceRun rd x u es = some y) : pieceRun rd x u (es ++ m) = some (y.1, y.2 ++ m) := by
  obtain ⟨b, e, p⟩ := u
  cases x with
  | params ps =>
    simp only [pieceRun, seqN_eq] at h ⊢
    cases hb : paramsOk (rd (Nat.add b p)) (Nat.add b p) ps <;> rw [hb] at h <;> cases h
    rfl
  | top s =>
    obtain ⟨z, hz, h⟩ := bindO_eq_some h
    cases h
    show bindO (foldS (stepAt rd b) s ⟨e, 0, 0⟩ p () (es ++ m)) _ = _
    rw [foldS_ends m s hz]
    rfl
  | fin =>
    change (bif Nat.beq p e then some ((⟨b, e, p⟩ : Cur), es) else none) = some y at h
    change (bif Nat.beq p e then some ((⟨b, e, p⟩ : Cur), es ++ m) else none) = _
    cases hb : Nat.beq p e <;> rw [hb] at h <;> cases h
    rfl
  | stop =>
    simp only [pieceRun, seqN_eq] at h ⊢
    cases hb : endOk (rd (Nat.add b p)) (Nat.add b p) <;> rw [hb] at h <;> cases h
    rfl

/-- **A walk with more arm ends**: the same, those left after it. -/
theorem run_ends (m : List ℕ) : ∀ (xs : List Piece) {u : Cur} {es : List ℕ} {y : Cur × List ℕ},
    run rd xs u es = some y → run rd xs u (es ++ m) = some (y.1, y.2 ++ m)
  | [], _, _, _, h => by cases h; rfl
  | x :: xs, u, es, y, h => by
    rw [run_cons] at h ⊢
    obtain ⟨z, hz, h⟩ := bindO_eq_some h
    rw [pieceRun_ends m hz, bindO_some]
    exact run_ends m xs h

theorem run_of_runTo {xs : List Piece} {u u' : Cur} {es : List ℕ} (h : runTo rd xs u es u' = true) :
    run rd xs u es = some (u', []) := by
  unfold runTo at h
  cases hr : run rd xs u es with
  | none => rw [hr] at h; cases h
  | some y =>
    rw [hr] at h
    obtain ⟨⟨b, e, p⟩, es'⟩ := y
    obtain ⟨b', e', p'⟩ := u'
    change (Nat.beq b b' && Nat.beq e e' && Nat.beq p p' &&
      List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) es') = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
    cases es' with
    | nil => rfl
    | cons => cases h

/-- The pieces of functions `Q`, before the image's end. -/
def fnPieces (Q : List Core.Fn) : List Piece := Q.flatMap fun f ↦ .params f.params :: (f.body.map .top ++ [.fin])

/-- The number of pieces of functions `Q`. -/
noncomputable def piecesLen (Q : List Core.Fn) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0
    (fun f _ n ↦ Nat.add (List.rec (motive := fun _ ↦ ℕ) 2 (fun _ _ k ↦ Nat.succ k) f.body) n) Q

theorem pieces_cons (f : Core.Fn) (P : List Core.Fn) :
    pieces (f :: P) = .params f.params :: (f.body.map .top ++ .fin :: pieces P) := by
  show .params f.params :: List.rec (motive := fun _ ↦ List Piece) (.fin :: pieces P) (fun s _ r ↦ .top s :: r)
    f.body = _
  congr 1
  induction f.body with
  | nil => rfl
  | cons s ss ih => exact congrArg (.top s :: ·) ih

theorem pieces_append : ∀ (Q R : List Core.Fn), pieces (Q ++ R) = fnPieces Q ++ pieces R
  | [], _ => rfl
  | f :: Q, R => by simp [List.cons_append, pieces_cons, pieces_append Q R, fnPieces]

theorem fnPieces_length : ∀ Q : List Core.Fn, (fnPieces Q).length = piecesLen Q
  | [] => rfl
  | f :: Q => by
    have h : ∀ ss : List Stmt, List.rec (motive := fun _ ↦ ℕ) 2 (fun _ _ k ↦ Nat.succ k) ss = ss.length + 2 := by
      intro ss; induction ss with
      | nil => rfl
      | cons _ _ ih => show Nat.succ _ = _; rw [ih, List.length_cons]
    have := fnPieces_length Q
    simp only [fnPieces, List.flatMap_cons, List.length_append, List.length_cons, List.length_map] at this ⊢
    rw [this]
    show _ = Nat.add (List.rec (motive := fun _ ↦ ℕ) 2 (fun _ _ k ↦ Nat.succ k) f.body) (piecesLen Q)
    rw [h, Nat.add_eq]
    simp only [List.length_nil]

/-- Pieces from function `j` and piece `a` of it, `n` further on: from function `j + k`, piece `a'`. -/
theorem drop_pieces {P : List Core.Fn} {j a n k a' : ℕ} (h : a + n = piecesLen ((P.drop j).take k) + a') :
    ((pieces (P.drop j)).drop a).drop n = (pieces (P.drop (j + k))).drop a' := by
  have hs : pieces (P.drop j) = fnPieces ((P.drop j).take k) ++ pieces (P.drop (j + k)) := by
    conv_lhs => rw [← List.take_append_drop k (P.drop j)]
    rw [pieces_append, List.drop_drop]
  rw [List.drop_drop, h, ← List.drop_drop, hs, List.drop_left' (fnPieces_length _)]

/-- **Two slices**: pieces `a` to `a + n` of the pieces from function `j` reach cursor `u'` with no arm
end left, and the pieces from function `j + k`'s piece `a'`, the same, reach `z` from it. -/
theorem run_cut {P : List Core.Fn} {j a n k a' : ℕ} {u u' : Cur} {es m : List ℕ} {z : Cur × List ℕ}
    (h1 : runTo rd (((pieces (P.drop j)).drop a).take n) u es u' = true)
    (hl : a + n = piecesLen ((P.drop j).take k) + a') (h2 : run rd ((pieces (P.drop (j + k))).drop a') u' m = some z) :
    run rd ((pieces (P.drop j)).drop a) u (es ++ m) = some z := by
  rw [← List.take_append_drop n ((pieces (P.drop j)).drop a), run_append, run_ends m _ (run_of_runTo h1), bindO_some,
    drop_pieces hl]
  exact h2

/-- The last slice. -/
theorem run_last {xs : List Piece} {a : ℕ} {u u' : Cur} {es : List ℕ} (h : runTo rd (xs.drop a) u es u' = true) :
    run rd (xs.drop a) u es = some (u', []) :=
  run_of_runTo h

/-! ## What the walk shows -/

theorem start_zero (P : List Core.Fn) : start P 0 = 0 := by simp [start]

theorem start_succ (f : Core.Fn) (P : List Core.Fn) (j : ℕ) :
    start (f :: P) (j + 1) = 1 + sizeL f.body + start P j := by
  simp [start]

/-- The top-level statements' walk is the body's. -/
theorem run_tops {b e : ℕ} : ∀ (ss : List Stmt) {p : ℕ} {es : List ℕ} {y : Cur × List ℕ},
    run rd (ss.map .top) ⟨b, e, p⟩ es = some y →
      y.1.b = b ∧ y.1.e = e ∧ foldL (stepAt rd b) ss ⟨e, 0, 0⟩ p () es = some (y.1.p, (), y.2)
  | [], p, es, y, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | s :: ss, p, es, y, h => by
    rw [List.map_cons, run_cons] at h
    obtain ⟨z, hz, h⟩ := bindO_eq_some h
    obtain ⟨w, hw, hz⟩ := bindO_eq_some hz
    cases hz
    obtain ⟨h1, h2, h3⟩ := run_tops ss h
    refine ⟨h1, h2, ?_⟩
    rw [foldL_cons]
    unfold consF
    rw [hw, bindO_some]
    exact h3

/-- **What a walk of a program's pieces shows**, from the cursor at its position `n`. -/
theorem image_run : ∀ (P : List Core.Fn) {u : Cur} {es : List ℕ} {y : Cur × List ℕ},
    run rd (pieces P) u es = some y →
      (∀ j f, P[j]? = some f →
        ParamsOf (rd (u.b + u.p + start P j)) (u.b + u.p + start P j) f.params (1 + sizeL f.body) ∧
        ∀ q s c, AtL ⟨1 + sizeL f.body, 0, 0⟩ 1 f.body q s c →
          RecOf (rd (u.b + u.p + start P j + q)) (u.b + u.p + start P j + q) s c) ∧
      EndOf (rd (u.b + u.p + start P P.length)) (u.b + u.p + start P P.length)
  | [], ⟨ub, ue, up⟩, es, y, h => by
    obtain ⟨z, hz, -⟩ := bindO_eq_some h
    simp only [pieceRun, seqN_eq] at hz
    cases hb : endOk (rd (Nat.add ub up)) (Nat.add ub up) <;> rw [hb] at hz <;> cases hz
    exact ⟨fun j f hf ↦ (by simp at hf), by simpa [start] using endOk_spec hb⟩
  | f :: P, ⟨ub, ue, up⟩, es, y, h => by
    rw [pieces_cons, run_cons] at h
    obtain ⟨z, hz, h⟩ := bindO_eq_some h
    simp only [pieceRun, seqN_eq] at hz
    cases hb : paramsOk (rd (Nat.add ub up)) (Nat.add ub up) f.params <;> rw [hb] at hz <;> cases hz
    obtain ⟨g, hg⟩ : ∃ g, Nat.add ub up = g := ⟨_, rfl⟩
    rw [hg] at hb h
    have hg' : ub + up = g := hg
    dsimp only
    have hpar := paramsOk_spec hb
    rw [run_append] at h
    obtain ⟨w, hw, h⟩ := bindO_eq_some h
    obtain ⟨hwb, hwe, hfold⟩ := run_tops f.body hw
    obtain ⟨hsz, F, -, -, hF⟩ := foldL_spec f.body hfold
    simp only at hsz
    rw [run_cons] at h
    obtain ⟨v, hv, h⟩ := bindO_eq_some h
    have hfin : pieceRun rd .fin w.1 w.2 = bif Nat.beq w.1.p w.1.e then some (w.1, w.2) else none := by
      obtain ⟨⟨wb, we, wp⟩, wes⟩ := w
      rfl
    rw [hfin] at hv
    rw [hwe, hsz] at hv
    cases hb' : Nat.beq (1 + sizeL f.body) (bits (rd g) 25 20) <;> rw [hb'] at hv <;> cases hv
    have he : bits (rd g) 25 20 = 1 + sizeL f.body := (Nat.eq_of_beq_eq_true hb').symm
    have hctx : (Rec.ctx (rd g)).e = 1 + sizeL f.body := he
    rw [hctx] at hpar
    obtain ⟨ih1, ih2⟩ := image_run P h
    have hn : w.1.b + w.1.p = ub + up + (1 + sizeL f.body) := by rw [hwb, hsz, hg']
    refine ⟨fun j f' hf ↦ ?_, ?_⟩
    · cases j with
      | zero =>
        cases hf
        rw [start_zero, Nat.add_zero, hg']
        refine ⟨hpar, fun q s c hat ↦ ?_⟩
        have := hF q s c (by rw [he]; exact hat)
        unfold stepAt at this
        rw [seqN_eq] at this
        cases hr : recOk (rd (Nat.add g q)) (Nat.add g q) s c <;> rw [hr] at this <;> cases this
        exact recOk_spec hr
      | succ j =>
        rw [start_succ, ← Nat.add_assoc, ← hn]
        exact ih1 j f' hf
    · rw [List.length_cons, start_succ, ← Nat.add_assoc, ← hn]
      exact ih2

/-- **A walk of all of a program's pieces, from the image's start, shows `ImageOf`.** -/
theorem imageOf_run {P : List Core.Fn} {es : List ℕ} {y : Cur × List ℕ} (h : run rd (pieces P) ⟨0, 0, 0⟩ es = some y) :
    ImageOf rd P := by
  obtain ⟨h1, h2⟩ := image_run P h
  simp only [Nat.add_zero, Nat.zero_add] at h1 h2
  exact ⟨fun j f hf ↦ (h1 j f hf).1, fun j f hf ↦ (h1 j f hf).2, h2⟩

end
end LeanVM.Guest.Image
