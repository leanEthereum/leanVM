/-
  LeanVM.Guest.Bridge.PairDefs

  The data check the computed hints' bridge reads of each function: every value a computed hint names at its certificate cell in the frame, and every buffer it writes or reads allocated on every path.
-/

module

public import LeanVM.Guest.Memory.HintsCheck
public import LeanVM.Core.Memory.Static

/-!
# The computed hints' cells

A computed hint (`compHint`: neither a witness nor an allocation) reads and writes frame values (`hintFrame`: its input, its start cell, its frame destination, a `log2Ceil`'s frame bits) and at most one buffer (`hintBuf`: its heap destination, or the bits a `log2Ceil` reads). `pairChk extra locs n body`, for a function's hint-only cells `extra` (its alignment's), certificate cells `locs` and frame size `n`, checks every computed hint atom of the body at any depth (`blockAll`, by the recursor, for the kernel):

- each frame value at its certificate cell, in `[2, n)`, no hint-only cell, its number below `2^30`, where the alignment's cell map is the certificate's (`cellOk`);
- each buffer read from offset `0`, of length in `(0, 2^30)`, its pointer at its certificate cell or a hint-only cell, allocated and written whole by a hint among the body's spine (`spine`: its top-level atoms before the first return or branch or `match` that may return, on every path that returns).

`ptrOk sp ag p`: the spine `sp` and the arms `ag` of its branches pin the heap pointer `p` (`WitDefs.lean`'s witness
check and `ExecHeapCheck.lean`'s heap runs read it).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- A computed core hint: neither a witness nor an allocation. -/
def compHint : Core.Hint → Bool
  | .witness .. | .alloc .. | .allocDyn .. => false
  | _ => true

/-- A destination's frame values. -/
def stackVals : Dest → List V
  | .stack vs => vs
  | .heap .. => []

/-- **The frame values a computed hint names**: its input, its start cell, its frame destination,
a `log2Ceil`'s frame bits and output. -/
def hintFrame : Core.Hint → List V
  | .bits v _ _ d => v :: stackVals d
  | .bitsExp v _ d => v :: stackVals d
  | .digitsExp v _ _ _ _ sc d => v :: (sc.toList ++ stackVals d)
  | .windowsExp v _ _ _ d => v :: stackVals d
  | .limbs v ds => v :: ds
  | .log2Ceil b _ _ dst => dst :: stackVals b
  | .inverse x d => [x, d]
  | _ => []

/-- **The buffer a computed hint writes**, or a `log2Ceil` reads: pointer, offset, length. -/
def hintBuf : Core.Hint → Option (V × ℕ × ℕ)
  | .log2Ceil b _ _ _ => destHeap? b
  | h => (hintDest? h).bind destHeap?

/-- No `ret` in a block, nested ones included: by the recursor, for the kernel. -/
noncomputable def noRet : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- No `ret` in arms. -/
noncomputable def noRetArms : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- **A body's spine**: its top-level atoms before the first return, a branch or `match` that may
return included. -/
noncomputable def spine : List Stmt → List Atom
  | .atom a :: ss => a :: spine ss
  | .call .. :: ss => spine ss
  | .callIf .. :: ss => spine ss
  | .dispatch .. :: ss => spine ss
  | .ite _ z n :: ss => bif noRet z && noRet n then spine ss else []
  | .match_ _ arms :: ss => bif noRetArms arms then spine ss else []
  | _ => []

/-- **A body's top-level branches**: for each `if` and `match` on its spine (none of whose arms returns), the
spines of its arms. A returning path runs one arm of each whole (`armSpines_on_path`). -/
noncomputable def armSpines : List Stmt → List (List (List Atom))
  | .atom _ :: ss => armSpines ss
  | .call .. :: ss => armSpines ss
  | .callIf .. :: ss => armSpines ss
  | .dispatch .. :: ss => armSpines ss
  | .ite _ z n :: ss => bif noRet z && noRet n then [spine z, spine n] :: armSpines ss else []
  | .match_ _ arms :: ss => bif noRetArms arms then arms.map spine :: armSpines ss else []
  | _ => []

/-- An allocation atom's pointer. -/
def allocOf : Atom → Option V
  | .hint (.alloc d _) => some d
  | .hint (.allocDyn d _) => some d
  | _ => none

/-- A load's pointer. -/
def loadPtr : Atom → Option V
  | .load _ p _ => some p
  | _ => none

/-- A load's pointer, at offset `0`. -/
def loadPtr0 : Atom → Option V
  | .load _ p 0 => some p
  | _ => none

/-- A heap hint's pointer, writing from offset `0` at least one word. -/
def heapPtr0 (a : Atom) : Option V :=
  match atomHeapDest? a with
  | some (p, 0, _ + 1) => some p
  | _ => none

/-- An atom passing `t` on the spine `sp`, or in every arm of one of the branches `ag`. -/
def pins (sp : List Atom) (ag : List (List (List Atom))) (t : Atom → Bool) : Bool :=
  sp.any t || ag.any fun g ↦ g.all fun arm ↦ arm.any t

/-- **The spine pins a heap pointer**: in `K` by its allocation or a load through it, a word of
the memory by a load through it at offset `0` or a heap hint writing from offset `0`; a load on the
spine `sp` or in every arm of one of its branches `ag` (`pins`). -/
def ptrOk (sp : List Atom) (ag : List (List (List Atom))) (p : V) : Bool :=
  (sp.any (fun a ↦ allocOf a == some p) || pins sp ag (fun a ↦ loadPtr a == some p)) &&
    (pins sp ag (fun a ↦ loadPtr0 a == some p) || sp.any (fun a ↦ heapPtr0 a == some p))

/-- A frame value at its certificate cell (of the cell map `loc`), in `[2, n)`, no hint-only cell (of
`extra`), its number below `2^30`. -/
def cellOk (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (v : V) : Bool :=
  (extra.lookup v.idx).isNone && Nat.blt v.idx (2 ^ 30) && Nat.ble 2 (loc v.idx) && Nat.blt (loc v.idx) n

/-- A frame value at its hint-only cell (of `extra`), in `[2, n)`. -/
def hintOnlyOk (extra : List (ℕ × ℕ)) (n : ℕ) (v : V) : Bool :=
  match extra.lookup v.idx with
  | some c => Nat.ble 2 c && Nat.blt c n
  | none => false

/-- A buffer from offset `0`, of length in `(0, 2^30)`, its pointer at its certificate cell or a
hint-only one, allocated and written whole on the spine `sp`. -/
def bufOk (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (sp : List Atom) (b : V × ℕ × ℕ) : Bool :=
  Nat.beq b.2.1 0 && Nat.blt 0 b.2.2 && Nat.blt b.2.2 (2 ^ 30) &&
    (cellOk extra loc n b.1 || (extra.lookup b.1.idx).isSome) &&
    sp.any (fun a ↦ allocOf a == some b.1) && sp.any (fun a ↦ atomHeapDest? a == some b)

/-- **A computed hint atom's cells and buffer.** -/
def pairAtomOk (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (sp : List Atom) : Atom → Bool
  | .hint h => !compHint h || ((hintFrame h).all (fun v ↦ cellOk extra loc n v || hintOnlyOk extra n v) &&
      match hintBuf h with
    | none => true
    | some b => bufOk extra loc n sp b)
  | _ => true

/-- Every atom of a block, at any depth, passes `p`: by the recursor, for the kernel. -/
noncomputable def blockAll (p : Atom → Bool) : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- Every atom of arms, at any depth, passes `p`. -/
noncomputable def armsAll (p : Atom → Bool) : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- The computed hints' check of a function over a cell map `loc`. -/
noncomputable def pairChkAt (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (body : List Stmt) : Bool :=
  blockAll (pairAtomOk extra loc n (spine body)) body

/-- `bufOk` over the spine's allocated pointers `pa` and heap destinations `ph`, each listed once. -/
def bufOkL (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (pa : List V) (ph : List (V × ℕ × ℕ)) (b : V × ℕ × ℕ) :
    Bool :=
  Nat.beq b.2.1 0 && Nat.blt 0 b.2.2 && Nat.blt b.2.2 (2 ^ 30) &&
    (cellOk extra loc n b.1 || (extra.lookup b.1.idx).isSome) &&
    pa.any (fun p ↦ vBeq p b.1) && ph.any (fun q ↦ vBeq q.1 b.1 && Nat.beq q.2.1 b.2.1 && Nat.beq q.2.2 b.2.2)

/-- `pairAtomOk` of a computed hint, over the spine's lists `pa`, `ph`. -/
def pairHintL (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (pa : List V) (ph : List (V × ℕ × ℕ)) (h : Core.Hint) :
    Bool :=
  (hintFrame h).all (fun v ↦ cellOk extra loc n v || hintOnlyOk extra n v) &&
    match hintBuf h with
    | none => true
    | some b => bufOkL extra loc n pa ph b

/-- `pairAtomOk` of a hint, by the recursor: a witness or an allocation passes, a computed hint as
`pairHintL`. -/
noncomputable def pairHintK (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (pa : List V) (ph : List (V × ℕ × ℕ))
    (h : Core.Hint) : Bool :=
  Core.Hint.rec (motive := fun _ ↦ Bool) (fun _ _ ↦ true) (fun _ _ _ _ ↦ pairHintL extra loc n pa ph h)
    (fun _ _ _ ↦ pairHintL extra loc n pa ph h) (fun _ _ _ _ _ _ _ ↦ pairHintL extra loc n pa ph h)
    (fun _ _ _ _ _ ↦ pairHintL extra loc n pa ph h) (fun _ _ ↦ pairHintL extra loc n pa ph h)
    (fun _ _ _ _ ↦ pairHintL extra loc n pa ph h) (fun _ _ ↦ pairHintL extra loc n pa ph h)
    (fun _ _ ↦ true) (fun _ _ ↦ true) h

/-- **`pairAtomOk` by the recursor**, the spine's allocated pointers and heap destinations listed once. -/
noncomputable def pairAtomK (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (pa : List V) (ph : List (V × ℕ × ℕ))
    (a : Atom) : Bool :=
  Atom.rec (motive := fun _ ↦ Bool) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true)
    (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ true)
    (fun _ _ _ ↦ true) (fun _ _ ↦ true) (pairHintK extra loc n pa ph) (fun _ _ ↦ true) a

/-- **`pairChkAt`'s kernel form**: the spine's lists computed once, when a buffer is read, the atoms by the
recursor. -/
noncomputable def pairChkK (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (body : List Stmt) : Bool :=
  blockAll (pairAtomK extra loc n ((spine body).filterMap allocOf) ((spine body).filterMap atomHeapDest?)) body

/-- **The computed hints' check of a function**: its hint-only cells, certificate cells, frame size
and body. -/
noncomputable def pairChk (extra : List (ℕ × ℕ)) (locs : List ℕ) (n : ℕ) (body : List Stmt) : Bool :=
  pairChkAt extra (locs.getD · 0) n body


/-- Every atom of a block passes `pa`, every branch's and conditional call's condition `pc`, every `match`'s
selector and arm count `pm`, at any depth, by the recursor: one walk for the checks of each kind (`blockS_imp`). -/
noncomputable def blockS (pa : Atom → Bool) (pc : V → Bool) (pm : V → ℕ → Bool) : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ pa a) (fun c _ _ hz hn ↦ pc c && hz && hn) (fun x arms ha ↦ pm x arms.length && ha)
    (fun _ _ _ ↦ true) (fun c _ _ ↦ pc c) (fun _ _ _ _ ↦ true) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `blockS` of arms. -/
noncomputable def armsS (pa : Atom → Bool) (pc : V → Bool) (pm : V → ℕ → Bool) : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ pa a) (fun c _ _ hz hn ↦ pc c && hz && hn) (fun x arms ha ↦ pm x arms.length && ha)
    (fun _ _ _ ↦ true) (fun c _ _ ↦ pc c) (fun _ _ _ _ ↦ true) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)
end

public section

private theorem any_alloc (v : V) : ∀ sp : List Atom,
    (sp.filterMap allocOf).any (fun p ↦ vBeq p v) = sp.any (fun a ↦ allocOf a == some v)
  | [] => rfl
  | a :: sp => by
    rw [List.filterMap_cons, List.any_cons, ← any_alloc v sp]
    rcases allocOf a with _ | p
    · simp
    · have : vBeq p v = (some p == some v) := Bool.eq_iff_iff.mpr (by simp [vBeq_iff])
      simp [this]

private theorem any_heap (b : V × ℕ × ℕ) : ∀ sp : List Atom,
    (sp.filterMap atomHeapDest?).any (fun q ↦ vBeq q.1 b.1 && Nat.beq q.2.1 b.2.1 && Nat.beq q.2.2 b.2.2) =
      sp.any (fun a ↦ atomHeapDest? a == some b)
  | [] => rfl
  | a :: sp => by
    rw [List.filterMap_cons, List.any_cons, ← any_heap b sp]
    rcases atomHeapDest? a with _ | ⟨p, o, l⟩
    · simp
    · obtain ⟨p', o', l'⟩ := b
      have : (vBeq p p' && Nat.beq o o' && Nat.beq l l') = (some (p, o, l) == some (p', o', l')) :=
        Bool.eq_iff_iff.mpr (by simp [vBeq_iff, Nat.beq_eq, and_assoc])
      simp only [List.any_cons, ← this]

/-- **`pairChkAt` is its kernel form.** -/
theorem pairChkAt_eq_K (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (body : List Stmt) :
    pairChkAt extra loc n body = pairChkK extra loc n body := by
  rw [pairChkAt, pairChkK]
  congr 1
  funext a
  cases a <;> try rfl
  rename_i h
  cases h <;> simp only [pairAtomK, pairHintK, pairHintL, pairAtomOk, compHint, Bool.not_true, Bool.false_or, bufOk,
    bufOkL, any_alloc, any_heap] <;> rfl

/-- **`pairChk` from its kernel form.** -/
theorem pairChk_of_K {extra : List (ℕ × ℕ)} {locs : List ℕ} {n : ℕ} {body : List Stmt}
    (h : pairChkK extra (locs.getD · 0) n body = true) : pairChk extra locs n body = true := by
  rwa [pairChk, pairChkAt_eq_K]

theorem blockAll_cons (p : Atom → Bool) (s : Stmt) (ss : List Stmt) :
    blockAll p (s :: ss) = (blockAll p [s] && blockAll p ss) := by
  show (_ && _) = ((_ && true) && _)
  rw [Bool.and_true]
  rfl

section

variable (p q : Atom → Bool)

mutual
private theorem blockAll1_and : ∀ s : Stmt,
    blockAll (fun a ↦ p a && q a) [s] = (blockAll p [s] && blockAll q [s])
  | .atom a => by
    show ((p a && q a) && true) = ((p a && true) && (q a && true))
    simp only [Bool.and_true]
  | .ite _ z n => by
    show ((blockAll (fun a ↦ p a && q a) z && blockAll (fun a ↦ p a && q a) n) && true) =
      (((blockAll p z && blockAll p n) && true) && ((blockAll q z && blockAll q n) && true))
    rw [blockAll_and z, blockAll_and n]
    cases blockAll p z <;> cases blockAll p n <;> cases blockAll q z <;> cases blockAll q n <;> rfl
  | .match_ _ arms => by
    show (armsAll (fun a ↦ p a && q a) arms && true) = ((armsAll p arms && true) && (armsAll q arms && true))
    rw [armsAll_and arms]
    simp only [Bool.and_true]
  | .call .. | .callIf .. | .dispatch .. | .ret _ => rfl

/-- **One walk for two atom checks.** -/
theorem blockAll_and : ∀ ss : List Stmt,
    blockAll (fun a ↦ p a && q a) ss = (blockAll p ss && blockAll q ss)
  | [] => rfl
  | s :: ss => by
    rw [blockAll_cons, blockAll_cons p, blockAll_cons q, blockAll1_and s, blockAll_and ss]
    cases blockAll p [s] <;> cases blockAll p ss <;> cases blockAll q [s] <;> cases blockAll q ss <;> rfl

theorem armsAll_and : ∀ as : List (List Stmt),
    armsAll (fun a ↦ p a && q a) as = (armsAll p as && armsAll q as)
  | [] => rfl
  | b :: as => by
    show (blockAll (fun a ↦ p a && q a) b && armsAll (fun a ↦ p a && q a) as) =
      ((blockAll p b && armsAll p as) && (blockAll q b && armsAll q as))
    rw [blockAll_and b, armsAll_and as]
    cases blockAll p b <;> cases armsAll p as <;> cases blockAll q b <;> cases armsAll q as <;> rfl
end

end

theorem blockS_cons (pa : Atom → Bool) (pc : V → Bool) (pm : V → ℕ → Bool) (s : Stmt) (ss : List Stmt) :
    blockS pa pc pm (s :: ss) = (blockS pa pc pm [s] && blockS pa pc pm ss) := by
  show (_ && _) = ((_ && true) && _)
  rw [Bool.and_true]
  rfl

section

variable {pa pa' : Atom → Bool} {pc pc' : V → Bool} {pm pm' : V → ℕ → Bool}

mutual
private theorem blockS1_imp (ha : ∀ a, pa a = true → pa' a = true) (hc : ∀ c, pc c = true → pc' c = true)
    (hm : ∀ x k, pm x k = true → pm' x k = true) :
    ∀ s : Stmt, blockS pa pc pm [s] = true → blockS pa' pc' pm' [s] = true
  | .atom a, h => by
    replace h : (pa a && true) = true := h
    show (pa' a && true) = true
    simp only [Bool.and_true] at h ⊢
    exact ha a h
  | .ite c z n, h => by
    replace h : ((pc c && blockS pa pc pm z && blockS pa pc pm n) && true) = true := h
    show ((pc' c && blockS pa' pc' pm' z && blockS pa' pc' pm' n) && true) = true
    simp only [Bool.and_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨hc c h.1.1, blockS_imp ha hc hm z h.1.2⟩, blockS_imp ha hc hm n h.2⟩
  | .match_ x arms, h => by
    replace h : ((pm x arms.length && armsS pa pc pm arms) && true) = true := h
    show ((pm' x arms.length && armsS pa' pc' pm' arms) && true) = true
    simp only [Bool.and_true, Bool.and_eq_true] at h ⊢
    exact ⟨hm x _ h.1, armsS_imp ha hc hm arms h.2⟩
  | .callIf c _ _, h => by
    replace h : (pc c && true) = true := h
    show (pc' c && true) = true
    simp only [Bool.and_true] at h ⊢
    exact hc c h
  | .call .., _ | .dispatch .., _ | .ret _, _ => rfl

/-- **A walk's checks imply weaker ones.** -/
theorem blockS_imp (ha : ∀ a, pa a = true → pa' a = true) (hc : ∀ c, pc c = true → pc' c = true)
    (hm : ∀ x k, pm x k = true → pm' x k = true) :
    ∀ ss : List Stmt, blockS pa pc pm ss = true → blockS pa' pc' pm' ss = true
  | [], _ => rfl
  | s :: ss, h => by
    rw [blockS_cons, Bool.and_eq_true] at h ⊢
    exact ⟨blockS1_imp ha hc hm s h.1, blockS_imp ha hc hm ss h.2⟩

theorem armsS_imp (ha : ∀ a, pa a = true → pa' a = true) (hc : ∀ c, pc c = true → pc' c = true)
    (hm : ∀ x k, pm x k = true → pm' x k = true) :
    ∀ as : List (List Stmt), armsS pa pc pm as = true → armsS pa' pc' pm' as = true
  | [], _ => rfl
  | b :: as, h => by
    replace h : (blockS pa pc pm b && armsS pa pc pm as) = true := h
    show (blockS pa' pc' pm' b && armsS pa' pc' pm' as) = true
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨blockS_imp ha hc hm b h.1, armsS_imp ha hc hm as h.2⟩
end

end

section

variable (p : Atom → Bool)

mutual
private theorem blockS1_all : ∀ s : Stmt, blockS p (fun _ ↦ true) (fun _ _ ↦ true) [s] = blockAll p [s]
  | .atom _ => rfl
  | .ite _ z n => by
    show ((true && blockS p (fun _ ↦ true) (fun _ _ ↦ true) z && blockS p (fun _ ↦ true) (fun _ _ ↦ true) n) && true) =
      ((blockAll p z && blockAll p n) && true)
    rw [blockS_all z, blockS_all n]
    rfl
  | .match_ _ arms => by
    show ((true && armsS p (fun _ ↦ true) (fun _ _ ↦ true) arms) && true) = (armsAll p arms && true)
    rw [armsS_all arms]
    rfl
  | .call .. | .callIf .. | .dispatch .. | .ret _ => rfl

/-- `blockS` with only its atom check is `blockAll`. -/
theorem blockS_all : ∀ ss : List Stmt, blockS p (fun _ ↦ true) (fun _ _ ↦ true) ss = blockAll p ss
  | [] => rfl
  | s :: ss => by rw [blockS_cons, blockAll_cons, blockS1_all s, blockS_all ss]

theorem armsS_all : ∀ as : List (List Stmt), armsS p (fun _ ↦ true) (fun _ _ ↦ true) as = armsAll p as
  | [] => rfl
  | b :: as => by
    show (blockS p (fun _ ↦ true) (fun _ _ ↦ true) b && armsS p (fun _ ↦ true) (fun _ _ ↦ true) as) =
      (blockAll p b && armsAll p as)
    rw [blockS_all b, armsS_all as]
end

end

end

end LeanVM.Guest.Bridge
