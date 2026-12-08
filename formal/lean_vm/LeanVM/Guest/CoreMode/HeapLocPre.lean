/-
  LeanVM.Guest.CoreMode.HeapLocPre

  The lean heap check's checks of a body as a whole (`preBody`, `splitOk`) by recursors, over a body given by its
  chunks.
-/

module

public import LeanVM.Guest.CoreMode.HeapLoc

/-!
# Whole-body checks by recursors

`preBody` and `splitOk` read a function's whole body: its top-level atoms (`topAtoms`), every value it names
(`noGhost`), its loads at each arm of the selector (`readsArms`). Written by structural recursion over `f.body`, the
kernel walks them through each definition's `brecOn`: most of their cost. Here the same checks by the recursors
(`Stmt.rec`, `List.rec`), over a body `B` equal to `f.body` (its chunks joined by `Core.flatR`), a split's arm as
`selD` (`selL` by a difference list). `preBodyF_eq` and `splitOkF_eq` state them equal to the originals.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (Trie)

@[expose] public noncomputable section

/-! ## A body at an arm of the selector -/

/-- `selIs` by numbers. -/
def selIsF (x : ℕ) (v : V) : Bool := Nat.beq v.idx x && Nat.beq v.tag 0 && v.path.isEmpty

theorem nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · exact (decide_eq_false (Nat.ne_of_beq_eq_false h)).symm
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm

theorem selIsF_eq (x : ℕ) (v : V) : selIsF x v = selIs x v := by
  obtain ⟨p, t, i⟩ := v
  simp only [selIsF, selIs, nbeq, V.n, V.mk.injEq]
  cases p <;> simp [and_comm]

/-- A statement at arm `r` of the selector `V.n x` (`selS`), prepended to `t`. -/
def selDS (x r : ℕ) (s : Stmt) : List Stmt → List Stmt :=
  Stmt.rec (motive_1 := fun _ ↦ List Stmt → List Stmt) (motive_2 := fun _ ↦ List Stmt → List Stmt)
    (motive_3 := fun _ ↦ List (List Stmt))
    (fun a t ↦ .atom a :: t) (fun c _ _ rz rn t ↦ .ite c (rz []) (rn []) :: t)
    (fun y _ ra t ↦ bif selIsF x y && Nat.blt r ra.length then appR (ra.getD r []) t else .match_ y ra :: t)
    (fun f args rets t ↦ .call f args rets :: t) (fun c f args t ↦ .callIf c f args :: t)
    (fun y fs args rets t ↦ bif selIsF x y && Nat.blt r fs.length then .call (fs.getD r 0) args rets :: t
      else .dispatch y fs args rets :: t)
    (fun vs t ↦ .ret vs :: t) id (fun _ _ a b t ↦ a (b t)) [] (fun _ _ a b ↦ a [] :: b) s

/-- A block at arm `r` (`selL`), prepended to `t`. -/
def selDL (x r : ℕ) (ss : List Stmt) : List Stmt → List Stmt :=
  Stmt.rec_1 (motive_1 := fun _ ↦ List Stmt → List Stmt) (motive_2 := fun _ ↦ List Stmt → List Stmt)
    (motive_3 := fun _ ↦ List (List Stmt))
    (fun a t ↦ .atom a :: t) (fun c _ _ rz rn t ↦ .ite c (rz []) (rn []) :: t)
    (fun y _ ra t ↦ bif selIsF x y && Nat.blt r ra.length then appR (ra.getD r []) t else .match_ y ra :: t)
    (fun f args rets t ↦ .call f args rets :: t) (fun c f args t ↦ .callIf c f args :: t)
    (fun y fs args rets t ↦ bif selIsF x y && Nat.blt r fs.length then .call (fs.getD r 0) args rets :: t
      else .dispatch y fs args rets :: t)
    (fun vs t ↦ .ret vs :: t) id (fun _ _ a b t ↦ a (b t)) [] (fun _ _ a b ↦ a [] :: b) ss

/-- Arms at arm `r` (`selA`). -/
def selDA (x r : ℕ) (as : List (List Stmt)) : List (List Stmt) :=
  Stmt.rec_2 (motive_1 := fun _ ↦ List Stmt → List Stmt) (motive_2 := fun _ ↦ List Stmt → List Stmt)
    (motive_3 := fun _ ↦ List (List Stmt))
    (fun a t ↦ .atom a :: t) (fun c _ _ rz rn t ↦ .ite c (rz []) (rn []) :: t)
    (fun y _ ra t ↦ bif selIsF x y && Nat.blt r ra.length then appR (ra.getD r []) t else .match_ y ra :: t)
    (fun f args rets t ↦ .call f args rets :: t) (fun c f args t ↦ .callIf c f args :: t)
    (fun y fs args rets t ↦ bif selIsF x y && Nat.blt r fs.length then .call (fs.getD r 0) args rets :: t
      else .dispatch y fs args rets :: t)
    (fun vs t ↦ .ret vs :: t) id (fun _ _ a b t ↦ a (b t)) [] (fun _ _ a b ↦ a [] :: b) as

theorem selDL_eq (x r : ℕ) (ss : List Stmt) : ∀ t, selDL x r ss t = selL x r ss ++ t :=
  Stmt.rec_1 (motive_1 := fun s ↦ ∀ t, selDS x r s t = selS x r s ++ t)
    (motive_2 := fun ss ↦ ∀ t, selDL x r ss t = selL x r ss ++ t)
    (motive_3 := fun as ↦ selDA x r as = selA x r as)
    (fun _ _ ↦ rfl)
    (fun c z n hz hn t ↦ by
      show Stmt.ite c (selDL x r z []) (selDL x r n []) :: t = [Stmt.ite c (selL x r z) (selL x r n)] ++ t
      rw [hz, hn, List.append_nil, List.append_nil]; rfl)
    (fun y arms ha t ↦ by
      show (bif selIsF x y && Nat.blt r (selDA x r arms).length then appR ((selDA x r arms).getD r []) t
        else .match_ y (selDA x r arms) :: t) =
        (bif selIs x y && Nat.blt r (selA x r arms).length then (selA x r arms).getD r []
          else [.match_ y (selA x r arms)]) ++ t
      rw [ha, selIsF_eq, appR_eq]; cases (selIs x y && Nat.blt r (selA x r arms).length) <;> rfl)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun y fs args rets t ↦ by
      show (bif selIsF x y && Nat.blt r fs.length then Stmt.call (fs.getD r 0) args rets :: t
        else .dispatch y fs args rets :: t) =
        (bif selIs x y && Nat.blt r fs.length then [Stmt.call (fs.getD r 0) args rets]
          else [.dispatch y fs args rets]) ++ t
      rw [selIsF_eq]; cases (selIs x y && Nat.blt r fs.length) <;> rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun s ss hs hss t ↦ by
      show selDS x r s (selDL x r ss t) = (selS x r s ++ selL x r ss) ++ t
      rw [hss, hs, List.append_assoc])
    rfl
    (fun a as ha has ↦ by
      show selDL x r a [] :: selDA x r as = selL x r a :: selA x r as
      rw [ha, has, List.append_nil])
    ss

/-- **A block at arm `r` of the selector `V.n x`** (`selL`), by a difference list. -/
def selD (x r : ℕ) (ss : List Stmt) : List Stmt := selDL x r ss []

theorem selD_eq (x r : ℕ) (ss : List Stmt) : selD x r ss = selL x r ss := by
  rw [selD, selDL_eq, List.append_nil]

theorem selD_body {x r : ℕ} {B : List Stmt} {f : Fn} (h : B = f.body) : selD x r B = (selF x r f).body := by
  rw [selD_eq, h]; rfl

/-! ## Top-level atoms -/

/-- A statement has no `ret` (`Memory.Stmt.noRet`), by the recursor. -/
def noRetS (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => false)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) s

/-- A block's (`noRetS`). -/
def noRetL (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => false)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) ss

/-- Arms' (`noRetS`). -/
def noRetA (as : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => false)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) as

theorem noRetS_eq (s : Stmt) : noRetS s = Memory.Stmt.noRet s :=
  Stmt.rec (motive_1 := fun s ↦ noRetS s = Memory.Stmt.noRet s) (motive_2 := fun ss ↦ noRetL ss = Memory.Stmt.noRetListS ss)
    (motive_3 := fun as ↦ noRetA as = Memory.Stmt.noRetArms as)
    (fun _ ↦ by simp [noRetS, Memory.Stmt.noRet])
    (fun _ z n hz hn ↦ by
      show (noRetL z && noRetL n) = _; rw [hz, hn]; simp [Memory.Stmt.noRet])
    (fun _ arms ha ↦ by show noRetA arms = _; rw [ha]; simp [Memory.Stmt.noRet])
    (fun _ _ _ ↦ by simp [noRetS, Memory.Stmt.noRet]) (fun _ _ _ ↦ by simp [noRetS, Memory.Stmt.noRet])
    (fun _ _ _ _ ↦ by simp [noRetS, Memory.Stmt.noRet]) (fun _ ↦ by simp [noRetS, Memory.Stmt.noRet])
    (by simp [noRetL, Memory.Stmt.noRetListS])
    (fun s ss hs hss ↦ by show (noRetS s && noRetL ss) = _; rw [hs, hss]; simp [Memory.Stmt.noRetListS])
    (by simp [noRetA, Memory.Stmt.noRetArms])
    (fun a as ha has ↦ by show (noRetL a && noRetA as) = _; rw [ha, has]; simp [Memory.Stmt.noRetArms])
    s

/-- `a :: r` for an atom `a`, else `r`. -/
def atomCons (s : Stmt) (r : List Atom) : List Atom :=
  Stmt.rec (motive_1 := fun _ => List Atom → List Atom) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun a r => a :: r) (fun _ _ _ _ _ r => r) (fun _ _ _ r => r) (fun _ _ _ r => r) (fun _ _ _ r => r)
    (fun _ _ _ _ r => r) (fun _ r => r) true (fun _ _ _ _ => true) true (fun _ _ _ _ => true) s r

/-- **The top-level atoms before a block's first `ret`** (`topAtoms`), by the recursors. -/
def topAtomsR (ss : List Stmt) : List Atom :=
  List.rec (motive := fun _ => List Atom) [] (fun s _ r => cond (noRetS s) (atomCons s r) []) ss

theorem topAtomsR_eq (ss : List Stmt) : topAtomsR ss = topAtoms ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    show cond (noRetS s) (atomCons s (topAtomsR ss)) [] = _
    rw [ih, noRetS_eq]
    cases s <;> simp only [topAtoms] <;> rfl

/-! ## The values a body names -/

/-- Every value of `l` below `DB`, by the recursor. -/
def allV (l : List V) : Bool := List.rec (motive := fun _ => Bool) true (fun v _ r => Nat.blt v.idx DB && r) l

theorem allV_eq (l : List V) : allV l = l.all fun v ↦ Nat.blt v.idx DB := by
  induction l with
  | nil => rfl
  | cons v l ih => show (Nat.blt v.idx DB && allV l) = _; rw [ih, List.all_cons]

/-- `v` below `DB`. -/
def okV (v : V) : Bool := Nat.blt v.idx DB

/-- A hint destination's values below `DB` (`destUses`), by the recursor. -/
def ngDest (d : Dest) : Bool := Dest.rec (motive := fun _ => Bool) (fun cells => allV cells) (fun p _ _ => okV p) d

/-- A hint's values below `DB` (`hintUses`), by the recursor. -/
def ngHint (h : Hint) : Bool :=
  Hint.rec (motive := fun _ => Bool) (fun _ d => ngDest d) (fun v _ _ d => okV v && ngDest d)
    (fun v _ d => okV v && ngDest d)
    (fun v _ _ _ _ sc d => okV v && (Option.rec (motive := fun _ => Bool) true okV sc && ngDest d))
    (fun v _ _ _ d => okV v && ngDest d) (fun v ds => okV v && allV ds) (fun b _ _ dst => okV dst && ngDest b)
    (fun x dst => okV x && okV dst) (fun dst _ => okV dst) (fun dst s => okV dst && okV s) h

/-- An atom's values below `DB` (`atomUses`), by the recursor. -/
def ngAtom (a : Atom) : Bool :=
  Atom.rec (motive := fun _ => Bool) (fun d _ => okV d) (fun d a b => okV d && (okV a && okV b))
    (fun d a b => okV d && (okV a && okV b)) (fun d s => okV d && okV s) (fun d p _ => okV d && okV p)
    (fun a b => okV a && okV b) (fun x i p => okV x && (okV i && okV p)) (fun x y _ _ k => okV x && (okV y && okV k))
    (fun a b => okV a && okV b) (fun ins outs _ _ => allV ins && allV outs)
    (fun ins outs _ => allV ins && allV outs) (fun p run => okV p && allV run)
    ngHint (fun _ p => okV p) a

/-- An atom's temporaries below `DB` (`atomTmps`), by the recursor. -/
def ngAtomT (a : Atom) : Bool :=
  Atom.rec (motive := fun _ => Bool) (fun _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ => true)
    (fun _ _ _ => true) (fun _ _ => true) (fun _ _ _ => true) (fun _ _ t1 t2 _ => okV t1 && okV t2) (fun _ _ => true)
    (fun _ _ _ _ => true) (fun _ _ _ => true) (fun _ _ => true) (fun _ => true) (fun t _ => okV t) a

theorem allV_append (a b : List V) : allV (a ++ b) = (allV a && allV b) := by
  rw [allV_eq, allV_eq, allV_eq, List.all_append]

theorem ngDest_eq (d : Dest) : ngDest d = allV (destUses d) := by
  cases d <;> simp [ngDest, destUses, allV, okV]

theorem ngHint_eq (h : Hint) : ngHint h = allV (hintUses h) := by
  cases h with
  | digitsExp v _ _ _ _ sc d =>
    show (okV v && (Option.rec (motive := fun _ => Bool) true okV sc && ngDest d)) = _
    rw [ngDest_eq]; cases sc <;> simp [hintUses, allV, okV]
  | _ => simp [ngHint, hintUses, ngDest_eq, allV, okV]

theorem ngAtom_eq (a : Atom) : ngAtom a = allV (atomUses a) := by
  cases a with
  | keccak ins outs _ _ => show (allV ins && allV outs) = _; rw [← allV_append]; rfl
  | keccakMode ins outs _ => show (allV ins && allV outs) = _; rw [← allV_append]; rfl
  | hint h => exact ngHint_eq h
  | _ => simp [ngAtom, atomUses, allV, okV]

theorem ngAtomT_eq (a : Atom) : ngAtomT a = allV (atomTmps a) := by
  cases a <;> simp [ngAtomT, atomTmps, allV, okV]

/-- `Stmt.uses` of a statement below `DB`. -/
def ngUS (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    ngAtom (fun c _ _ rz rn => Nat.blt c.idx DB && (rz && rn))
    (fun x _ ra => Nat.blt x.idx DB && ra) (fun _ args rets => allV args && allV rets)
    (fun c _ args => Nat.blt c.idx DB && allV args)
    (fun x _ args rets => Nat.blt x.idx DB && (allV args && allV rets)) (fun vs => allV vs)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) s

/-- A block's (`ngUS`). -/
def ngUL (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    ngAtom (fun c _ _ rz rn => Nat.blt c.idx DB && (rz && rn))
    (fun x _ ra => Nat.blt x.idx DB && ra) (fun _ args rets => allV args && allV rets)
    (fun c _ args => Nat.blt c.idx DB && allV args)
    (fun x _ args rets => Nat.blt x.idx DB && (allV args && allV rets)) (fun vs => allV vs)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) ss

/-- Arms' (`ngUS`). -/
def ngUA (as : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    ngAtom (fun c _ _ rz rn => Nat.blt c.idx DB && (rz && rn))
    (fun x _ ra => Nat.blt x.idx DB && ra) (fun _ args rets => allV args && allV rets)
    (fun c _ args => Nat.blt c.idx DB && allV args)
    (fun x _ args rets => Nat.blt x.idx DB && (allV args && allV rets)) (fun vs => allV vs)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) as

theorem ngUL_eq (ss : List Stmt) : ngUL ss = (Stmt.usesList ss).all fun v ↦ Nat.blt v.idx DB :=
  Stmt.rec_1 (motive_1 := fun s ↦ ngUS s = (Stmt.uses s).all fun v ↦ Nat.blt v.idx DB)
    (motive_2 := fun ss ↦ ngUL ss = (Stmt.usesList ss).all fun v ↦ Nat.blt v.idx DB)
    (motive_3 := fun as ↦ ngUA as = (Stmt.usesArms as).all fun v ↦ Nat.blt v.idx DB)
    (fun a ↦ by show ngAtom a = _; rw [ngAtom_eq, allV_eq]; rfl)
    (fun c z n hz hn ↦ by
      show (Nat.blt c.idx DB && (ngUL z && ngUL n)) = _; rw [hz, hn]; simp [Stmt.uses, List.all_append])
    (fun x arms ha ↦ by show (Nat.blt x.idx DB && ngUA arms) = _; rw [ha]; simp [Stmt.uses])
    (fun _ args rets ↦ by show (allV args && allV rets) = _; rw [allV_eq, allV_eq]; simp [Stmt.uses, List.all_append])
    (fun c _ args ↦ by show (Nat.blt c.idx DB && allV args) = _; rw [allV_eq]; simp [Stmt.uses])
    (fun x _ args rets ↦ by
      show (Nat.blt x.idx DB && (allV args && allV rets)) = _; rw [allV_eq, allV_eq]
      simp [Stmt.uses, List.all_append])
    (fun vs ↦ by show allV vs = _; rw [allV_eq]; simp [Stmt.uses])
    (by simp [ngUL, Stmt.usesList])
    (fun s ss hs hss ↦ by show (ngUS s && ngUL ss) = _; rw [hs, hss]; simp [Stmt.usesList, List.all_append])
    (by simp [ngUA, Stmt.usesArms])
    (fun a as ha has ↦ by show (ngUL a && ngUA as) = _; rw [ha, has]; simp [Stmt.usesArms, List.all_append])
    ss

/-- `Stmt.tmps` of a block below `DB`. -/
def ngTL (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    ngAtomT (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => true)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) ss

/-- A statement's (`ngTL`). -/
def ngTS (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    ngAtomT (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => true)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) s

/-- Arms' (`ngTL`). -/
def ngTA (as : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    ngAtomT (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => true)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) as

theorem ngTL_eq (ss : List Stmt) : ngTL ss = (Stmt.tmpsList ss).all fun v ↦ Nat.blt v.idx DB :=
  Stmt.rec_1 (motive_1 := fun s ↦ ngTS s = (Stmt.tmps s).all fun v ↦ Nat.blt v.idx DB)
    (motive_2 := fun ss ↦ ngTL ss = (Stmt.tmpsList ss).all fun v ↦ Nat.blt v.idx DB)
    (motive_3 := fun as ↦ ngTA as = (Stmt.tmpsArms as).all fun v ↦ Nat.blt v.idx DB)
    (fun a ↦ by show ngAtomT a = _; rw [ngAtomT_eq, allV_eq]; rfl)
    (fun _ z n hz hn ↦ by show (ngTL z && ngTL n) = _; rw [hz, hn]; simp [Stmt.tmps, List.all_append])
    (fun _ arms ha ↦ by show ngTA arms = _; rw [ha]; simp [Stmt.tmps])
    (fun _ _ _ ↦ by simp [ngTS, Stmt.tmps]) (fun _ _ _ ↦ by simp [ngTS, Stmt.tmps])
    (fun _ _ _ _ ↦ by simp [ngTS, Stmt.tmps]) (fun _ ↦ by simp [ngTS, Stmt.tmps])
    (by simp [ngTL, Stmt.tmpsList])
    (fun s ss hs hss ↦ by show (ngTS s && ngTL ss) = _; rw [hs, hss]; simp [Stmt.tmpsList, List.all_append])
    (by simp [ngTA, Stmt.tmpsArms])
    (fun a as ha has ↦ by show (ngTL a && ngTA as) = _; rw [ha, has]; simp [Stmt.tmpsArms, List.all_append])
    ss

/-- **`noGhost`** of a function whose body is `B`, by the recursors. -/
def noGhostF (f : Fn) (B : List Stmt) : Bool := (ngUL B && ngTL B) && allV f.params

theorem noGhostF_eq {f : Fn} {B : List Stmt} (h : B = f.body) : noGhostF f B = noGhost f := by
  subst h; rw [noGhostF, noGhost, ngUL_eq, ngTL_eq, allV_eq, List.all_append, List.all_append]

/-! ## The loads of a body -/

/-- Every atom of a block (nested ones too) passes `P`, by the recursor. -/
def atomsAllL (P : Atom → Bool) (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    P (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => true)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) ss

/-- A statement's (`atomsAllL`). -/
def atomsAllS (P : Atom → Bool) (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    P (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => true)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) s

/-- Arms' (`atomsAllL`). -/
def atomsAllA (P : Atom → Bool) (as : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    P (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => true)
    true (fun _ _ a b => a && b) true (fun _ _ a b => a && b) as

theorem atomsAllL_eq {P : Atom → Bool} {c : Stmt → Bool} (hA : ∀ a, P a = c (.atom a))
    (hN : ∀ s, (∀ a, s ≠ .atom a) → c s = true) (ss : List Stmt) :
    atomsAllL P ss = (Bridge.stmtsOf ss).all c :=
  Stmt.rec_1 (motive_1 := fun s ↦ atomsAllS P s = (c s && (Bridge.stmtsSub s).all c))
    (motive_2 := fun ss ↦ atomsAllL P ss = (Bridge.stmtsOf ss).all c)
    (motive_3 := fun as ↦ atomsAllA P as = (Bridge.stmtsArms as).all c)
    (fun a ↦ by show P a = _; rw [hA]; simp [Bridge.stmtsSub])
    (fun x z n hz hn ↦ by
      show (atomsAllL P z && atomsAllL P n) = _
      rw [hz, hn, hN _ (fun _ h ↦ Stmt.noConfusion h)]; simp [Bridge.stmtsSub, List.all_append])
    (fun x arms ha ↦ by
      show atomsAllA P arms = _; rw [ha, hN _ (fun _ h ↦ Stmt.noConfusion h)]; simp [Bridge.stmtsSub])
    (fun _ _ _ ↦ by show true = _; rw [hN _ (fun _ h ↦ Stmt.noConfusion h)]; simp [Bridge.stmtsSub])
    (fun _ _ _ ↦ by show true = _; rw [hN _ (fun _ h ↦ Stmt.noConfusion h)]; simp [Bridge.stmtsSub])
    (fun _ _ _ _ ↦ by show true = _; rw [hN _ (fun _ h ↦ Stmt.noConfusion h)]; simp [Bridge.stmtsSub])
    (fun _ ↦ by show true = _; rw [hN _ (fun _ h ↦ Stmt.noConfusion h)]; simp [Bridge.stmtsSub])
    (by simp [atomsAllL, Bridge.stmtsOf])
    (fun s ss hs hss ↦ by
      show (atomsAllS P s && atomsAllL P ss) = _; rw [hs, hss]; simp [Bridge.stmtsOf, List.all_append, Bool.and_assoc])
    (by simp [atomsAllA, Bridge.stmtsArms])
    (fun a as ha has ↦ by
      show (atomsAllL P a && atomsAllA P as) = _; rw [ha, has]; simp [Bridge.stmtsArms, List.all_append])
    ss

/-- A load's read in `R` is one in `Ra` (`readsIn`'s test), by the recursor. -/
def ldChk (R Ra : Trie (List (ℕ × ℕ × Wit))) (a : Atom) : Bool :=
  Atom.rec (motive := fun _ => Bool) (fun _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ => true)
    (fun d p off => !(readWitT R d p off).isSome || (readWitT Ra d p off).isSome) (fun _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ _ _ => true) (fun _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ => true) (fun _ _ => true)
    (fun _ => true) (fun _ _ => true) a

theorem readsIn_eq (R Ra : Trie (List (ℕ × ℕ × Wit))) (ss : List Stmt) :
    atomsAllL (ldChk R Ra) ss = readsIn R Ra ss := by
  unfold readsIn
  refine atomsAllL_eq (fun a ↦ ?_) (fun s hs ↦ ?_) ss
  · cases a <;> rfl
  · cases s with
    | atom a => exact absurd rfl (hs a)
    | _ => rfl

/-- `readsArms` over the body `B`, each arm by `selD`. -/
def readsArmsF (R : Trie (List (ℕ × ℕ × Wit))) (B : List Stmt) (H : HCert) : ℕ → List HArm → Bool
  | _, [] => true
  | r, a :: as => (H.arm a).readT.seq (fun Ra ↦ atomsAllL (ldChk R Ra) (selD H.sel r B)) &&
      readsArmsF R B H (r + 1) as

theorem readsArmsF_eq {R : Trie (List (ℕ × ℕ × Wit))} {f : Fn} {B : List Stmt} (h : B = f.body) (H : HCert) :
    ∀ (r : ℕ) (as : List HArm), readsArmsF R B H r as = readsArms R f H r as
  | _, [] => rfl
  | r, a :: as => by
    rw [readsArmsF, readsArms, readsArmsF_eq h H (r + 1) as, selD_eq, h]
    congr 1; congr 1; funext Ra; exact readsIn_eq R Ra _

/-! ## The checks -/


/-- **`splitOk`** of a function whose body is `B`, by the recursors. -/
def splitOkF (f : Fn) (H : HCert) (B : List Stmt) : Bool :=
  paramsN f.params 0 && noGhostF f B && dersOk H.ders && H.sig.term.isEmpty && Nat.blt 0 H.arms.length &&
    Nat.blt H.arms.length capE && armLeL H.sel H.arms.length B && H.readT.seq fun R ↦ readsArmsF R B H 0 H.arms

theorem splitOkF_eq {f : Fn} {H : HCert} {B : List Stmt} (h : B = f.body) : splitOkF f H B = splitOk f H := by
  rw [splitOkF, splitOk, noGhostF_eq h, h]
  congr 1; congr 1; funext R; exact readsArmsF_eq rfl H 0 H.arms

/-- No frame run cell at return holds whatever the atoms (`faOk` lists the body's runs first). -/
theorem faOk_or (as : List Atom) (D : Trie Unit) (l : List (ℕ × ℕ)) : (l.isEmpty || faOk as D l) = faOk as D l := by
  cases l
  · rw [faOk, Exec.listSeq_eq]; rfl
  · rfl

/-- **`preBody`** of a function whose body is `B`, its top-level atoms by the recursors, none read when no frame run
cell is guaranteed at return. -/
def preBodyF (T : Tabs) (f : Fn) (H : HCert) (n : ℕ) (B : List Stmt) : Bool :=
  paramsN f.params 0 && (H.fas.isEmpty || faOk (topAtomsR B) (dstKeys (topAtomsR B)) H.fas) && H.arms.isEmpty &&
    H.sig.term.isEmpty && entryOk T n f.params.length H

theorem preBodyF_eq {T : Tabs} {f : Fn} {H : HCert} {n : ℕ} {B : List Stmt} (h : B = f.body) :
    preBodyF T f H n B = preBody T f H n := by
  rw [preBodyF, faOk_or, preBody, topAtomsR_eq, h]

/-- Arm `r` of a split, its body `Bd` (`selD`): its reads in `R` read in its certificate (`readsArmsF`'s test), and its
`preBodyF` against its tables `T` to its end `n`. -/
def armPre (R : Trie (List (ℕ × ℕ × Wit))) (f : Fn) (H : HCert) (T : Tabs) (n r : ℕ) (a : HArm) (Bd : List Stmt) :
    Bool :=
  (H.arm a).readT.seq (fun Ra ↦ atomsAllL (ldChk R Ra) Bd) && preBodyF T (selF H.sel r f) (H.arm a) n Bd

/-- Each arm from `r` (`armPre`), with its tables and end from `Ts`, its body computed once for both of its checks. -/
def armsPre (R : Trie (List (ℕ × ℕ × Wit))) (f : Fn) (H : HCert) (B : List Stmt) :
    List (Tabs × ℕ) → ℕ → List HArm → Bool
  | [], _, [] => true
  | (T, n) :: Ts, r, a :: as => armPre R f H T n r a (selD H.sel r B) && armsPre R f H B Ts (r + 1) as
  | _, _, _ => false

/-- **A split's shared checks and each arm's `preBody`** in one pass over the arms (`splitOkF`, `preBodyF`): each arm's
body is built once (`selD`) for its reads and its `preBody`. -/
def splitPreF (f : Fn) (H : HCert) (B : List Stmt) (Ts : List (Tabs × ℕ)) : Bool :=
  paramsN f.params 0 && noGhostF f B && dersOk H.ders && H.sig.term.isEmpty && Nat.blt 0 H.arms.length &&
    Nat.blt H.arms.length capE && armLeL H.sel H.arms.length B && H.readT.seq fun R ↦ armsPre R f H B Ts 0 H.arms

theorem readsArmsF_of_pre {R : Trie (List (ℕ × ℕ × Wit))} {f : Fn} {H : HCert} {B : List Stmt} :
    ∀ (Ts : List (Tabs × ℕ)) (r : ℕ) (as : List HArm), armsPre R f H B Ts r as = true → readsArmsF R B H r as = true
  | [], _, [], _ => rfl
  | (T, n) :: Ts, r, a :: as, h => by
    simp only [armsPre, armPre, Bool.and_eq_true] at h
    simp only [readsArmsF, Bool.and_eq_true]
    exact ⟨h.1.1, readsArmsF_of_pre Ts (r + 1) as h.2⟩
  | [], _, _ :: _, h => by simp [armsPre] at h
  | _ :: _, _, [], h => by simp [armsPre] at h

theorem armPre_of_pre {R : Trie (List (ℕ × ℕ × Wit))} {f : Fn} {H : HCert} {B : List Stmt} {T : Tabs} {n : ℕ} :
    ∀ (Ts : List (Tabs × ℕ)) (r : ℕ) (as : List HArm) (j : ℕ), armsPre R f H B Ts r as = true → j < as.length →
      Ts[j]? = some (T, n) → preBodyF T (selF H.sel (r + j) f) (H.arm as[j]!) n (selD H.sel (r + j) B) = true
  | (T', n') :: Ts, r, a :: as, 0, h, _, hT => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    simp only [armsPre, armPre, Bool.and_eq_true] at h
    simpa using h.1.2
  | _ :: Ts, r, _ :: as, j + 1, h, hj, hT => by
    simp only [armsPre, Bool.and_eq_true] at h
    have := armPre_of_pre Ts (r + 1) as j h.2 (by simpa using hj) (by simpa using hT)
    rwa [show r + 1 + j = r + (j + 1) by omega] at this
  | [], _, _, _, _, _, hT => by simp at hT
  | _ :: _, _, [], _, _, hj, _ => by simp at hj

/-- **A split's shared checks**, from the fused check. -/
theorem splitOkF_of_pre {f : Fn} {H : HCert} {B : List Stmt} {Ts : List (Tabs × ℕ)} (h : splitPreF f H B Ts = true) :
    splitOkF f H B = true := by
  simp only [splitPreF, splitOkF, Bool.and_eq_true, Trie.seq_eq] at h ⊢
  exact ⟨h.1, readsArmsF_of_pre Ts 0 H.arms h.2⟩

/-- **Arm `j`'s `preBody`**, from the fused check. -/
theorem preBodyF_of_pre {f : Fn} {H : HCert} {B : List Stmt} {Ts : List (Tabs × ℕ)} {T : Tabs} {n : ℕ} (j : ℕ)
    (h : splitPreF f H B Ts = true) (hj : Nat.blt j H.arms.length = true) (hT : Ts[j]? = some (T, n)) :
    preBodyF T (selF H.sel j f) (H.arm H.arms[j]!) n (selD H.sel j B) = true := by
  simp only [splitPreF, Bool.and_eq_true, Trie.seq_eq] at h
  have := armPre_of_pre Ts 0 H.arms j h.2 (by simpa using hj) hT
  rwa [Nat.zero_add] at this

/-- **`preLoop`** of a function whose body is `B`: the function with that body. -/
def preLoopF (T : Tabs) (f : Fn) (H : HCert) (n : ℕ) (B : List Stmt) : Bool := preLoop T ⟨f.id, f.params, B⟩ H n

theorem preLoopF_eq {T : Tabs} {f : Fn} {H : HCert} {n : ℕ} {B : List Stmt} (h : B = f.body) :
    preLoopF T f H n B = preLoop T f H n := by
  subst h; rfl

/-- **A loop helper with dispatches**: `okLoop` of the function with its top-level dispatches as matches
(`dispF`). -/
def okLoopD (T : Tabs) (pows : Exec.PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (n : ℕ) (ends I : List ℕ) :
    Bool :=
  okLoop T pows sigOf (dispF f) H n ends I

theorem dispF_body (f : Fn) : (dispF f).body = dispL f.body := rfl

/-- **`preLoop` with the loop's end given** as `e`, `endOfFn f` (`preLoop_of_E`): its tail by `Res.endOfFn_tail`, where
`preLoop` evaluates `loopTail` on the body. -/
def preLoopE (T : Tabs) (f : Fn) (H : HCert) (n : ℕ) (e : Option (Option ℕ)) : Bool :=
  paramsN f.params 0 && H.fas.isEmpty && H.dups.isEmpty && H.arms.isEmpty && H.sig.retM.isEmpty &&
    H.sig.postV.isEmpty && H.sig.retEq.isEmpty && H.sig.postQ.isEmpty && entryOk T n f.params.length H &&
    match lpOf f H with
    | some (_, ei) => match endOf ei with
      | some endc => e == some endc
      | none => false
    | none => false

theorem preLoop_of_E {T : Tabs} {f : Fn} {H : HCert} {n : ℕ} {e : Option (Option ℕ)} (he : Res.endOfFn f = e)
    (h : preLoopE T f H n e = true) : preLoop T f H n = true := by
  subst he
  unfold preLoopE at h
  unfold preLoop
  rcases hl : lpOf f H with _ | ⟨_, ei⟩
  · simp [hl] at h
  rcases hc : endOf ei with _ | endc
  · simp [hl, hc] at h
  simp only [hl, hc, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨h.1, by rw [Res.loopTailK_eq]; exact Res.endOfFn_tail h.2⟩

end

end LeanVM.Guest.CoreMode.HLoc
