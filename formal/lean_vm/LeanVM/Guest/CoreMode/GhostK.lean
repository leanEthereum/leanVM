/-
  LeanVM.Guest.CoreMode.GhostK

  A call's ghost words (`hpArgOk`) with the body's top-level atoms in buckets (`AtomBkt.lean`), for the kernel:
  `jumpCallOkK`, equal to `jumpCallOk` (`jumpCallOkK_eq`).
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.AtomBkt

/-!
# The ghost words over indexed atoms

`hpArgOk` names each callee's ghost word by `ghostW`, which follows a value's word through the body's top-level
atoms (`wordNf`, `defOf`) and the word a top-level `load` reads (`hpVal`), each step a scan of the body to its first
`ret`. The scans read the same atoms (`topAtomsR`): `GhIx` keeps them in buckets by the value an atom defines (`ixDef`)
and by the pointer it reads (`ixLd`), so a step reads one bucket (`defOfI_eq`, `hpValI_eq`), and `hpArgOkI` is
`hpArgOk` (`hpArgOkI_eq`). `jumpCallOkK` is `jumpCallOk` with it.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Check (getF)

@[expose] public section

/-- The body's top-level atoms before its first `ret`. -/
def topAtomsR : List Stmt → List Atom
  | [] => []
  | .ret _ :: _ => []
  | .atom a :: ss => a :: topAtomsR ss
  | _ :: ss => topAtomsR ss

/-- `defOf`'s test of an atom: a `const`, `copy` or `mul` defining value `n`. -/
def defSel (n : ℕ) : Atom → Option Atom
  | .const d c => bif (vnum d).any (Nat.beq · n) then some (.const d c) else none
  | .copy d s => bif (vnum d).any (Nat.beq · n) then some (.copy d s) else none
  | .mul d a b => bif (vnum d).any (Nat.beq · n) then some (.mul d a b) else none
  | _ => none

theorem defOf_eq (n : ℕ) : ∀ body : List Stmt, defOf body n = (topAtomsR body).findSome? (defSel n)
  | [] => rfl
  | .ret _ :: _ => rfl
  | .atom a :: ss => by
    rw [topAtomsR, List.findSome?_cons, ← defOf_eq n ss]
    cases a with
    | const d c => cases h : (vnum d).any (Nat.beq · n) <;> simp [defOf, defSel, h]
    | copy d c => cases h : (vnum d).any (Nat.beq · n) <;> simp [defOf, defSel, h]
    | mul d x y => cases h : (vnum d).any (Nat.beq · n) <;> simp [defOf, defSel, h]
    | _ => rfl
  | .ite .. :: ss | .match_ .. :: ss | .call .. :: ss | .callIf .. :: ss | .dispatch .. :: ss => by
    simp only [defOf, topAtomsR, defOf_eq n ss]

/-- `hpVal`'s test of an atom: a `load` through value `k` at cell `d`, the value it defines. -/
def hpSel (k d : ℕ) : Atom → Option ℕ
  | .load v p off => match vnum p, vnum v with
    | some k', some n => bif Nat.beq k' k && Nat.beq off d then some n else none
    | _, _ => none
  | _ => none

theorem hpVal_eq (k d : ℕ) : ∀ body : List Stmt, hpVal body k d = (topAtomsR body).findSome? (hpSel k d)
  | [] => rfl
  | .ret _ :: _ => rfl
  | .atom a :: ss => by
    rw [topAtomsR, List.findSome?_cons, ← hpVal_eq k d ss]
    cases a with
    | load v p off =>
      show (match vnum p, vnum v with
        | some k', some n => bif Nat.beq k' k && Nat.beq off d then some n else hpVal ss k d
        | _, _ => hpVal ss k d) = _
      simp only [hpSel]
      rcases vnum p with _ | k' <;> rcases vnum v with _ | n
      · rfl
      · rfl
      · rfl
      · dsimp only
        cases Nat.beq k' k && Nat.beq off d <;> rfl
    | _ => rfl
  | .ite .. :: ss | .match_ .. :: ss | .call .. :: ss | .callIf .. :: ss | .dispatch .. :: ss => by
    simp only [hpVal, topAtomsR, hpVal_eq k d ss]

/-- The value an atom defines, `defSel`'s key. -/
def ixDef : Atom → Option ℕ
  | .const d _ | .copy d _ | .mul d _ _ => some d.idx
  | _ => none

theorem vnum_idx {v : V} {n : ℕ} (h : vnum v = some n) : v.idx = n := by
  unfold vnum at h
  cases hc : (v.path.isEmpty && Nat.beq v.tag 0) <;> rw [hc] at h <;> cases h
  rfl

/-- **The body's top-level atoms by the value they define and the pointer they read.** -/
structure GhIx where
  as : List Atom
  df : Exec.Trie (List Atom)
  ld : Exec.Trie (List Atom)

/-- The index of a body. -/
noncomputable def GhIx.of (body : List Stmt) : GhIx :=
  ⟨topAtomsR body, keyT ixDef (topAtomsR body), keyT ixLd (topAtomsR body)⟩

/-- `defOf`, over the index. -/
noncomputable def defOfI (I : GhIx) (n : ℕ) : Option Atom := (bkt ixDef I.df I.as (V.n n)).findSome? (defSel n)

/-- `hpVal`, over the index. -/
noncomputable def hpValI (I : GhIx) (k d : ℕ) : Option ℕ := (bkt ixLd I.ld I.as (V.n k)).findSome? (hpSel k d)

theorem idx_of_any {d : V} {n : ℕ} (h : (vnum d).any (Nat.beq · n) = true) : d.idx = n := by
  cases hv : vnum d with
  | none => rw [hv] at h; cases h
  | some m => rw [hv] at h; exact (vnum_idx hv).trans (Nat.eq_of_beq_eq_true h)

theorem ixDef_of_defSel {n : ℕ} {a : Atom} (h : (defSel n a).isSome) : ixDef a = some n := by
  cases a with
  | const d c => cases hd : (vnum d).any (Nat.beq · n) <;> simp [defSel, hd] at h; simp [ixDef, idx_of_any hd]
  | copy d c => cases hd : (vnum d).any (Nat.beq · n) <;> simp [defSel, hd] at h; simp [ixDef, idx_of_any hd]
  | mul d x y => cases hd : (vnum d).any (Nat.beq · n) <;> simp [defSel, hd] at h; simp [ixDef, idx_of_any hd]
  | _ => simp [defSel] at h

theorem ixLd_of_hpSel {k d : ℕ} {a : Atom} (h : (hpSel k d a).isSome) : ixLd a = some k := by
  cases a with
  | load v p off =>
    simp only [hpSel] at h
    split at h
    · rename_i k' n hp _
      cases hb : (Nat.beq k' k && Nat.beq off d)
      · rw [hb] at h
        cases h
      · rw [Bool.and_eq_true] at hb
        simp [ixLd, vnum_idx hp, Nat.eq_of_beq_eq_true hb.1]
    · cases h
  | _ => simp [hpSel] at h

theorem defOfI_eq (body : List Stmt) (n : ℕ) : defOfI (GhIx.of body) n = defOf body n := by
  show (bkt ixDef (keyT ixDef (topAtomsR body)) (topAtomsR body) (V.n n)).findSome? (defSel n) = _
  rw [findSome?_bkt (key := ixDef) (f := defSel n) (v := V.n n) _ fun _ ha ↦ ixDef_of_defSel ha, defOf_eq]

theorem hpValI_eq (body : List Stmt) (k d : ℕ) : hpValI (GhIx.of body) k d = hpVal body k d := by
  show (bkt ixLd (keyT ixLd (topAtomsR body)) (topAtomsR body) (V.n k)).findSome? (hpSel k d) = _
  rw [findSome?_bkt (key := ixLd) (f := hpSel k d) (v := V.n k) _ fun _ ha ↦ ixLd_of_hpSel ha, hpVal_eq]

/-- `wordNf`, over the index. -/
noncomputable def wordNfI (pows : Exec.PowTree) (I : GhIx) : ℕ → ℕ → CCell
  | 0, n => ⟨[(n, 1)], 0⟩
  | k + 1, n => match defOfI I n with
    | some (.const _ c) => match powOf pows c with
      | some e => ⟨[], e⟩
      | none => ⟨[(n, 1)], 0⟩
    | some (.copy _ s) => match vnum s with
      | some m => wordNfI pows I k m
      | none => ⟨[(n, 1)], 0⟩
    | some (.mul _ a b) => match vnum a, vnum b with
      | some x, some y => (wordNfI pows I k x).mul (wordNfI pows I k y)
      | _, _ => ⟨[(n, 1)], 0⟩
    | _ => ⟨[(n, 1)], 0⟩

theorem wordNfI_eq (pows : Exec.PowTree) (body : List Stmt) :
    ∀ k n, wordNfI pows (GhIx.of body) k n = wordNf pows body k n
  | 0, _ => rfl
  | k + 1, n => by
    rw [wordNfI, wordNf, defOfI_eq]
    simp only [wordNfI_eq pows body k]
    rfl

/-- `hpValS`, over the index. -/
noncomputable def hpValSI (pows : Exec.PowTree) (I : GhIx) (a d : ℕ) : Option ℕ :=
  match hpValI I a d with
  | some n => some n
  | none => match wordNfI pows I baseFuel a with
    | ⟨[(b, 1)], k⟩ => hpValI I b (d + k)
    | _ => none

/-- `ghostW`, over the index. -/
noncomputable def ghostWI (Cf : CFun) (I : GhIx) (as : List ℕ) (p : ℕ × ℕ) : Option CCell :=
  bif Nat.beq p.1 1 then some ⟨[(p.2 - 2, 1)], 0⟩ else
    (as[p.1 - 2]?).bind fun a ↦ match hpValSI Cf.pows I a p.2 with
      | some n => some (wordNfI Cf.pows I wordFuel n)
      | none => (derIdx Cf.H.ders ⟨[(a, 1)], p.2⟩ 0).map fun k ↦ baseC (DB + k)

theorem ghostWI_eq (Cf : CFun) : ghostWI Cf (GhIx.of Cf.fn.body) = ghostW Cf := by
  funext as p
  have hs : ∀ a d, hpValSI Cf.pows (GhIx.of Cf.fn.body) a d = hpValS Cf.pows Cf.fn.body a d := fun a d ↦ by
    simp only [hpValSI, hpValS, hpValI_eq, wordNfI_eq]
    rfl
  have hw : wordNfI Cf.pows (GhIx.of Cf.fn.body) wordFuel = wordNf Cf.pows Cf.fn.body wordFuel :=
    funext (wordNfI_eq _ _ _)
  simp only [ghostWI, ghostW, hs, hw]
  rfl

/-- `hpArgOk`, its ghost words over the body's index. -/
noncomputable def hpArgOkI (Cf : CFun) (G : Mode.Sig) (f : FnId) : Bool :=
  (hpBs G).all (fun p ↦ !Nat.beq p.1 1 || (decide (2 ≤ p.2) && decide (p.2 - 2 < Cf.fn.params.length) &&
    decide (p.2 < 2 ^ 28) && Cf.frame.sig.entry.contains p.2)) &&
  Cf.H.gargs.all fun x ↦ !(x.1 == f) || decide (x.2.2.map some = (hpBs G).map (ghostWI Cf (GhIx.of Cf.fn.body) x.2.1))

theorem hpArgOkI_eq (Cf : CFun) : hpArgOkI Cf = hpArgOk Cf := by
  funext G f
  rw [hpArgOkI, hpArgOk, ghostWI_eq]

/-- `callOkC` with `hpArgOkI`. -/
noncomputable def callOkCK (Cf : CFun) (G : Mode.Sig) (f : FnId) (na nr : ℕ) : Bool :=
  match Cf.hcs.lookup f with
  | some p => decide (p = (na, nr)) && G.entry.contains 0 && G.entry.contains 1
  | none => fitB G (Cf.sigOf f) na nr && hpArgOkI Cf G f

theorem callOkCK_eq (Cf : CFun) : callOkCK Cf = callOkC Cf := by
  funext G f na nr
  rw [callOkCK, callOkC, hpArgOkI_eq]
  rfl

/-- **`jumpCallOk` with `callOkCK`**, for the kernel (`jumpCallOkK_eq`). -/
noncomputable def jumpCallOkK (Cf : CFun) : OffsetInstruction → Bool
  | .jump _ od of => dspNo Cf.X od of && match Cf.X.pcAt od with
    | some t => match getF Cf.X.ents t with
      | some f => !(decide (Cf.frame.entry ≤ t) && decide (t < Cf.frame.entry + Cf.frame.len)) &&
        decide (t < 2 ^ 30) && !Cf.X.selfAt of && !Cf.X.nextAt of && match Cf.frame.sigs.get t, getF Cf.X.sites of with
        | some G, some s => decide (s.r < 2 ^ 30) &&
            Exec.natSeq s.args.length fun na ↦ Exec.natSeq s.rets.length fun nr ↦ callOkCK Cf G f na nr
        | _, _ => false
      | none => true
    | none => true
  | _ => true

/-- The kernel's `jumpCallOkK` is `jumpCallOk`. -/
theorem jumpCallOkK_eq (Cf : CFun) : jumpCallOkK Cf = jumpCallOk Cf := by
  funext ins
  cases ins <;> simp only [jumpCallOkK, jumpCallOk, callOkCK_eq]
  rfl

end

end LeanVM.Guest.CoreMode
