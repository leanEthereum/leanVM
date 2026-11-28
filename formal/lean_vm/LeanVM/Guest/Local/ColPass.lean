/-
  LeanVM.Guest.Local.ColPass

  A function's passing local check with its atoms checked apart, by columns: the walk accepts an
  atom when its record names the state's code range and limit, and the atoms' own check holds there.
-/

module

public import LeanVM.Guest.Local.Pass

/-!
# The walk with its atoms checked by columns

The local walk (`LCert.step`) checks each atom on its witnesses (`LCert.atomAt`): the bulk of a
large function's walk, and a test of lane fields once its reads are columns (`ColAtom.atomT`). The
walk `stepA atomCol` checks instead that an atom's record names the state's code range start `cs`
and limit `lim` (`rCs`, `rLim`, in the bits an atom's record leaves free below `rCtl`), which the
atoms' columnar check reads off the record by position. `AtomsHold`, every atom of the body holding
on its witnesses at its record's `cs` and `lim`, is what that check gives; with it, the gate
`atomCol` passes the atoms (`atomGate_col`) and the walk's checks give `LocalPass` unchanged
(`LocalPass.of_cols`).
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest.Core
open LeanVM.Guest.Packed (fld)

@[expose] public section

/-- An atom record's code range start `cs`, past `AtomRec`'s fields (`atomW` bits). -/
def rCs (y : ℕ) : ℕ := fld y 181 20

/-- An atom record's limit `lim`, its witnesses' bound. -/
def rLim (y : ℕ) : ℕ := fld y 201 20

/-- **The columns' atom gate**: atom record `y` names the state's `cs` and `lim`. -/
noncomputable def LCert.atomCol (D : LCert) (y : ℕ) (st : LCert.St) (_ : Atom) : Bool :=
  Nat.beq (rCs y) st.cs && Nat.beq (rLim y) (D.lim st)

/-- **Every atom of the body holds on its witnesses** at its record's `cs` and `lim`: what the atoms'
columnar check gives. -/
def LCert.AtomsHold (D : LCert) (C : Check.Cert) (body : List Stmt) : Prop :=
  ∀ q a c, AtL ⟨sizeL body, 0, 0⟩ 0 body q (.atom a) c →
    D.atomOk C.facts (AtomRec.ofNat (D.recAt q)) (rCs (D.recAt q)) (rLim (D.recAt q)) a = true

end

public section

variable {D : LCert} {G : Check.Glob} {f : CompiledFunction} {cf : Fn} {C : Check.Cert}

/-- **The columns' gate passes the atoms** that hold at their records' `cs` and `lim`. -/
theorem atomGate_col {body : List Stmt} (h : D.AtomsHold C body) {q : ℕ} {s : Stmt} {c : Ctx}
    (hat : AtL ⟨sizeL body, 0, 0⟩ 0 body q s c) : D.AtomGate C D.atomCol q s := by
  unfold LCert.AtomGate
  intro a st hs _ _ _ hok
  subst hs
  simp only [LCert.atomCol, Bool.and_eq_true, Nat.beq_eq] at hok
  unfold LCert.atomAt
  rw [← hok.1, ← hok.2]
  exact h q a c hat

/-- **A function's checks, its atoms by columns**: the whole-vector checks, the ranges covering the
code and the parts the body, each code range, each part walked with the gate `atomCol`, and every
atom holding at its record's `cs` and `lim`. -/
theorem LocalPass.of_cols (hY : D.lay.ok = true) (hw : D.wholeOk f cf C = true) {codes : List (ℕ × ℕ × ℕ)}
    {parts : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcov : (rangesCover 0 codes D.lay.n && codes.all (fun t ↦ Nat.blt t.2.2 D.lay.nr) &&
      partsCover 0 0 parts cf.body.length) = true)
    (hcode : AllOf (fun t ↦ (D.codeRange f t.1 t.2.1 t.2.2 && D.spineRange t.1 t.2.1) = true) codes)
    (hpart : AllOf (fun t ↦
      D.partOkA D.atomCol G C ((cf.body.drop t.1).take (t.2.1 - t.1)) t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) parts)
    (hatoms : D.AtomsHold C cf.body) : LocalPass D G f cf C :=
  LocalPass.of_rangesA (fun _ _ _ hat ↦ atomGate_col hatoms hat) hY hw hcov hcode hpart

end

end LeanVM.Guest.Local
