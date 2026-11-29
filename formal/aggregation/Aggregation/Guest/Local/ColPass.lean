/-
  Aggregation.Guest.Local.ColPass

  A function's passing local check with its atoms checked apart, by columns: the walk accepts an
  atom when its record names it, the state's code range and limit, and the atoms' own check holds there.
-/

module

public import Aggregation.Guest.Local.Pass
public import Aggregation.Guest.Local.ColAtom
public import Aggregation.Guest.Renumber

/-!
# The walk with its atoms checked by columns

The local walk (`LCert.step`) checks each atom on its witnesses (`LCert.atomAt`): the bulk of a
large function's walk, and a test of lane fields once its reads are columns (`ColAtom.atomT`). The
walk `stepA atomColC` checks instead that an atom's record **names** it (`AtomNames`: an atom record
of its kind, its values' keys `v + 1` (`rKey`), its immediates (`rN0`, `rN1`)) and the state's code
range start `cs` and limit `lim` (`rCs`, `rLim`, in the bits an atom's record leaves free below
`rCtl`). The atoms' columnar check reads its lanes off the records by position (`Local.ColHold`) and
gives `AtomHoldAt` at every position (`HoldRange`): an atom a record names holds on the record's
witnesses at its `cs` and `lim`. With it the gate passes the atoms (`atomGate_cols`) and the walk's
checks give `LocalPass` unchanged (`LocalPass.of_cols`). A `keccak`, a frame address and a hint,
which the columns do not test (`ColAtom.colKind`), keep the walk's own test; every atom's record
names its kind.

The fields an atom's record adds past `rArm` (bit `265`): five keys of 20 bits, the immediates of
64 bits (a constant's limbs, a load's offset).
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest.Core
open LeanVM.Guest.Packed (fld)

@[expose] public section

/-- An atom record's code range start `cs`, past `AtomRec`'s fields (`atomW` bits). -/
def rCs (y : ℕ) : ℕ := fld y 181 20

/-- An atom record's limit `lim`, its witnesses' bound. -/
def rLim (y : ℕ) : ℕ := fld y 201 20

/-- An atom record's key of its value `m < 5`: the value's index plus one, `0` for none. -/
def rKey (y m : ℕ) : ℕ := fld y (265 + 20 * m) 20

/-- An atom record's first immediate: a constant's low limb, a load's offset. -/
def rN0 (y : ℕ) : ℕ := fld y 365 64

/-- An atom record's second immediate: a constant's high limb. -/
def rN1 (y : ℕ) : ℕ := fld y 429 64

/-- An atom's kind in the columns' numbering (`ColAtom.AtomLaneOf`'s): its constructor's index plus one. -/
def colKindN : Atom → ℕ
  | .const .. => 1
  | .add .. => 2
  | .mul .. => 3
  | .copy .. => 4
  | .load .. => 5
  | .assertEq .. => 6
  | .assertNe .. => 7
  | .rangeCheck .. => 8
  | .assertInK .. => 9
  | .keccak .. => 10
  | .frameAddr .. => 11
  | .hint _ => 12
  | .touch .. => 13

/-- Record `y`'s keys from `m` are the values `vs`' indices plus one. -/
def keysOk (y : ℕ) (vs : List V) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun v _ r m ↦ Nat.beq (rKey y m) (v.idx + 1) && r (m + 1)) vs

/-- Record `y`'s immediates are atom `a`'s. -/
def immOk (y : ℕ) : Atom → Bool
  | .const _ c => Nat.beq (rN0 y) (Check.limbNat c 0) && Nat.beq (rN1 y) (Check.limbNat c 1)
  | .load _ _ off => Nat.beq (rN0 y) off
  | _ => true

/-- **Record `y` names atom `a`**: an atom's record (`rCtl` clear), its kind, its values' keys and
its immediates. -/
def AtomNames (y : ℕ) (a : Atom) : Bool :=
  Nat.beq (rCtl y) 0 && Nat.beq (fld y 0 4 + 1) (colKindN a) && keysOk y a.vals 0 && immOk y a

/-- **The columns' atom gate**, as stated (`atomColC_eq`): atom record `y` names its kind; an atom
the columns test (`colKind`) is named by it with the state's `cs` and `lim`, any other is checked on
its witnesses. -/
noncomputable def LCert.atomColCS (D : LCert) (C : Check.Cert) (y : ℕ) (st : LCert.St) (a : Atom) : Bool :=
  Nat.beq (fld y 0 4 + 1) (colKindN a) &&
    bif ColAtom.colKind a then AtomNames y a && Nat.beq (rCs y) st.cs && Nat.beq (rLim y) (D.lim st)
    else D.atomAt C y st a

/-- Record `y`'s key at bit `o` is value `v`'s index plus one. -/
def keyAt (y o : ℕ) (v : V) : Bool := Nat.beq (fld y o 20) (Nat.add v.idx 1)

/-- The gate for an atom of the columns' kind `K`, its keys' and immediates' tests `ks` and `im`. -/
noncomputable def LCert.colG (D : LCert) (y : ℕ) (st : LCert.St) (K : ℕ) (ks im : Bool) : Bool :=
  Nat.beq (Nat.add (fld y 0 4) 1) K &&
    (Nat.beq (fld y 228 1) 0 && Nat.beq (Nat.add (fld y 0 4) 1) K && ks && im && Nat.beq (fld y 181 20) st.cs &&
      Nat.beq (fld y 201 20) (D.lim st))

/-- **The columns' atom gate** (`atomColCS`), in one dispatch on the atom and the kernel's operations:
what the walk evaluates. -/
noncomputable def LCert.atomColC (D : LCert) (C : Check.Cert) (y : ℕ) (st : LCert.St) (a : Atom) : Bool :=
  Atom.casesOn (motive := fun _ ↦ Bool) a
    (fun d c ↦ D.colG y st 1 (keyAt y 265 d && true)
      (Nat.beq (fld y 365 64) (Check.limbNat c 0) && Nat.beq (fld y 429 64) (Check.limbNat c 1)))
    (fun d a b ↦ D.colG y st 2 (keyAt y 265 d && (keyAt y 285 a && (keyAt y 305 b && true))) true)
    (fun d a b ↦ D.colG y st 3 (keyAt y 265 d && (keyAt y 285 a && (keyAt y 305 b && true))) true)
    (fun d s ↦ D.colG y st 4 (keyAt y 265 d && (keyAt y 285 s && true)) true)
    (fun d p off ↦ D.colG y st 5 (keyAt y 265 d && (keyAt y 285 p && true)) (Nat.beq (fld y 365 64) off))
    (fun a b ↦ D.colG y st 6 (keyAt y 265 a && (keyAt y 285 b && true)) true)
    (fun x i p ↦ D.colG y st 7 (keyAt y 265 x && (keyAt y 285 i && (keyAt y 305 p && true))) true)
    (fun x y' t1 t2 k ↦ D.colG y st 8 (keyAt y 265 x && (keyAt y 285 y' && (keyAt y 305 t1 &&
      (keyAt y 325 t2 && (keyAt y 345 k && true))))) true)
    (fun a b ↦ D.colG y st 9 (keyAt y 265 a && (keyAt y 285 b && true)) true)
    (fun ins outs io oo ↦ Nat.beq (Nat.add (fld y 0 4) 1) 10 && D.atomAt C y st (.keccak ins outs io oo))
    (fun p run ↦ Nat.beq (Nat.add (fld y 0 4) 1) 11 && D.atomAt C y st (.frameAddr p run))
    (fun h ↦ Nat.beq (Nat.add (fld y 0 4) 1) 12 && D.atomAt C y st (.hint h))
    (fun t p ↦ D.colG y st 13 (keyAt y 265 t && (keyAt y 285 p && true)) true)

theorem atomColC_eq (D : LCert) (C : Check.Cert) (y : ℕ) (st : LCert.St) (a : Atom) :
    D.atomColC C y st a = D.atomColCS C y st a := by
  cases a <;> rfl

/-- **The atom a record names holds** on its witnesses at its `cs` and `lim`, whatever the facts:
what the atoms' columnar check gives at position `q`. -/
def LCert.AtomHoldAt (D : LCert) (q : ℕ) : Prop :=
  ∀ a, ColAtom.colKind a = true → AtomNames (D.recAt q) a = true →
    ∀ F, D.atomOk F (AtomRec.ofNat (D.recAt q)) (rCs (D.recAt q)) (rLim (D.recAt q)) a = true

/-- `AtomHoldAt` at the positions from `a` to `b`. -/
def LCert.HoldRange (D : LCert) (a b : ℕ) : Prop := ∀ q, a ≤ q → q < b → D.AtomHoldAt q

end

public section

variable {D : LCert} {G : Check.Glob} {f : CompiledFunction} {cf : Fn} {C : Check.Cert}

theorem HoldRange.trans {a b c : ℕ} (h1 : D.HoldRange a b) (h2 : D.HoldRange b c) : D.HoldRange a c :=
  fun q ha hc ↦ if hb : q < b then h1 q ha hb else h2 q (by omega) hc

theorem HoldRange.empty (a : ℕ) : D.HoldRange a a := fun _ h1 h2 ↦ absurd h2 (by omega)

/-- **The columns' gate passes the atoms** its records name, at positions where they hold. -/
theorem atomGate_cols {n : ℕ} (h : D.HoldRange 0 n) {q : ℕ} (hq : q < n) {s : Stmt} :
    D.AtomGate C (D.atomColC C) q s := by
  unfold LCert.AtomGate
  intro a st hs _ _ _ hok
  subst hs
  rw [atomColC_eq] at hok
  unfold LCert.atomColCS at hok
  simp only [Bool.and_eq_true] at hok
  cases hk : ColAtom.colKind a
  · rw [hk] at hok
    exact hok.2
  · rw [hk] at hok
    simp only [Bool.cond_true, Bool.and_eq_true, Nat.beq_eq] at hok
    obtain ⟨-, ⟨hn, hcs⟩, hlim⟩ := hok
    unfold LCert.atomAt
    rw [← hcs, ← hlim]
    exact h q (Nat.zero_le _) hq a hk hn _

/-- **A function's checks, its atoms by columns**: the whole-vector checks, the ranges covering the
code and the parts the body, each code range, each part walked with the gate `atomColC`, and the
atoms holding at the body's `n` positions. -/
theorem LocalPass.of_cols (hY : D.lay.ok = true) (hw : D.wholeOk f cf C = true) {codes : List (ℕ × ℕ × ℕ)}
    {parts : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcov : (rangesCover 0 codes D.lay.n && codes.all (fun t ↦ Nat.blt t.2.2 D.lay.nr) &&
      partsCover 0 0 parts cf.body.length) = true)
    (hcode : AllOf (fun t ↦ (D.codeRange f t.1 t.2.1 t.2.2 && D.spineRange t.1 t.2.1) = true) codes)
    (hpart : AllOf (fun t ↦
      D.partOkA (D.atomColC C) G C ((cf.body.drop t.1).take (t.2.1 - t.1)) t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) parts)
    {n : ℕ} (hatoms : D.HoldRange 0 n) (hn : Nat.beq (D.lay.blk 0).se n = true) : LocalPass D G f cf C := by
  have hroot : D.rootOk (sizeL cf.body) = true := by
    have h := hw
    simp only [LCert.wholeOk, Bool.and_eq_true] at h
    exact sizeLR_eq cf.body ▸ h.1.1.1.1.1.1.1.1.2
  have hse : (D.lay.blk 0).se = sizeL cf.body := by
    simp only [LCert.rootOk, Bool.and_eq_true, Nat.beq_eq] at hroot
    exact hroot.1.1.2
  rw [Nat.beq_eq, hse] at hn
  subst hn
  exact LocalPass.of_rangesA (fun _ _ _ hat ↦ atomGate_cols hatoms (by have := (atL_range hat).2; omega))
    hY hw hcov hcode hpart

end

end LeanVM.Guest.Local
