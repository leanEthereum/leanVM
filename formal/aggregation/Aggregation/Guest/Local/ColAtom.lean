/-
  Aggregation.Guest.Local.ColAtom

  The local check of an atom as a test of lane fields: the atom's lane, its witnesses' code words
  and its pointers, and what the test passing says (`atomOk_of`).
-/

module

public import Aggregation.Guest.Local.Cols
public import Aggregation.Guest.Packed.Test

/-!
# An atom's columnar check

At an atom's position the local check's `atomOk` reads the atom, its operands' cells
(`LCert.cellAt`), up to three witness instructions (`LCert.witAt`: an instruction of the code
whose block's range holds the atom's block's start `cs`, before the block's limit `lim`) and an
immediate. Here the same reads are five lanes of `atomW` bits, and `atomT` the test over them:

* lane `0`, the **atom lane** (`AtomLaneOf`): its kind (`Image.atomKind`'s numbering, 5 bits),
  its operands' cells in the constructor's order (16 bits each, at `cellO m`), its immediates
  (a constant's limbs, 64 bits each at `n0O` and `n1O`, or a load's offset at `n0O`);
* lanes `1` to `3`, the **witness words**: in their `witW` bits from `codeP` witness `k`'s code
  lane's (the instruction, `insOf`, and its run's block and range, `laneBid`, `laneCs`, `laneCe`),
  read through the CODE table (`Cols.codeData`), whatever they are when there is no witness;
  below them and above them the CODE join's key (`ColJoin`);
* lane `4`, the **pointer lane**: the atom record's witnesses (`AtomRec.wit`, `w + 1` or `0`, 20
  bits each), `cs`, `lim` and the code's length `n` (20 bits each), then the function's index
  in the joins' list of certificates (`ColJoin.tO`).

`atomOk_of`: when `atomT` holds on lanes meaning that, the local check's `atomOk` accepts the
atom. A `keccak`, a frame address and a hint are not tested here (`colKind`): their positions
keep the local check's own test.
-/

namespace LeanVM.Guest.Local.ColAtom

open LeanVM.Guest.Packed LeanVM.Guest.Core LeanVM.Guest.Local LTest

@[expose] public section

/-- The lanes' width. -/
def atomW : ℕ := 256

/-- The witness words' width: the code lane past its salt (`codeP`) up to its block's range. -/
def witW : ℕ := 224

/-- Where the atom lane holds its operand `m`'s cell. -/
def cellO (m : ℕ) : ℕ := 5 + 16 * m

/-- Where the atom lane holds its first immediate (a constant's low limb, a load's offset). -/
def n0O : ℕ := 85

/-- Where the atom lane holds its second immediate (a constant's high limb). -/
def n1O : ℕ := 149

/-! ## The test -/

/-- The atom's kind. -/
def kindN : LNum := .fld 0 0 5

/-- Operand `m`'s cell. -/
def cellN (m : ℕ) : LNum := .fld 0 (cellO m) 16

/-- The first immediate, the second. -/
def n0N : LNum := .fld 0 n0O 64
def n1N : LNum := .fld 0 n1O 64

/-- Witness `k`'s field `[o, o + b)` of its instruction and range, past the salt. -/
def wf (k o b : ℕ) : LNum := .fld (1 + k) (20 + o) b

/-- The record's witness `k` (`w + 1`, or `0`). -/
def witN (k : ℕ) : LNum := .fld 4 (20 * k) 20

def csN : LNum := .fld 4 60 20
def limN : LNum := .fld 4 80 20
def nN : LNum := .fld 4 100 20

/-- **Witness `k` is readable** (`LCert.witAt`): there is one, `w < n`, its block's range holds
`cs`, and `w < lim`. -/
def witOk (k : ℕ) : LTest :=
  all [not (eq (witN k) (.cst 0)), le (witN k) nN, le (wf k 184 20) csN, not (le (wf k 204 20) csN),
    le (witN k) limN]

/-- Witness `k`'s opcode is `t` (`insOf`'s numbering). -/
def opIs (k t : ℕ) : LTest := eq (wf k 0 3) (.cst t)

/-- Witness `k` is `SET o k0 k1` (`isSet`). -/
def setT (k : ℕ) (o k0 k1 : LNum) : LTest :=
  all [witOk k, opIs k 2, eq (wf k 3 20) o, eq (wf k 23 64) k0, eq (wf k 87 64) k1]

/-- Witness `k` is `MUL a b d` or `MUL b a d` (`isMul`). -/
def mulT (k : ℕ) (d a b : LNum) : LTest :=
  all [witOk k, opIs k 1, eq (wf k 43 20) d,
    or (and (eq (wf k 3 20) a) (eq (wf k 23 20) b)) (and (eq (wf k 3 20) b) (eq (wf k 23 20) a))]

/-- Witness `k` is `DEREF p off d .cell` (`isLoad`). -/
def loadT (k : ℕ) (d p off : LNum) : LTest :=
  all [witOk k, opIs k 3, eq (wf k 3 20) p, eq (wf k 23 40) off, eq (wf k 63 20) d, eq (wf k 83 2) (.cst 0)]

/-- `(x, y, z)` is a permutation of `(p, q, r)` (`Check.perm3`). -/
def perm3T (x y z p q r : LNum) : LTest :=
  any [all [eq x p, eq y q, eq z r], all [eq x q, eq y p, eq z r], all [eq x p, eq y r, eq z q],
    all [eq x r, eq y p, eq z q], all [eq x q, eq y r, eq z p], all [eq x r, eq y q, eq z p]]

/-- `{u, v} = {a, b}`. -/
def pairT (u v a b : LNum) : LTest := or (and (eq u a) (eq v b)) (and (eq u b) (eq v a))

/-- `fp[a] = fp[b]` (`LCert.sameOk`): one cell, `MUL` by a `SET` one, or `XOR` into a `SET` zero. -/
def sameT (a b : LNum) : LTest :=
  or (eq a b) (and (witOk 0)
    (or (and (opIs 0 1) (or (and (pairT (wf 0 43 20) (wf 0 3 20) a b) (setT 1 (wf 0 23 20) (.cst 1) (.cst 0)))
        (and (pairT (wf 0 43 20) (wf 0 23 20) a b) (setT 1 (wf 0 3 20) (.cst 1) (.cst 0)))))
      (and (opIs 0 0) (and (pairT (wf 0 3 20) (wf 0 23 20) a b) (setT 1 (wf 0 43 20) (.cst 0) (.cst 0))))))

/-- The kind is `c`. -/
def kindIs (c : ℕ) : LTest := eq kindN (.cst c)

/-- **An atom's test**, by its kind. -/
def atomT : LTest :=
  all [imp (kindIs 1) (setT 0 (cellN 0) n0N n1N),
    imp (kindIs 2) (all [witOk 0, opIs 0 0, perm3T (wf 0 3 20) (wf 0 23 20) (wf 0 43 20) (cellN 1) (cellN 2) (cellN 0)]),
    imp (kindIs 3) (mulT 0 (cellN 0) (cellN 1) (cellN 2)),
    imp (kindIs 4) (sameT (cellN 0) (cellN 1)),
    imp (kindIs 5) (loadT 0 (cellN 0) (cellN 1) n0N),
    imp (kindIs 6) (sameT (cellN 0) (cellN 1)),
    imp (kindIs 7) (and (mulT 0 (cellN 2) (cellN 0) (cellN 1)) (setT 1 (cellN 2) (.cst 1) (.cst 0))),
    imp (kindIs 8) (all [loadT 0 (cellN 2) (cellN 0) (.cst 0), mulT 1 (cellN 4) (cellN 0) (cellN 1),
      loadT 2 (cellN 3) (cellN 1) (.cst 0)]),
    imp (kindIs 9) (all [witOk 0, opIs 0 4, eq (wf 0 23 20) (cellN 0), eq (wf 0 43 20) (cellN 1)]),
    imp (kindIs 13) (loadT 0 (cellN 0) (cellN 1) (.cst 0))]

theorem atomT_fits : atomT.fits atomW = true := by decide

/-! ## The lanes' meaning -/

/-- The kinds tested here: all but `keccak`, a frame address and a hint. -/
def colKind : Atom → Bool
  | .keccak .. | .frameAddr .. | .hint _ => false
  | _ => true

/-- **Lane `A` is atom `a`'s**: its kind, its operands' cells (by `cell`) and its immediates. -/
def AtomLaneOf (cell : V → ℕ) (A : ℕ) : Atom → Prop
  | .const d c => fld A 0 5 = 1 ∧ fld A (cellO 0) 16 = cell d ∧ fld A n0O 64 = Check.limbNat c 0 ∧
      fld A n1O 64 = Check.limbNat c 1
  | .add d a b => fld A 0 5 = 2 ∧ fld A (cellO 0) 16 = cell d ∧ fld A (cellO 1) 16 = cell a ∧
      fld A (cellO 2) 16 = cell b
  | .mul d a b => fld A 0 5 = 3 ∧ fld A (cellO 0) 16 = cell d ∧ fld A (cellO 1) 16 = cell a ∧
      fld A (cellO 2) 16 = cell b
  | .copy d s => fld A 0 5 = 4 ∧ fld A (cellO 0) 16 = cell d ∧ fld A (cellO 1) 16 = cell s
  | .load d p off => fld A 0 5 = 5 ∧ fld A (cellO 0) 16 = cell d ∧ fld A (cellO 1) 16 = cell p ∧
      fld A n0O 64 = off
  | .assertEq a b => fld A 0 5 = 6 ∧ fld A (cellO 0) 16 = cell a ∧ fld A (cellO 1) 16 = cell b
  | .assertNe x i p => fld A 0 5 = 7 ∧ fld A (cellO 0) 16 = cell x ∧ fld A (cellO 1) 16 = cell i ∧
      fld A (cellO 2) 16 = cell p
  | .rangeCheck x y t1 t2 k => fld A 0 5 = 8 ∧ fld A (cellO 0) 16 = cell x ∧ fld A (cellO 1) 16 = cell y ∧
      fld A (cellO 2) 16 = cell t1 ∧ fld A (cellO 3) 16 = cell t2 ∧ fld A (cellO 4) 16 = cell k
  | .assertInK a b => fld A 0 5 = 9 ∧ fld A (cellO 0) 16 = cell a ∧ fld A (cellO 1) 16 = cell b
  | .touch d p => fld A 0 5 = 13 ∧ fld A (cellO 0) 16 = cell d ∧ fld A (cellO 1) 16 = cell p
  | _ => False

/-- **The lanes of an atom record's reads**: the pointer lane holds the record's witnesses, `cs`,
`lim` and the code's length; each witness word holds its witness's code lane, read in the CODE
table. -/
structure ReadsOf (D : LCert) (r : AtomRec) (cs lim : ℕ) (x : ℕ → ℕ) : Prop where
  wit : ∀ k < 3, fld (x 4) (20 * k) 20 = r.wit k
  word : ∀ k < 3, r.wit k ≠ 0 → fld (x (1 + k)) codeP witW = fld (Cols.codeData D (r.wit k - 1)) codeP witW
  cs : fld (x 4) 60 20 = cs
  lim : fld (x 4) 80 20 = lim
  n : fld (x 4) 100 20 = D.lay.n

end

/-! ## Soundness -/

public section

variable {D : LCert} {r : AtomRec} {cs lim : ℕ} {x : ℕ → ℕ}

@[simp] theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h e; subst e; rw [Nat.beq_refl] at h; cases h
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

@[simp] theorem ble_false_iff {a b : ℕ} : Nat.ble a b = false ↔ ¬ a ≤ b := by
  constructor
  · intro h e; rw [Nat.ble_eq_true_of_le e] at h; cases h
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) h

/-- Words alike past the salt have the same fields there. -/
theorem fld_of_word {y z : ℕ} (hw : fld y codeP witW = fld z codeP witW) {o k : ℕ} (h1 : codeP ≤ o)
    (h2 : o + k ≤ codeP + witW) : fld y o k = fld z o k := by
  have e : ∀ x, fld (fld x codeP witW) (o - codeP) k = fld x o k := fun x ↦ by
    rw [Cols.fld_fld (by omega), show codeP + (o - codeP) = o by omega]
  rw [← e y, ← e z, hw]

/-- Words alike past the salt are the same instruction. -/
theorem insOf_congr {y z : ℕ} (hw : fld y codeP witW = fld z codeP witW) : insOf y = insOf z := by
  have h := fun {o k : ℕ} (h1 : 20 ≤ o) (h2 : o + k ≤ 244) ↦ fld_of_word hw (o := o) (k := k) h1 h2
  simp (disch := decide) only [insOf, h]

/-- **A readable witness is read**: `witOk k` gives `LCert.witAt`'s instruction, the word's. -/
theorem witAt_of (R : ReadsOf D r cs lim x) {k : ℕ} (hk : k < 3) (h : (witOk k).holds x = true) :
    D.witAt r k cs lim = some (insOf (x (1 + k))) := by
  simp only [witOk, holds_all, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    holds, LNum.val, Bool.not_eq_true', beq_false_iff, ble_false_iff, Nat.ble_eq, witN, wf, nN, csN, limN] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  rw [R.wit k hk] at h0 h1 h4
  rw [R.cs] at h2 h3
  rw [R.n] at h1
  rw [R.lim] at h4
  have hw := R.word k hk h0
  rw [fld_of_word hw (o := 204) (k := 20) (by decide) (by decide), Cols.codeData] at h2
  rw [fld_of_word hw (o := 224) (k := 20) (by decide) (by decide), Cols.codeData] at h3
  rw [insOf_congr hw, Cols.codeData]
  simp only [LCert.witAt, seqN_eq]
  have e0 : Nat.beq (r.wit k) 0 = false := beq_false_iff.mpr h0
  rw [e0]
  simp only [Bool.cond_false, laneCs, laneCe]
  rw [show Nat.blt (r.wit k - 1) D.lay.n = true from Nat.blt_eq.mpr (by omega),
    show Nat.ble (fld (D.lane (r.wit k - 1)) 204 20) cs = true from Nat.ble_eq.mpr h2,
    show Nat.blt cs (fld (D.lane (r.wit k - 1)) 224 20) = true from Nat.blt_eq.mpr (by omega),
    show Nat.blt (r.wit k - 1) lim = true from Nat.blt_eq.mpr (by omega)]
  rfl

/-- `witIs` of a readable witness is its test on the word's instruction. -/
theorem witIs_of (R : ReadsOf D r cs lim x) {k : ℕ} (hk : k < 3) (h : (witOk k).holds x = true)
    {p : OffsetInstruction → Bool} (hp : p (insOf (x (1 + k))) = true) : D.witIs r k cs lim p = true := by
  rw [LCert.witIs, witAt_of R hk h]
  exact hp

theorem insOf_set {y : ℕ} (h : fld y 20 3 = 2) : insOf y = .set (fld y 23 20) (fld y 43 64) (fld y 107 64) := by
  simp [insOf, h]

theorem insOf_mul {y : ℕ} (h : fld y 20 3 = 1) : insOf y = .mul (fld y 23 20) (fld y 43 20) (fld y 63 20) := by
  simp [insOf, h]

theorem insOf_xor {y : ℕ} (h : fld y 20 3 = 0) : insOf y = .xor (fld y 23 20) (fld y 43 20) (fld y 63 20) := by
  simp [insOf, h]

theorem insOf_deref {y : ℕ} (h : fld y 20 3 = 3) :
    insOf y = .deref (fld y 23 20) (fld y 43 40) (fld y 83 20) (modeOf (fld y 103 2)) := by
  simp [insOf, h]

theorem insOf_jump {y : ℕ} (h : fld y 20 3 = 4) : insOf y = .jump (fld y 23 20) (fld y 43 20) (fld y 63 20) := by
  simp [insOf, h]

/-- A `SET` test gives `isSet`. -/
theorem setT_of (R : ReadsOf D r cs lim x) {k : ℕ} (hk : k < 3) {o k0 k1 : LNum}
    (h : (setT k o k0 k1).holds x = true) :
    D.witIs r k cs lim (LCert.isSet (o.val x) (k0.val x) (k1.val x)) = true := by
  simp only [setT, holds_all, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨hw, hop, ho, h0, h1⟩ := h
  simp only [opIs, holds, LNum.val, wf, Nat.beq_eq] at hop ho h0 h1
  refine witIs_of R hk hw ?_
  rw [insOf_set hop]
  simp [LCert.isSet, ho, h0, h1]

/-- A `MUL` test gives `isMul`. -/
theorem mulT_of (R : ReadsOf D r cs lim x) {k : ℕ} (hk : k < 3) {d a b : LNum}
    (h : (mulT k d a b).holds x = true) :
    D.witIs r k cs lim (LCert.isMul (d.val x) (a.val x) (b.val x)) = true := by
  simp only [mulT, holds_all, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨hw, hop, hd, hab⟩ := h
  simp only [opIs, holds, LNum.val, wf, Nat.beq_eq, Bool.or_eq_true, Bool.and_eq_true] at hop hd hab
  refine witIs_of R hk hw ?_
  rw [insOf_mul hop]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [LCert.isMul, hd, ha, hb]

/-- A `DEREF` test gives `isLoad`. -/
theorem loadT_of (R : ReadsOf D r cs lim x) {k : ℕ} (hk : k < 3) {d p off : LNum}
    (h : (loadT k d p off).holds x = true) :
    D.witIs r k cs lim (LCert.isLoad (d.val x) (p.val x) (off.val x)) = true := by
  simp only [loadT, holds_all, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨hw, hop, hp, hoff, hd, hm⟩ := h
  simp only [opIs, holds, LNum.val, wf, Nat.beq_eq] at hop hp hoff hd hm
  refine witIs_of R hk hw ?_
  rw [insOf_deref hop, hm]
  simp [LCert.isLoad, modeOf, hp, hoff, hd]

/-- The permutation test gives `Check.perm3`. -/
theorem perm3T_of {a b c p q r : LNum} (h : (perm3T a b c p q r).holds x = true) :
    Check.perm3 (a.val x) (b.val x) (c.val x) (p.val x) (q.val x) (r.val x) = true := by
  simp only [perm3T, any, all, holds, Bool.and_true] at h
  simpa [Check.perm3, Nat.beq_eq, and_assoc, or_assoc] using h

/-- The `sameOk` test gives `sameOk`. -/
theorem sameT_of (R : ReadsOf D r cs lim x) {a b : LNum} (h : (sameT a b).holds x = true) :
    D.sameOk r cs lim (a.val x) (b.val x) = true := by
  simp only [sameT, holds, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  unfold LCert.sameOk
  rcases h with h | ⟨hw, h⟩
  · rw [h, Nat.beq_refl, Bool.true_or]
  · rw [Bool.or_eq_true]
    refine .inr (witIs_of R (by decide) hw ?_)
    simp only [opIs, pairT, holds, LNum.val, wf, Nat.beq_eq, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hop, (⟨hp, hs⟩ | ⟨hp, hs⟩)⟩ | ⟨hop, hp, hs⟩
    · rw [insOf_mul hop]
      have := setT_of R (by decide) hs
      simp only [LNum.val] at this
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, this]
    · rw [insOf_mul hop]
      have := setT_of R (by decide) hs
      simp only [LNum.val] at this
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, this]
    · rw [insOf_xor hop]
      have := setT_of R (by decide) hs
      simp only [LNum.val] at this
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, this]

/-- **An atom's test passing is the local check's `atomOk`**, on lanes meaning the atom and the
record's reads, its operands' cells `D.cellAt`'s. -/
theorem atomOk_of (F : Exec.Facts) (R : ReadsOf D r cs lim x) {a : Atom} (hA : AtomLaneOf D.cellAt (x 0) a)
    (h : atomT.holds x = true) : D.atomOk F r cs lim a = true := by
  simp only [atomT, holds_all, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    holds_imp, kindIs, kindN, holds, LNum.val, Bool.or_eq_true, Bool.not_eq_true', beq_false_iff] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h13⟩ := h
  cases a with
  | const d c =>
    obtain ⟨hk, hc, l0, l1⟩ := hA
    have := setT_of R (by decide) ((h1.resolve_left (by simp [hk])))
    simpa [LCert.atomOk, LNum.val, cellN, n0N, n1N, hc, l0, l1] using this
  | add d a b =>
    obtain ⟨hk, hd, ha, hb⟩ := hA
    have h := h2.resolve_left (by simp [hk])
    obtain ⟨hw, hop, hp⟩ := h
    simp only [opIs, holds, LNum.val, wf, Nat.beq_eq] at hop
    simp only [LCert.atomOk]
    refine witIs_of R (by decide) hw ?_
    rw [insOf_xor hop]
    have := perm3T_of hp
    simpa [LNum.val, wf, cellN, hd, ha, hb] using this
  | mul d a b =>
    obtain ⟨hk, hd, ha, hb⟩ := hA
    have := mulT_of R (by decide) (h3.resolve_left (by simp [hk]))
    simpa [LCert.atomOk, LNum.val, cellN, hd, ha, hb] using this
  | copy d s =>
    obtain ⟨hk, hd, hs⟩ := hA
    have := sameT_of R (h4.resolve_left (by simp [hk]))
    simpa [LCert.atomOk, LNum.val, cellN, hd, hs] using this
  | load d p off =>
    obtain ⟨hk, hd, hp, ho⟩ := hA
    have := loadT_of R (by decide) (h5.resolve_left (by simp [hk]))
    simpa [LCert.atomOk, LNum.val, cellN, n0N, hd, hp, ho] using this
  | assertEq a b =>
    obtain ⟨hk, ha, hb⟩ := hA
    have := sameT_of R (h6.resolve_left (by simp [hk]))
    simpa [LCert.atomOk, LNum.val, cellN, ha, hb] using this
  | assertNe x i p =>
    obtain ⟨hk, hx, hi, hp⟩ := hA
    have h := h7.resolve_left (by simp [hk])
    simp only [Bool.and_eq_true] at h
    have m := mulT_of R (by decide) h.1
    have s := setT_of R (by decide) h.2
    simp only [LNum.val, cellN, hx, hi, hp] at m s
    simp [LCert.atomOk, m, s]
  | rangeCheck x y t1 t2 k =>
    obtain ⟨hk, hx, hy, h1', h2', hk'⟩ := hA
    have h := h8.resolve_left (by simp [hk])
    have l1 := loadT_of R (by decide) h.1
    have m := mulT_of R (by decide) h.2.1
    have l2 := loadT_of R (by decide) h.2.2
    simp only [LNum.val, cellN, hx, hy, h1', h2', hk'] at l1 m l2
    simp [LCert.atomOk, l1, m, l2]
  | assertInK a b =>
    obtain ⟨hk, ha, hb⟩ := hA
    have h := h9.resolve_left (by simp [hk])
    obtain ⟨hw, hop, e1, e2⟩ := h
    simp only [opIs, holds, LNum.val, wf, cellN, Nat.beq_eq] at hop e1 e2
    simp only [LCert.atomOk]
    refine witIs_of R (by decide) hw ?_
    rw [insOf_jump hop]
    simp [e1, e2, ha, hb]
  | touch d p =>
    obtain ⟨hk, hd, hp⟩ := hA
    have := loadT_of R (by decide) (h13.resolve_left (by simp [hk]))
    simpa [LCert.atomOk, LNum.val, cellN, hd, hp] using this
  | keccak => exact hA.elim
  | frameAddr => exact hA.elim
  | hint => exact hA.elim

end

end LeanVM.Guest.Local.ColAtom
