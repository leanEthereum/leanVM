/-
  Aggregation.Guest.Local.ColJoin

  The joins that tie an atom's lanes to its function's tables: its witness words to the CODE
  table's code lanes, its operands' cells to the VCELL table's cells.
-/

module

public import Aggregation.Guest.Local.ColAtom
public import Aggregation.Guest.Packed.MNet
public import Aggregation.Guest.Packed.TreeCol
public import Aggregation.Guest.Renumber

/-!
# The atom lanes' joins

The columnar atom test (`Local.ColAtom`) reads claimed lanes: witness words (a code lane's low
`witW` bits) and operands' cells. Two joins make the claims the tables': **CODE** (rows of `256`
bits) and **VCELL** (rows of `64` bits). A join is a **membership** check: its column of chunks
holds **readers** (the claims, the tag bit `tb` set) and **table rows** (tag clear), a network
(`MNet`, swaps only) orders them, and one lane check says that every reader follows a lane equal
to it but for the tag (`memberOkM`). By induction down the sorted order, every reader equals a tag-clear
lane with the tag set (`member_spec`); since a reader chunk's tag-clear lanes hold no key
(`zeroTagT`), that lane is a table row (`member_rows`). A row holds its key, so the reader's key
names the table entry it equals.

The rows (`t` the function's index in the bucket's list of local certificates `Ds`, 10 bits):

* **CODE** (`codeRow t o y`): `o + 1` (20 bits, in place of the code lane's salt), the code lane `y`
  of offset `o`'s `witW` bits past its salt, the tag (bit `244`) and `t`. A reader is the witness
  word itself: the generator writes `w` (the record's witness, `o + 1`) below its `witW` bits, the
  tag and `t` above them.
* **VCELL** (`cellRow t v c`): the cell `c` (16 bits), the tag (bit `16`), `v + 1` (20 bits) and
  `t`. A reader of operand `m` is its cell in the atom lane (`cellO m`) or'ed with the atom's
  VCELL block `m` (column `5`, at `blkO m`: zero, the tag, `v + 1`, `t`), cut to `64` bits
  (`mapCol`).

A table chunk is **segments** of rows (`codeSeg`, `cellSeg`): an aligned block of `2^k` leaves of the
function's code tree (or cell tree), each leaf's lanes widened or cut to the join's width, folded
into one column (`RTree.col`), and keyed lane by lane (`mapCol`). The kernel reads each leaf once,
with no lookup per row; the generator picks the blocks that hold the readers' keys.

`pinT` ties the readers' keys to the pointer lane (`ColAtom`'s lane `4`, the function's index at
`tO`): a witness `w ≠ 0` is a reader of key `(t, w)`, a nonzero VCELL key a reader of `t`.
`joinedAt_of`: when the pins and both joins pass, every atom lane's witness words and operands'
cells are its function's (`JoinedAt`), what `ColAtom.ReadsOf.word` and the cells of
`ColAtom.AtomLaneOf` ask (`readsOf_word`, `atomLaneOf_of`).
-/

namespace LeanVM.Guest.Local.ColJoin

open LeanVM.Guest.Packed LeanVM.Guest.Core LeanVM.Guest.Local LeanVM.Guest.Local.ColAtom LTest

@[expose] public section

/-- The width of a function's index in a row. -/
def tW : ℕ := 10

/-! ## Columns mapped lane by lane -/

/-- The `2^d` lanes `g (a + i) (lane X w i) % 2^w'` of `w'` bits: `X` split in halves, each mapped,
so the kernel reads every bit of `X` `d` times. -/
def mapCol (w w' : ℕ) (g : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ) (fun a x ↦ Nat.mod (g a (Nat.mod x (Nat.pow 2 w))) (Nat.pow 2 w'))
    (fun d r a x ↦ Nat.add (r a (Nat.mod x (Nat.pow 2 (Nat.mul w (Nat.pow 2 d)))))
      (Nat.shiftLeft (r (Nat.add a (Nat.pow 2 d)) (Nat.shiftRight x (Nat.mul w (Nat.pow 2 d))))
        (Nat.mul w' (Nat.pow 2 d))))

/-- The columns `c` of `L` lanes of `w` bits, one after the other. -/
def catCols (w : ℕ) (cs : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0 (fun p _ r ↦ Nat.add p.2 (Nat.mul r (Nat.pow 2 (Nat.mul w p.1)))) cs

/-- The `c · 2^k` lanes of `w'` bits `g o (lane of the tree at o)` for `o` from `c · i`: leaves `[i, i + 2^k)`
of the tree `t` of `c = 2^e` lanes of `W` bits each, widened or cut to `w'` bits, folded, keyed by `g`. -/
noncomputable def segCol (W w' e : ℕ) (g : ℕ → ℕ → ℕ) (t : RTree) (h k i : ℕ) : ℕ :=
  mapCol w' w' g (k + e) (2 ^ e * i)
    (RTree.col (w' * 2 ^ e) (mapCol W w' (fun _ y ↦ y) e 0) (RTree.sub t h (2 ^ k) i) (2 ^ k / 2))

/-- A segment `(t, k, i)` of `c` lanes a leaf reads `2^k` aligned leaves from `i` of a complete tree
whose left subtree holds `h` leaves, its function's index `t` and its rows' keys in range. -/
def segOk (c h t k i : ℕ) : Bool :=
  Nat.blt t (2 ^ tW) && Nat.ble (2 ^ k) (max 1 (2 * h)) && Nat.beq (i % 2 ^ k) 0 && Nat.blt i (max 1 (2 * h)) &&
    Nat.ble (c * (i + 2 ^ k)) (2 ^ 20 - 1)

/-- A table chunk's segments, `c` lanes a leaf, fit `n` lanes and read their trees (`h t`). -/
def segsOk (c n : ℕ) (h : ℕ → ℕ) (segs : List (ℕ × ℕ × ℕ)) : Bool :=
  Nat.ble (segs.foldr (fun s a ↦ c * 2 ^ s.2.1 + a) 0) n && segs.all fun s ↦ segOk c (h s.1) s.1 s.2.1 s.2.2

/-! ## The membership join -/

/-- The membership check of lane `0` and its next lane `1`, when `2` (the next lane exists) is odd:
a next lane with the tag (bit `tb`) is lane `0` with the tag set. -/
def memberE (tb : ℕ) : LExp :=
  .ite (.var 2) (.ite (.low (.shr (.var 1) tb) 1) (LExp.eqE (.or (.var 0) (.cst (2 ^ tb))) (.var 1)) (.cst 1)) (.cst 1)

/-- The membership check on the ordered chunks `Y`: lane `0` has no tag, and `memberE` everywhere. -/
def memberOk (w n m tb : ℕ) (Y : List ℕ) : Bool :=
  Nat.beq (fld (Y.getD 0 0) tb 1) 0 &&
    allOneM w n m (fun b k ↦ [Y.getD b 0, nextChunk w n Y b, nextMask w n m b].getD k 0) (memberE tb)

/-- **Ordered by a network, every reader a member**: the network `st` orders the chunks `X`, and
the membership check holds on the result. -/
def memberOkM (w n m tb : ℕ) (st : List MStage) (X : List ℕ) : Bool :=
  MNet.ok w n m st && memberOk w n m tb (MNet.run w n m st X)

/-- The network `st` swaps only, steered by bits of `w`-bit control lanes. -/
def stagesOk (w : ℕ) (st : List MStage) : Bool := st.all fun g ↦ Nat.blt g.s w && g.swap

/-- A reader chunk's lane without the tag (bit `tb`) holds no key (bits `[po, po + pk)`). -/
def zeroTagT (tb po pk : ℕ) : LTest := imp (eq (.fld 0 tb 1) (.cst 0)) (eq (.fld 0 po pk) (.cst 0))

/-- The reader chunks `R` fit `n` lanes of `w` bits, below `2^(w-1)`, and without the tag hold no key. -/
def readersOk (w n tb po pk : ℕ) (R : List ℕ) : Bool :=
  (zeroTagT tb po pk).fits w && R.all fun r ↦ fits w n r && guarded w n r && allOne w n (fun _ ↦ r) (zeroTagT tb po pk).toL

/-! ## The rows -/

/-- **CODE's row** of offset `o` of function `t`, its code lane `y`: `o + 1`, `y`'s `witW` bits past
its salt, the tag (clear) and `t`. -/
def codeRow (t o y : ℕ) : ℕ := Cols.put (Cols.put ((o + 1) % 2 ^ 20) codeP (fld y codeP witW)) 245 (t % 2 ^ tW)

/-- `codeRow` in the kernel's operations, which it reduces without unfolding instances. -/
def codeRowK (t o y : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.mod (Nat.add o 1) (Nat.pow 2 20)) (Nat.shiftLeft (Nat.mod (Nat.shiftRight y 20) (Nat.pow 2 224)) 20))
    (Nat.shiftLeft (Nat.mod t (Nat.pow 2 10)) 245)

/-- **A segment of CODE's table**: the rows of offsets `[16 i, 16 (i + 2^k))` of function `t` of the
certificates `Ds` (`D0` past them). -/
noncomputable def codeSeg (Ds : List LCert) (D0 : LCert) (t k i : ℕ) : ℕ :=
  segCol codeW 256 4 (codeRowK t) (Ds.getD t D0).code (Ds.getD t D0).hc k i

/-- A CODE table chunk: its segments `(t, k, i)`. -/
noncomputable def codeTab (Ds : List LCert) (D0 : LCert) (segs : List (ℕ × ℕ × ℕ)) : ℕ :=
  catCols 256 (segs.map fun s ↦ (16 * 2 ^ s.2.1, codeSeg Ds D0 s.1 s.2.1 s.2.2))

/-- **VCELL's row** of value `v` of function `t`, its cell `c`: `c`, the tag (clear), `v + 1` and `t`. -/
def cellRow (t v c : ℕ) : ℕ := Cols.put (Cols.put (c % 2 ^ 16) 17 ((v + 1) % 2 ^ 20)) 37 (t % 2 ^ tW)

/-- `cellRow` in the kernel's operations. -/
def cellRowK (t v c : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.mod c (Nat.pow 2 16)) (Nat.shiftLeft (Nat.mod (Nat.add v 1) (Nat.pow 2 20)) 17))
    (Nat.shiftLeft (Nat.mod t (Nat.pow 2 10)) 37)

/-- **A segment of VCELL's table**: the rows of values `[256 i, 256 (i + 2^k))` of function `t`. -/
noncomputable def cellSeg (Ds : List LCert) (D0 : LCert) (t k i : ℕ) : ℕ :=
  segCol cellW 64 8 (cellRowK t) (Ds.getD t D0).cells (Ds.getD t D0).hv k i

/-- A VCELL table chunk: its segments `(t, k, i)`. -/
noncomputable def cellTab (Ds : List LCert) (D0 : LCert) (segs : List (ℕ × ℕ × ℕ)) : ℕ :=
  catCols 64 (segs.map fun s ↦ (256 * 2 ^ s.2.1, cellSeg Ds D0 s.1 s.2.1 s.2.2))

/-- Where the pointer lane holds the atom's function's index. -/
def tO : ℕ := 120

/-- Where column `5` holds the VCELL block of operand `m` (47 bits: zero, the tag, `v + 1`, `t`). -/
def blkO (m : ℕ) : ℕ := 47 * m

/-- The reader of operand `m`: its cell in the atom lane, its VCELL block. -/
def cellReadE (m : ℕ) : LExp := .or (.low (.shr (.var 0) (cellO m)) 16) (.low (.shr (.var 1) (blkO m)) 47)

/-! ## The checks -/

/-- The function's index in the pointer lane. -/
def tN : LNum := .fld 4 tO tW

/-- Witness `k`'s pin: `w ≠ 0` is a reader of key `(t, w)`. -/
def pinW (k : ℕ) : LTest :=
  imp (not (eq (witN k) (.cst 0)))
    (all [eq (.fld (1 + k) 244 1) (.cst 1), eq (.fld (1 + k) 0 20) (witN k), eq (.fld (1 + k) 245 tW) tN])

/-- Operand `m`'s pin: its VCELL block's low bits are clear, and a key `v + 1 ≠ 0` is a reader of `t`. -/
def pinV (m : ℕ) : LTest :=
  all [eq (.fld 5 (blkO m) 16) (.cst 0), imp (not (eq (.fld 5 (blkO m + 17) 20) (.cst 0)))
    (all [eq (.fld 5 (blkO m + 16) 1) (.cst 1), eq (.fld 5 (blkO m + 37) tW) tN])]

/-- **The readers' pins**: a witness `w ≠ 0` is a reader of key `(t, w)` (its word's tag, `o + 1`
and `t`), and a VCELL block's low bits are clear and its key `v + 1 ≠ 0` a reader of `t`. -/
def pinT : LTest :=
  all [pinW 0, pinW 1, pinW 2, pinV 0, pinV 1, pinV 2, pinV 3, pinV 4]

/-- **The CODE join of a chunk of atom lanes** (`2^d` lanes): the witness words `W k` not listed
in `S` are zero, and the words listed, readers, are members of the table chunks of segments `T`. -/
noncomputable def codeJoinOk (Ds : List LCert) (D0 : LCert) (d m : ℕ) (st : List MStage) (W : ℕ → ℕ)
    (S : List ℕ) (T : List (List (ℕ × ℕ × ℕ))) : Bool :=
  (List.range 3).all (fun k ↦ S.contains k || Nat.beq (W k) 0) && Nat.ble (S.length + T.length) m &&
    stagesOk 256 st && readersOk 256 (2 ^ d) 244 0 20 (S.map W) &&
    (D0 :: Ds).all (fun D ↦ RTree.treeOk D.code D.hc) && T.all (segsOk 16 (2 ^ d) fun t ↦ (Ds.getD t D0).hc) &&
    memberOkM 256 (2 ^ d) m 244 st (S.map W ++ T.map (codeTab Ds D0))

/-- The VCELL readers of operand `o` of `N` atom lanes `A` and their VCELL blocks `B`. -/
def cellReader (N d A B o : ℕ) : ℕ :=
  mapCol 256 64 (fun _ x ↦ x) d 0 (LExp.evalCol 256 N (fun k ↦ [A, B].getD k 0) (cellReadE o))

/-- Operand `o`'s VCELL keys `v + 1` in the blocks `B`, as a column. -/
def cellKeys (N B o : ℕ) : ℕ := LExp.evalCol 256 N (fun _ ↦ B) (.low (.shr (.var 0) (blkO o + 17)) 20)

/-- **The VCELL join of `N` atom lanes** (at most `2^d`): the operands `o` not listed in `S` name no
value, and the readers of those listed are members of the table chunks of segments `T`. -/
noncomputable def cellJoinOk (Ds : List LCert) (D0 : LCert) (N d m : ℕ) (st : List MStage) (A B : ℕ)
    (S : List ℕ) (T : List (List (ℕ × ℕ × ℕ))) : Bool :=
  Nat.ble N (2 ^ d) && (List.range 5).all (fun o ↦ S.contains o || Nat.beq (cellKeys N B o) 0) &&
    Nat.ble (S.length + T.length) m && stagesOk 64 st && readersOk 64 (2 ^ d) 16 17 20 (S.map (cellReader N d A B)) &&
    (D0 :: Ds).all (fun D ↦ RTree.treeOk D.cells D.hv) && T.all (segsOk 256 (2 ^ d) fun t ↦ (Ds.getD t D0).hv) &&
    memberOkM 64 (2 ^ d) m 16 st (S.map (cellReader N d A B) ++ T.map (cellTab Ds D0))

/-! ## What the joins give -/

/-- **An atom lane joined**: its witness words hold its function's code lanes at the witnesses
(their low `witW` bits), its operands' cells are its function's cells of the values its VCELL
blocks name (`v + 1`), the function `Ds[t]` (`D0` past them). -/
structure JoinedAt (Ds : List LCert) (D0 : LCert) (x : ℕ → ℕ) : Prop where
  word : ∀ k < 3, fld (x 4) (20 * k) 20 ≠ 0 → fld (x (1 + k)) codeP witW =
    fld ((Ds.getD (fld (x 4) tO tW) D0).lane (fld (x 4) (20 * k) 20 - 1)) codeP witW
  cell : ∀ m < 5, fld (x 5) (blkO m + 17) 20 ≠ 0 → fld (x 0) (cellO m) 16 =
    (Ds.getD (fld (x 4) tO tW) D0).cellAt (V.n (fld (x 5) (blkO m + 17) 20 - 1))

/-- **Lane `A` is atom `a`'s but for its cells**: its kind and immediates (`AtomLaneOf`'s other fields). -/
def KindOf (A : ℕ) : Atom → Prop
  | .const _ c => fld A 0 5 = 1 ∧ fld A n0O 64 = Check.limbNat c 0 ∧ fld A n1O 64 = Check.limbNat c 1
  | .add .. => fld A 0 5 = 2
  | .mul .. => fld A 0 5 = 3
  | .copy .. => fld A 0 5 = 4
  | .load _ _ off => fld A 0 5 = 5 ∧ fld A n0O 64 = off
  | .assertEq .. => fld A 0 5 = 6
  | .assertNe .. => fld A 0 5 = 7
  | .rangeCheck .. => fld A 0 5 = 8
  | .assertInK .. => fld A 0 5 = 9
  | .touch .. => fld A 0 5 = 13
  | _ => False

/-- **The atom's lanes name it**: the atom lane `A` holds its kind and immediates, its VCELL blocks
`B` its values (`v + 1`). -/
def AtomVals (A B : ℕ) (a : Atom) : Prop :=
  KindOf A a ∧ ∀ m < a.vals.length, fld B (blkO m + 17) 20 = (a.vals.getD m default).idx + 1

end

/-! ## Soundness -/

public section

variable {w n m tb : ℕ}

theorem pinT_fits : pinT.fits ColAtom.atomW = true := by decide

theorem fld_xor_pow {x o k tb : ℕ} (h : tb < o ∨ o + k ≤ tb) : fld (x ^^^ 2 ^ tb) o k = fld x o k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Cols.testBit_fld, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < k
  · simp [hi, show tb ≠ o + i by omega]
  · simp [hi]

theorem fld_one_of_testBit {x tb : ℕ} : fld x tb 1 = (x.testBit tb).toNat := by
  rw [Cols.fld_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  cases h : (x / 2 ^ tb % 2 == 1) <;> simp_all

theorem lane_mod_mul {X k i : ℕ} (hi : i < k) : lane (X % 2 ^ (w * k)) w i = lane X w i := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_lane, Nat.testBit_mod_two_pow]
  by_cases hj : j < w
  · have : w * i + j < w * k := by
      have := Nat.mul_le_mul_left w (show i + 1 ≤ k by omega); rw [Nat.mul_succ] at this; omega
    simp [hj, this]
  · simp [hj]

/-- **A mapped column**: lane `i < 2^d` is `g` of `X`'s lane `i`. -/
theorem mapCol_spec {w w' : ℕ} (g : ℕ → ℕ → ℕ) : ∀ (d a X : ℕ), mapCol w w' g d a X < 2 ^ (w' * 2 ^ d) ∧
    ∀ i < 2 ^ d, lane (mapCol w w' g d a X) w' i = g (a + i) (lane X w i) % 2 ^ w'
  | 0, a, X => by
    refine ⟨?_, fun i hi ↦ ?_⟩
    · show g a (X % 2 ^ w) % 2 ^ w' < 2 ^ (w' * 2 ^ 0)
      rw [Nat.pow_zero, Nat.mul_one]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · obtain rfl : i = 0 := by simpa using hi
      show lane (g a (X % 2 ^ w) % 2 ^ w') w' 0 = _
      rw [lane_zero_right, lane_zero_right, Nat.mod_mod, Nat.add_zero]
  | d + 1, a, X => by
    obtain ⟨l1, l2⟩ := mapCol_spec (w := w) (w' := w') g d a (X % 2 ^ (w * 2 ^ d))
    obtain ⟨r1, r2⟩ := mapCol_spec (w := w) (w' := w') g d (a + 2 ^ d) (X >>> (w * 2 ^ d))
    have e : mapCol w w' g (d + 1) a X = mapCol w w' g d a (X % 2 ^ (w * 2 ^ d)) +
        mapCol w w' g d (a + 2 ^ d) (X >>> (w * 2 ^ d)) * 2 ^ (w' * 2 ^ d) := by
      show Nat.add _ (Nat.shiftLeft _ _) = _
      exact congrArg (Nat.add _) (Nat.shiftLeft_eq _ _)
    rw [e]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · have := add_mul_lt l1 r1
      rwa [← Nat.two_mul, ← Nat.pow_succ'] at this
    · rw [lane_add_mul l1]
      have hi' : i < 2 ^ d + 2 ^ d := by rw [Nat.pow_succ] at hi; omega
      split_ifs with h
      · rw [l2 i h, lane_mod_mul h]
      · rw [r2 (i - 2 ^ d) (by omega), lane_shiftRight_mul, Nat.sub_add_cancel (by omega), Nat.add_assoc,
          Nat.add_sub_cancel' (by omega)]

theorem memberE_spec (hw : 2 ≤ w) (htb : tb + 1 < w) {x : ℕ → ℕ} (h : LExp.evalLane w x (memberE tb) = 1)
    (h0 : x 0 < 2 ^ (w - 1)) (h1 : x 1 < 2 ^ (w - 1)) (h2 : x 2 = 1) (ht : (x 1).testBit tb = true) :
    x 0 ||| 2 ^ tb = x 1 := by
  have hw0 : 0 < w := by omega
  have hle : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hpw : 2 ^ tb < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have e0 : x 0 % 2 ^ w = x 0 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h0 hle)
  have e1 : x 1 % 2 ^ w = x 1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 hle)
  have e2 : x 2 % 2 ^ w % 2 = 1 := by rw [h2, Nat.one_mod_two_pow hw0]
  have e3 : x 1 >>> tb % 2 ^ 1 % 2 = 1 := by
    have := fld_one_of_testBit (x := x 1) (tb := tb)
    rw [ht] at this
    rw [Nat.pow_one, Nat.mod_mod]; exact this
  have e4 : 2 ^ tb % 2 ^ w = 2 ^ tb := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hpw hle)
  have e5 : (x 0 ||| 2 ^ tb) % 2 ^ (w - 1) = x 0 ||| 2 ^ tb := Nat.mod_eq_of_lt (Nat.or_lt_two_pow h0 hpw)
  have e6 : x 1 % 2 ^ (w - 1) = x 1 := Nat.mod_eq_of_lt h1
  simp only [memberE, LExp.evalLane, LExp.evalLane_eqE, e0, e1, e2, e3, e4, e5, e6, ↓reduceIte] at h
  by_contra hne
  simp [hne] at h

/-- **Every reader follows a member**: when the network orders the chunks `X` and the membership
check holds, every lane with the tag is a lane without it, with the tag set. -/
theorem member_spec (hw : 2 ≤ w) (hn : 0 < n) {st : List MStage} (hs : ∀ g ∈ st, g.s < w)
    (hsw : ∀ g ∈ st, g.swap = true) (htb : tb + 1 < w) {X : List ℕ} (hX : ∀ b < m, X.getD b 0 < 2 ^ (w * n))
    (hx : ∀ a < m * n, Chunks.lane X w n a < 2 ^ (w - 1)) (h : memberOkM w n m tb st X = true) :
    ∀ a < m * n, (Chunks.lane X w n a).testBit tb = true →
      ∃ c < m * n, Chunks.lane X w n c = Chunks.lane X w n a ^^^ 2 ^ tb := by
  have hw0 : 0 < w := by omega
  simp only [memberOkM, memberOk, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hok, h0, hc⟩ := h
  obtain ⟨σ, hin, hon, hrun⟩ := MNet.run_spec hw0 hn st hs hok
  obtain ⟨bY, rY⟩ := hrun X hX
  have hc := allOneM_spec hw hc
  set y := fun i ↦ Chunks.lane X w n (σ i)
  have hpw : 2 ^ tb < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hy : ∀ i < m * n, y i < 2 ^ (w - 1) := fun i hi ↦ hx _ (hin i hi)
  -- a reader's previous lane is it with or without the tag
  have step : ∀ i, i + 1 < m * n → (y (i + 1)).testBit tb = true → y i ||| 2 ^ tb = y (i + 1) := by
    intro i hi ht
    obtain ⟨h1, h2, h3⟩ := split_lt hn (show i < m * n by omega)
    have e0 : lane ((MNet.run w n m st X).getD (i / n) 0) w (i % n) = y i := by
      rw [← lane_chunks_add hn _ h2, h3]; exact rY i (by omega)
    have e1 : lane (nextChunk w n (MNet.run w n m st X) (i / n)) w (i % n) = y (i + 1) := by
      rw [lane_nextChunk hn (bY _ h1) h2, h3]; exact rY (i + 1) hi
    have e2 : lane (nextMask w n m (i / n)) w (i % n) = 1 := by
      rw [lane_nextMask hw0 h1 h2, h3]; simp [hi]
    have := memberE_spec hw htb (hc _ h1 _ h2)
      (by simp only [List.getD_cons_zero]; rw [e0]; exact hy i (by omega))
      (by simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [e1]; exact hy _ hi)
      (by simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [e2])
      (by simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [e1]; exact ht)
    simpa only [List.getD_cons_zero, List.getD_cons_succ, e0, e1] using this
  have bit_or : ∀ {x : ℕ}, x.testBit tb = true → x ||| 2 ^ tb = x := fun hx ↦ by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hj : tb = j
    · subst hj; simp [hx]
    · simp [hj]
  have bit_xor : ∀ {x : ℕ}, x.testBit tb = false → (x ||| 2 ^ tb) ^^^ 2 ^ tb = x := fun hx ↦ by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hj : tb = j
    · subst hj; simp [hx]
    · simp [hj]
  intro a ha ht
  have first : (y 0).testBit tb = false := by
    have e : y 0 = lane ((MNet.run w n m st X).getD 0 0) w 0 := by
      show Chunks.lane X w n (σ 0) = _
      rw [← rY 0 (by omega)]; simp [Chunks.lane]
    rw [e, lane_zero_right, Nat.testBit_mod_two_pow, decide_eq_true (by omega : tb < w), Bool.true_and]
    have := fld_one_of_testBit (x := (MNet.run w n m st X).getD 0 0) (tb := tb)
    rw [h0] at this
    cases hb : ((MNet.run w n m st X).getD 0 0).testBit tb
    · rfl
    · rw [hb] at this; exact absurd this (by decide)
  have back : ∀ i < m * n, (y i).testBit tb = true → ∃ i' < m * n, y i' = y i ^^^ 2 ^ tb := by
    intro i
    induction i with
    | zero => intro _ h; rw [first] at h; cases h
    | succ i ih =>
      intro hi ht
      have hs := step i hi ht
      cases hb : (y i).testBit tb
      · exact ⟨i, by omega, by rw [← hs, bit_xor hb]⟩
      · obtain ⟨i', h1, h2⟩ := ih (by omega) hb
        exact ⟨i', h1, by rw [h2, ← hs, bit_or hb]⟩
  obtain ⟨i, hi, rfl⟩ := hon hsw a ha
  obtain ⟨i', hi', e⟩ := back i hi ht
  exact ⟨σ i', hin i' hi', e⟩

theorem getD_append' (R T : List ℕ) (b : ℕ) :
    (R ++ T).getD b 0 = if b < R.length then R.getD b 0 else T.getD (b - R.length) 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]

theorem getD_mem {R : List ℕ} {b : ℕ} (h : b < R.length) : R.getD b 0 ∈ R := by
  rw [getD_lt h]; exact List.getElem_mem h

theorem fld_zero_left (o k : ℕ) : fld 0 o k = 0 := by
  rw [Cols.fld_eq, Nat.zero_shiftRight, Nat.zero_mod]

theorem readersOk_spec (hw : 2 ≤ w) {po pk : ℕ} {R : List ℕ} (h : readersOk w n tb po pk R = true) {r : ℕ}
    (hr : r ∈ R) : r < 2 ^ (w * n) ∧ ∀ j < n, lane r w j < 2 ^ (w - 1) ∧
      (fld (lane r w j) tb 1 = 0 → fld (lane r w j) po pk = 0) := by
  simp only [readersOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hf, ha⟩ := h
  obtain ⟨⟨h1, h2⟩, h3⟩ := ha r hr
  refine ⟨fits_iff.mp h1, fun j hj ↦ ⟨(guarded_iff (by omega)).mp h2 j hj, fun h0 ↦ ?_⟩⟩
  have := LTest.allOne_holds hw hf h3 j hj
  simp only [zeroTagT, holds_imp, holds, LNum.val, Bool.or_eq_true, Bool.not_eq_true', beq_false_iff,
    Nat.beq_eq] at this
  exact this.resolve_left (not_not.mpr h0)

/-- **Readers are rows**: when the readers `R` and the table `T` (whose lanes satisfy `P`) pass the
membership join, a reader lane with the tag and a key is a lane of `P` with the tag set. -/
theorem member_rows {P : ℕ → Prop} (hw : 2 ≤ w) (hn : 0 < n) {st : List MStage} (hst : stagesOk w st = true)
    (htb : tb + 1 < w) {po pk : ℕ} (hp : tb < po ∨ po + pk ≤ tb) {R T : List ℕ} (hm : R.length + T.length ≤ m)
    (hR : readersOk w n tb po pk R = true)
    (hT : ∀ b < T.length, T.getD b 0 < 2 ^ (w * n) ∧
      ∀ j < n, lane (T.getD b 0) w j < 2 ^ (w - 1) ∧ P (lane (T.getD b 0) w j))
    (h : memberOkM w n m tb st (R ++ T) = true) {r j : ℕ} (hr : r ∈ R) (hj : j < n)
    (ht : fld (lane r w j) tb 1 = 1) (hk : fld (lane r w j) po pk ≠ 0) : P (lane r w j ^^^ 2 ^ tb) := by
  simp only [stagesOk, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at hst
  have hb : ∀ b, (R ++ T).getD b 0 < 2 ^ (w * n) ∧ ∀ j < n, lane ((R ++ T).getD b 0) w j < 2 ^ (w - 1) := by
    intro b
    rw [getD_append']
    split_ifs with h1
    · have := readersOk_spec hw hR (getD_mem h1)
      exact ⟨this.1, fun j hj ↦ (this.2 j hj).1⟩
    · by_cases h2 : b - R.length < T.length
      · exact ⟨(hT _ h2).1, fun j hj ↦ ((hT _ h2).2 j hj).1⟩
      · rw [getD_ge (by omega)]
        exact ⟨Nat.two_pow_pos _, fun j _ ↦ by rw [lane_zero_left]; exact Nat.two_pow_pos _⟩
  obtain ⟨b, hbR, rfl⟩ : ∃ b < R.length, R.getD b 0 = r := by
    obtain ⟨b, hb, e⟩ := List.mem_iff_getElem.mp hr
    exact ⟨b, hb, by rw [getD_lt hb, e]⟩
  have hla : Chunks.lane (R ++ T) w n (n * b + j) = lane (R.getD b 0) w j := by
    rw [lane_chunks_add hn _ hj, getD_append']; simp only [hbR, ↓reduceIte]
  have htb' : (lane (R.getD b 0) w j).testBit tb = true := by
    have := fld_one_of_testBit (x := lane (R.getD b 0) w j) (tb := tb)
    rw [ht] at this
    cases hh : (lane (R.getD b 0) w j).testBit tb
    · rw [hh] at this; exact absurd this (by decide)
    · rfl
  obtain ⟨c, hc, hce⟩ := member_spec hw hn (fun g hg ↦ (hst g hg).1) (fun g hg ↦ (hst g hg).2) htb
    (fun b _ ↦ (hb b).1)
    (fun a ha ↦ by obtain ⟨_, h2, h3⟩ := split_lt hn ha; rw [← h3, lane_chunks_add hn _ h2]; exact (hb _).2 _ h2)
    h (n * b + j) (lt_mul_of (by omega) hj) (by rw [hla]; exact htb')
  rw [hla] at hce
  obtain ⟨_, c2, c3⟩ := split_lt hn hc
  rw [← c3, lane_chunks_add hn _ c2, getD_append'] at hce
  have hk' : fld (lane (R.getD b 0) w j ^^^ 2 ^ tb) po pk ≠ 0 := by rwa [fld_xor_pow hp]
  have ht' : fld (lane (R.getD b 0) w j ^^^ 2 ^ tb) tb 1 = 0 := by
    rw [fld_one_of_testBit, Nat.testBit_xor, Nat.testBit_two_pow_self, htb']; rfl
  split_ifs at hce with h1
  · have := ((readersOk_spec hw hR (getD_mem h1)).2 _ c2).2 (by rw [hce]; exact ht')
    exact absurd (by rw [← hce]; exact this) hk'
  · by_cases h2 : c / n - R.length < T.length
    · rw [← hce]; exact ((hT _ h2).2 _ c2).2
    · rw [getD_ge (by omega), lane_zero_left] at hce
      exact absurd (by rw [← hce]; exact fld_zero_left _ _) hk'

/-! ### Rows' fields -/

theorem codeRow_in (o y : ℕ) : Cols.put ((o + 1) % 2 ^ 20) codeP (fld y codeP witW) < 2 ^ 245 :=
  Nat.lt_of_lt_of_le (Cols.put_lt (Nat.mod_lt _ (Nat.two_pow_pos 20)) (fld_lt _ _ _))
    (Nat.pow_le_pow_right (by decide) (by decide))

theorem codeRow_lt (t o y : ℕ) : codeRow t o y < 2 ^ 255 :=
  Cols.put_lt (codeRow_in o y) (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem codeRow_word (t o y : ℕ) : fld (codeRow t o y) codeP witW = fld y codeP witW := by
  rw [codeRow, Cols.fld_put_lo (by decide)]
  show fld (Cols.put ((o + 1) % 2 ^ 20) 20 (fld y 20 witW)) 20 witW = fld y 20 witW
  rw [Cols.fld_put_hi0 (Nat.mod_lt _ (Nat.two_pow_pos 20)), Cols.fld_zero (fld_lt _ _ _)]

theorem codeRow_off (t o y : ℕ) : fld (codeRow t o y) 0 20 = (o + 1) % 2 ^ 20 := by
  rw [codeRow, Cols.fld_put_lo (by decide), Cols.fld_put_lo (by decide), Cols.fld_zero (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem codeRow_fn (t o y : ℕ) : fld (codeRow t o y) 245 tW = t % 2 ^ tW := by
  rw [codeRow, Cols.fld_put_hi0 (codeRow_in o y), Cols.fld_zero (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem cellAt_lt (D : LCert) (v : V) : D.cellAt v < 2 ^ 16 := Packed.lane_lt _ _ _

theorem cellRow_lt (t v c : ℕ) : cellRow t v c < 2 ^ 47 :=
  Cols.put_lt (Cols.put_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 16)) (by decide))
    (Nat.mod_lt _ (Nat.two_pow_pos _))) (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem cellRow_cell (t v c : ℕ) : fld (cellRow t v c) 0 16 = c % 2 ^ 16 := by
  rw [cellRow, Cols.fld_put_lo (by decide), Cols.fld_put_lo (by decide), Cols.fld_zero (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem cellRow_val (t v c : ℕ) : fld (cellRow t v c) 17 20 = (v + 1) % 2 ^ 20 := by
  have hA : c % 2 ^ 16 < 2 ^ 17 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 16)) (by decide)
  rw [cellRow, Cols.fld_put_lo (by decide), Cols.fld_put_hi0 hA, Cols.fld_zero (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem cellRow_fn (t v c : ℕ) : fld (cellRow t v c) 37 tW = t % 2 ^ tW := by
  have hA : c % 2 ^ 16 < 2 ^ 17 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 16)) (by decide)
  rw [cellRow, Cols.fld_put_hi0 (Cols.put_lt hA (Nat.mod_lt _ (Nat.two_pow_pos 20))),
    Cols.fld_zero (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem codeRowK_eq (t o y : ℕ) : codeRowK t o y = codeRow t o y := rfl

theorem cellRowK_eq (t v c : ℕ) : cellRowK t v c = cellRow t v c := rfl

theorem codeRow_mod (t o y : ℕ) : codeRow t o (y % 2 ^ 256) = codeRow t o y := by
  have e : fld (y % 2 ^ 256) codeP witW = fld y codeP witW := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Cols.testBit_fld, Nat.testBit_mod_two_pow]
    by_cases hi : i < witW
    · simp [hi, show codeP + i < 256 by unfold codeP witW at *; omega]
    · simp [hi]
  rw [codeRow, codeRow, e]

theorem cellRow_mod (t v c : ℕ) : cellRow t v (c % 2 ^ 64) = cellRow t v c := by
  simp only [cellRow, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 16 ≤ 64 by decide))]

/-- A key of 20 bits with `+ 1` taken mod `2^20` and nonzero names `x - 1`. -/
theorem succ_mod {o u : ℕ} (ho : o < 2 ^ 20) (h : (o + 1) % 2 ^ 20 = u) (hu : u ≠ 0) : o = u - 1 := by
  by_cases e : o + 1 < 2 ^ 20
  · rw [Nat.mod_eq_of_lt e] at h; omega
  · have : o + 1 = 2 ^ 20 := by omega
    rw [this, Nat.mod_self] at h; omega

/-! ### The tables' segments -/

theorem lane_lane {x w c a b : ℕ} (hb : b < c) : lane x w (c * a + b) = lane (lane x (w * c) a) w b := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_lane]
  by_cases hj : j < w
  · have h1 : w * b + j < w * c := by
      have := Nat.mul_le_mul_left w (show b + 1 ≤ c by omega); rw [Nat.mul_succ] at this; omega
    have h2 : w * (c * a + b) + j = w * c * a + (w * b + j) := by rw [Nat.mul_add, Nat.mul_assoc]; omega
    simp [hj, h1, h2]
  · simp [hj]

/-- **Columns one after the other**: each lane is one of a column's, or zero past them. -/
theorem catCols_spec {w : ℕ} {Q : ℕ → Prop} : ∀ cs : List (ℕ × ℕ),
    (∀ p ∈ cs, p.2 < 2 ^ (w * p.1) ∧ ∀ j < p.1, Q (lane p.2 w j)) →
    catCols w cs < 2 ^ (w * cs.foldr (fun p a ↦ p.1 + a) 0) ∧
      ∀ j, lane (catCols w cs) w j = 0 ∨ Q (lane (catCols w cs) w j)
  | [], _ => ⟨by show 0 < _; exact Nat.two_pow_pos _, fun j ↦ Or.inl (lane_zero_left _ _)⟩
  | p :: cs, h => by
    obtain ⟨b, q⟩ := catCols_spec cs fun p' hp ↦ h p' (List.mem_cons_of_mem _ hp)
    obtain ⟨hp1, hp2⟩ := h p List.mem_cons_self
    have e : catCols w (p :: cs) = p.2 + catCols w cs * 2 ^ (w * p.1) := rfl
    rw [e, List.foldr_cons]
    refine ⟨add_mul_lt hp1 b, fun j ↦ ?_⟩
    rw [lane_add_mul hp1]
    split_ifs with hj
    · exact Or.inr (hp2 j hj)
    · exact q _

theorem max_two_pow (d : ℕ) : max 1 (2 * (2 ^ d / 2)) = 2 ^ d := by
  cases d with
  | zero => rfl
  | succ d => rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide), Nat.mul_comm, max_eq_right (Nat.one_le_two_pow.trans (Nat.le_mul_of_pos_right _ (by decide)))]

/-- **A segment's lanes**: lane `j` of a segment of a tree passing `treeOk` is `g` of its offset and
the tree's lane there. -/
theorem segCol_spec {W w' e : ℕ} (g : ℕ → ℕ → ℕ) {t : RTree} {h tt k i : ℕ} (ht : RTree.treeOk t h = true)
    (hs : segOk (2 ^ e) h tt k i = true) :
    segCol W w' e g t h k i < 2 ^ (w' * (2 ^ e * 2 ^ k)) ∧ ∀ j < 2 ^ e * 2 ^ k,
      lane (segCol W w' e g t h k i) w' j = g (2 ^ e * i + j) (RTree.get W (2 ^ e) h t (2 ^ e * i + j) % 2 ^ w') % 2 ^ w' := by
  obtain ⟨dt, hcomp, rfl⟩ := RTree.treeOk_complete t h ht
  simp only [segOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, max_two_pow] at hs
  obtain ⟨⟨⟨⟨-, hk⟩, hdvd⟩, hi⟩, -⟩ := hs
  have hk' : k ≤ dt := (Nat.pow_le_pow_iff_right (by decide)).mp hk
  obtain ⟨hsub, hch⟩ := RTree.sub_spec dt t hcomp k hk' i (Nat.dvd_of_mod_eq_zero hdvd) hi
  obtain ⟨cb, cl⟩ := RTree.col_spec (w := w' * 2 ^ e) (mapCol W w' (fun _ y ↦ y) e 0) k _ hsub
  have he : 2 ^ e * 2 ^ k = 2 ^ (k + e) := by rw [Nat.pow_add, Nat.mul_comm]
  obtain ⟨ob, ol⟩ := mapCol_spec (w := w') (w' := w') g (k + e) (2 ^ e * i)
    (RTree.col (w' * 2 ^ e) (mapCol W w' (fun _ y ↦ y) e 0) (RTree.sub t (2 ^ dt / 2) (2 ^ k) i) (2 ^ k / 2))
  refine ⟨by rw [he]; exact ob, fun j hj ↦ ?_⟩
  have hc : 0 < 2 ^ e := Nat.two_pow_pos e
  have hq : j / 2 ^ e < 2 ^ k := (Nat.div_lt_iff_lt_mul hc).mpr (by rw [Nat.mul_comm]; exact hj)
  rw [segCol, ol j (by rw [← he]; exact hj)]
  have hjq : j = 2 ^ e * (j / 2 ^ e) + j % 2 ^ e := (Nat.div_add_mod j (2 ^ e)).symm
  obtain ⟨fb, fl⟩ := mapCol_spec (w := W) (w' := w') (fun _ y ↦ y) e 0 (RTree.chunk t (2 ^ dt / 2) (i + j / 2 ^ e))
  have hl : lane (RTree.col (w' * 2 ^ e) (mapCol W w' (fun _ y ↦ y) e 0) (RTree.sub t (2 ^ dt / 2) (2 ^ k) i)
      (2 ^ k / 2)) w' j = RTree.get W (2 ^ e) (2 ^ dt / 2) t (2 ^ e * i + j) % 2 ^ w' := by
    conv_lhs => rw [hjq]
    rw [lane_lane (Nat.mod_lt _ hc), cl _ hq, hch _ hq, Nat.mod_eq_of_lt fb, fl _ (Nat.mod_lt _ hc)]
    have h1 : (2 ^ e * i + j) / 2 ^ e = i + j / 2 ^ e := Nat.mul_add_div hc i j
    have h2 : (2 ^ e * i + j) % 2 ^ e = j % 2 ^ e := by rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    show _ = lane (RTree.chunk t (2 ^ dt / 2) ((2 ^ e * i + j) / 2 ^ e)) W ((2 ^ e * i + j) % 2 ^ e) % 2 ^ w'
    rw [h1, h2]
  rw [hl]

theorem getD_mem_cons {α : Type} {Ds : List α} {D0 : α} (t : ℕ) : Ds.getD t D0 ∈ D0 :: Ds := by
  by_cases h : t < Ds.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.mem_cons_of_mem _ (List.getElem_mem h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact List.mem_cons_self

/-- A CODE row of the certificates: offset `o` of function `t`. -/
def CodeRowOf (Ds : List LCert) (D0 : LCert) (y : ℕ) : Prop :=
  ∃ t o, t < 2 ^ tW ∧ o < 2 ^ 20 ∧ y = codeRow t o ((Ds.getD t D0).lane o)

/-- A VCELL row of the certificates: value `v` of function `t`. -/
def CellRowOf (Ds : List LCert) (D0 : LCert) (y : ℕ) : Prop :=
  ∃ t v, t < 2 ^ tW ∧ v < 2 ^ 20 ∧ y = cellRow t v ((Ds.getD t D0).cellAt (V.n v))

theorem segs_sum {c : ℕ} {f : ℕ → ℕ → ℕ → ℕ} (segs : List (ℕ × ℕ × ℕ)) :
    (segs.map fun s ↦ (c * 2 ^ s.2.1, f s.1 s.2.1 s.2.2)).foldr (fun p a ↦ p.1 + a) 0 =
      segs.foldr (fun s a ↦ c * 2 ^ s.2.1 + a) 0 := by
  induction segs with
  | nil => rfl
  | cons s segs ih => simp only [List.map_cons, List.foldr_cons, ih]

/-- **A CODE table chunk's lanes** are zero or rows of the certificates. -/
theorem codeTab_rows {Ds : List LCert} {D0 : LCert} {n : ℕ} {segs : List (ℕ × ℕ × ℕ)}
    (htr : (D0 :: Ds).all (fun D ↦ RTree.treeOk D.code D.hc) = true)
    (hs : segsOk 16 n (fun t ↦ (Ds.getD t D0).hc) segs = true) :
    codeTab Ds D0 segs < 2 ^ (256 * n) ∧ ∀ j, lane (codeTab Ds D0 segs) 256 j < 2 ^ (256 - 1) ∧
      (lane (codeTab Ds D0 segs) 256 j = 0 ∨ CodeRowOf Ds D0 (lane (codeTab Ds D0 segs) 256 j)) := by
  simp only [segsOk, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hs
  rw [List.all_eq_true] at htr
  unfold codeTab
  obtain ⟨b, q⟩ := catCols_spec (w := 256) (Q := CodeRowOf Ds D0)
    (segs.map fun s ↦ (16 * 2 ^ s.2.1, codeSeg Ds D0 s.1 s.2.1 s.2.2)) (by
      intro p hp
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hp
      have ht := htr _ (getD_mem_cons s.1)
      have hso := hs.2 s hs'
      obtain ⟨sb, sl⟩ := segCol_spec (W := codeW) (w' := 256) (e := 4) (codeRowK s.1) ht hso
      simp only [segOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hso
      refine ⟨sb, fun j hj ↦ ⟨s.1, 16 * s.2.2 + j, hso.1.1.1.1, by omega, ?_⟩⟩
      show lane (segCol codeW 256 4 (codeRowK s.1) _ _ _ _) 256 j = _
      rw [sl j hj, codeRowK_eq, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (codeRow_lt _ _ _) (by decide)), codeRow_mod]
      rfl)
  rw [segs_sum] at b
  refine ⟨?_, fun j ↦ ⟨?_, q j⟩⟩
  · exact Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs.1))
  · rcases q j with h | ⟨t, o, -, -, h⟩
    · rw [h]; exact Nat.two_pow_pos _
    · rw [h]; exact codeRow_lt _ _ _

/-- **A VCELL table chunk's lanes** are zero or rows of the certificates. -/
theorem cellTab_rows {Ds : List LCert} {D0 : LCert} {n : ℕ} {segs : List (ℕ × ℕ × ℕ)}
    (htr : (D0 :: Ds).all (fun D ↦ RTree.treeOk D.cells D.hv) = true)
    (hs : segsOk 256 n (fun t ↦ (Ds.getD t D0).hv) segs = true) :
    cellTab Ds D0 segs < 2 ^ (64 * n) ∧ ∀ j, lane (cellTab Ds D0 segs) 64 j < 2 ^ (64 - 1) ∧
      (lane (cellTab Ds D0 segs) 64 j = 0 ∨ CellRowOf Ds D0 (lane (cellTab Ds D0 segs) 64 j)) := by
  simp only [segsOk, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hs
  rw [List.all_eq_true] at htr
  unfold cellTab
  obtain ⟨b, q⟩ := catCols_spec (w := 64) (Q := CellRowOf Ds D0)
    (segs.map fun s ↦ (256 * 2 ^ s.2.1, cellSeg Ds D0 s.1 s.2.1 s.2.2)) (by
      intro p hp
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hp
      have ht := htr _ (getD_mem_cons s.1)
      have hso := hs.2 s hs'
      obtain ⟨sb, sl⟩ := segCol_spec (W := cellW) (w' := 64) (e := 8) (cellRowK s.1) ht hso
      simp only [segOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hso
      refine ⟨sb, fun j hj ↦ ⟨s.1, 256 * s.2.2 + j, hso.1.1.1.1, by omega, ?_⟩⟩
      show lane (segCol cellW 64 8 (cellRowK s.1) _ _ _ _) 64 j = _
      rw [sl j hj, cellRowK_eq, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (cellRow_lt _ _ _) (by decide)), cellRow_mod]
      rfl)
  rw [segs_sum] at b
  refine ⟨?_, fun j ↦ ⟨?_, q j⟩⟩
  · exact Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs.1))
  · rcases q j with h | ⟨t, v, -, -, h⟩
    · rw [h]; exact Nat.two_pow_pos _
    · rw [h]; exact Nat.lt_of_lt_of_le (cellRow_lt _ _ _) (by decide)

theorem tabs_ok {w n : ℕ} {P : ℕ → Prop} {f : List (ℕ × ℕ × ℕ) → ℕ} {T : List (List (ℕ × ℕ × ℕ))}
    (h : ∀ segs ∈ T, f segs < 2 ^ (w * n) ∧ ∀ j, lane (f segs) w j < 2 ^ (w - 1) ∧ P (lane (f segs) w j)) :
    ∀ b < (T.map f).length, (T.map f).getD b 0 < 2 ^ (w * n) ∧
      ∀ j < n, lane ((T.map f).getD b 0) w j < 2 ^ (w - 1) ∧ P (lane ((T.map f).getD b 0) w j) := by
  intro b hb
  have hb' : b < T.length := by simpa using hb
  rw [getD_lt hb, List.getElem_map]
  obtain ⟨h1, h2⟩ := h _ (List.getElem_mem hb')
  exact ⟨h1, fun j _ ↦ h2 j⟩

/-! ### The joins' readers -/

/-- **The CODE join's readers**: a word `W k` of lane `i` with the tag and a key `w ≠ 0` holds the code
lane at `w - 1` of the function its key names. -/
theorem code_read {Ds : List LCert} {D0 : LCert} {d m : ℕ} {st : List MStage} {W : ℕ → ℕ} {S : List ℕ}
    {T : List (List (ℕ × ℕ × ℕ))} (h : codeJoinOk Ds D0 d m st W S T = true) {k i : ℕ} (hk : k < 3) (hi : i < 2 ^ d)
    (ht : fld (lane (W k) 256 i) 244 1 = 1) (hw : fld (lane (W k) 256 i) 0 20 ≠ 0) :
    fld (lane (W k) 256 i) codeP witW = fld ((Ds.getD (fld (lane (W k) 256 i) 245 tW) D0).lane
      (fld (lane (W k) 256 i) 0 20 - 1)) codeP witW := by
  simp only [codeJoinOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hS, hm⟩, hst⟩, hR⟩, htr⟩, hT⟩, hj⟩ := h
  have hkS : k ∈ S := by
    have := List.all_eq_true.mp hS k (List.mem_range.mpr hk)
    simp only [Bool.or_eq_true, List.contains_iff_mem, Nat.beq_eq] at this
    rcases this with h | h
    · exact h
    · rw [h, lane_zero_left, fld_zero_left] at ht; exact absurd ht (by decide)
  rcases member_rows (P := fun y ↦ y = 0 ∨ CodeRowOf Ds D0 y) (by decide) (Nat.two_pow_pos d) hst
    (by decide) (Or.inr (by decide)) (by simpa using hm) hR
    (tabs_ok (w := 256) (n := 2 ^ d) (P := fun y ↦ y = 0 ∨ CodeRowOf Ds D0 y) (f := codeTab Ds D0) fun segs hs ↦ codeTab_rows htr (List.all_eq_true.mp hT segs hs)) hj (List.mem_map_of_mem hkS) hi ht hw with h0 | ⟨t, o, htw, ho, hx⟩
  · have := congrArg (fld · 0 20) h0
    simp only [fld_xor_pow (Or.inr (show 0 + 20 ≤ 244 by decide)), fld_zero_left] at this
    exact absurd this hw
  have e1 := codeRow_word t o ((Ds.getD t D0).lane o)
  have e2 := codeRow_off t o ((Ds.getD t D0).lane o)
  have e3 := codeRow_fn t o ((Ds.getD t D0).lane o)
  rw [← hx, fld_xor_pow (Or.inr (by decide))] at e1
  rw [← hx, fld_xor_pow (Or.inr (by decide))] at e2
  rw [← hx, fld_xor_pow (Or.inl (by decide)), Nat.mod_eq_of_lt htw] at e3
  rw [e1, e3, ← succ_mod ho e2.symm hw]

theorem fld_or (x y o k : ℕ) : fld (x ||| y) o k = fld x o k ||| fld y o k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Cols.testBit_fld, Nat.testBit_or]
  cases decide (i < k) <;> simp

theorem fld_of_lt {x o k : ℕ} (h : x < 2 ^ o) : fld x o k = 0 := by
  rw [Cols.fld_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- **The VCELL join's readers**: operand `o` of atom lane `i`, whose VCELL block has clear low bits,
the tag and a key `v + 1 ≠ 0`, holds the cell of `v` of the function the block names. -/
theorem cell_read {Ds : List LCert} {D0 : LCert} {N d m : ℕ} {st : List MStage} {A B : ℕ} {S : List ℕ}
    {T : List (List (ℕ × ℕ × ℕ))} (h : cellJoinOk Ds D0 N d m st A B S T = true) {o i : ℕ} (ho : o < 5) (hi : i < N)
    (hz : fld (lane B 256 i) (blkO o) 16 = 0) (ht : fld (lane B 256 i) (blkO o + 16) 1 = 1)
    (hv : fld (lane B 256 i) (blkO o + 17) 20 ≠ 0) :
    fld (lane A 256 i) (cellO o) 16 = (Ds.getD (fld (lane B 256 i) (blkO o + 37) tW) D0).cellAt
      (V.n (fld (lane B 256 i) (blkO o + 17) 20 - 1)) := by
  simp only [cellJoinOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hN, hS⟩, hm⟩, hst⟩, hR⟩, htr⟩, hT⟩, hj⟩ := h
  have hoS : o ∈ S := by
    have := List.all_eq_true.mp hS o (List.mem_range.mpr ho)
    simp only [Bool.or_eq_true, List.contains_iff_mem, Nat.beq_eq] at this
    rcases this with h | h
    · exact h
    · have e := congrArg (lane · 256 i) h
      simp only [cellKeys, lane_zero_left] at e
      rw [(LExp.evalCol_spec (n := N) (by decide) _ _).2 i hi] at e
      simp only [LExp.evalLane, Nat.mod_eq_of_lt (lane_lt _ _ _)] at e
      exact absurd e hv
  have small : fld (lane A 256 i) (cellO o) 16 < 2 ^ 16 := fld_lt _ _ _
  have hy : lane (cellReader N d A B o) 64 i = fld (lane A 256 i) (cellO o) 16 ||| fld (lane B 256 i) (blkO o) 47 := by
    unfold cellReader
    rw [(mapCol_spec (w := 256) (w' := 64) (fun _ x ↦ x) d 0 _).2 i (by omega),
      ((LExp.evalCol_spec (n := N) (by decide) _ (cellReadE o)).2 i hi)]
    simp only [cellReadE, LExp.evalLane, List.getD_cons_zero, List.getD_cons_succ,
      Nat.mod_eq_of_lt (lane_lt _ _ _)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.or_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (by decide))) (fld_lt _ _ _)) (Nat.pow_le_pow_right (by decide) (by decide)))
  have hs : fld (lane A 256 i) (cellO o) 16 < 2 ^ 16 := small
  have y0 : fld (lane (cellReader N d A B o) 64 i) 0 16 = fld (lane A 256 i) (cellO o) 16 := by
    rw [hy, fld_or, Cols.fld_fld (x := lane B 256 i) (show 0 + 16 ≤ 47 by decide), Nat.add_zero, hz, Nat.or_zero,
      Cols.fld_zero hs]
  have hs' : fld (lane A 256 i) (cellO o) 16 < 2 ^ 16 := hs
  have y16 : fld (lane (cellReader N d A B o) 64 i) 16 1 = 1 := by
    rw [hy, fld_or, fld_of_lt hs', Cols.fld_fld (by decide), Nat.zero_or, ht]
  have y17 : fld (lane (cellReader N d A B o) 64 i) 17 20 = fld (lane B 256 i) (blkO o + 17) 20 := by
    rw [hy, fld_or, fld_of_lt (Nat.lt_of_lt_of_le hs' (Nat.pow_le_pow_right (by decide) (by decide))),
      Cols.fld_fld (by decide), Nat.zero_or]
  have y37 : fld (lane (cellReader N d A B o) 64 i) 37 tW = fld (lane B 256 i) (blkO o + 37) tW := by
    rw [hy, fld_or, fld_of_lt (Nat.lt_of_lt_of_le hs' (Nat.pow_le_pow_right (by decide) (by decide))),
      Cols.fld_fld (by decide), Nat.zero_or]
  rcases member_rows (P := fun y ↦ y = 0 ∨ CellRowOf Ds D0 y) (by decide) (Nat.two_pow_pos d) hst
    (by decide) (Or.inl (by decide)) (by simpa using hm) hR
    (tabs_ok (w := 64) (n := 2 ^ d) (P := fun y ↦ y = 0 ∨ CellRowOf Ds D0 y) (f := cellTab Ds D0) fun segs hs ↦ cellTab_rows htr (List.all_eq_true.mp hT segs hs)) hj (List.mem_map_of_mem hoS) (by omega) y16 (by rw [y17]; exact hv) with h0 | ⟨t, v, htw, hv', hx⟩
  · have := congrArg (fld · 17 20) h0
    simp only [fld_xor_pow (Or.inl (show 16 < 17 by decide)), fld_zero_left, y17] at this
    exact absurd this hv
  have e1 := cellRow_cell t v ((Ds.getD t D0).cellAt (V.n v))
  have e2 := cellRow_val t v ((Ds.getD t D0).cellAt (V.n v))
  have e3 := cellRow_fn t v ((Ds.getD t D0).cellAt (V.n v))
  rw [← hx, fld_xor_pow (Or.inr (by decide)), y0, Nat.mod_eq_of_lt (cellAt_lt _ _)] at e1
  rw [← hx, fld_xor_pow (Or.inl (by decide)), y17] at e2
  rw [← hx, fld_xor_pow (Or.inl (by decide)), y37, Nat.mod_eq_of_lt htw] at e3
  rw [e1, e3, ← succ_mod hv' e2.symm hv]

/-- **The joins give every atom lane its reads**: when the pins, the CODE join and the VCELL join of
`N` atom lanes `X` (`ColAtom`'s five columns and the VCELL blocks, column `5`) pass, every lane is
joined. -/
theorem joinedAt_of {Ds : List LCert} {D0 : LCert} {N d mc mv : ℕ} {stc stv : List MStage} {S Sv : List ℕ}
    {Tc Tv : List (List (ℕ × ℕ × ℕ))}
    {X : ℕ → ℕ} (hp : allOne ColAtom.atomW N X pinT.toL = true)
    (hc : codeJoinOk Ds D0 d mc stc (fun k ↦ X (1 + k)) S Tc = true)
    (hv : cellJoinOk Ds D0 N d mv stv (X 0) (X 5) Sv Tv = true) :
    ∀ i < N, JoinedAt Ds D0 (fun k ↦ lane (X k) ColAtom.atomW i) := by
  intro i hi
  have hN : N ≤ 2 ^ d := by
    simp only [cellJoinOk, Bool.and_eq_true, Nat.ble_eq] at hv; exact hv.1.1.1.1.1.1.1
  have hpin := LTest.allOne_holds (by decide) pinT_fits hp i hi
  simp only [pinT, holds_all, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hpin
  obtain ⟨w0, w1, w2, v0, v1, v2, v3, v4⟩ := hpin
  have hW : ∀ k < 3, (pinW k).holds (fun k ↦ lane (X k) ColAtom.atomW i) = true := by
    intro k hk
    match k, hk with
    | 0, _ => exact w0
    | 1, _ => exact w1
    | 2, _ => exact w2
  have hV : ∀ m < 5, (pinV m).holds (fun k ↦ lane (X k) ColAtom.atomW i) = true := by
    intro m hm
    match m, hm with
    | 0, _ => exact v0
    | 1, _ => exact v1
    | 2, _ => exact v2
    | 3, _ => exact v3
    | 4, _ => exact v4
  constructor
  · intro k hk hw
    simp only [ColAtom.atomW] at hw ⊢
    have h := hW k hk
    simp only [pinW, holds_imp, holds_all, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      holds, LNum.val, witN, tN, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, ColAtom.atomW] at h
    obtain ⟨h1, h2, h3⟩ := h.resolve_left (by simpa using hw)
    have := code_read hc hk (Nat.lt_of_lt_of_le hi hN) h1 (by rw [h2]; exact hw)
    rwa [h2, h3] at this
  · intro m hm hu
    simp only [ColAtom.atomW] at hu ⊢
    have h := hV m hm
    simp only [pinV, holds_imp, holds_all, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      holds, LNum.val, tN, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, ColAtom.atomW] at h
    obtain ⟨h0, h'⟩ := h
    obtain ⟨h1, h2⟩ := h'.resolve_left (by simpa using hu)
    have := cell_read hv hm hi h0 h1 hu
    rwa [h2] at this

/-- **`ReadsOf.word` from the joins**, for the record `r` whose witnesses the pointer lane holds, in the
certificate the lane names. -/
theorem readsOf_word {Ds : List LCert} {D0 : LCert} {x : ℕ → ℕ} (hj : JoinedAt Ds D0 x) {D : LCert} {r : AtomRec}
    (hD : Ds.getD (fld (x 4) tO tW) D0 = D) (hw : ∀ k < 3, fld (x 4) (20 * k) 20 = r.wit k) :
    ∀ k < 3, r.wit k ≠ 0 → fld (x (1 + k)) codeP witW = fld (Cols.codeData D (r.wit k - 1)) codeP witW := fun k hk h ↦ by
  have := hj.word k hk (by rw [hw k hk]; exact h)
  rwa [hD, hw k hk] at this

/-- **`AtomLaneOf` from the joins**: a joined lane naming atom `a` (`AtomVals`) holds its cells, its
function's (`D.cellAt`). -/
theorem atomLaneOf_of {Ds : List LCert} {D0 : LCert} {x : ℕ → ℕ} (hj : JoinedAt Ds D0 x) {a : Atom}
    (ha : AtomVals (x 0) (x 5) a) : AtomLaneOf (Ds.getD (fld (x 4) tO tW) D0).cellAt (x 0) a := by
  obtain ⟨hk, hv⟩ := ha
  have c : ∀ m < a.vals.length, m < 5 →
      fld (x 0) (cellO m) 16 = (Ds.getD (fld (x 4) tO tW) D0).cellAt (a.vals.getD m default) := by
    intro m hm h5
    rw [hj.cell m h5 (by rw [hv m hm]; omega), hv m hm, Nat.add_sub_cancel]
    rfl
  cases a with
  | const => exact ⟨hk.1, c 0 (by simp [Atom.vals]) (by decide), hk.2.1, hk.2.2⟩
  | add => exact ⟨hk, c 0 (by simp [Atom.vals]) (by decide), c 1 (by simp [Atom.vals]) (by decide),
      c 2 (by simp [Atom.vals]) (by decide)⟩
  | mul => exact ⟨hk, c 0 (by simp [Atom.vals]) (by decide), c 1 (by simp [Atom.vals]) (by decide),
      c 2 (by simp [Atom.vals]) (by decide)⟩
  | copy => exact ⟨hk, c 0 (by simp [Atom.vals]) (by decide), c 1 (by simp [Atom.vals]) (by decide)⟩
  | load => exact ⟨hk.1, c 0 (by simp [Atom.vals]) (by decide), c 1 (by simp [Atom.vals]) (by decide), hk.2⟩
  | assertEq => exact ⟨hk, c 0 (by simp [Atom.vals]) (by decide), c 1 (by simp [Atom.vals]) (by decide)⟩
  | assertNe => exact ⟨hk, c 0 (by simp [Atom.vals]) (by decide), c 1 (by simp [Atom.vals]) (by decide),
      c 2 (by simp [Atom.vals]) (by decide)⟩
  | rangeCheck => exact ⟨hk, c 0 (by simp [Atom.vals]) (by decide), c 1 (by simp [Atom.vals]) (by decide),
      c 2 (by simp [Atom.vals]) (by decide), c 3 (by simp [Atom.vals]) (by decide),
      c 4 (by simp [Atom.vals]) (by decide)⟩
  | assertInK => exact ⟨hk, c 0 (by simp [Atom.vals]) (by decide), c 1 (by simp [Atom.vals]) (by decide)⟩
  | touch => exact ⟨hk, c 0 (by simp [Atom.vals]) (by decide), c 1 (by simp [Atom.vals]) (by decide)⟩
  | keccak => exact hk.elim
  | frameAddr => exact hk.elim
  | hint => exact hk.elim

end

end LeanVM.Guest.Local.ColJoin
