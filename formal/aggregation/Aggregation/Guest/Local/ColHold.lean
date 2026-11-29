/-
  Aggregation.Guest.Local.ColHold

  The columnar atom check's lanes read off the local certificates' statement records by position,
  and what the check gives there: every atom a record names holds (`LCert.HoldRange`).
-/

module

public import Aggregation.Guest.Local.ColJoin
public import Aggregation.Guest.Local.ColPass
public import Aggregation.Guest.Packed.ListCol
public import Aggregation.Guest.Packed.Narrow

/-!
# The atom lanes, read off the records

The columnar atom test (`ColAtom.atomT`) and its joins (`ColJoin`) read, at each lane, an atom lane
(column `0`), witness words (`1` to `3`), a pointer lane (`4`) and VCELL blocks (`5`). Here a chunk
of lanes is **segments** `(t, a, len)`: the statement records of function `Ds[t]` at positions
`a` to `a + len`, one lane each, in order. Columns `0`, `4` and `5` are computed from the records
(`colsOf`): each chunk of `stmtC` slots of `stmtS` is mapped to its slots' lanes (`fAtom`, `fPtr`,
`fVcs`) by a few operations on the whole chunk (`laneC`, its fields' formulas lane by lane
`Packed.IsPack`) and narrowed to `256` bits (`chunkCol`, `Packed.narrowCol`); a segment's chunks are
joined by a binary counter (`Packed.listCol`) and cut to its positions (`slotColW`), the segments
one after the other (`ColJoin.catCols`). A lane is the record's fields moved, so it means what the
record does; the witness words are claims the CODE join ties (`ColJoin.JoinedAt`).

`chunk_hold`: when the test, the pins and the joins pass on such columns, every segment's
positions hold (`LCert.HoldRange`): an atom a position's record names (`AtomNames`, which the walk
checks) holds on its witnesses at the record's `cs` and `lim`. A lane gets a mark in its top bit
(`mark`), so that the counter's rows are nonzero; no test reads it.
-/

namespace LeanVM.Guest.Local.ColHold

open LeanVM.Guest.Packed LeanVM.Guest.Core LeanVM.Guest.Local LeanVM.Guest.Local.ColAtom
open LeanVM.Guest.Local.ColJoin LTest

@[expose] public section

/-! ## The lanes -/

/-- A lane's mark: its top bit (bit `255`), over its other bits. -/
def mark (x : ℕ) : ℕ := Nat.lor (Nat.mod x (Nat.pow 2 255)) (Nat.pow 2 255)

/-- The record in slot `y`. -/
def recOf (y : ℕ) : ℕ := Nat.shiftRight y stmtP

/-- **The atom lane** of slot `y` (`ColAtom`'s column `0`): the kind plus one (`0` for a control
statement), the cells, the immediates. -/
def fAtom (y : ℕ) : ℕ :=
  mark (Cols.put (Cols.put (Cols.put ((fld (recOf y) 0 4 + 1) * (1 - fld (recOf y) 228 1)) 5 (fld (recOf y) 4 80))
    85 (rN0 (recOf y))) 149 (rN1 (recOf y)))

/-- **The pointer lane** of slot `y` (`ColAtom`'s column `4`), of a function of `n` offsets and
index `t`: the witnesses (none for a control statement), `cs`, `lim`, `n` and `t`. -/
def fPtr (n t y : ℕ) : ℕ :=
  mark (Cols.put (Cols.put (Cols.put (Cols.put (fld (recOf y) 120 60 * (1 - fld (recOf y) 228 1)) 60 (rCs (recOf y)))
    80 (rLim (recOf y))) 100 (n % 2 ^ 20)) tO (t % 2 ^ tW))

/-- A VCELL block of key `u` of function `t`: zero, the tag (whether `u ≠ 0`), `u` and `t` if tagged. -/
def vblk (t u : ℕ) : ℕ := Cols.put (Cols.put (Cols.put 0 16 (1 - (1 - u))) 17 (u % 2 ^ 20)) 37 (t % 2 ^ tW * (1 - (1 - u)))

/-- **The VCELL blocks** of slot `y` (`ColJoin`'s column `5`), of function `t`: a block per key. -/
def fVcs (t y : ℕ) : ℕ :=
  mark (Cols.put (Cols.put (Cols.put (Cols.put (vblk t (rKey (recOf y) 0)) 47 (vblk t (rKey (recOf y) 1))) 94
    (vblk t (rKey (recOf y) 2))) 141 (vblk t (rKey (recOf y) 3))) 188 (vblk t (rKey (recOf y) 4)))

/-! The lanes in the kernel's operations, which it reduces without unfolding instances. -/

def fAtomK (y : ℕ) : ℕ :=
  Nat.lor (Nat.mod (Nat.lor (Nat.lor (Nat.lor
    (Nat.mul (Nat.add (fld (Nat.shiftRight y 20) 0 4) 1) (Nat.sub 1 (fld (Nat.shiftRight y 20) 228 1)))
    (Nat.shiftLeft (fld (Nat.shiftRight y 20) 4 80) 5)) (Nat.shiftLeft (fld (Nat.shiftRight y 20) 365 64) 85))
    (Nat.shiftLeft (fld (Nat.shiftRight y 20) 429 64) 149)) (Nat.pow 2 255)) (Nat.pow 2 255)

def fPtrK (n t y : ℕ) : ℕ :=
  Nat.lor (Nat.mod (Nat.lor (Nat.lor (Nat.lor (Nat.lor
    (Nat.mul (fld (Nat.shiftRight y 20) 120 60) (Nat.sub 1 (fld (Nat.shiftRight y 20) 228 1)))
    (Nat.shiftLeft (fld (Nat.shiftRight y 20) 181 20) 60)) (Nat.shiftLeft (fld (Nat.shiftRight y 20) 201 20) 80))
    (Nat.shiftLeft (Nat.mod n (Nat.pow 2 20)) 100)) (Nat.shiftLeft (Nat.mod t (Nat.pow 2 10)) 120)) (Nat.pow 2 255))
    (Nat.pow 2 255)

def vblkK (t u : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft (Nat.sub 1 (Nat.sub 1 u)) 16)) (Nat.shiftLeft (Nat.mod u (Nat.pow 2 20)) 17))
    (Nat.shiftLeft (Nat.mul (Nat.mod t (Nat.pow 2 10)) (Nat.sub 1 (Nat.sub 1 u))) 37)

def fVcsK (t y : ℕ) : ℕ :=
  Nat.lor (Nat.mod (Nat.lor (Nat.lor (Nat.lor (Nat.lor (vblkK t (fld (Nat.shiftRight y 20) 265 20))
    (Nat.shiftLeft (vblkK t (fld (Nat.shiftRight y 20) 285 20)) 47))
    (Nat.shiftLeft (vblkK t (fld (Nat.shiftRight y 20) 305 20)) 94))
    (Nat.shiftLeft (vblkK t (fld (Nat.shiftRight y 20) 325 20)) 141))
    (Nat.shiftLeft (vblkK t (fld (Nat.shiftRight y 20) 345 20)) 188)) (Nat.pow 2 255)) (Nat.pow 2 255)

theorem fAtomK_eq (y : ℕ) : fAtomK y = fAtom y := rfl
theorem fPtrK_eq (n t y : ℕ) : fPtrK n t y = fPtr n t y := rfl
theorem fVcsK_eq (t y : ℕ) : fVcsK t y = fVcs t y := rfl

/-- Column `k` (`0`, `4` or `5`) of slot `y` of function `D` of index `t`. -/
def laneF (k : ℕ) (D : LCert) (t y : ℕ) : ℕ :=
  bif Nat.beq k 0 then fAtomK y else bif Nat.beq k 4 then fPtrK D.lay.n t y else fVcsK t y

/-! The lanes of a chunk of `stmtS` (`stmtC` slots of `stmtW` bits), all at once: each a formula of
the slots' fields, in a few operations on the chunk (`laneC`), then narrowed to `256` bits
(`chunkCol`). -/

/-- Every slot's field `[o, o + k)`. -/
def cF (X o k : ℕ) : ℕ := fldCol 513 17 X o k

/-- Every slot's lane `c`. -/
def cR (c : ℕ) : ℕ := rep 513 17 c

/-- Every lane cut to `255` bits and marked. -/
def topC (A : ℕ) : ℕ := Nat.lor (Nat.land A (cR (Nat.sub (Nat.pow 2 255) 1))) (cR (Nat.pow 2 255))

/-- `fAtomK` of every slot. -/
def atomCk (X : ℕ) : ℕ :=
  topC (Nat.lor (Nat.lor (Nat.lor
    (Nat.land (Nat.add (cF X 20 4) (cR 1)) (Nat.xor (cR 31) (Nat.mul (cF X 248 1) 31)))
    (Nat.shiftLeft (cF X 24 80) 5)) (Nat.shiftLeft (cF X 385 64) 85)) (Nat.shiftLeft (cF X 449 64) 149))

/-- `fPtrK n t` of every slot. -/
def ptrCk (n t X : ℕ) : ℕ :=
  topC (Nat.lor (Nat.lor (Nat.lor (Nat.lor
    (Nat.land (cF X 140 60) (Nat.xor (cR (Nat.sub (Nat.pow 2 60) 1)) (Nat.mul (cF X 248 1) (Nat.sub (Nat.pow 2 60) 1))))
    (Nat.shiftLeft (cF X 201 20) 60)) (Nat.shiftLeft (cF X 221 20) 80))
    (cR (Nat.shiftLeft (Nat.mod n (Nat.pow 2 20)) 100))) (cR (Nat.shiftLeft (Nat.mod t (Nat.pow 2 10)) 120)))

/-- `vblkK t` of every slot's key `U`: whether it is nonzero by the carry of `U + 2^20 - 1` into bit `20`. -/
def vblkC (t U : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.shiftLeft (fldCol 513 17 (Nat.add U (cR (Nat.sub (Nat.pow 2 20) 1))) 20 1) 16) (Nat.shiftLeft U 17))
    (Nat.shiftLeft (Nat.mul (fldCol 513 17 (Nat.add U (cR (Nat.sub (Nat.pow 2 20) 1))) 20 1) (Nat.mod t (Nat.pow 2 10))) 37)

/-- `fVcsK t` of every slot. -/
def vcsCk (t X : ℕ) : ℕ :=
  topC (Nat.lor (Nat.lor (Nat.lor (Nat.lor (vblkC t (cF X 285 20))
    (Nat.shiftLeft (vblkC t (cF X 305 20)) 47)) (Nat.shiftLeft (vblkC t (cF X 325 20)) 94))
    (Nat.shiftLeft (vblkC t (cF X 345 20)) 141)) (Nat.shiftLeft (vblkC t (cF X 365 20)) 188))

/-- `laneF k D t` of every slot of the chunk `X`, at `stmtW` bits. -/
def laneC (k : ℕ) (D : LCert) (t X : ℕ) : ℕ :=
  bif Nat.beq k 0 then atomCk X else bif Nat.beq k 4 then ptrCk D.lay.n t X else vcsCk t X

/-- A chunk's `stmtC` slots' bits. -/
def chunkMask : ℕ := Nat.sub (Nat.pow 2 (Nat.mul 513 17)) 1

/-- **The column `k` of a chunk `x` of `stmtS`**: its `stmtC` slots' lanes, at `256` bits (`chunkCol_is`). -/
def chunkCol (k : ℕ) (D : LCert) (t x : ℕ) : ℕ :=
  narrowCol 513 256 5 (laneC k D t (Nat.land x chunkMask))

/-- **A segment's column `k`**: the columns of the chunks holding positions `a` to `a + len`, joined by a
binary counter (`listCol`), from `a` on (`lane_slotColW`). -/
def slotColW (k : ℕ) (D : LCert) (t a len : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (listCol 4352 (chunkCol k D t) ((D.stmtS.drop (Nat.div a 17)).take
      (Nat.div (Nat.add (Nat.add (Nat.mod a 17) len) 16) 17))).1
    (Nat.mul 256 (Nat.mod a 17))) (Nat.sub (Nat.pow 2 (Nat.mul 256 len)) 1)

/-- **A chunk's column `k`** (`0`, `4` or `5`): its segments `(t, a, len)` one after the other. -/
def colsOf (Ds : List LCert) (D0 : LCert) (segs : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ :=
  catCols 256 (segs.map fun s ↦ (s.2.2, slotColW k (Ds.getD s.1 D0) s.1 s.2.1 s.2.2))

/-- **A chunk's columns**: the records' atom lanes, the witness words `W0` to `W2`, the records'
pointer lanes and VCELL blocks. -/
def colsX (Ds : List LCert) (D0 : LCert) (segs : List (ℕ × ℕ × ℕ)) (W0 W1 W2 : ℕ) (k : ℕ) : ℕ :=
  [colsOf Ds D0 segs 0, W0, W1, W2, colsOf Ds D0 segs 4, colsOf Ds D0 segs 5].getD k 0

/-- The segments name functions below `2^tW`, of fewer than `2^20` offsets, and slots each has. -/
def holdSegsOk (Ds : List LCert) (D0 : LCert) (segs : List (ℕ × ℕ × ℕ)) : Bool :=
  segs.all fun s ↦ Nat.blt s.1 (2 ^ tW) && Nat.blt (Ds.getD s.1 D0).lay.n (2 ^ 20) &&
    Nat.ble (s.2.1 + s.2.2) (Nat.mul stmtC (LCert.lenK (Ds.getD s.1 D0).stmtS))

end

/-! ## Slots -/

public section

theorem fld_mod_pow {x o k m : ℕ} (h : o + k ≤ m) : fld (x % 2 ^ m) o k = fld x o k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Cols.testBit_fld, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi, show o + i < m by omega]
  · simp [hi]

theorem fld_shr (x a b w : ℕ) : fld (Nat.shiftRight x a) b w = fld x (a + b) w := by
  unfold fld
  rw [show Nat.shiftRight (Nat.shiftRight x a) b = Nat.shiftRight x (a + b) from (Nat.shiftRight_add x a b).symm]

theorem recOf_slot {D : LCert} {q : ℕ} :
    recOf (fld (D.stmtS.getD (q / stmtC) 0) (stmtW * (q % stmtC)) stmtW) = D.recAt q := by
  unfold LCert.recAt recOf slotRec; rfl

/-! ## Lanes' fields -/

theorem mark_eq (x : ℕ) : mark x = Cols.put (x % 2 ^ 255) 255 1 := by
  unfold mark Cols.put; rw [Nat.one_shiftLeft]; rfl

theorem mark_pos (x : ℕ) : 0 < mark x ∧ mark x < 2 ^ 256 := by
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, ?_⟩
  · have h := Cols.fld_put_hi0 (a := x % 2 ^ 255) (b := 1) (o := 255) (k := 1) (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [← mark_eq, h0, fld_zero_left] at h
    exact absurd h (by decide)
  · rw [mark_eq]; exact Cols.put_lt (k := 1) (Nat.mod_lt _ (Nat.two_pow_pos _)) (by decide)

theorem fld_mark {x o k : ℕ} (h : o + k ≤ 255) : fld (mark x) o k = fld x o k := by
  rw [mark_eq, Cols.fld_put_lo h, fld_mod_pow h]

theorem one_sub_le (u : ℕ) : 1 - (1 - u) ≤ 1 := Nat.sub_le _ _

theorem ctl_lt {r : ℕ} : 1 - fld r 228 1 ≤ 1 := Nat.sub_le _ _

theorem kind_lt (r : ℕ) : (fld r 0 4 + 1) * (1 - fld r 228 1) < 2 ^ 5 := by
  have h1 := fld_lt r 0 4
  have h2 := @ctl_lt r
  calc (fld r 0 4 + 1) * (1 - fld r 228 1) ≤ (fld r 0 4 + 1) * 1 := Nat.mul_le_mul_left _ h2
    _ < 2 ^ 5 := by simp only [Nat.mul_one]; omega

theorem fAtom_kind (y : ℕ) : fld (fAtom y) 0 5 = (fld (recOf y) 0 4 + 1) * (1 - fld (recOf y) 228 1) := by
  rw [fAtom, fld_mark (by decide), Cols.fld_put_lo (by decide), Cols.fld_put_lo (by decide),
    Cols.fld_put_lo (by decide), Cols.fld_zero (kind_lt _)]

theorem fAtom_in1 (y : ℕ) : Cols.put ((fld (recOf y) 0 4 + 1) * (1 - fld (recOf y) 228 1)) 5 (fld (recOf y) 4 80) < 2 ^ 85 :=
  Cols.put_lt (kind_lt _) (fld_lt _ _ _)

theorem fAtom_in2 (y : ℕ) : Cols.put (Cols.put ((fld (recOf y) 0 4 + 1) * (1 - fld (recOf y) 228 1)) 5
    (fld (recOf y) 4 80)) 85 (rN0 (recOf y)) < 2 ^ 149 :=
  Cols.put_lt (fAtom_in1 y) (fld_lt _ _ _)

theorem fAtom_n0 (y : ℕ) : fld (fAtom y) n0O 64 = rN0 (recOf y) := by
  rw [show n0O = 85 from rfl, fAtom, fld_mark (by decide), Cols.fld_put_lo (by decide), Cols.fld_put_hi0 (fAtom_in1 y),
    Cols.fld_zero (x := rN0 (recOf y)) (fld_lt _ _ _)]

theorem fAtom_n1 (y : ℕ) : fld (fAtom y) n1O 64 = rN1 (recOf y) := by
  rw [show n1O = 149 from rfl, fAtom, fld_mark (by decide), Cols.fld_put_hi0 (fAtom_in2 y),
    Cols.fld_zero (x := rN1 (recOf y)) (fld_lt _ _ _)]

theorem wits_lt (r : ℕ) : fld r 120 60 * (1 - fld r 228 1) < 2 ^ 60 :=
  Nat.lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left (fld r 120 60) (@ctl_lt r)) (fld_lt _ _ _)

theorem fPtr_in1 (y : ℕ) : Cols.put (fld (recOf y) 120 60 * (1 - fld (recOf y) 228 1)) 60 (rCs (recOf y)) < 2 ^ 80 :=
  Cols.put_lt (wits_lt _) (fld_lt _ _ _)

theorem fPtr_in2 (y : ℕ) : Cols.put (Cols.put (fld (recOf y) 120 60 * (1 - fld (recOf y) 228 1)) 60
    (rCs (recOf y))) 80 (rLim (recOf y)) < 2 ^ 100 :=
  Cols.put_lt (fPtr_in1 y) (fld_lt _ _ _)

theorem fPtr_in3 (n y : ℕ) : Cols.put (Cols.put (Cols.put (fld (recOf y) 120 60 * (1 - fld (recOf y) 228 1)) 60
    (rCs (recOf y))) 80 (rLim (recOf y))) 100 (n % 2 ^ 20) < 2 ^ tO :=
  Cols.put_lt (fPtr_in2 y) (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem fPtr_wit {n t y : ℕ} (hc : fld (recOf y) 228 1 = 0) {k : ℕ} (hk : k < 3) :
    fld (fPtr n t y) (20 * k) 20 = fld (recOf y) (120 + 20 * k) 20 := by
  rw [fPtr, fld_mark (by omega), Cols.fld_put_lo (by unfold tO; omega), Cols.fld_put_lo (by omega),
    Cols.fld_put_lo (by omega), Cols.fld_put_lo (by omega), hc, Nat.sub_zero, Nat.mul_one, Cols.fld_fld (by omega)]

theorem fPtr_cs (n t y : ℕ) : fld (fPtr n t y) 60 20 = rCs (recOf y) := by
  rw [fPtr, fld_mark (by decide), Cols.fld_put_lo (by decide), Cols.fld_put_lo (by decide),
    Cols.fld_put_lo (by decide), Cols.fld_put_hi0 (wits_lt _), Cols.fld_zero (x := rCs (recOf y)) (fld_lt _ _ _)]

theorem fPtr_lim (n t y : ℕ) : fld (fPtr n t y) 80 20 = rLim (recOf y) := by
  rw [fPtr, fld_mark (by decide), Cols.fld_put_lo (by decide), Cols.fld_put_lo (by decide),
    Cols.fld_put_hi0 (fPtr_in1 y), Cols.fld_zero (x := rLim (recOf y)) (fld_lt _ _ _)]

theorem fPtr_n (n t y : ℕ) : fld (fPtr n t y) 100 20 = n % 2 ^ 20 := by
  rw [fPtr, fld_mark (by decide), Cols.fld_put_lo (by decide), Cols.fld_put_hi0 (fPtr_in2 y),
    Cols.fld_zero (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem fPtr_t (n t y : ℕ) : fld (fPtr n t y) tO tW = t % 2 ^ tW := by
  rw [fPtr, fld_mark (by decide), Cols.fld_put_hi0 (fPtr_in3 n y), Cols.fld_zero (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem vblk_in (u : ℕ) : Cols.put 0 16 (1 - (1 - u)) < 2 ^ 17 :=
  Cols.put_lt (k := 1) (Nat.two_pow_pos 16) (Nat.lt_of_le_of_lt (one_sub_le u) (by decide))

theorem vblk_lt (t u : ℕ) : vblk t u < 2 ^ 47 := by
  have h2 : Cols.put (Cols.put 0 16 (1 - (1 - u))) 17 (u % 2 ^ 20) < 2 ^ 37 :=
    Cols.put_lt (k := 20) (vblk_in u) (Nat.mod_lt u (Nat.two_pow_pos 20))
  have h3 : t % 2 ^ tW * (1 - (1 - u)) < 2 ^ 10 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left (t % 2 ^ tW) (one_sub_le u)) (Nat.le_of_eq (Nat.mul_one _)))
      (Nat.mod_lt _ (Nat.two_pow_pos _))
  exact Cols.put_lt (o := 37) (k := 10) h2 h3

theorem vblk_key (t u : ℕ) : fld (vblk t u) 17 20 = u % 2 ^ 20 := by
  rw [vblk, Cols.fld_put_lo (by decide), Cols.fld_put_hi0 (vblk_in u), Cols.fld_zero (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem fld_lane_of {x w m o k : ℕ} (h : o + k ≤ w) : fld x (w * m + o) k = fld (lane x w m) o k := by
  show _ = fld (fld x (w * m) w) o k
  rw [Cols.fld_fld h]

theorem vblk_lt2 (t u v : ℕ) : Cols.put (vblk t u) 47 (vblk t v) < 2 ^ 94 := Cols.put_lt (vblk_lt _ _) (vblk_lt _ _)

theorem fVcs_key (t y : ℕ) {m : ℕ} (hm : m < 5) : fld (fVcs t y) (blkO m + 17) 20 = rKey (recOf y) m := by
  have h2 := vblk_lt2 t (rKey (recOf y) 0) (rKey (recOf y) 1)
  have h3 := Cols.put_lt (o := 94) (k := 47) h2 (vblk_lt t (rKey (recOf y) 2))
  have h4 := Cols.put_lt (o := 141) (k := 47) h3 (vblk_lt t (rKey (recOf y) 3))
  have e : ∀ u, fld (vblk t u) 17 20 = u % 2 ^ 20 := vblk_key t
  unfold fVcs blkO
  rw [fld_mark (by omega)]
  match m, hm with
  | 0, _ =>
    rw [Cols.fld_put_lo (by decide), Cols.fld_put_lo (by decide), Cols.fld_put_lo (by decide),
      Cols.fld_put_lo (by decide), e]
    exact Nat.mod_eq_of_lt (fld_lt _ _ _)
  | 1, _ =>
    rw [Cols.fld_put_lo (by decide), Cols.fld_put_lo (by decide), Cols.fld_put_lo (by decide),
      show 47 * 1 + 17 = 47 + 17 from rfl, Cols.fld_put_hi (vblk_lt _ _), e]
    exact Nat.mod_eq_of_lt (fld_lt _ _ _)
  | 2, _ =>
    rw [Cols.fld_put_lo (by decide), Cols.fld_put_lo (by decide),
      show 47 * 2 + 17 = 94 + 17 from rfl, Cols.fld_put_hi h2, e]
    exact Nat.mod_eq_of_lt (fld_lt _ _ _)
  | 3, _ =>
    rw [Cols.fld_put_lo (by decide), show 47 * 3 + 17 = 141 + 17 from rfl, Cols.fld_put_hi h3, e]
    exact Nat.mod_eq_of_lt (fld_lt _ _ _)
  | 4, _ =>
    rw [show 47 * 4 + 17 = 188 + 17 from rfl, Cols.fld_put_hi h4, e]
    exact Nat.mod_eq_of_lt (fld_lt _ _ _)

/-! ## The chunks' lanes -/

section

open Packed (IsPack)

theorem cF_is (X : ℕ) {o k : ℕ} (h : o + k ≤ 513) :
    IsPack 513 17 (cF X o k) (fun i ↦ fld (lane X 513 i) o k) k :=
  IsPack.fldOf (by norm_num) h X

theorem cR_is {c b : ℕ} (hc : c < 2 ^ b) : IsPack 513 17 (cR c) (fun _ ↦ c) b := IsPack.rep (by norm_num) hc

theorem topC_is {A a : ℕ} {f : ℕ → ℕ} (hA : IsPack 513 17 A f a) (ha : a ≤ 513) :
    IsPack 513 17 (topC A) (fun i ↦ (f i &&& (2 ^ 255 - 1)) ||| 2 ^ 255) 256 :=
  ((hA.landR (cR_is (b := 255) (c := Nat.sub (Nat.pow 2 255) 1) (Nat.sub_lt (Nat.two_pow_pos _) one_pos)) (by omega)).lor
    (cR_is (b := 256) (c := Nat.pow 2 255) (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) (by norm_num)).mono
    (by norm_num)

theorem atomCk_is (X : ℕ) : IsPack 513 17 (atomCk X) (fun i ↦
    ((((((fld (lane X 513 i) 20 4 + 1) &&& (31 ^^^ fld (lane X 513 i) 248 1 * 31)) |||
      fld (lane X 513 i) 24 80 <<< 5) ||| fld (lane X 513 i) 385 64 <<< 85) ||| fld (lane X 513 i) 449 64 <<< 149) &&&
        (2 ^ 255 - 1)) ||| 2 ^ 255) 256 := by
  have k := ((cF_is X (o := 20) (k := 4) (by norm_num)).add (cR_is (c := 1) (b := 1) (by norm_num))).land
    ((cR_is (c := 31) (b := 5) (by norm_num)).xor
      ((cF_is X (o := 248) (k := 1) (by norm_num)).mulC (c := 31) (b := 5) (by norm_num)) (by norm_num)) (by norm_num)
  have a1 := k.lor ((cF_is X (o := 24) (k := 80) (by norm_num)).shl 5) (by norm_num)
  have a2 := a1.lor ((cF_is X (o := 385) (k := 64) (by norm_num)).shl 85) (by norm_num)
  have a3 := a2.lor ((cF_is X (o := 449) (k := 64) (by norm_num)).shl 149) (by norm_num)
  exact topC_is a3 (by norm_num)

theorem ptrCk_is (n t X : ℕ) : IsPack 513 17 (ptrCk n t X) (fun i ↦
    ((((((fld (lane X 513 i) 140 60 &&& ((2 ^ 60 - 1) ^^^ fld (lane X 513 i) 248 1 * (2 ^ 60 - 1))) |||
      fld (lane X 513 i) 201 20 <<< 60) ||| fld (lane X 513 i) 221 20 <<< 80) ||| (n % 2 ^ 20) <<< 100) |||
        (t % 2 ^ 10) <<< 120) &&& (2 ^ 255 - 1)) ||| 2 ^ 255) 256 := by
  have w := (cF_is X (o := 140) (k := 60) (by norm_num)).land
    ((cR_is (c := Nat.sub (Nat.pow 2 60) 1) (b := 60) (Nat.sub_lt (Nat.two_pow_pos _) one_pos)).xor
      ((cF_is X (o := 248) (k := 1) (by norm_num)).mulC (c := Nat.sub (Nat.pow 2 60) 1) (b := 60)
        (Nat.sub_lt (Nat.two_pow_pos _) one_pos)) (by norm_num)) (by norm_num)
  have a1 := w.lor ((cF_is X (o := 201) (k := 20) (by norm_num)).shl 60) (by norm_num)
  have a2 := a1.lor ((cF_is X (o := 221) (k := 20) (by norm_num)).shl 80) (by norm_num)
  have hn : Nat.shiftLeft (Nat.mod n (Nat.pow 2 20)) 100 < 2 ^ 120 := by
    show (n % 2 ^ 20) <<< 100 < 2 ^ 120
    rw [Nat.shiftLeft_eq, show (120 : ℕ) = 20 + 100 from rfl, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have ht : Nat.shiftLeft (Nat.mod t (Nat.pow 2 10)) 120 < 2 ^ 130 := by
    show (t % 2 ^ 10) <<< 120 < 2 ^ 130
    rw [Nat.shiftLeft_eq, show (130 : ℕ) = 10 + 120 from rfl, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have a3 := a2.lor (cR_is hn) (by norm_num)
  have a4 := a3.lor (cR_is ht) (by norm_num)
  exact topC_is a4 (by norm_num)

theorem vblkC_is {U : ℕ} {u : ℕ → ℕ} (hU : IsPack 513 17 U u 20) (t : ℕ) : IsPack 513 17 (vblkC t U) (fun i ↦
    ((fld (u i + (2 ^ 20 - 1)) 20 1 <<< 16) ||| (u i <<< 17)) ||| ((fld (u i + (2 ^ 20 - 1)) 20 1 * (t % 2 ^ 10)) <<< 37))
    48 := by
  have z := (hU.add (cR_is (c := Nat.sub (Nat.pow 2 20) 1) (b := 20) (Nat.sub_lt (Nat.two_pow_pos _) one_pos))).fld
    (by norm_num) (by norm_num) (o := 20) (k := 1) (by norm_num)
  have a1 := (z.shl 16).lor (hU.shl 17) (by norm_num)
  have a2 := a1.lor ((z.mulC (c := Nat.mod t (Nat.pow 2 10)) (b := 10) (Nat.mod_lt _ (Nat.two_pow_pos _))).shl 37)
    (by norm_num)
  exact a2

theorem vcsCk_is (t X : ℕ) : IsPack 513 17 (vcsCk t X) (fun i ↦
    let vb := fun u ↦ ((fld (u + (2 ^ 20 - 1)) 20 1 <<< 16) ||| (u <<< 17)) |||
      ((fld (u + (2 ^ 20 - 1)) 20 1 * (t % 2 ^ 10)) <<< 37)
    (((((vb (fld (lane X 513 i) 285 20) ||| vb (fld (lane X 513 i) 305 20) <<< 47) |||
      vb (fld (lane X 513 i) 325 20) <<< 94) ||| vb (fld (lane X 513 i) 345 20) <<< 141) |||
        vb (fld (lane X 513 i) 365 20) <<< 188) &&& (2 ^ 255 - 1)) ||| 2 ^ 255) 256 := by
  have b0 := vblkC_is (cF_is X (o := 285) (k := 20) (by norm_num)) t
  have b1 := vblkC_is (cF_is X (o := 305) (k := 20) (by norm_num)) t
  have b2 := vblkC_is (cF_is X (o := 325) (k := 20) (by norm_num)) t
  have b3 := vblkC_is (cF_is X (o := 345) (k := 20) (by norm_num)) t
  have b4 := vblkC_is (cF_is X (o := 365) (k := 20) (by norm_num)) t
  have a1 := b0.lor (b1.shl 47) (by norm_num)
  have a2 := a1.lor (b2.shl 94) (by norm_num)
  have a3 := a2.lor (b3.shl 141) (by norm_num)
  have a4 := a3.lor (b4.shl 188) (by norm_num)
  exact topC_is a4 (by norm_num)

theorem kind_eq (y : ℕ) :
    (fld y 20 4 + 1) * (1 - fld y 248 1) = (fld y 20 4 + 1) &&& (31 ^^^ fld y 248 1 * 31) := by
  have hk : fld y 20 4 < 16 := fld_lt y 20 4
  have hc : fld y 248 1 < 2 := fld_lt y 248 1
  rcases (show fld y 248 1 = 0 ∨ fld y 248 1 = 1 by omega) with h | h <;> rw [h]
  · rw [show (31 : ℕ) ^^^ 0 * 31 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    simp
  · simp

theorem wit_eq (y : ℕ) :
    fld y 140 60 * (1 - fld y 248 1) = fld y 140 60 &&& ((2 ^ 60 - 1) ^^^ fld y 248 1 * (2 ^ 60 - 1)) := by
  have hc : fld y 248 1 < 2 := fld_lt y 248 1
  rcases (show fld y 248 1 = 0 ∨ fld y 248 1 = 1 by omega) with h | h <;> rw [h]
  · rw [show (2 ^ 60 - 1 : ℕ) ^^^ 0 * (2 ^ 60 - 1) = 2 ^ 60 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (fld_lt _ _ _)]
    simp
  · simp

theorem nz_eq {u : ℕ} (hu : u < 2 ^ 20) : fld (u + (2 ^ 20 - 1)) 20 1 = 1 - (1 - u) := by
  rw [show fld (u + (2 ^ 20 - 1)) 20 1 = (u + (2 ^ 20 - 1)) / 2 ^ 20 % 2 ^ 1 by
    rw [← Nat.shiftRight_eq_div_pow]; rfl]
  norm_num at hu ⊢
  omega

theorem fAtomK_lane (y : ℕ) : fAtomK y =
    ((((((fld y 20 4 + 1) &&& (31 ^^^ fld y 248 1 * 31)) ||| fld y 24 80 <<< 5) ||| fld y 385 64 <<< 85) |||
      fld y 449 64 <<< 149) &&& (2 ^ 255 - 1)) ||| 2 ^ 255 := by
  rw [show fAtomK y = (((((fld (Nat.shiftRight y 20) 0 4 + 1) * (1 - fld (Nat.shiftRight y 20) 228 1)) |||
      fld (Nat.shiftRight y 20) 4 80 <<< 5) ||| fld (Nat.shiftRight y 20) 365 64 <<< 85) |||
        fld (Nat.shiftRight y 20) 429 64 <<< 149) % 2 ^ 255 ||| 2 ^ 255 from rfl]
  simp only [fld_shr, Nat.reduceAdd, Nat.and_two_pow_sub_one_eq_mod]
  rw [kind_eq]

theorem fPtrK_lane (n t y : ℕ) : fPtrK n t y =
    ((((((fld y 140 60 &&& ((2 ^ 60 - 1) ^^^ fld y 248 1 * (2 ^ 60 - 1))) ||| fld y 201 20 <<< 60) |||
      fld y 221 20 <<< 80) ||| (n % 2 ^ 20) <<< 100) ||| (t % 2 ^ 10) <<< 120) &&& (2 ^ 255 - 1)) ||| 2 ^ 255 := by
  rw [show fPtrK n t y = (((((fld (Nat.shiftRight y 20) 120 60 * (1 - fld (Nat.shiftRight y 20) 228 1)) |||
      fld (Nat.shiftRight y 20) 181 20 <<< 60) ||| fld (Nat.shiftRight y 20) 201 20 <<< 80) |||
        (n % 2 ^ 20) <<< 100) ||| (t % 2 ^ 10) <<< 120) % 2 ^ 255 ||| 2 ^ 255 from rfl]
  simp only [fld_shr, Nat.reduceAdd, Nat.and_two_pow_sub_one_eq_mod]
  rw [wit_eq]

theorem vblkK_eq (t : ℕ) {u : ℕ} (hu : u < 2 ^ 20) : vblkK t u =
    ((fld (u + (2 ^ 20 - 1)) 20 1 <<< 16) ||| (u <<< 17)) ||| ((fld (u + (2 ^ 20 - 1)) 20 1 * (t % 2 ^ 10)) <<< 37) := by
  rw [show vblkK t u = ((0 ||| (1 - (1 - u)) <<< 16) ||| (u % 2 ^ 20) <<< 17) |||
    ((t % 2 ^ 10) * (1 - (1 - u))) <<< 37 from rfl, nz_eq hu, Nat.mod_eq_of_lt hu, Nat.zero_or, Nat.mul_comm (t % 2 ^ 10)]

theorem fVcsK_lane (t y : ℕ) : fVcsK t y =
    let vb := fun u ↦ ((fld (u + (2 ^ 20 - 1)) 20 1 <<< 16) ||| (u <<< 17)) |||
      ((fld (u + (2 ^ 20 - 1)) 20 1 * (t % 2 ^ 10)) <<< 37)
    (((((vb (fld y 285 20) ||| vb (fld y 305 20) <<< 47) ||| vb (fld y 325 20) <<< 94) ||| vb (fld y 345 20) <<< 141) |||
      vb (fld y 365 20) <<< 188) &&& (2 ^ 255 - 1)) ||| 2 ^ 255 := by
  rw [show fVcsK t y = (((((vblkK t (fld (Nat.shiftRight y 20) 265 20) ||| vblkK t (fld (Nat.shiftRight y 20) 285 20) <<< 47) |||
      vblkK t (fld (Nat.shiftRight y 20) 305 20) <<< 94) ||| vblkK t (fld (Nat.shiftRight y 20) 325 20) <<< 141) |||
        vblkK t (fld (Nat.shiftRight y 20) 345 20) <<< 188) % 2 ^ 255) ||| 2 ^ 255 from rfl]
  simp only [fld_shr, Nat.reduceAdd, Nat.and_two_pow_sub_one_eq_mod]
  rw [vblkK_eq t (fld_lt _ _ _), vblkK_eq t (fld_lt _ _ _), vblkK_eq t (fld_lt _ _ _), vblkK_eq t (fld_lt _ _ _),
    vblkK_eq t (fld_lt _ _ _)]

/-- **A chunk's lanes at `stmtW` bits** are `laneF` of its slots. -/
theorem laneC_is (k : ℕ) (D : LCert) (t X : ℕ) :
    IsPack 513 17 (laneC k D t X) (fun i ↦ laneF k D t (lane X 513 i)) 256 := by
  unfold laneC laneF
  cases Nat.beq k 0
  · cases Nat.beq k 4
    · exact (vcsCk_is t X).congr fun i _ ↦ (fVcsK_lane t _).symm
    · exact (ptrCk_is D.lay.n t X).congr fun i _ ↦ (fPtrK_lane _ t _).symm
  · exact (atomCk_is X).congr fun i _ ↦ (fAtomK_lane _).symm

set_option exponentiation.threshold 9000 in
theorem lane_chunkMask {i : ℕ} (hi : i < 17) (x : ℕ) : lane (Nat.land x chunkMask) 513 i = lane x 513 i :=
  lane_land_mask (w := 513) (n := 17) hi x

/-- **A chunk's column** is `laneF` of its `stmtC` slots, at `256` bits. -/
theorem chunkCol_is (k : ℕ) (D : LCert) (t x : ℕ) :
    IsPack 256 17 (chunkCol k D t x) (fun i ↦ laneF k D t (fld x (513 * i) 513)) 256 :=
  ((laneC_is k D t (Nat.land x chunkMask)).narrow (w' := 256) (d := 5) (le_refl _) (by norm_num) (by norm_num)
    (by norm_num)).congr fun i hi ↦ by
    rw [lane_chunkMask hi]; rfl

end

/-! ## Segments' lanes -/

variable {Ds : List LCert} {D0 : LCert}

theorem laneF_lt (k : ℕ) (D : LCert) (t y : ℕ) : 0 < laneF k D t y ∧ laneF k D t y < 2 ^ 256 := by
  unfold laneF
  cases Nat.beq k 0
  · cases Nat.beq k 4
    · exact mark_pos _
    · exact mark_pos _
  · exact mark_pos _

theorem lane_chunkCol (k : ℕ) (D : LCert) (t x : ℕ) {j : ℕ} (hj : j < 17) :
    lane (chunkCol k D t x) 256 j = laneF k D t (fld x (513 * j) 513) := by
  have h := chunkCol_is k D t x
  rw [h.eq, lane_pack (h.lt (le_refl _)), ite_eq_left hj]

set_option exponentiation.threshold 5000 in
theorem chunkCol_pos (k : ℕ) (D : LCert) (t x : ℕ) : 0 < chunkCol k D t x ∧ chunkCol k D t x < 2 ^ 4352 := by
  have h := chunkCol_is k D t x
  refine ⟨?_, by rw [h.eq]; exact pack_lt (h.lt (le_refl _))⟩
  rw [h.eq, show (17 : ℕ) = 16 + 1 from rfl, pack_succ]
  exact Nat.add_pos_left (laneF_lt k D t _).1 _

theorem getD_map0 {L : List ℕ} {F : ℕ → ℕ} {i : ℕ} (h : i < L.length) : (L.map F).getD i 0 = F (L.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, h]

set_option exponentiation.threshold 5000 in
/-- Lane `j` of chunk `K`'s column in the chunks' column. -/
theorem lane_chunks (k : ℕ) (D : LCert) (t : ℕ) {L : List ℕ} {K j : ℕ} (hK : K < L.length) (hj : j < 17) :
    lane (listCol 4352 (chunkCol k D t) L).1 256 (17 * K + j) = lane (chunkCol k D t (L.getD K 0)) 256 j := by
  rw [listCol_eq (chunkCol_pos k D t), ← lane_of_block _ 256 17 K j hj,
    lane_packL (fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact (chunkCol_pos k D t _).2),
    getD_map0 hK]

/-- **Lane `i` of a segment's column** is `laneF` of the slot of position `a + i`. -/
theorem lane_slotColW {k : ℕ} {D : LCert} {t a len i : ℕ} (hs : a + len ≤ stmtC * D.stmtS.length) (hi : i < len) :
    lane (slotColW k D t a len) 256 i =
      laneF k D t (fld (D.stmtS.getD ((a + i) / stmtC) 0) (stmtW * ((a + i) % stmtC)) stmtW) := by
  unfold slotColW
  rw [lane_land_mask hi, lane_shr_lanes']
  unfold stmtC stmtW at *
  have hlenL : (i + a % 17) / 17 <
      ((D.stmtS.drop (Nat.div a 17)).take (Nat.div (Nat.add (Nat.add (Nat.mod a 17) len) 16) 17)).length := by
    rw [List.length_take, List.length_drop]
    show (i + a % 17) / 17 < min ((a % 17 + len + 16) / 17) (D.stmtS.length - a / 17)
    omega
  rw [show i + Nat.mod a 17 = 17 * ((i + a % 17) / 17) + (i + a % 17) % 17 by show i + a % 17 = _; omega,
    lane_chunks k D t hlenL (Nat.mod_lt _ (by norm_num)),
    lane_chunkCol k D t _ (Nat.mod_lt _ (by norm_num))]
  have hK : (i + a % 17) / 17 < Nat.div (Nat.add (Nat.add (Nat.mod a 17) len) 16) 17 := by
    show (i + a % 17) / 17 < (a % 17 + len + 16) / 17
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hK, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    show Nat.div a 17 + (i + a % 17) / 17 = (a + i) / 17 by show a / 17 + (i + a % 17) / 17 = _; omega,
    show (i + a % 17) % 17 = (a + i) % 17 by omega]

theorem slotColW_lt (k : ℕ) (D : LCert) (t a len : ℕ) : slotColW k D t a len < 2 ^ (256 * len) := by
  unfold slotColW
  rw [show Nat.sub (Nat.pow 2 (Nat.mul 256 len)) 1 = 2 ^ (256 * len) - 1 from rfl]
  exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) one_pos)

/-- **Columns one after the other**: lane `j` of column `k` is at the columns' lanes before it plus `j`. -/
theorem lane_catCols {w : ℕ} : ∀ (cs : List (ℕ × ℕ)), (∀ p ∈ cs, p.2 < 2 ^ (w * p.1)) → ∀ k < cs.length,
    ∀ j < (cs.getD k (0, 0)).1,
      lane (catCols w cs) w (((cs.take k).map (·.1)).sum + j) = lane (cs.getD k (0, 0)).2 w j
  | [], _, _, hk, _, _ => absurd hk (by simp)
  | p :: cs, h, 0, _, j, hj => by
    have e : catCols w (p :: cs) = p.2 + catCols w cs * 2 ^ (w * p.1) := rfl
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.getD_cons_zero] at hj ⊢
    rw [e, lane_add_mul (h p List.mem_cons_self), ite_eq_left hj]
  | p :: cs, h, k + 1, hk, j, hj => by
    have e : catCols w (p :: cs) = p.2 + catCols w cs * 2 ^ (w * p.1) := rfl
    simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons] at hj ⊢
    rw [e, lane_add_mul (h p List.mem_cons_self), ite_eq_right (by omega),
      show p.1 + (List.map (·.1) (List.take k cs)).sum + j - p.1 = (List.map (·.1) (List.take k cs)).sum + j by omega]
    exact lane_catCols cs (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)) k (by simp at hk; omega) j hj

/-- Lane `off + j` of a chunk's column `k`, in segment `n` at `off`, is the slot of position `a + j`. -/
theorem lane_colsOf {segs : List (ℕ × ℕ × ℕ)} (hseg : holdSegsOk Ds D0 segs = true) {k n : ℕ} (hn : n < segs.length)
    {j : ℕ} (hj : j < (segs.getD n (0, 0, 0)).2.2) :
    lane (colsOf Ds D0 segs k) 256 (((segs.take n).map (·.2.2)).sum + j) =
      laneF k (Ds.getD (segs.getD n (0, 0, 0)).1 D0) (segs.getD n (0, 0, 0)).1
        (fld ((Ds.getD (segs.getD n (0, 0, 0)).1 D0).stmtS.getD (((segs.getD n (0, 0, 0)).2.1 + j) / stmtC) 0)
          (stmtW * (((segs.getD n (0, 0, 0)).2.1 + j) % stmtC)) stmtW) := by
  have hall : ∀ s ∈ segs, s.2.1 + s.2.2 ≤ stmtC * (Ds.getD s.1 D0).stmtS.length := fun s hs ↦ by
    have := List.all_eq_true.mp hseg s hs
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this
    rw [← lenK_eq]; exact this.2
  have hmem : segs.getD n (0, 0, 0) ∈ segs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]; exact List.getElem_mem hn
  unfold colsOf
  have h := lane_catCols (w := 256) (segs.map fun s ↦ (s.2.2, slotColW k (Ds.getD s.1 D0) s.1 s.2.1 s.2.2))
    (fun p hp ↦ by obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp; exact slotColW_lt _ _ _ _ _) n (by simpa using hn) j
  have eg : (segs.map fun s ↦ (s.2.2, slotColW k (Ds.getD s.1 D0) s.1 s.2.1 s.2.2)).getD n (0, 0) =
      ((segs.getD n (0, 0, 0)).2.2, slotColW k (Ds.getD (segs.getD n (0, 0, 0)).1 D0) (segs.getD n (0, 0, 0)).1
        (segs.getD n (0, 0, 0)).2.1 (segs.getD n (0, 0, 0)).2.2) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some,
      Option.getD_some]
  rw [eg] at h
  have et : ((List.take n (segs.map fun s ↦ (s.2.2, slotColW k (Ds.getD s.1 D0) s.1 s.2.1 s.2.2))).map
      (·.1)).sum = ((segs.take n).map (·.2.2)).sum := by
    rw [← List.map_take, List.map_map]; rfl
  rw [et] at h
  have h' := h hj
  simp only at h'
  rw [h', lane_slotColW (hall _ hmem) hj]

end

/-! ## What a chunk's checks give -/

public section

variable {Ds : List LCert} {D0 : LCert}

theorem vals_le (a : Atom) (h : ColAtom.colKind a = true) : a.vals.length ≤ 5 := by
  cases a <;> simp_all [ColAtom.colKind, Atom.vals]

theorem keysOk_spec {y : ℕ} : ∀ (vs : List V) (m0 : ℕ), keysOk y vs m0 = true →
    ∀ m < vs.length, rKey y (m0 + m) = (vs.getD m default).idx + 1
  | [], _, _, m, hm => absurd hm (by simp)
  | v :: vs, m0, h, m, hm => by
    have h' : (Nat.beq (rKey y m0) (v.idx + 1) && keysOk y vs (m0 + 1)) = true := h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h'
    cases m with
    | zero => simpa using h'.1
    | succ m =>
      have := keysOk_spec vs (m0 + 1) h'.2 m (by simpa using hm)
      rw [show m0 + (m + 1) = m0 + 1 + m by omega, this]; rfl

/-- **The lanes name the atom** a record names. -/
theorem atomVals_of {y : ℕ} {a : Atom} (hk : ColAtom.colKind a = true) (hn : AtomNames (recOf y) a = true) (t : ℕ) :
    AtomVals (fAtom y) (fVcs t y) a := by
  unfold AtomNames at hn
  simp only [Bool.and_eq_true, Nat.beq_eq] at hn
  obtain ⟨⟨⟨hc, hkd⟩, hks⟩, him⟩ := hn
  have hc' : fld (recOf y) 228 1 = 0 := hc
  have hkind : fld (fAtom y) 0 5 = colKindN a := by rw [fAtom_kind, hc', Nat.sub_zero, Nat.mul_one, hkd]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · have h0 := fAtom_n0 y
    have h1 := fAtom_n1 y
    cases a <;> simp_all [KindOf, colKindN, immOk, ColAtom.colKind, Bool.and_eq_true, Nat.beq_eq]
  · rw [fVcs_key t y (Nat.lt_of_lt_of_le hm (vals_le a hk))]
    have := keysOk_spec _ 0 hks m hm
    rwa [Nat.zero_add] at this

/-- A segment's positions hold, its function and range given. -/
theorem hold_of {segs : List (ℕ × ℕ × ℕ)}
    (h : ∀ n < segs.length, (Ds.getD (segs.getD n (0, 0, 0)).1 D0).HoldRange (segs.getD n (0, 0, 0)).2.1
      ((segs.getD n (0, 0, 0)).2.1 + (segs.getD n (0, 0, 0)).2.2))
    {n : ℕ} (hn : n < segs.length) {D : LCert} {a b : ℕ} (hD : Ds.getD (segs.getD n (0, 0, 0)).1 D0 = D)
    (ha : (segs.getD n (0, 0, 0)).2.1 = a) (hb : (segs.getD n (0, 0, 0)).2.1 + (segs.getD n (0, 0, 0)).2.2 = b) :
    D.HoldRange a b := by
  subst hD ha hb; exact h n hn

/-- **A chunk's checks give its segments' positions**: when the atom test, the pins and the joins pass
on columns `0`, `4` and `5` read off the records (`colsOf`), every atom a record of a segment names
holds there. -/
theorem chunk_hold {N d mc mv : ℕ} {stc stv : List MStage} {S Sv : List ℕ} {Tc Tv : List (List (ℕ × ℕ × ℕ))}
    {segs : List (ℕ × ℕ × ℕ)} {W0 W1 W2 : ℕ}
    (hok : (Nat.beq N ((segs.map (·.2.2)).sum) && holdSegsOk Ds D0 segs &&
      allOne ColAtom.atomW N (colsX Ds D0 segs W0 W1 W2) atomT.toL &&
      allOne ColAtom.atomW N (colsX Ds D0 segs W0 W1 W2) pinT.toL &&
      codeJoinOk Ds D0 d mc stc (fun k ↦ colsX Ds D0 segs W0 W1 W2 (1 + k)) S Tc &&
      cellJoinOk Ds D0 N d mv stv (colsX Ds D0 segs W0 W1 W2 0) (colsX Ds D0 segs W0 W1 W2 5) Sv Tv) = true) :
    ∀ n < segs.length, (Ds.getD (segs.getD n (0, 0, 0)).1 D0).HoldRange (segs.getD n (0, 0, 0)).2.1
      ((segs.getD n (0, 0, 0)).2.1 + (segs.getD n (0, 0, 0)).2.2) := by
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨⟨⟨⟨⟨hN, hseg⟩, ht⟩, hp⟩, hc⟩, hv⟩ := hok
  generalize hX : colsX Ds D0 segs W0 W1 W2 = X at ht hp hc hv
  have h0 : X 0 = colsOf Ds D0 segs 0 := by rw [← hX]; rfl
  have h4 : X 4 = colsOf Ds D0 segs 4 := by rw [← hX]; rfl
  have h5 : X 5 = colsOf Ds D0 segs 5 := by rw [← hX]; rfl
  intro n hn
  unfold LCert.HoldRange
  intro q hq1 hq2
  set s := segs.getD n (0, 0, 0) with hs
  set D := Ds.getD s.1 D0 with hD
  have hmem : s ∈ segs := by
    rw [hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]; exact List.getElem_mem hn
  have hsok := List.all_eq_true.mp hseg s hmem
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hsok
  obtain ⟨⟨htw, hnl⟩, -⟩ := hsok
  set j := q - s.2.1 with hj
  have hjl : j < s.2.2 := by omega
  set i := ((segs.take n).map (·.2.2)).sum + j with hi
  have hiN : i < N := by
    rw [hN, hi]
    have e := List.sum_take_add_sum_drop (segs.map (·.2.2)) n
    have hdrop : s.2.2 ≤ ((segs.map (·.2.2)).drop n).sum := by
      rw [List.drop_eq_getElem_cons (by simpa using hn), List.sum_cons, List.getElem_map]
      have : segs[n] = s := by rw [hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
      rw [this]; omega
    rw [← List.map_take] at e
    omega
  have hq : s.2.1 + j = q := by omega
  set y := fld (D.stmtS.getD (q / stmtC) 0) (stmtW * (q % stmtC)) stmtW with hy
  have hl0 : lane (X 0) 256 i = fAtom y := by
    rw [h0, hi, lane_colsOf hseg hn hjl, ← hs, hq]; rfl
  have hl4 : lane (X 4) 256 i = fPtr D.lay.n s.1 y := by
    rw [h4, hi, lane_colsOf hseg hn hjl, ← hs, hq]; rfl
  have hl5 : lane (X 5) 256 i = fVcs s.1 y := by
    rw [h5, hi, lane_colsOf hseg hn hjl, ← hs, hq]; rfl
  have hrec : recOf y = D.recAt q := recOf_slot
  have hJ := joinedAt_of hp hc hv i hiN
  have hT := LTest.allOne_holds (by decide) atomT_fits ht i hiN
  unfold LCert.AtomHoldAt
  intro a hk hnm F
  rw [← hrec] at hnm ⊢
  have hctl : fld (recOf y) 228 1 = 0 := by
    have h := hnm
    unfold AtomNames at h; simp only [Bool.and_eq_true, Nat.beq_eq, rCtl] at h; exact h.1.1.1
  have hDt : Ds.getD (fld (lane (X 4) ColAtom.atomW i) tO tW) D0 = D := by
    show Ds.getD (fld (lane (X 4) 256 i) tO tW) D0 = D
    rw [hl4, fPtr_t, Nat.mod_eq_of_lt htw]
  have hA : AtomLaneOf D.cellAt (lane (X 0) ColAtom.atomW i) a := by
    have h : AtomLaneOf (Ds.getD (fld (lane (X 4) ColAtom.atomW i) tO tW) D0).cellAt (lane (X 0) ColAtom.atomW i) a :=
      atomLaneOf_of hJ (show AtomVals (lane (X 0) 256 i) (lane (X 5) 256 i) a by
        rw [hl0, hl5]; exact atomVals_of hk hnm s.1)
    rwa [hDt] at h
  have hw : ∀ k < 3, fld (lane (X 4) ColAtom.atomW i) (20 * k) 20 = (AtomRec.ofNat (recOf y)).wit k := fun k hk ↦ by
    show fld (lane (X 4) 256 i) (20 * k) 20 = _
    rw [hl4, fPtr_wit hctl hk]; rfl
  have R : ReadsOf D (AtomRec.ofNat (recOf y)) (rCs (recOf y)) (rLim (recOf y)) (fun k ↦ lane (X k) ColAtom.atomW i) :=
    { wit := hw
      word := readsOf_word hJ hDt hw
      cs := by show fld (lane (X 4) 256 i) 60 20 = _; rw [hl4, fPtr_cs]
      lim := by show fld (lane (X 4) 256 i) 80 20 = _; rw [hl4, fPtr_lim]
      n := by show fld (lane (X 4) 256 i) 100 20 = _; rw [hl4, fPtr_n, Nat.mod_eq_of_lt hnl] }
  exact atomOk_of F R hA hT

end

end LeanVM.Guest.Local.ColHold
