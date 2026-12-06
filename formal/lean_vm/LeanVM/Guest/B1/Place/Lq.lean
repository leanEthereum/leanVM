/-
  LeanVM.Guest.B1.Place.Lq

  `level_queries` complete placed, at every specialization of `lqTable`: the statement.
-/

module

public import LeanVM.Guest.B1.Place.HelperAt
public import LeanVM.Guest.B1.Opening.QueriesPlacedD1
public import LeanVM.Guest.B1.Whir.FfSound
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.B1.Whir.HelperT
public import LeanVM.Guest.B1.Whir.Witness
public import LeanVM.Guest.B1.Whir.LqSound
public import LeanVM.Guest.B1.Bits.QueryWindowsAt
public import LeanVM.Facts.MerkleLeaf

/-!
# `level_queries`, placed

`level_queries__L{q}_L{base}_…_L{d}_L{cd}_…(lam, coefs, hs, queries, zeros, tabs)` (`lqBody`) hints
the cap (`4·2^cd` cells) and its active flags (`2·2^cd`) into two `HeapBuf`s of its own, hints the
count of distinct positions (`g^N`, at level 0 also `g^odd`, `D = odd + 2N` positions), checks the
cap up to the root `(r0, r1)` by `verify_merkle_cap__L{cd}`, opens the `D` positions on the cap's
leaves (`opening_queries`, the specialization `lqOqN …` of shape `lqOqS`), ties the `q - D` other
queries to their openers (`level_repeats`), at the final level checks every query's fold
(`final_folds`), and returns the root and `λ^q`.

**The honest data**, by query `k < q`: its position `pq k`, its mark `mk k` and its fold `fd k`
(the words of its record), the address `eb k` of its windows' run; by opened position `j < D`
(`OqStatic`): the query `slot j` that opens it, its tie class, position, row and siblings; by
repeat `r < q - D`: the query `other r` and its opener `opener r`.

* `LqCaps`: the honest cap `capW` and flags `flW` (the hints), checked to `(r0, r1)` by
  `verify_merkle_cap` on every memory holding them, each opened position's leaf climbed to its
  cap leaf's cells, which is flagged;
* `LqStatic`: the opened positions' static facts, their records (mark `1`, the row's fold), the
  repeats' (mark `g^(r + 1)`, the opener's position and fold), and at the final level every
  fold the final polynomial's value (`ffVal`);
* `LqReg`, `LqMem`: the caller's words `Lin` hold the rounds at `coefs`, the final level's high
  part at `hs`, the split tables at `tabs` and every query's record at `queries` with its
  windows.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-- The `opening_queries` specialization of `level_queries` at the entry's numbers. -/
abbrev lqOqN (base folds leaf d cd : ℕ) : FnId := oqName base folds leaf (d - cd)

/-- Its shape. -/
abbrev lqOqS (base folds leaf d cd : ℕ) : Oq := (oqShapeOf (lqOqN base folds leaf d cd)).oq

/-- `opening_queries`' iterations on `D` distinct positions: two positions an iteration at level
0, one deeper. -/
def lqIters (base D : ℕ) : ℕ := D / (1 + base)

/-- Level 0's positions before the iterations: one when `D` is odd. -/
def lqOdd (base D : ℕ) : ℕ := D % (1 + base)

theorem oqCount_lq {base : ℕ} (hb : base ≤ 1) (D : ℕ) :
    oqCount (lqOdd base D) base (lqIters base D) = D := by
  obtain rfl | rfl : base = 0 ∨ base = 1 := by omega
  · simp [oqCount, lqIters]
  · simp only [oqCount, lqOdd, lqIters, ↓reduceIte]; omega

/-- The honest cap and flags of `D` opened positions at cap depth `cd`: the cap checked to the
root `(r0, r1)` on every memory holding both, each position's leaf climbed to its cap leaf's
cells, which is flagged. -/
def LqCaps (s : Oq) (cd D : ℕ) (capW flW : List E) (r0 r1 : E) (qs : ℕ → ℕ) (rows : ℕ → List K)
    (sibs : ℕ → List Digest256) : Prop :=
  capW.length = 4 * 2 ^ cd ∧ flW.length = 2 * 2 ^ cd ∧
    (∀ (rd : Reader) (CAP FL : E), ReadsAt rd CAP capW → ReadsAt rd FL flW →
      MeaningVerifyMerkleCap cd rd [CAP, FL] [r0, r1]) ∧
    ∀ j < D,
      capW.getD (2 * (2 ^ cd + qs j / 2 ^ s.pd)) 0 =
        (digestHalves (climbD (merkleLeafDigest (rows j)) (qs j) (sibs j))).1 ∧
      capW.getD (2 * (2 ^ cd + qs j / 2 ^ s.pd) + 1) 0 =
        (digestHalves (climbD (merkleLeafDigest (rows j)) (qs j) (sibs j))).2 ∧
      flW.getD (2 ^ cd + qs j / 2 ^ s.pd) 0 = 1

/-- **The level's static facts**: `1 ≤ D ≤ q` opened positions (`OqStatic`), position `j`'s
record its slot's (the position, the mark `1`, the row's fold); repeat `r`'s query marked
`g^(r + 1)`, with the position and the fold of its opener, which is marked `1`; at the final
level (`fin = 1`) every query's fold the final polynomial's value at its position. -/
def LqStatic (s : Oq) (cd q mu nhs hbits fin : ℕ) (rounds : List FoldRound) (hsv : List E)
    (pq : ℕ → ℕ) (mk fd : ℕ → E) (D : ℕ) (slot tie qs : ℕ → ℕ) (rows : ℕ → List K)
    (sibs : ℕ → List Digest256) (other opener : ℕ → ℕ) : Prop :=
  1 ≤ D ∧ D ≤ q ∧ OqStatic s cd q slot tie qs rows sibs D ∧
    (∀ j < D, pq (slot j) = qs j ∧ mk (slot j) = 1 ∧
      fd (slot j) = qwFold s.base rounds (oqQW qs rows sibs j)) ∧
    (∀ r < q - D, other r < q ∧ opener r < q ∧ mk (opener r) = 1 ∧ mk (other r) = gen ^ (r + 1) ∧
      pq (other r) = pq (opener r) ∧ fd (other r) = fd (opener r)) ∧
    (fin = 1 → hsv.length = nhs ∧ ∀ k < q, fd k = ffVal mu nhs hbits hsv (eOfNat (pq k)))

/-- Where the caller's words `level_queries` reads lie: the rounds' coefficients from `ecoefs`,
the final level's high part from `ehs`, the split tables from `etabs`, the queries' records from
`equeries`, query `k`'s windows from `eb k`. -/
def LqReg (R : ℕ → Prop) (s : Oq) (cd q nhs fin ecoefs ehs equeries etabs : ℕ) (eb : ℕ → ℕ) : Prop :=
  (∀ l < 2 * s.folds, R (ecoefs + l)) ∧ (fin = 1 → ∀ l < nhs, R (ehs + l)) ∧
    (∀ e < 2 * splitTabLen, R (etabs + splitTab + e)) ∧
    ∀ k < q, R (equeries + k) ∧ R (equeries + (qWins + k)) ∧ R (equeries + (qMark + k)) ∧
      R (equeries + (qFold + k)) ∧ ∀ i < qwN (s.pd + cd) cd, R (eb k + i)

/-- The caller's words `level_queries` reads, on a memory. -/
def LqMem (rd : Reader) (s : Oq) (cd q fin ecoefs ehs equeries etabs : ℕ) (rounds : List FoldRound)
    (hsv : List E) (eb pq : ℕ → ℕ) (mk fd : ℕ → E) : Prop :=
  RoundsAt rd (ofK (addressOfIndex ecoefs)) rounds ∧
    (fin = 1 → WordsAt rd (ofK (addressOfIndex ehs)) hsv) ∧
    SplitTabs rd (ofK (addressOfIndex etabs)) ∧
    ∀ k < q, LoadHolds rd (ofK (addressOfIndex equeries)) k (eOfNat (pq k)) ∧
      LoadHolds rd (ofK (addressOfIndex equeries)) (qWins + k) (ofK (addressOfIndex (eb k))) ∧
      (∀ i < qwN (s.pd + cd) cd,
        LoadHolds rd (ofK (addressOfIndex (eb k))) i (gen ^ qwVal (s.pd + cd) cd (pq k) i)) ∧
      LoadHolds rd (ofK (addressOfIndex equeries)) (qMark + k) (mk k) ∧
      LoadHolds rd (ofK (addressOfIndex equeries)) (qFold + k) (fd k)

end
end LeanVM.Guest.B1
