module

public import X86.Pilot.LeafBalanceModel
public import X86.Pilot.StackOpenDefs

/-!
# `prove_balance`'s unproved callees: their contracts

`prove_balance` calls four functions no program theorem covers yet; their contracts are hypotheses of its proof,
stated here over `LeafBalanceModel`:

- `FormulaNew`: `leaf::Formula::new(block, offset, alpha, beta, public)` (`New`), into a 64-byte `Formula` (`terms` at
  0, `offset` at 24, `size` at 32, `rows` at 40, `constant` at 48); a term is 40 bytes (kind at 0: 0 `Col`, 1 `Prod`,
  2 `Index`; `i` at 8, `j` at 16, the weight at 24 and 32), as `Formula::leaves`' contract reads it.
- `EqTable`: `primitives::multilinear::eq_table(r)` (`Multilinear_eq_table`): a fresh vector, `eqTable r`.
- `EqSums`: `primitives::multilinear::eq_sums(point, columns)` (`Multilinear_eq_sums`): a fresh vector, `eqSumsV`.
- `ProductSumcheck`: `pcs::sumcheck::product_sumcheck(ps, p, w, 1, ONE)` (`Sumcheck_product_sumcheck`): the
  transcript moves `Callees.productSumcheck` gives, its three result vectors (the folded `w` second), `p` and `w`
  (moved in) freed.

Each takes `K` bytes of stack below its return address (`MallocKit.Stk K`). A `Block` is read as `BlkAt` gives it.
-/

namespace X86.Pilot.LeafBalanceCallees

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.CoordModel
open X86.Pilot.StackOpenDefs (esAt wsAt vecE at')

@[expose] public section

/-! ## Values in memory -/

section
variable [XHost] [AllocModel]

/-- The `i`th element's pair of words: `(word, word)` at `p + 16 i`. -/
def pairAt (d : DataMem) (p : BitVec 64) (i : Nat) : Nat × Nat :=
  ((word d (at' p (16 * i))).toNat, (word d (at' p (16 * i + 8))).toNat)

/-- **A `Block` at `a`** (80 bytes): `owner` (an `Option<usize>`, its tag byte at 0, the value at 8), `coords` (a
`Vec<Coord>` at 16: capacity, pointer, length), `kappa` at 64, `rows` at 72; the coordinates' bytes satisfy `Y`. -/
structure BlkAt (d : DataMem) (Y : BitVec 64 → Prop) (a : BitVec 64) (b : Blk) : Prop where
  owner : match b.owner with
    | none => (d.get? a).getD 0 = 0
    | some o => (d.get? a).getD 0 ≠ 0 ∧ (word d (at' a 8)).toNat = o
  nc : lenAt d (at' a 16) = b.coords.length
  csY : NoWrap (ptrAt d (at' a 16)) (32 * b.coords.length) ∧
    ∀ i < 32 * b.coords.length, Y (at' (ptrAt d (at' a 16)) i)
  cs : ∀ i (h : i < b.coords.length), CoordAt d Y (at' (ptrAt d (at' a 16)) (32 * i)) b.coords[i]
  kappa : (word d (at' a 64)).toNat = b.kappa
  rows : (word d (at' a 72)).toNat = b.rows

/-- A term's kind, `i`, `j`. -/
def tmWords : Tm → Nat × Nat × Nat
  | .col i => (0, i, 0)
  | .prod i j => (1, i, j)
  | .index => (2, 0, 0)

/-- **A `Formula` at `a`** with the terms vector well formed. -/
structure FmAt (d : DataMem) (a : BitVec 64) (f : Fm) : Prop where
  vec : VecAt d a 40
  nt : lenAt d a = f.terms.length
  terms : ∀ i (h : i < f.terms.length), let e := at' (ptrAt d a) (40 * i)
    ((word d e).toNat, (word d (at' e 8)).toNat, (word d (at' e 16)).toNat) = tmWords f.terms[i].1 ∧
      pair (word d (at' e 32)) (word d (at' e 24)) = f.terms[i].2
  offset : (word d (at' a 24)).toNat = f.offset
  size : (word d (at' a 32)).toNat = f.size
  rows : (word d (at' a 40)).toNat = f.rows
  constant : pair (word d (at' a 56)) (word d (at' a 48)) = f.constant

/-- The bytes a callee only reads: data memory, not wrapping, apart from its stack, the registry and `n` bytes at
`o` (its output). -/
def RdC (K : Nat) (m : MachineData) (o : BitVec 64) (n : Nat) (a : BitVec 64) (k : Nat) : Prop :=
  Mapped m.dmem a k ∧ NoWrap a k ∧ Apart a k (W K m) (stack + K + 8) ∧ Apart a k base size ∧ Apart a k o n

/-- An output's `n` bytes at `o`: data memory, not wrapping, apart from the stack and the registry. -/
def OutC (K : Nat) (m : MachineData) (o : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem o n ∧ NoWrap o n ∧ Apart o n (W K m) (stack + K + 8) ∧ Apart o n base size

/-- A fresh vector's block at `v` (`e`-byte elements) added to the registry. -/
def FreshV (d d' : DataMem) (v : BitVec 64) (e : Nat) : Prop :=
  Fresh d d' (ptrAt d' v) (blkAt d' v e) ∧ (blkAt d' v e ≠ 0 → Adds d d' (ptrAt d' v) (blkAt d' v e))

end

/-! ## `Formula::new` -/

namespace FormulaNew

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def blkP (m : MachineData) : BitVec 64 := reg m .rsi
def offOf (m : MachineData) : Nat := (reg m .rdx).toNat
def alP (m : MachineData) : BitVec 64 := reg m .rcx
def alN (m : MachineData) : Nat := (reg m .r8).toNat
/-- `beta`: its low limb in R9, its high limb and `public` the stack arguments. -/
def betaOf (m : MachineData) : V := pair (word m.dmem (rspOf m + 8#64)) (reg m .r9)
def pubOf (m : MachineData) : Nat := (word m.dmem (rspOf m + 16#64)).toNat

section
variable [XHost] [AllocModel] (K : Nat) (b : Blk)

/-- **`Formula::new`'s precondition**, for the block `b`: the output's 64 bytes; the stack arguments; the block (its
coordinates' bytes read only) and `alpha` read only. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  args : Mapped m.dmem (rspOf m + 8#64) 16 ∧ NoWrap (rspOf m + 8#64) 16
  out : OutC K m (outOf m) 64
  blk : RdC K m (outOf m) 64 (blkP m) 80 ∧ BlkAt m.dmem (fun q => (m.dmem.get? q).isSome ∧
    ¬InRange (W K m) (stack + K + 8) q ∧ ¬InRange base size q ∧ ¬InRange (outOf m) 64 q) (blkP m) b
  alpha : RdC K m (outOf m) 64 (alP m) (16 * alN m)

/-- **`Formula::new`'s postcondition**: the formula `formulaNew`, its terms in a fresh block; every other byte outside
the output, the registry and the stack as it was. -/
def Post (m m' : MachineData) : Prop :=
  FmAt m'.dmem (outOf m) (formulaNew b (offOf m) (esAt m.dmem (alP m) (alN m)) (betaOf m) (pubOf m)) ∧
    FreshV m.dmem m'.dmem (outOf m) 40 ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 64 q ∨ InRange (ptrAt m'.dmem (outOf m))
      (blkAt m'.dmem (outOf m) 40) q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q) ∧ Saved m m'

end

end FormulaNew

/-! ## `eq_table` -/

namespace EqTable

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def rOf (m : MachineData) : BitVec 64 := reg m .rsi
def kOf (m : MachineData) : Nat := (reg m .rdx).toNat

section
variable [XHost] [AllocModel] (K : Nat)

/-- **`eq_table(r)`'s precondition**: `k ≤ 40` coordinates read only, the output header, the image (`G_SPILL`). -/
structure Pre (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  k40 : kOf m ≤ 40
  out : OutC K m (outOf m) 24
  r : RdC K m (outOf m) 24 (rOf m) (16 * kOf m)

/-- **`eq_table(r)`'s postcondition**: a vector of `2^k` elements, `eqTable r`, in a fresh block. -/
def Post (m m' : MachineData) : Prop :=
  VecAt m'.dmem (outOf m) 16 ∧ vecE m'.dmem (outOf m) = eqTable (esAt m.dmem (rOf m) (kOf m)) ∧
    FreshV m.dmem m'.dmem (outOf m) 16 ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (ptrAt m'.dmem (outOf m))
      (blkAt m'.dmem (outOf m) 16) q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q) ∧ Saved m m'

end

end EqTable

/-! ## `eq_sums` -/

namespace EqSums

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def pOf (m : MachineData) : BitVec 64 := reg m .rsi
def kOf (m : MachineData) : Nat := (reg m .rdx).toNat
def cP (m : MachineData) : BitVec 64 := reg m .rcx
def cN (m : MachineData) : Nat := (reg m .r8).toNat
/-- Column `i`: its header (pointer, length) at `cP + 16 i`. -/
def colP (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (at' (cP m) (16 * i))
def colN (m : MachineData) (i : Nat) : Nat := (word m.dmem (at' (cP m) (16 * i + 8))).toNat
def colsOf (m : MachineData) : List (List (BitVec 64)) :=
  (List.range (cN m)).map fun i => wsAt m.dmem (colP m i) (colN m i)

section
variable [XHost] [AllocModel] (K : Nat)

/-- **`eq_sums(point, columns)`'s precondition**: `k ≤ 40` coordinates, the column headers and the columns read
only, the output header, the image. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  k40 : kOf m ≤ 40
  out : OutC K m (outOf m) 24
  p : RdC K m (outOf m) 24 (pOf m) (16 * kOf m)
  hs : RdC K m (outOf m) 24 (cP m) (16 * cN m)
  cs : ∀ i < cN m, RdC K m (outOf m) 24 (colP m i) (8 * colN m i)

/-- **`eq_sums`' postcondition**: a vector of one sum per column, `eqSumsV`, in a fresh block. -/
def Post (m m' : MachineData) : Prop :=
  VecAt m'.dmem (outOf m) 16 ∧ vecE m'.dmem (outOf m) = eqSumsV (esAt m.dmem (pOf m) (kOf m)) (colsOf m) ∧
    FreshV m.dmem m'.dmem (outOf m) 16 ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (ptrAt m'.dmem (outOf m))
      (blkAt m'.dmem (outOf m) 16) q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q) ∧ Saved m m'

end

end EqSums

/-! ## `product_sumcheck` -/

namespace ProductSumcheck

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def psP (m : MachineData) : BitVec 64 := reg m .rsi
def pV (m : MachineData) : BitVec 64 := reg m .rdx
def wV (m : MachineData) : BitVec 64 := reg m .rcx

/-- The prover state's vectors' blocks at the entry, which pushes may reallocate. -/
def PsBlk (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (ptrAt m.dmem (at' (psP m) 232)) (16 * capAt m.dmem (at' (psP m) 232)) q ∨
    InRange (ptrAt m.dmem (at' (psP m) 256)) (24 * capAt m.dmem (at' (psP m) 256)) q

/-- The blocks of `p` and `w`, moved in and freed. -/
def Moved (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (ptrAt m.dmem (pV m)) (16 * capAt m.dmem (pV m)) q ∨
    InRange (ptrAt m.dmem (wV m)) (16 * capAt m.dmem (wV m)) q

section
variable [XHost] [AllocModel] (C : LeafBalanceModel.Callees) (K : Nat)

/-- **`product_sumcheck(ps, p, w, 1, ONE)`'s precondition**: the count one and `ONE` (R8, R9, the stack argument);
the output's 72 bytes; the two vectors (owned) and their headers; the prover state as `stack_open::open` asks for it
(nothing held, its 280 bytes and the bytes `psOf` reads apart from the rest); the moves have a run. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  one : reg m .r8 = 1#64 ∧ reg m .r9 = 1#64 ∧ word m.dmem (rspOf m + 8#64) = 0#64
  args : Mapped m.dmem (rspOf m + 8#64) 8 ∧ NoWrap (rspOf m + 8#64) 8
  out : OutC K m (outOf m) 72
  pv : OutC K m (pV m) 24 ∧ VecAt m.dmem (pV m) 16
  wv : OutC K m (wV m) 24 ∧ VecAt m.dmem (wV m) 16
  ps : OutC K m (psP m) 280 ∧ StackOpenDefs.PSOk m.dmem (psP m) ∧ word m.dmem (psP m) = 0
  psR : ∀ q, StackOpenDefs.PsBytes m.dmem (psP m) q →
    (m.dmem.get? q).isSome ∧ ¬InRange (W K m) (stack + K + 8) q ∧ ¬InRange base size q
  sep : [(outOf m, 72), (pV m, 24), (wV m, 24), (psP m, 280)].Pairwise fun a b => Apart a.1 a.2 b.1 b.2
  run : ∃ s s', Runs (C.productSumcheck (vecE m.dmem (pV m)) (vecE m.dmem (wV m)))
    (StackOpenDefs.psOf m.dmem (psP m)) s s'

/-- **`product_sumcheck`'s postcondition**: the transcript after is the moves' run with result `s`, the result's
second vector; three well formed vectors in fresh blocks; every byte outside the output, the prover state, the
registry, the stack, bytes not data memory and the freed or reallocated blocks as it was. -/
def Post (m m' : MachineData) : Prop :=
  (∃ s, Runs (C.productSumcheck (vecE m.dmem (pV m)) (vecE m.dmem (wV m))) (StackOpenDefs.psOf m.dmem (psP m)) s
      (StackOpenDefs.psOf m'.dmem (psP m)) ∧ vecE m'.dmem (at' (outOf m) 24) = s) ∧
    (∀ o ∈ [0, 24, 48], VecAt m'.dmem (at' (outOf m) o) 16 ∧ FreshV m.dmem m'.dmem (at' (outOf m) o) 16) ∧
    StackOpenDefs.PSOk m'.dmem (psP m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 72 q ∨ InRange (psP m) 280 q ∨ InRange base size q ∨
      InRange (W K m) (stack + K) q ∨ m.dmem.get? q = none ∨ Moved m q ∨ PsBlk m q) ∧
    SavedOut m m' (fun q => Moved m q ∨ PsBlk m q)

end

end ProductSumcheck

end

end X86.Pilot.LeafBalanceCallees
