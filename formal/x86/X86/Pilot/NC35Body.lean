module

public import X86.Pilot.NC35Model
public import X86.Pilot.FieldDot
public import X86.Pilot.XmulXAtF128
public import X86.Pilot.AccReduce
public import X86.Spec.Alloc
public import X86.Pilot.FromElemF128Defs

/-!
# `Terms::project`'s pool task (`New_call_35`): the body's interface

The task body (`NC35Model.TaskOk`, directives 32 to 852) is `Projection::new(terms, range)`, a `feed` per block `h`
of the range (each after `sequences.block`), then `finish()` and the frees (`crates/stable_prover/pcs/src/stack_open/
basis.rs`). This module fixes, for the two remaining parts to be proved apart:

- the extra precondition `BP` (the `P` of `TaskOk`): the closure's cells, `Terms` and `Sequences` read-only, apart
  from each other, the stack, the outputs and the registry (`Ob`, `oAt`), and the bounds that keep the binary off its
  `ud2`s;
- the model of the Rust (`blk`: `sequences.block`; `PSt.feed`: `feed`; `finish`): `V35 m t i`, word `i` of task `t`'s
  vector (two per `F128`), is the `V` of `TaskOk`;
- the two cuts inside the body: the `h` loop's head `At134` (directive 134, `.LNew_call_35_15`) and `finish`'s start
  `At600` (`.LNew_call_35_21`), with the frame's words as a table (`tbl`), the heap (`Heap`) and the model's state in
  memory (`PsMem`);
- the two hypotheses left: `HTurnOk` (one turn of the `h` loop, 134 to 134 or 600) and `FinishOk` (600 to 852).

Everything is read from the entry's memory `m.dmem` except the model's state; frame offsets are from `G m`, RSP at
both cuts. All Rust `usize` values are words read as numbers (`toNat`); `BP` keeps every product below `2 ^ 64`.

Layouts (offsets in bytes). The closure: 0 `&n_ranges`, 8 `&per`, 16 `&n_blocks`, 24 `&Terms`, 32 `&Sequences`, 40
`&s`, 48 the output. `Terms`: claims (ptr 8, len 16), patterns (ptr 32, len 40), rings (ptr 56, len 64). A claim (40
bytes): `gamma` (ptr 8, len 16), `range` (24, 32). A pattern (1048): `claims` (ptr 8, len 16), `pi` from 24 (64
`F128`). A ring (88): `fold`'s tables (ptr 8, len 16, each 256 `u128`), `e_hi` (ptr 32, len 40), `first` at 80.
`Sequences`: the tag at 0 (`Lanes` 0, `StackXf` 1, `FoldedXf` 2); `Lanes(words, n)` and `StackXf(words, n)`: `n` at
8, `words` (ptr 16, len 24); `FoldedXf(&Folded)`: the pointer at 8, and `Folded`: `coefs` (ptr 8, len 16), `stride`
at 32. A ring's run (`RingRun`, 3136 bytes in the runs' block): the fold's tag byte at 0, its 128 words from 32, the
sums' 256 words from 1056 (`EndRun`'s layout), the mass's 2 words at 3104.
-/

namespace X86.Pilot.NC35Body

open X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.NC35Model
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.FieldDot (xs)

@[expose] public section

/-! ## The closure's cells, `Terms`, `Sequences` (entry memory) -/

/-- The word at `a + o` at the entry. -/
def ew (m : MachineData) (a : BitVec 64) (o : Nat) : BitVec 64 := word m.dmem (a + BitVec.ofNat 64 o)

def nrW (m : MachineData) : BitVec 64 := word m.dmem (cw m 0)
def perW (m : MachineData) : BitVec 64 := word m.dmem (cw m 8)
def nbW (m : MachineData) : BitVec 64 := word m.dmem (cw m 16)
def tmP (m : MachineData) : BitVec 64 := cw m 24
def sqP (m : MachineData) : BitVec 64 := cw m 32
def sW (m : MachineData) : BitVec 64 := word m.dmem (cw m 40)

def clP (m : MachineData) : BitVec 64 := ew m (tmP m) 8
def clN (m : MachineData) : Nat := (ew m (tmP m) 16).toNat
def paP (m : MachineData) : BitVec 64 := ew m (tmP m) 32
def paN (m : MachineData) : Nat := (ew m (tmP m) 40).toNat
def rgP (m : MachineData) : BitVec 64 := ew m (tmP m) 56
def rgN (m : MachineData) : Nat := (ew m (tmP m) 64).toNat

/-- Claim `c`: its `gamma`'s pointer and length, its range. -/
def cla (m : MachineData) (c : Nat) : BitVec 64 := clP m + BitVec.ofNat 64 (40 * c)
def gamP (m : MachineData) (c : Nat) : BitVec 64 := ew m (cla m c) 8
def gamN (m : MachineData) (c : Nat) : Nat := (ew m (cla m c) 16).toNat
def cS (m : MachineData) (c : Nat) : Nat := (ew m (cla m c) 24).toNat
def cE (m : MachineData) (c : Nat) : Nat := (ew m (cla m c) 32).toNat

/-- Pattern `p`: its claims (`pcl m p i`, the `i`-th), `pi`'s word `x` (element `x / 2`, limb `x % 2`). -/
def pat (m : MachineData) (p : Nat) : BitVec 64 := paP m + BitVec.ofNat 64 (1048 * p)
def pcP (m : MachineData) (p : Nat) : BitVec 64 := ew m (pat m p) 8
def pcN (m : MachineData) (p : Nat) : Nat := (ew m (pat m p) 16).toNat
def pcl (m : MachineData) (p i : Nat) : Nat := (ew m (pcP m p) (8 * i)).toNat
def piW (m : MachineData) (p x : Nat) : BitVec 64 := ew m (pat m p) (24 + 8 * x)

/-- Ring `b`: `fold`'s tables, `e_hi` (`ehW m b h c`: limb `c` of `e_hi[h]`), `first`. -/
def rng (m : MachineData) (b : Nat) : BitVec 64 := rgP m + BitVec.ofNat 64 (88 * b)
def tbP (m : MachineData) (b : Nat) : BitVec 64 := ew m (rng m b) 8
def tbN (m : MachineData) (b : Nat) : Nat := (ew m (rng m b) 16).toNat
def ehP (m : MachineData) (b : Nat) : BitVec 64 := ew m (rng m b) 32
def ehN (m : MachineData) (b : Nat) : Nat := (ew m (rng m b) 40).toNat
def ehW (m : MachineData) (b h c : Nat) : BitVec 64 := ew m (ehP m b) (16 * h + 8 * c)
def fst (m : MachineData) (b : Nat) : Nat := (ew m (rng m b) 80).toNat

/-- `Sequences`' tag and words; `FoldedXf`'s `Folded`. -/
def sqT (m : MachineData) : BitVec 64 := word m.dmem (sqP m)
def sqA (m : MachineData) (o : Nat) : BitVec 64 := ew m (sqP m) o
def fdP (m : MachineData) : BitVec 64 := sqA m 8

/-! ## A task's range of blocks -/

def nr (m : MachineData) : Nat := (nrW m).toNat
/-- Task `t`'s sequence and its range `bS..bE` of blocks (`k * per .. min((k + 1) * per, n_blocks)`). -/
def seqOf (m : MachineData) (t : Nat) : Nat := t / nr m
def kOf (m : MachineData) (t : Nat) : Nat := t % nr m
def bS (m : MachineData) (t : Nat) : Nat := kOf m t * (perW m).toNat
def bE (m : MachineData) (t : Nat) : Nat := min ((kOf m t + 1) * (perW m).toNat) (nbW m).toNat
def bL (m : MachineData) (t : Nat) : Nat := bE m t - bS m t
/-- `q`'s elements: a dot per pattern and block of the range. -/
def nq (m : MachineData) (t : Nat) : Nat := paN m * bL m t

/-! ## The read-only objects -/

section
variable [XHost]

/-- `transpose_bits`' constants: `PAIRS` twice, its second half twice, `order` as bytes, `UNITS`. -/
def k4L : Label := ".LCPI247_4"
def k5L : Label := ".LCPI247_5"
def k6L : Label := ".LCPI247_6"
def k7L : Label := ".LCPI247_7"
def k4B : List UInt8 := [8, 0, 8, 0, 9, 1, 9, 1, 10, 2, 10, 2, 11, 3, 11, 3]
def k5B : List UInt8 := [12, 4, 12, 4, 13, 5, 13, 5, 14, 6, 14, 6, 15, 7, 15, 7]
def k6B : List UInt8 := [0, 4, 1, 5, 2, 6, 3, 7]
def k7B : List UInt8 := [1, 2, 4, 8, 16, 32, 64, 128]

/-- The objects the body reads and never writes. -/
inductive Ob where
  | clo | cNr | cPer | cNb | cS | terms | claims | gamma (c : Nat) | pats | pcl (p : Nat) | rings | tbl (b : Nat)
  | ehi (b : Nat) | seqs | sdat | fold | coefs | xc | gs | ft | k4 | k5 | k6 | k7
  deriving DecidableEq

/-- An object that exists: its index in range, the `Sequences` variant that has it. -/
def Ob.ok (m : MachineData) : Ob → Prop
  | .gamma c => c < clN m
  | .pcl p => p < paN m
  | .tbl b => b < rgN m
  | .ehi b => b < rgN m
  | .sdat => sqT m ≠ 2
  | .fold => sqT m = 2
  | .coefs => sqT m = 2
  | _ => True

/-- An object's bytes. -/
def oAt (m : MachineData) : Ob → BitVec 64 × Nat
  | .clo => (clOf m, 56)
  | .cNr => (cw m 0, 8)
  | .cPer => (cw m 8, 8)
  | .cNb => (cw m 16, 8)
  | .cS => (cw m 40, 8)
  | .terms => (tmP m, 72)
  | .claims => (clP m, 40 * clN m)
  | .gamma c => (gamP m c, 16 * gamN m c)
  | .pats => (paP m, 1048 * paN m)
  | .pcl p => (pcP m p, 8 * pcN m p)
  | .rings => (rgP m, 88 * rgN m)
  | .tbl b => (tbP m b, 32768)
  | .ehi b => (ehP m b, 16 * ehN m b)
  | .seqs => (sqP m, 32)
  | .sdat => (sqA m 16, 8 * (sqA m 24).toNat)
  | .fold => (fdP m, 40)
  | .coefs => (ew m (fdP m) 8, 16 * (ew m (fdP m) 16).toNat)
  | .xc => (XmulXAt.T, 1536)
  | .gs => (AccReduce.T, 16)
  | .ft => (FieldMul.tableAddr, 16)
  | .k4 => ((Labels.label k4L).toBitVec, 16)
  | .k5 => ((Labels.label k5L).toBitVec, 16)
  | .k6 => ((Labels.label k6L).toBitVec, 8)
  | .k7 => ((Labels.label k7L).toBitVec, 8)

variable [AllocModel]

/-- Read-only: data memory at the entry, not wrapping, apart from the stack, the registry and the outputs. -/
def RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n (Z m) (stack + 8200) ∧ Apart a n base size ∧
    Apart a n (outE m (sOf m)) (24 * (eOf m - sOf m))

/-- **The body's precondition** (`TaskOk`'s `P`): the nonempty objects read-only and pairwise apart (an empty one, whose
pointer may dangle, is never read); the bounds that keep the binary off its `ud2`s (`n_ranges` and `s` nonzero, the
rings' count at 63-65, `from_elem`'s at 60 and 611, a task's range nonempty at 131 and 614, a claim index inside the
claims at 302, 320, 651, a claim's range inside its `gamma` at 670, `e_hi` covering the blocks at 473, eight fold tables
at 537, a ring's terms starting inside the row at 764, the `FoldedXf` limb at 219); `x_at`'s rows (`StackXf`'s words,
`FoldedXf`'s coefficients) of nonzero length when the object is empty, so an empty one's rows are the empty slice at 8
(`x_at`'s contract wants a row apart from its table and its return address even when empty); the constants' bytes
(`G_SPILL` for `Acc8::reduce`, `transpose_bits`' four); `s` is 1 or 2 and the indices below `2 ^ 62` (`2 m + j` at 157
and 183, `64 h` at 144 without wrapping). -/
structure BP (m : MachineData) : Prop where
  roP : ∀ o, Ob.ok m o → 0 < (oAt m o).2 → RO m (oAt m o).1 (oAt m o).2
  apP : ∀ o o', Ob.ok m o → Ob.ok m o' → 0 < (oAt m o).2 → 0 < (oAt m o').2 → o ≠ o' →
    Apart (oAt m o).1 (oAt m o).2 (oAt m o').1 (oAt m o').2
  nr0 : nrW m ≠ 0
  s12 : sW m = 1 ∨ sW m = 2
  e62 : eOf m < 2 ^ 62
  nb57 : (nbW m).toNat < 2 ^ 57
  kp : ∀ t, sOf m ≤ t → t < eOf m → (kOf m t + 1) * (perW m).toNat < 2 ^ 64
  ne : ∀ t, sOf m ≤ t → t < eOf m → bS m t < bE m t
  q16 : ∀ t, sOf m ≤ t → t < eOf m → 16 * nq m t ≤ 9223372036854775800
  nt16 : 16 * (clN m + 128 * rgN m) ≤ 9223372036854775800
  rg63 : rgN m ≤ 2941126287262364
  pcl : ∀ p < paN m, ∀ i < pcN m p, pcl m p i < clN m
  gam : ∀ c < clN m, cE m c ≤ gamN m c
  tb8 : ∀ b < rgN m, tbN m b = 8
  eh : ∀ b < rgN m, (nbW m).toNat ≤ ehN m b
  fst : ∀ b < rgN m, fst m b ≤ clN m + 128 * rgN m
  tag : sqT m = 0 ∨ sqT m = 1 ∨ sqT m = 2
  xr : (sqT m = 1 → sqA m 24 = 0 → sqA m 8 ≠ 0) ∧ (sqT m = 2 → ew m (fdP m) 16 = 0 → ew m (fdP m) 32 ≠ 0)
  xcLo : 16 ≤ XmulXAt.T.toNat
  ftAl : FieldMul.tableAddr.toNat % 16 = 0
  gs0 : word m.dmem AccReduce.T = BitVec.ofNat 64 VecLanes.G0
  gs1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  k4 : bytesOf m.dmem (Labels.label k4L).toBitVec 16 = k4B
  k5 : bytesOf m.dmem (Labels.label k5L).toBitVec 16 = k5B
  k6 : bytesOf m.dmem (Labels.label k6L).toBitVec 8 = k6B
  k7 : bytesOf m.dmem (Labels.label k7L).toBitVec 8 = k7B

/-- `BP.roP`, the size's positivity decided for a fixed-size object. -/
theorem BP.ro {m : MachineData} (h : BP m) (o : Ob) (ho : Ob.ok m o)
    (hp : 0 < (oAt m o).2 := by simp [oAt]) :
    RO m (oAt m o).1 (oAt m o).2 :=
  h.roP o ho hp

/-- `BP.apP`, the sizes' positivity decided for fixed-size objects. -/
theorem BP.ap {m : MachineData} (h : BP m) (o o' : Ob) (ho : Ob.ok m o) (ho' : Ob.ok m o') (hne : o ≠ o')
    (hp : 0 < (oAt m o).2 := by simp [oAt]) (hp' : 0 < (oAt m o').2 := by simp [oAt]) :
    Apart (oAt m o).1 (oAt m o).2 (oAt m o').1 (oAt m o').2 :=
  h.apP o o' ho ho' hp hp' hne

end

/-! ## The model: `sequences.block` -/

/-- `whir_lanes::row`'s test: the row `l * n .. (l + 1) * n` reversed or past `v`'s length `vl` (then empty). -/
def rowBad (l n vl : BitVec 64) : Bool := ((l + 1) * n).ult (l * n) || vl.ult ((l + 1) * n)

section
variable [XHost]

/-- **`sequences.block(m, j, h, &mut words)`'s word `x`** for task `t` (`m`, `j` its sequence's quotient and remainder
by `s`), from the entry's memory, as the binary computes it (`whir_lanes::row` and `x_at` by their models). `Lanes`:
the row `2 m + j`'s words `64 h + x`, zero if the row is empty or shorter than `64 (h + 1)`; `StackXf`: `x_at(row
2 m, 64 h + x)`; `FoldedXf`: limb `j` of `x_at(lane 2 m, 64 h + x)`. -/
def blk (m : MachineData) (t h x : Nat) : BitVec 64 :=
  let q := seqOf m t
  let mm := q / (sW m).toNat
  let j := q % (sW m).toNat
  let c := BitVec.ofNat 64 (64 * h + x)
  if sqT m = 0 then
    let l := BitVec.ofNat 64 (2 * mm + j)
    let rp := sqA m 16 + l * sqA m 8 * 8
    if rowBad l (sqA m 8) (sqA m 24) then 0
    else if 64 * h + 63 < (sqA m 8).toNat ∧ rp ≠ 0 then word m.dmem (rp + BitVec.ofNat 64 (8 * (64 * h + x)))
    else 0
  else if sqT m = 1 then
    let l := BitVec.ofNat 64 (2 * mm)
    let bad := rowBad l (sqA m 8) (sqA m 24)
    XmulXAt.xAt m.dmem (if bad then 8 else sqA m 16 + l * sqA m 8 * 8) (if bad then 0 else (sqA m 8).toNat)
      XmulXAt.T c
  else
    let l := BitVec.ofNat 64 (2 * mm)
    let st := ew m (fdP m) 32
    let bad := rowBad l st (ew m (fdP m) 16)
    let v := XmulXAtF128.xAt2 m.dmem (if bad then 8 else ew m (fdP m) 8 + (l * st) <<< 4)
      (if bad then 0 else st.toNat) XmulXAt.T c
    if j = 0 then v.1 else v.2

end

/-! ## The model: `Projection` -/

/-- `f 0 ^ ... ^ f (n - 1)` at 128 bits. -/
def xs128 : Nat → (Nat → BitVec 128) → BitVec 128
  | 0, _ => 0
  | n + 1, f => xs128 n f ^^^ f n

/-- `bit 0 + 2 bit 1 + ... + 2 ^ (n - 1) bit (n - 1)`. -/
def bsum (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bsum f n + (if f n then 2 ^ n else 0)

/-- **`dot_block(pi, words)`**'s limb `c`: `sum_x pi[x] * words[x]` unreduced (each limb of `pi[x]` carry-less times
`words[x]`), reduced once. -/
def dotBlock (pi w : Nat → BitVec 64) (c : Nat) : BitVec 64 :=
  let s := xs128 64 fun x => BitVec.clmul (pi (2 * x + c)) (w x)
  red64 (s.extractLsb' 0 64) (s.extractLsb' 64 64)

/-- Byte `n` of column `j` of `transpose_bits`: bit `k` is bit `n` of `words[8 j + k]`. -/
def colByte (w : Nat → BitVec 64) (n j : Nat) : Nat := bsum (fun k => (w (8 * j + k)).getLsbD n) 8

/-- **`ring.fold(words)`**'s word `i` (element `i / 2`, limb `i % 2`): `fold_columns` over the eight tables from
`tb` (4096 bytes each), the `XOR` of table `j`'s entry at column `j`'s byte. -/
def foldW (d : DataMem) (tb : BitVec 64) (w : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  xs 8 fun j => word d (tb + BitVec.ofNat 64 (4096 * j + 16 * colByte w (i / 2) j + 8 * (i % 2)))

/-- A ring's run: the fold's tag, its 128 words, the mass's 2 words, the 8 sums' 256 words, in the run's layout. -/
structure Run where
  tag : Bool
  fold : Nat → BitVec 64
  mass : Nat → BitVec 64
  sig : Nat → BitVec 64

/-- `fold[k].mul_unreduced(splat(mass))`'s part of sum word `j` (`EndRun.prodW`): `j = 32 k + o`, `o` coefficient
`o / 4 % 2`'s word `o % 2` of element `2 (o / 8) + o / 2 % 2`. -/
def prodJ (R : Run) (j : Nat) : BitVec 64 :=
  let k := j / 32
  let o := j % 32
  let e := 2 * (o / 8) + o / 2 % 2
  (kar (o / 4 % 2) (R.fold (16 * k + 2 * e)) (R.fold (16 * k + 2 * e + 1)) (R.mass 0) (R.mass 1)).extractLsb'
    (64 * (o % 2)) 64

/-- `end_run` on one run (`EndRun.RunDone`): the sums gain the products if the fold is there, the tag and mass
cleared. -/
def Run.endRun (R : Run) : Run :=
  { R with tag := false, mass := fun _ => 0, sig := fun j => R.sig j ^^^ (if R.tag then prodJ R j else 0) }

/-- A run as `Projection::new` leaves it. -/
def Run.init : Run := ⟨false, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- The `Projection`'s state: `last` (64 words), `q`'s words (two per element), the runs. -/
structure PSt where
  last : Option (Nat → BitVec 64)
  q : Nat → BitVec 64
  run : Nat → Run

def PSt.init : PSt := ⟨none, fun _ => 0, fun _ => Run.init⟩

/-- `end_run`: every run of the `rgN m` ended. -/
def PSt.endRuns (m : MachineData) (st : PSt) : PSt :=
  { st with run := fun b => if b < rgN m then (st.run b).endRun else st.run b }

/-- `self.last.as_ref() == Some(words)`. -/
def PSt.same (st : PSt) (w : Nat → BitVec 64) : Bool :=
  match st.last with
  | some l => (List.range 64).all fun x => l x == w x
  | none => false

/-- `terms.active(pattern p, h)`: one of its claims' ranges holds `h`. -/
def active (m : MachineData) (p h : Nat) : Bool :=
  (List.range (pcN m p)).any fun i => decide (cS m (pcl m p i) ≤ h ∧ h < cE m (pcl m p i))

/-- Word `a` of `q` with element `i` set to the limbs `v`. -/
def upd2 (q : Nat → BitVec 64) (i : Nat) (v : Nat → BitVec 64) (a : Nat) : BitVec 64 :=
  if a = 2 * i then v 0 else if a = 2 * i + 1 then v 1 else q a

/-- `feed`'s turn of pattern `p` at block `h` of task `t` (`sm` the block's equality with the last): if active,
`q[p len + h - start]` is the element before it when `sm` and the pattern was active at `h - 1`, else
`dot_block(pi, words)`. -/
def qStep (m : MachineData) (t h : Nat) (w : Nat → BitVec 64) (sm : Bool) (q : Nat → BitVec 64) (p : Nat) :
    Nat → BitVec 64 :=
  if active m p h then
    let i := p * bL m t + (h - bS m t)
    upd2 q i (if sm && active m p (h - 1) then fun c => q (2 * (i - 1) + c) else dotBlock (piW m p) w)
  else q

section
variable [XHost]

/-- `feed`'s turn of ring `b` at block `h`: if `e_hi[h]` is nonzero, the mass gains it and the fold is set if absent
(`ring.fold(words)`). -/
def rStep (m : MachineData) (h : Nat) (w : Nat → BitVec 64) (b : Nat) (R : Run) : Run :=
  if ehW m b h 0 = 0 ∧ ehW m b h 1 = 0 then R
  else
    { R with
      tag := true
      mass := fun c => R.mass c ^^^ ehW m b h c
      fold := if R.tag then R.fold else foldW m.dmem (tbP m b) w }

/-- **`feed(h, words)`**: unless the block equals the last, `end_run` and `last = Some(words)`; then each pattern's
dot (`qStep`, in order) and each ring's run (`rStep`). -/
def PSt.feed (m : MachineData) (t h : Nat) (w : Nat → BitVec 64) (st : PSt) : PSt :=
  let sm := st.same w
  let st1 := if sm then st else { st.endRuns m with last := some w }
  { st1 with
    q := (List.range (paN m)).foldl (qStep m t h w sm) st1.q
    run := fun b => if b < rgN m then rStep m h w b (st1.run b) else st1.run b }

/-- The state after the first `n` blocks of task `t`'s range. -/
def psAt (m : MachineData) (t : Nat) : Nat → PSt
  | 0 => PSt.init
  | n + 1 => (psAt m t n).feed m t (bS m t + n) (blk m t (bS m t + n))

/-! ## The model: `finish` -/

/-- `field::dot(a, b)`'s limb `c` over `n` elements given as words, `g` `field::mul`'s table (`FieldDot.rv` with
`eW d A i h` as `a (2 i + h)`). -/
def dotW (g : V) (a b : Nat → BitVec 64) (n c : Nat) : BitVec 64 :=
  if n = 0 then 0 else
    let pw := fun i q => (kar c (a (2 * i)) (a (2 * i + 1)) (b (2 * i)) (b (2 * i + 1))).extractLsb' (64 * q) 64
    let vs := fun q => xs (n / 8) fun t => xs 8 fun e => pw (8 * t + e) q
    let j := 8 * (n / 8)
    red64 (vs 0) (vs 1) ^^^ xs (n % 8) fun i =>
      (mulF128 g (pair (a (2 * (j + i) + 1)) (a (2 * (j + i))))
        (pair (b (2 * (j + i) + 1)) (b (2 * (j + i))))).extractLsb' (64 * c) 64

/-- Limb `c` of slice `n < 64` of a run's sums: `Acc8::reduce` of sum `n / 8`, element `n % 8` (`AccReduce.Post`). -/
def slice (R : Run) (n c : Nat) : BitVec 64 :=
  let e := n % 8
  let o := 32 * (n / 8) + 8 * (e / 2) + 4 * c + 2 * (e % 2)
  red64 (R.sig o) (R.sig (o + 1))

/-- `transpose_s_hat`'s word `w < 128`: bit `n` is bit `w` of slice `n` (limb `w / 64`, bit `w % 64`). -/
def sHat (R : Run) (w : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (bsum (fun n => (slice R n (w / 64)).getLsbD (w % 64)) 64)

/-- `finish`'s claims, in order (pattern by pattern, each pattern's claims in order) over a zero row: claim `c`'s
range cut to the task's, if nonempty, gives `row[c] = dot(gamma_c[range], q[p len + range - start])`. -/
def rowClaims (m : MachineData) (t : Nat) (q : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range (paN m)).foldl (fun row p => (List.range (pcN m p)).foldl (fun row i =>
    let c := pcl m p i
    let rs := max (cS m c) (bS m t)
    let re := min (cE m c) (bE m t)
    if rs < re then
      upd2 row c fun cc => dotW (word128 m.dmem FieldMul.tableAddr) (fun a => ew m (gamP m c) (16 * rs + 8 * a))
        (fun a => q (2 * (p * bL m t + (rs - bS m t)) + a)) (re - rs) cc
    else row) row) (fun _ => 0)

/-- `finish`'s rings, in order: ring `b`'s terms `first + w` (`w < 128`, inside the row of `n_terms`) the low limb
`transpose_s_hat`'s word `w`, the high limb zero. -/
def rowRings (m : MachineData) (runs : Nat → Run) (row : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range (rgN m)).foldl (fun row b a =>
    if fst m b ≤ a / 2 ∧ a / 2 < fst m b + 128 ∧ a / 2 < nT m then
      (if a % 2 = 0 then sHat (runs b) (a / 2 - fst m b) else 0)
    else row a) row

/-- **`finish()`**'s row from the state: `end_run`, then the claims and the rings. -/
def finish (m : MachineData) (t : Nat) (st : PSt) : Nat → BitVec 64 :=
  rowRings m (st.endRuns m).run (rowClaims m t (st.endRuns m).q)

/-- **The vector the body leaves** (`TaskOk`'s `V`): `finish()` after every block of task `t`'s range. -/
def V35 (m : MachineData) (t i : Nat) : BitVec 64 := finish m t (psAt m t (bL m t)) i

end

/-! ## `from_elem`'s contract with the registry kept -/

section
variable [AllocModel]

/-- `from_elem`'s Post with every entry of the registry at a byte of data memory kept, but the new block's when one is
allocated. `FromElemF128.Post` keeps them except also at `8` (its `n = 0` case's dangling pointer); the body's cuts and
`At852` keep every entry, so both `from_elem` calls (`q` at 60, the row at 611) are taken with this contract. -/
def FeLv (m m' : MachineData) : Prop :=
  FromElemF128.Post m m' ∧
    ∀ q, (FromElemF128.nOf m ≠ 0 → q ≠ FromElemF128.ptrO m m') → (m.dmem.get? q).isSome →
    live m'.dmem q = live m.dmem q

end

/-! ## The cuts -/

/-- What the task allocated: `q`'s capacity and pointer, the runs' pointer (32 when there are no rings). -/
structure Alc where
  qc : BitVec 64
  qp : BitVec 64
  rp : BitVec 64

/-- **The frame's words** at both cuts (offsets from `G m`): the runs (24, 32), `q` (56, 88), the range (64, 72, its
length 80), `e` (312), the task (336), its sequence (368), and the `Projection`'s fields: `q` (1112, 1120, 1128), the
runs (1136, 1144, 1152), `terms` (1160), `blocks` (1168, 1176). -/
def tbl (m : MachineData) (t : Nat) (A : Alc) : List (Nat × BitVec 64) :=
  [(24, A.rp), (32, ew m (tmP m) 64), (56, A.qp), (64, BitVec.ofNat 64 (bS m t)), (72, BitVec.ofNat 64 (bE m t)),
    (80, BitVec.ofNat 64 (bL m t)), (88, BitVec.ofNat 64 (nq m t)), (312, m.regs.get64 .rdx),
    (336, BitVec.ofNat 64 t), (368, BitVec.ofNat 64 (seqOf m t)), (1112, A.qc), (1120, A.qp),
    (1128, BitVec.ofNat 64 (nq m t)), (1136, ew m (tmP m) 64), (1144, A.rp), (1152, ew m (tmP m) 64),
    (1160, tmP m), (1168, BitVec.ofNat 64 (bS m t)), (1176, BitVec.ofNat 64 (bE m t))]

/-- Run `r`'s address. -/
def runA (A : Alc) (r : Nat) : BitVec 64 := A.rp + BitVec.ofNat 64 (3136 * r)

section
variable [AllocModel]

/-- The task's blocks, relative to the head's memory `d0`: `q` (`16 qc` bytes, at least `nq`) and the runs (`3136`
bytes each, 32-byte aligned), apart. -/
structure Heap (m : MachineData) (t : Nat) (d0 d : DataMem) (A : Alc) : Prop where
  qcap : nq m t ≤ A.qc.toNat
  q63 : A.qc.toNat * 16 < 2 ^ 63
  qb : A.qc ≠ 0 → NB d0 d A.qp (16 * A.qc.toNat)
  rb : rgN m ≠ 0 → NB d0 d A.rp (3136 * rgN m)
  ral : A.rp.toNat % 32 = 0
  qr : A.qc ≠ 0 → rgN m ≠ 0 → Apart A.qp (16 * A.qc.toNat) A.rp (3136 * rgN m)
  /-- No rings: the runs' pointer is the dangling 32. -/
  rp0 : rgN m = 0 → A.rp = 32

end

/-- **The model's state in memory**: `q`'s `2 nq` words; each run's tag byte (0 or 1), its fold's words when tagged,
its mass and sums. -/
structure PsMem (m : MachineData) (t : Nat) (d : DataMem) (A : Alc) (st : PSt) : Prop where
  q : ∀ i < 2 * nq m t, word d (A.qp + BitVec.ofNat 64 (8 * i)) = st.q i
  tag : ∀ r < rgN m, d.get? (runA A r) = some (if (st.run r).tag then 1 else 0)
  fold : ∀ r < rgN m, (st.run r).tag = true → ∀ i < 128,
    word d (runA A r + BitVec.ofNat 64 (32 + 8 * i)) = (st.run r).fold i
  mass : ∀ r < rgN m, ∀ i < 2, word d (runA A r + BitVec.ofNat 64 (3104 + 8 * i)) = (st.run r).mass i
  sig : ∀ r < rgN m, ∀ i < 256, word d (runA A r + BitVec.ofNat 64 (1056 + 8 * i)) = (st.run r).sig i

section
variable [XHost] [AllocModel]

/-- What both cuts keep: the task in range; R15, RSP, RBP, the caller's frame words, the constants, the frame's
table, the heap; relative to the head's memory `d0`, as `At852`: only the stack, the registry and bytes fresh at
`d0` written, `d0`'s data memory and live blocks kept. -/
structure Body (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  lo : sOf m ≤ t
  hi : t < eOf m
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544
  rsp : rspOf st.data = G m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem
  ws : WordsAt st.data.dmem (G m) (tbl m t A)
  heap : Heap m t d0 st.data.dmem A
  fr : SameOutside d0 st.data.dmem
    (fun q => InRange (Z m) (stack + 8200) q ∨ InRange base size q ∨ d0.get? q = none)
  kp : Kept d0 st.data.dmem
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  /-- `d0` keeps the entry's memory, so fresh blocks lie outside the frame. -/
  k0 : Kept m.dmem d0
  /-- `d0` holds the read-only objects' entry bytes. -/
  h0 : SameOutside m.dmem d0 (XT m t)

/-- **The `h` loop's head** (134) at block `h` of task `t`'s range: R12 `h`; R8's bit 0 and frame word 168 whether a
block was fed (`last` is `Some`); frame word 592 (`last`'s tag in the `Projection`) zero; the model's state after the
blocks `bS..h` in memory, `last`'s words at frame 600. -/
structure At134 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 134)
  bd : Body m t d0 A st
  lo : bS m t ≤ h
  hi : h < bE m t
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h
  r8 : (st.data.regs.get64 .r8).getLsbD 0 = decide (bS m t < h)
  w168 : fwd m st.data.dmem 168 = BitVec.ofNat 64 (if bS m t < h then 1 else 0)
  w592 : fwd m st.data.dmem 592 = 0
  ps : PsMem m t st.data.dmem A (psAt m t (h - bS m t))
  last : ∀ l, (psAt m t (h - bS m t)).last = some l → ∀ x < 64, fwd m st.data.dmem (600 + 8 * x) = l x

/-- **`finish`'s start** (600): RBX `&Terms`; the model's state after every block of the range in memory. -/
structure At600 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 600)
  bd : Body m t d0 A st
  rbx : st.data.regs.get64 .rbx = tmP m
  ps : PsMem m t st.data.dmem A (psAt m t (bL m t))
  /-- `end_run`'s arguments at 606, live from 460/464 on every path. -/
  rdi : st.data.regs.get64 .rdi = A.rp
  rsi : st.data.regs.get64 .rsi = ew m (tmP m) 64

/-- **One turn of the `h` loop** (134 to 134 or 600, `.LNew_call_35_15` to its back edge at 596): `sequences.block`
(`whir_lanes::row`, `x_at`, `memcpy`, `memset`), `feed` (`end_run`, `memcpy`, `mul_base_unreduced`, `memset`,
`memcpy`), to the next block's head, or past the range's last block to `finish`'s start. -/
def HTurnOk (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, At134 k m t h d0 A st →
    Eventually (stepX) (fun st' => At134 k m t (h + 1) d0 A st' ∨ At600 k m t d0 A st') st

/-- **`finish` and the frees** (600 to 852): `end_run`, `from_elem` for the row, the claims' `dot`s, the rings'
`Acc8::reduce`s and transposes (`memcpy`, `memset`), the vector moved to frame 1696, `free(q)` and `free(runs)`. -/
def FinishOk (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A st, At600 k m t d0 A st → Eventually (stepX) (At852 k m V35 t d0) st

end

end

end X86.Pilot.NC35Body
