module

public import ProverAsm.Bus.X64.Sort.Sort8K.Code
public import ProverAsm.Bus.X64.Sort.Sort8K.Model

/-!
# What a `sort8_stable` monomorph's edges compute

The ghosts each edge gives and the elements it writes, stated on the source cut's environment `E` by what the code
reads there (`elAt`: the two words of an element) and the monomorph's `is_less` (`lt`). Each monomorph proves them
on its own code (`Sem`); the steps (`Sort8K.Steps`) use them for both.

- `SigA`, `SigB`: `sort4_stable`'s offsets after its first two comparisons, and its picks (the minimum, the maximum,
  `unknown_left`, `unknown_right`) after the next two;
- `CopyRun`: the four it writes to the scratch, the unknowns in the order of the fifth comparison;
- `SigM1`, `SigM`: the merge's four element pointers after a step from each end (`left`, `right` forward on
  `is_less(*right, *left)`, `left_rev`, `right_rev` back on `is_less(*right_rev, *left_rev)`); `UpW`, `DownW`: the
  element each step writes;
- `MetE`: the merge's two ends met, which the last walk's panic leaves contradict.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The element at byte `o` of region `r`: its two words. -/
def elAt (E : Env) (r o : Nat) : Nat × Nat := ((E.load r o 8).toNat, (E.load r (o + 8) 8).toNat)

/-- The element written at byte `o` of region `r` is the one at `src E` (a region, a byte offset of it). -/
def CopyW (S : SState) (r o : Nat) (src : Env → Nat × Nat) : Prop :=
  ∀ w < 2, ∃ v : Sym, (∀ t < 8, findWrite r (o + 8 * w + t) S.mem = some (v, t)) ∧
    ∀ [Kraken.Labels] (E : Env), v.eval E = E.load (src E).1 ((src E).2 + 8 * w) 8

/-- The ghosts' value that the cut's aliases say. -/
def AlIn [Kraken.Labels] (c : Cut2) (E : Env) : Prop :=
  ∀ q ∈ c.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2

/-- The cut's aliases, as a `Match` with its state has them. -/
def AlHyp [Kraken.Labels] (c : Cut2) (E : Env) : Prop :=
  ∀ x r o, c.S.aliases.lookup x = some (r, o) → x.eval E = E.base r + BitVec.ofInt 64 o

section
variable (lt : Nat × Nat → Nat × Nat → Bool)

/-! ## `sort4_stable` on the group from element `i0` of region 1 -/

/-- `c1 = is_less(v[1], v[0])`. -/
def c1E (E : Env) (i0 : Nat) : Bool := lt (elAt E 1 (16 * (i0 + 1))) (elAt E 1 (16 * i0))

/-- `c2 = is_less(v[3], v[2])`. -/
def c2E (E : Env) (i0 : Nat) : Bool := lt (elAt E 1 (16 * (i0 + 3))) (elAt E 1 (16 * (i0 + 2)))

/-- The offsets of `a`, `b`, `c - 32`, `d` in the group: the first two comparisons'. -/
def SigA [Kraken.Labels] (σ : List (Nat × Sym)) (E : Env) (i0 : Nat) : Prop :=
  gOf σ E 18 = BitVec.ofNat 64 (16 * (c1E lt E i0).toNat) ∧
    gOf σ E 19 = BitVec.ofNat 64 (16 * (!c1E lt E i0).toNat) ∧
    gOf σ E 20 = BitVec.ofNat 64 (16 * (c2E lt E i0).toNat) ∧
    gOf σ E 21 = BitVec.ofNat 64 (16 * (3 - (c2E lt E i0).toNat))

/-- The offsets in `v` of `a`, `b`, `c`, `d`, from the ghosts the first two comparisons gave. -/
def oA (E : Env) (i0 : Nat) : BitVec 64 := E.vars 18 + BitVec.ofNat 64 (16 * i0)
def oB (E : Env) (i0 : Nat) : BitVec 64 := E.vars 19 + BitVec.ofNat 64 (16 * i0)
def oC (E : Env) (i0 : Nat) : BitVec 64 := E.vars 20 + BitVec.ofNat 64 (16 * i0 + 32)
def oD (E : Env) (i0 : Nat) : BitVec 64 := E.vars 21 + BitVec.ofNat 64 (16 * i0)

/-- `c3 = is_less(c, a)`. -/
def c3E (E : Env) (i0 : Nat) : Bool :=
  lt (elAt E 1 (16 * i0 + 32 + (E.vars 20).toNat)) (elAt E 1 (16 * i0 + (E.vars 18).toNat))

/-- `c4 = is_less(d, b)`. -/
def c4E (E : Env) (i0 : Nat) : Bool :=
  lt (elAt E 1 (16 * i0 + (E.vars 21).toNat)) (elAt E 1 (16 * i0 + (E.vars 19).toNat))

/-- The offsets in `v` of the minimum, the maximum, `unknown_left`, `unknown_right`. -/
def SigB [Kraken.Labels] (σ : List (Nat × Sym)) (E : Env) (i0 : Nat) : Prop :=
  gOf σ E 22 = (if c3E lt E i0 then oC E i0 else oA E i0) ∧
    gOf σ E 23 = (if c4E lt E i0 then oB E i0 else oD E i0) ∧
    gOf σ E 24 = (if c3E lt E i0 then oA E i0 else if c4E lt E i0 then oC E i0 else oB E i0) ∧
    gOf σ E 25 = (if c4E lt E i0 then oD E i0 else if c3E lt E i0 then oB E i0 else oC E i0)

/-- `c5 = is_less(unknown_right, unknown_left)`. -/
def c5E (E : Env) : Bool := lt (elAt E 1 (E.vars 25).toNat) (elAt E 1 (E.vars 24).toNat)

/-- The four `sort4_stable` writes at byte `o` of the scratch (region 3): the minimum, the unknowns in the fifth
comparison's order, the maximum. -/
def CopyRun (S : SState) (o : Nat) : Prop :=
  CopyW S 3 o (fun E => (1, (E.vars 22).toNat)) ∧
    CopyW S 3 (o + 16) (fun E => (1, (if c5E lt E then E.vars 25 else E.vars 24).toNat)) ∧
    CopyW S 3 (o + 32) (fun E => (1, (if c5E lt E then E.vars 24 else E.vars 25).toNat)) ∧
    CopyW S 3 (o + 48) (fun E => (1, (E.vars 23).toNat))

/-! ## The merge -/

/-- The merge's first step from the front: `is_less(r[0], l[0])`, `r[0]` the second group's minimum in `v`, `l[0]`
the scratch's first. -/
def m0f (E : Env) : Bool := lt (elAt E 1 (E.vars 22).toNat) (elAt E 3 0)

/-- From the back: `is_less(r[3], l[3])`, `r[3]` the second group's maximum. -/
def m0b (E : Env) : Bool := lt (elAt E 1 (E.vars 23).toNat) (elAt E 3 48)

/-- The pointers after the first step from each end, the scratch region 3. -/
def SigM1 [Kraken.Labels] (σ : List (Nat × Sym)) (E : Env) : Prop :=
  gOf σ E 26 = E.base 3 + BitVec.ofNat 64 (16 * (!m0f lt E).toNat) ∧
    gOf σ E 27 = E.base 3 + BitVec.ofNat 64 (64 + 16 * (m0f lt E).toNat) ∧
    gOf σ E 28 = E.base 3 + BitVec.ofNat 64 48 - BitVec.ofNat 64 (16 * (m0b lt E).toNat) ∧
    gOf σ E 29 = E.base 3 + BitVec.ofNat 64 112 - BitVec.ofNat 64 (16 * (!m0b lt E).toNat)

/-- The first steps' writes, to `dst` (region 2). -/
def CopyM1 (S : SState) : Prop :=
  CopyW S 2 0 (fun E => if m0f lt E then (1, (E.vars 22).toNat) else (3, 0)) ∧
    CopyW S 2 112 (fun E => if m0b lt E then (3, 48) else (1, (E.vars 23).toNat))

/-- A step from the front: `is_less(*right, *left)`, regions 4 and 3. -/
def mF (E : Env) : Bool := lt (elAt E 4 0) (elAt E 3 0)

/-- From the back: `is_less(*right_rev, *left_rev)`, regions 6 and 5. -/
def mB (E : Env) : Bool := lt (elAt E 6 0) (elAt E 5 0)

/-- `left`, `right`, `left_rev`, `right_rev` after the steps. -/
def nL (E : Env) : BitVec 64 := E.base 3 + BitVec.ofNat 64 (16 * (!mF lt E).toNat)
def nR (E : Env) : BitVec 64 := E.base 4 + BitVec.ofNat 64 (16 * (mF lt E).toNat)
def nLR (E : Env) : BitVec 64 := E.base 5 - BitVec.ofNat 64 (16 * (mB lt E).toNat)
def nRR (E : Env) : BitVec 64 := E.base 6 - BitVec.ofNat 64 (16 * (!mB lt E).toNat)

/-- The pointers after a step from each end. -/
def SigM [Kraken.Labels] (σ : List (Nat × Sym)) (E : Env) : Prop :=
  gOf σ E 26 = nL lt E ∧ gOf σ E 27 = nR lt E ∧ gOf σ E 28 = nLR lt E ∧ gOf σ E 29 = nRR lt E

/-- The front step's write at byte `o` of `dst` (region 1): `*right` if it is less, else `*left`. -/
def UpW (S : SState) (o : Nat) : Prop := CopyW S 1 o fun E => if mF lt E then (4, 0) else (3, 0)

/-- The back step's write: `*left_rev` if `*right_rev` is less, else `*right_rev`. -/
def DownW (S : SState) (o : Nat) : Prop := CopyW S 1 o fun E => if mB lt E then (5, 0) else (6, 0)

/-- The two ends met: `left == left_rev + 1`, `right == right_rev + 1`. -/
def MetE (E : Env) : Prop := nL lt E = nLR lt E + 16#64 ∧ nR lt E = nRR lt E + 16#64

/-- A leaf of the last walk: the return, its writes the last two steps', or the panic block, whose conditions
contradict the ends' meeting. -/
def LastSem {s : Shape} (lf : Leaf) : Prop :=
  (lf.stop = .ret (.var 16) ∧ exitOk 40 (cm s 3).toCut lf.S (.var 16) (frW ++ [(1, 48, 80)]) = true ∧
      UpW lt lf.S 48 ∧ DownW lt lf.S 64) ∨
    (lf.stop = .at s.panic ∧ ∀ [Kraken.Labels] (g : Nat → BitVec 64) (d : MachineData) (ret : BitVec 64),
      AlHyp (cm s 3) ((cm s 3).toCut.env g d ret) →
      CondsOk ((cm s 3).toCut.env g d ret) lf.conds → ¬MetE lt ((cm s 3).toCut.env g d ret))

end

/-- **What a monomorph's edges compute**: its `is_less`, the strict part of a total preorder `Le`, and the edges'
ghosts and writes by it. -/
structure Sem {s : Shape} (W : Walks s) where
  lt : Nat × Nat → Nat × Nat → Bool
  Le : Nat × Nat → Nat × Nat → Prop
  hlt : LtOf lt Le
  sigA0 : ∀ [Kraken.Labels] (E : Env), SigA lt (W.σA 0) E 0
  sigA4 : ∀ [Kraken.Labels] (E : Env), SigA lt (W.σA 64) E 4
  sigB0 : ∀ [Kraken.Labels] (E : Env), SigB lt (W.σB 0) E 0
  sigB4 : ∀ [Kraken.Labels] (E : Env), SigB lt (W.σB 64) E 4
  runB1 : CopyRun lt W.sB1 0
  runB2 : CopyRun lt W.sB2 64
  copyM1 : CopyM1 lt W.sB2
  sigM1 : ∀ [Kraken.Labels] (E : Env), SigM1 lt W.σM1 E
  alM1 : ∀ [Kraken.Labels] (g : Nat → BitVec 64) (d d' : MachineData) (ret ret' : BitVec 64),
    AlIn (cm s 1) ((cm s 1).toCut.env (gOf W.σM1 ((b2 s).toCut.env g d ret)) d' ret')
  sigM12 : ∀ [Kraken.Labels] (E : Env), SigM lt W.σM12 E
  sigM23 : ∀ [Kraken.Labels] (E : Env), SigM lt W.σM23 E
  alM12 : ∀ [Kraken.Labels] (g : Nat → BitVec 64) (d d' : MachineData) (ret ret' : BitVec 64),
    AlHyp (cm s 1) ((cm s 1).toCut.env g d ret) →
    AlIn (cm s 2) ((cm s 2).toCut.env (gOf W.σM12 ((cm s 1).toCut.env g d ret)) d' ret')
  alM23 : ∀ [Kraken.Labels] (g : Nat → BitVec 64) (d d' : MachineData) (ret ret' : BitVec 64),
    AlHyp (cm s 2) ((cm s 2).toCut.env g d ret) →
    AlIn (cm s 3) ((cm s 3).toCut.env (gOf W.σM23 ((cm s 2).toCut.env g d ret)) d' ret')
  copyM12 : UpW lt W.sM1 16 ∧ DownW lt W.sM1 96
  copyM23 : UpW lt W.sM2 32 ∧ DownW lt W.sM2 80
  last : ∃ lv, run W.code W.jt (cuts s) (cm s 3).i (cm s 3).S = some lv ∧ ∀ lf ∈ lv, LastSem lt (s := s) lf

end

end ProverAsm.Bus.X64.Sort.Sort8K
