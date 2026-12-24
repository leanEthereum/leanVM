module

public import ProverAsm.Bus.X64.Sort.SmallP.Walks
public import ProverAsm.Bus.X64.Sort.SmallP.Model
public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Bus.X64.Sort.Triple
public import ProverAsm.Contract.Sort.Unstable

/-!
# `small_sort_general<(usize, Placement)>`: the facts its cuts carry

Over the slice `v` (RDI at the entry) of the `n ≤ 32` elements `xs`, `h = n / 2` (`hl`), the scratch `sp` the 1152
bytes below the frame (`Out`, the stack below the frame, holds it). Element `i` of an array at `a` is at `el a i`.

- `Base`: the direction flag clear, the runtime's invariant.
- The presort (`PS8`, `PQ1`, `PQ2`, `PS2`): the slice holds `xs`; `sort4_stable` of `v[o..o + 4)` picks its elements'
  indices (`s4`).
- The insertions (`Head`, `Hole`): a half from offset `o` of the elements `src` (`srcL`, `srcR`): the scratch's first
  `i` of the half are `L.take i` (`Ins`), or the step's `holeAt`; the left half with the right half's presorted
  `p0` (`LeftX`), the right half with the left half sorted (`RightX`).
- The merge (`PMg`, `POd`): the scratch holds the sorted halves `W`; after `k` steps from each end the slice's first and
  last `k` are the merge's (`out W h`), the fronts and backs at `mT W h`'s merges of the halves' tags.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey

set_option Elab.async false

@[expose] public section

/-- The precondition: `0` to `32` elements. -/
abbrev Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) : Prop :=
  SortPre rt S σ TripleAt 24 0 xs m0 ∧ xs.length ≤ 32

/-- A cut of the function: the frame 40 bytes, the outer memory the stack below it, the heap part the slice. -/
abbrev AtP [Host] (k S : Nat) (xs : List T) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 40 (Out S 40 m0) (Hs m0 24 xs.length) c P g st

/-- `h`. -/
abbrev hl (xs : List T) : Nat := xs.length / 2

/-- The left half's elements. -/
abbrev srcL (xs : List T) : List T := xs.take (hl xs)

/-- The right half's. -/
abbrev srcR (xs : List T) : List T := xs.drop (hl xs)

/-- The scratch: 1152 bytes below the frame. -/
def sp (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 1192

/-- Element `i` of an array at `a`. -/
abbrev el (a : BitVec 64) (i : Nat) : BitVec 64 := a + BitVec.ofNat 64 (24 * i)

/-- The elements `L` at `a`. -/
abbrev EAt (d : MachineData) (a : BitVec 64) (L : List T) : Prop := ElemsAt TripleAt 24 d.dmem a L

/-- Insertion step `i` of a half's elements `src`: `L` its elements, the first `i` a sorted permutation of `src`'s
first `i`, the rest `src`'s. -/
def Ins (src L : List T) (i : Nat) : Prop :=
  L.length = src.length ∧ L.drop i = src.drop i ∧ (L.take i).Perm (src.take i) ∧ (L.take i).Pairwise Le

/-- The presorted count: `4` from `8` elements, else `1`. -/
def P0 (xs : List T) (p0 : Nat) : Prop := (p0 = 4 ∧ 8 ≤ xs.length) ∨ (p0 = 1 ∧ 2 ≤ xs.length ∧ xs.length < 8)

/-! ## `sort4_stable`'s choices -/

/-- `is_less` on `xs`' indices. -/
def ltI (xs : List T) (i j : Nat) : Bool := ltB tripleKey.key (xs.getD i default) (xs.getD j default)

/-- `sort4_stable` of the indices `o` to `o + 3` before its fifth comparison: the minimum, `unknown_left`,
`unknown_right`, the maximum (`sort4M`'s). -/
def s4 (lt : Nat → Nat → Bool) (o : Nat) : Nat × Nat × Nat × Nat :=
  let c1 := lt (o + 1) o
  let c2 := lt (o + 3) (o + 2)
  let a := if c1 then o + 1 else o
  let b := if c1 then o else o + 1
  let c := if c2 then o + 3 else o + 2
  let d := if c2 then o + 2 else o + 3
  let c3 := lt c a
  let c4 := lt d b
  (if c3 then c else a, if c3 then a else if c4 then c else b, if c4 then d else if c3 then b else c,
    if c4 then b else d)

/-- `sort4_stable`'s output from its choices. -/
theorem sort4M_s4 (lt : Nat → Nat → Bool) (o : Nat) :
    sort4M lt o (o + 1) (o + 2) (o + 3) = let s := s4 lt o
      [s.1, if lt s.2.2.1 s.2.1 then s.2.2.1 else s.2.1, if lt s.2.2.1 s.2.1 then s.2.1 else s.2.2.1, s.2.2.2] :=
  rfl

/-- The group from `o`, sorted: `sort4_stable` of `xs[o..o + 4)`. -/
def grp (xs : List T) (o : Nat) : List T := (sort4M (ltI xs) o (o + 1) (o + 2) (o + 3)).map (xs.getD · default)

section
variable [Kraken.Labels] (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData)

/-- What every cut keeps: the direction flag clear, the runtime's invariant. -/
def Base (d : MachineData) : Prop := d.df = false ∧ rt.Inv σ d.dmem

/-! ## The presort -/

/-- From `8` elements, before the presort. -/
def PS8 (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ 8 ≤ xs.length

/-- Below `8` elements, before the copies. -/
def PS2 (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ 2 ≤ xs.length ∧ xs.length < 8

/-- The first group's choices (ghosts 21 to 24). -/
def PQ1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS8 rt σ xs m0 g d ∧ let s := s4 (ltI xs) 0
    g 21 = el (reg m0 .rdi) s.1 ∧ g 22 = el (reg m0 .rdi) s.2.1 ∧ g 23 = el (reg m0 .rdi) s.2.2.1 ∧
      g 24 = el (reg m0 .rdi) s.2.2.2

/-- The first group's three below its maximum (ghost 24) in the scratch, the maximum's key (29); the second group's
choices (25 to 28). -/
def PQ2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS8 rt σ xs m0 g d ∧ EAt d (sp m0) ((grp xs 0).take 3) ∧ g 24 = el (reg m0 .rdi) (s4 (ltI xs) 0).2.2.2 ∧
    g 29 = kb tripleKey xs (s4 (ltI xs) 0).2.2.2 ∧
    let s := s4 (ltI xs) (hl xs)
    g 25 = el (reg m0 .rdi) s.2.2.1 ∧ g 26 = el (reg m0 .rdi) s.2.1 ∧ g 27 = el (reg m0 .rdi) s.1 ∧
      g 28 = el (reg m0 .rdi) s.2.2.2

/-! ## The insertions -/

/-- The head of a half's step `i`, the half from offset `o` of the elements `src`: `v[o + i]` (ghost 23), the
scratch's `[o + i - 1]` (24), `i` (22), `24 i` (29). -/
def Head (o : Nat) (src : List T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i L, 1 ≤ i ∧ i < src.length ∧ Ins src L i ∧ EAt d (el (sp m0) o) (L.take i) ∧ g 22 = BitVec.ofNat 64 i ∧
    g 29 = BitVec.ofNat 64 (24 * i) ∧ g 23 = el (reg m0 .rdi) (o + i) ∧ g 24 = el (sp m0) (o + i - 1)

/-- The inner loop of a half's step `i`, the hole at `p - 1`: `L[p - 1 .. i)` one place right, each above `tmp =
L[i]` (its key ghost 26); `24 p` (25), the scratch's `[o + p - 2]` (24; `[o]` at `p = 1`). -/
def Hole (o : Nat) (src : List T) (g : Nat → BitVec 64) (d : MachineData) (p : Nat) : Prop :=
  ∃ i L, 1 ≤ i ∧ i < src.length ∧ Ins src L i ∧ 1 ≤ p ∧ p ≤ i ∧
    EAt d (el (sp m0) o) ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1)) ∧
    g 22 = BitVec.ofNat 64 i ∧ g 29 = BitVec.ofNat 64 (24 * i) ∧ g 23 = el (reg m0 .rdi) (o + i) ∧
    g 25 = BitVec.ofNat 64 (24 * p) ∧ g 26 = BitVec.ofNat 64 (L.getD i default).2.2 ∧
    g 24 = el (sp m0) (o + (p - 2)) ∧ ∀ r, p - 1 ≤ r → r < i → (L.getD i default).2.2 < (L.getD r default).2.2

/-- The left half's: the right half's presorted `p0` (ghost 21), `p0 ≤ i`. -/
def LeftX (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ p0 R, P0 xs p0 ∧ p0 ≤ (g 22).toNat ∧ g 21 = BitVec.ofNat 64 p0 ∧ Ins (srcR xs) R p0 ∧
    EAt d (el (sp m0) (hl xs)) (R.take p0)

/-- The right half's: the left half sorted; `v + 24 h` (ghost 27), the scratch's `[h]` (28). -/
def RightX (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ SL, SL.Perm (srcL xs) ∧ SL.Pairwise Le ∧ EAt d (sp m0) SL ∧ g 27 = el (reg m0 .rdi) (hl xs) ∧
    g 28 = el (sp m0) (hl xs)

def PLa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ Head m0 0 (srcL xs) g d ∧ LeftX xs m0 g d

def PLb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ (∃ p, 2 ≤ p ∧ Hole m0 0 (srcL xs) g d p) ∧ LeftX xs m0 g d

def PLz (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ Hole m0 0 (srcL xs) g d 1 ∧ LeftX xs m0 g d

def PRa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ Head m0 (hl xs) (srcR xs) g d ∧ RightX xs m0 g d

def PRb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ (∃ p, 2 ≤ p ∧ Hole m0 (hl xs) (srcR xs) g d p) ∧ RightX xs m0 g d

def PRz (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ Hole m0 (hl xs) (srcR xs) g d 1 ∧ RightX xs m0 g d

/-! ## The merge -/

/-- The halves sorted in the scratch, `W`. -/
def Halves (d : MachineData) (W : List T) : Prop :=
  W.length = xs.length ∧ (W.take (hl xs)).Perm (srcL xs) ∧ (W.take (hl xs)).Pairwise Le ∧
    (W.drop (hl xs)).Perm (srcR xs) ∧ (W.drop (hl xs)).Pairwise Le ∧ EAt d (sp m0) W

/-- After `k` steps from each end: the fronts at `a` of the left half and `b` of the right, the backs at `p` and `q`
(their counts left); the slice `V`, its first and last `k` the merge's. -/
def Ends (W : List T) (k a b p q : Nat) (V : List T) (d : MachineData) : Prop :=
  a ≤ hl xs ∧ p ≤ hl xs ∧ b ≤ xs.length - hl xs ∧ q ≤ xs.length - hl xs ∧
    (mT tripleKey.key W (hl xs)).drop k =
      ((lT (hl xs)).drop a).merge ((rT (hl xs) xs.length).drop b) (tle tripleKey.key W) ∧
    (mT tripleKey.key W (hl xs)).take (xs.length - k) =
      ((lT (hl xs)).take p).merge ((rT (hl xs) xs.length).take q) (tle tripleKey.key W) ∧
    V.length = xs.length ∧ V.take k = (out tripleKey.key W (hl xs)).take k ∧
    V.drop (xs.length - k) = (out tripleKey.key W (hl xs)).drop (xs.length - k) ∧ EAt d (reg m0 .rdi) V

/-- The merge's loop after `k < h` steps: the fronts (ghosts 31, 30), the backs (33, 32; each the element before its
run's rest), the output's front and back (34, 35), the steps left (36). -/
def PMg (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ ∃ W k a b p q V, Halves xs m0 d W ∧ k < hl xs ∧ Ends xs m0 W k a b p q V d ∧
    g 31 = el (sp m0) a ∧ g 30 = el (sp m0) (hl xs + b) ∧ g 33 + BitVec.ofNat 64 24 = el (sp m0) p ∧
    g 32 + BitVec.ofNat 64 24 = el (sp m0) (hl xs + q) ∧ g 34 = el (reg m0 .rdi) k ∧
    g 35 = el (reg m0 .rdi) (xs.length - 1 - k) ∧
    g 36 = BitVec.ofNat 64 (hl xs - k)

/-- After the loop, `h` steps from each end: the fronts (ghosts 38, 37), the backs (40, 39), the output's front (41). -/
def POd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ 1 ≤ hl xs ∧ ∃ W a b p q V, Halves xs m0 d W ∧ Ends xs m0 W (hl xs) a b p q V d ∧
    g 38 = el (sp m0) a ∧ g 37 = el (sp m0) (hl xs + b) ∧ g 40 + BitVec.ofNat 64 24 = el (sp m0) p ∧
    g 39 + BitVec.ofNat 64 24 = el (sp m0) (hl xs + q) ∧ g 41 = el (reg m0 .rdi) (hl xs)

end

end

end ProverAsm.Bus.X64.Sort.SmallP
