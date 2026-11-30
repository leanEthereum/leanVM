module

public import X86.Pilot.CovExit
public import X86.Pilot.CovFacts

/-!
# `coverage::sorted_firsts` at `n >= 2`: the cuts' facts

Every cut of the passes knows `PB`: the caller's registry entries, the two blocks (source at ghost 25, destination at
26) live and born in the call, the claims as at the entry, `2 <= n`, the two `Vec`s' capacities and lengths `n`. The
sort's state is a source order `ord` (`Src`: its words, a permutation whose remaining passes give `orderByKey`); inside
a pass, block `t` at `lo = 2 w t` with `rsi` blocks left (`Blk`); inside a block, the merge's state (`Sl`): the slot
`i + j - mid`, the destination's words before it the pass's, the pass from it the merge left and the later blocks. At
122, `Cmp`: the two claims' first bytes agree.

The dedup (`D*`): the sorted order at ghost 18, its words; phase one at `r` (the order's prefix kept), phase two with
the kept list `K` in the first `a` words and the order from `c`.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov

@[expose] public section

section
variable [AllocModel]

/-- Byte `s` of claim `a` at the entry. -/
def keyB (m0 : MachineData) (a s : Nat) : UInt8 := (m0.dmem.get? (clOf m0 + BitVec.ofNat 64 (64 * a + s))).getD 0

/-- The claims' order. -/
def leK (m0 : MachineData) (a b : Nat) : Bool := CovModel.lexLe (keyOf m0 a) (keyOf m0 b)

/-- The claims' equality. -/
def eqK (m0 : MachineData) (a b : Nat) : Bool := keyOf m0 a == keyOf m0 b

/-- The block at `p` holds `l` in its first `t` words. -/
def Words (d : MachineData) (p : BitVec 64) (l : List Nat) (t : Nat) : Prop :=
  ∀ s < t, word d.dmem (p + BitVec.ofNat 64 (8 * s)) = BitVec.ofNat 64 (l.getD s 0)

/-- The claims as at the entry. -/
def ClKept (m0 d : MachineData) : Prop :=
  ∀ i < 64 * nOf m0, d.dmem.get? (clOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (clOf m0 + BitVec.ofNat 64 i)

/-- What every cut of the passes knows. -/
structure PB (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep m0 d
  bs : HeapBlk m0 (g 25) (nOf m0 * 8) d
  bd : HeapBlk m0 (g 26) (nOf m0 * 8) d
  cl : ClKept m0 d
  n2 : 2 ≤ nOf m0
  nlt : nOf m0 * 64 < 2 ^ 63
  e27 : g 27 = reg m0 .rdx
  e28 : g 28 = reg m0 .rdx
  e29 : g 29 = reg m0 .rdx
  e30 : g 30 = reg m0 .rdx
  e31 : (g 31).toNat + 1 = nOf m0

/-- The sort before a pass at width `w`: `ord` a permutation, the passes left giving `orderByKey`. -/
structure St (m0 : MachineData) (w : Nat) (ord : List Nat) : Prop where
  perm : ord.Perm (List.range (nOf m0))
  pw : ∃ kk, w = 2 ^ kk ∧
    CovModel.orderByKey (leK m0) (nOf m0) = CovModel.sortAux (leK m0) (nOf m0) (nOf m0 - kk) w ord
  lt : w < nOf m0

/-- The width (ghost 32). -/
abbrev wOf (g : Nat → BitVec 64) : Nat := (g 32).toNat

/-- The pass at width `w`. -/
abbrev passOf (m0 : MachineData) (ord : List Nat) (w : Nat) : List Nat := CovModel.pass (leK m0) ord (nOf m0) w

/-- The pass from block `lo` on. -/
abbrev restOf (m0 : MachineData) (ord : List Nat) (w lo : Nat) : List Nat :=
  CovModel.passAux (leK m0) ord (nOf m0) w (nOf m0) lo

/-- The binary's block count. -/
abbrev blocks (n w : Nat) : Nat := (n - 1 + 2 * w) / (2 * w)

/-- The source: `St`, its words. -/
def Src (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (ord : List Nat) : Prop :=
  St m0 (wOf g) ord ∧ Words d (g 25) ord (nOf m0)

/-- Block `t` at `lo`, `rsi` (ghost 33) blocks left, `2 w` at ghost 35. -/
structure Blk (m0 : MachineData) (g : Nat → BitVec 64) (t lo : Nat) : Prop where
  e35 : (g 35).toNat = 2 * wOf g
  lo : lo = 2 * wOf g * t
  rsi : (g 33).toNat + t = blocks (nOf m0) (wOf g)
  pos : 0 < (g 33).toNat

/-- The merge's slot `i + j - mid`. -/
abbrev slotOf (g : Nat → BitVec 64) : Nat := (g 43).toNat + (g 44).toNat - (g 41).toNat

/-- Inside the block at `lo`: R11 `lo + 2 w`, `mid`, `hi`, `i`, `j`, the slot below `hi`, RAX and RBX its address and
the block's end; the destination's words before the slot the pass's, the pass from it the merge left and the later
blocks. -/
structure Sl (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (ord : List Nat) (lo : Nat) : Prop where
  r11 : (g 34).toNat = lo + 2 * wOf g
  mid : (g 41).toNat = min (lo + wOf g) (nOf m0)
  hi : (g 42).toNat = min (lo + 2 * wOf g) (nOf m0)
  ilo : lo ≤ (g 43).toNat
  imid : (g 43).toNat ≤ (g 41).toNat
  jmid : (g 41).toNat ≤ (g 44).toNat
  jhi : (g 44).toNat ≤ (g 42).toNat
  slt : slotOf g < (g 42).toNat
  sp : (g 39).toNat = (g 26).toNat + 8 * slotOf g
  ep : g 40 = g 26 + BitVec.ofNat 64 (8 * (g 42).toNat)
  dw : Words d (g 26) (passOf m0 ord (wOf g)) (slotOf g)
  rest : (passOf m0 ord (wOf g)).drop (slotOf g) =
    CovModel.merge (leK m0) ord (g 41).toNat (g 42).toNat ((g 41).toNat - (g 43).toNat + ((g 42).toNat - (g 44).toNat))
      (g 43).toNat (g 44).toNat ++ restOf m0 ord (wOf g) (lo + 2 * wOf g)

/-- The merge takes the left run's head. -/
def TakeL (m0 : MachineData) (g : Nat → BitVec 64) (ord : List Nat) : Prop :=
  (g 44).toNat = (g 42).toNat ∨
    ((g 43).toNat < (g 41).toNat ∧ leK m0 (ord.getD (g 43).toNat 0) (ord.getD (g 44).toNat 0) = true)

/-- The comparison at 122: RDX the halves begun, R15 the byte, R8 and RCX the two claims' current halves; the claims
agree before the byte. -/
structure Cmp (m0 : MachineData) (g : Nat → BitVec 64) (ord : List Nat) : Prop where
  h : (g 53).toNat = 1 ∨ (g 53).toNat = 2
  t : (g 52).toNat < 32
  a : (g 50).toNat = (clOf m0).toNat + 64 * ord.getD (g 43).toNat 0 + 32 * ((g 53).toNat - 1)
  b : (g 51).toNat = (clOf m0).toNat + 64 * ord.getD (g 44).toNat 0 + 32 * ((g 53).toNat - 1)
  agree : ∀ s < 32 * ((g 53).toNat - 1) + (g 52).toNat,
    keyB m0 (ord.getD (g 43).toNat 0) s = keyB m0 (ord.getD (g 44).toNat 0) s

/-- A pass's head. -/
def P46 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := PB m0 g d ∧ ∃ ord, Src m0 g d ord

/-- A block's head: R11 `lo`, the destination's words before it the pass's. -/
def P64 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB m0 g d ∧ ∃ ord t, Src m0 g d ord ∧ Blk m0 g t (g 34).toNat ∧
    Words d (g 26) (passOf m0 ord (wOf g)) (g 34).toNat ∧
    (passOf m0 ord (wOf g)).drop (g 34).toNat = restOf m0 ord (wOf g) (g 34).toNat

/-- A slot's head. -/
def P84 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB m0 g d ∧ ∃ ord t lo, Src m0 g d ord ∧ Blk m0 g t lo ∧ Sl m0 g d ord lo

/-- A slot from the left run. -/
def P90 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB m0 g d ∧ ∃ ord t lo, Src m0 g d ord ∧ Blk m0 g t lo ∧ Sl m0 g d ord lo ∧ TakeL m0 g ord ∧
    (g 43).toNat < (g 41).toNat

/-- A slot from the right run. -/
def P136 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB m0 g d ∧ ∃ ord t lo, Src m0 g d ord ∧ Blk m0 g t lo ∧ Sl m0 g d ord lo ∧ ¬TakeL m0 g ord ∧
    (g 44).toNat < (g 42).toNat

/-- Both runs. -/
def P101 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB m0 g d ∧ ∃ ord t lo, Src m0 g d ord ∧ Blk m0 g t lo ∧ Sl m0 g d ord lo ∧ (g 43).toNat < (g 41).toNat ∧
    (g 44).toNat < (g 42).toNat

/-- A byte of the comparison. -/
def P122 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB m0 g d ∧ ∃ ord t lo, Src m0 g d ord ∧ Blk m0 g t lo ∧ Sl m0 g d ord lo ∧ (g 43).toNat < (g 41).toNat ∧
    (g 44).toNat < (g 42).toNat ∧ Cmp m0 g ord

/-- A block done. -/
def P143 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB m0 g d ∧ ∃ ord t lo, Src m0 g d ord ∧ Blk m0 g t lo ∧ (g 34).toNat = lo + 2 * wOf g ∧
    Words d (g 26) (passOf m0 ord (wOf g)) (min (lo + 2 * wOf g) (nOf m0)) ∧
    (passOf m0 ord (wOf g)).drop (min (lo + 2 * wOf g) (nOf m0)) = restOf m0 ord (wOf g) (lo + 2 * wOf g)

/-! ## The dedup -/

/-- The sorted order. -/
abbrev sorted (m0 : MachineData) : List Nat := CovModel.orderByKey (leK m0) (nOf m0)

/-- What every cut of the dedup knows: the order's block (ghost 18), its capacity (19) and `n` (20). -/
structure DB (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep m0 d
  b : HeapBlk m0 (g 18) (nOf m0 * 8) d
  cl : ClKept m0 d
  n2 : 2 ≤ nOf m0
  nlt : nOf m0 * 64 < 2 ^ 63
  e19 : g 19 = reg m0 .rdx
  e20 : g 20 = reg m0 .rdx

/-- Back from `free`: the order sorted. -/
def P171 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  DB m0 g d ∧ Words d (g 18) (sorted m0) (nOf m0)

/-- Phase one at `r` (ghost 54): the order untouched, the dedup the first `r` entries and what follows. -/
structure Ph1 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  w : Words d (g 18) (sorted m0) (nOf m0)
  r1 : 1 ≤ (g 54).toNat
  rn : (g 54).toNat < nOf m0
  inv : CovModel.dedup (eqK m0) (sorted m0) = (sorted m0).take (g 54).toNat ++
    CovModel.dedupFrom (eqK m0) ((sorted m0).getD ((g 54).toNat - 1) 0) ((sorted m0).drop (g 54).toNat)

/-- Phase one's head. -/
def P180 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := DB m0 g d ∧ Ph1 m0 g d

/-- Phase one's comparison: RCX `order[r]`'s claim, RDX `order[r - 1]`'s, agreeing before byte RSI. -/
def P197 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  DB m0 g d ∧ Ph1 m0 g d ∧ (g 59).toNat < 64 ∧
    (g 57).toNat = (clOf m0).toNat + 64 * (sorted m0).getD (g 54).toNat 0 ∧
    (g 58).toNat = (clOf m0).toNat + 64 * (sorted m0).getD ((g 54).toNat - 1) 0 ∧
    ∀ s < (g 59).toNat, keyB m0 ((sorted m0).getD (g 54).toNat 0) s = keyB m0 ((sorted m0).getD ((g 54).toNat - 1) 0) s

/-- Phase two at `a` (ghost 54), `c` (ghost 60): the kept list `K` in the first `a` words, the order from `c` on. -/
structure Ph2 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (K : List Nat) : Prop where
  len : K.length = (g 54).toNat
  a1 : 1 ≤ (g 54).toNat
  ac : (g 54).toNat < (g 60).toNat
  cn : (g 60).toNat < nOf m0
  wk : Words d (g 18) K (g 54).toNat
  wo : ∀ s, (g 60).toNat ≤ s → s < nOf m0 →
    word d.dmem (g 18 + BitVec.ofNat 64 (8 * s)) = BitVec.ofNat 64 ((sorted m0).getD s 0)
  sub : ∀ x ∈ K, x ∈ (sorted m0).take (g 60).toNat
  inv : CovModel.dedup (eqK m0) (sorted m0) = K ++
    CovModel.dedupFrom (eqK m0) (K.getD ((g 54).toNat - 1) 0) ((sorted m0).drop (g 60).toNat)

/-- Phase two's head. -/
def P210 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := DB m0 g d ∧ ∃ K, Ph2 m0 g d K

/-- Phase two's comparison: RDX `order[c]`, RDI its claim, RSI the last kept one's, agreeing before byte R8. -/
def P228 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  DB m0 g d ∧ ∃ K, Ph2 m0 g d K ∧ (g 64).toNat < 64 ∧ (g 61).toNat = (sorted m0).getD (g 60).toNat 0 ∧
    (g 62).toNat = (clOf m0).toNat + 64 * (sorted m0).getD (g 60).toNat 0 ∧
    (g 63).toNat = (clOf m0).toNat + 64 * K.getD ((g 54).toNat - 1) 0 ∧
    ∀ s < (g 64).toNat, keyB m0 ((sorted m0).getD (g 60).toNat 0) s = keyB m0 (K.getD ((g 54).toNat - 1) 0) s

/-- At the exit: the result's capacity `n` (ghost 19), its length (20) and words. -/
def P238 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  DB' m0 g d ∧ (g 20).toNat = (firsts m0).length ∧ Words d (g 18) (firsts m0) (firsts m0).length
where
  /-- `DB` without `n` at ghost 20. -/
  DB' (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
    Keep m0 d ∧ HeapBlk m0 (g 18) (nOf m0 * 8) d ∧ ClKept m0 d ∧ 2 ≤ nOf m0 ∧ g 19 = reg m0 .rdx

end

end

end X86.Pilot.CovPass
