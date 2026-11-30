module

public import X86.Pilot.STHPre3

/-!
# `Hints::push`'s postcondition: entries and lists of blocks

`EntAt`: a hints entry at `x` (its name's byte vector at `x`, its stream's vector of entries at `x + 24`, `StrAt`);
`HintsAt` through it (`hintsAt_iff`); `eBlks`, `sBlks`: an entry's and a stream's blocks, `hBlks` through them. `Sep`
is a symmetric pairwise relation (`SR`), so it survives a permutation (`sep_perm`); `perm_mid` and `flatMap_at`
relate the blocks after a push to the blocks before.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

/-- Two ranges apart where both are nonempty. -/
def SR (a b : BitVec 64 × Nat) : Prop := a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2

theorem SR.symm {a b : BitVec 64 × Nat} (h : SR a b) : SR b a := fun hb ha => (h ha hb).symm

theorem sep_perm {l l' : List (BitVec 64 × Nat)} (p : l.Perm l') (h : Sep l) : Sep l' :=
  (p.pairwise_iff (R := SR) fun h => SR.symm h).mp h

theorem sep_cons {x : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} :
    Sep (x :: l) ↔ (∀ y ∈ l, SR x y) ∧ Sep l :=
  List.pairwise_cons

theorem sep_sub {l l' : List (BitVec 64 × Nat)} (s : l'.Sublist l) (h : Sep l) : Sep l' := h.sublist s

/-- Two members of a separated list at different positions. -/
theorem sep_two {l : List (BitVec 64 × Nat)} (h : Sep l) {a b : BitVec 64 × Nat} (hab : [a, b].Sublist l) : SR a b :=
  (List.pairwise_cons.mp (h.sublist hab)).1 b (List.mem_singleton_self _)

/-- A push into a stream: its old block `o` out, its new block `N` and the entry's `E` in. -/
theorem perm_mid {α : Type} [DecidableEq α] (A B r : List α) (a o N E : α) :
    (A ++ (a :: o :: r) ++ B).Perm (o :: (A ++ a :: r ++ B)) ∧
      (A ++ (a :: N :: (r ++ [E])) ++ B).Perm (N :: E :: (A ++ a :: r ++ B)) := by
  constructor <;> refine List.perm_iff_count.mpr fun x => ?_ <;>
    simp only [List.count_append, List.count_cons, List.count_nil] <;> omega

/-- A `flatMap` over a range split at `i`. -/
theorem flatMap_at {α : Type} (f : Nat → List α) {i n : Nat} (h : i < n) :
    (List.range n).flatMap f = (List.range i).flatMap f ++ f i ++
      ((List.range (n - (i + 1))).map (i + 1 + ·)).flatMap f := by
  rw [show List.range n = List.range (i + 1 + (n - (i + 1))) by congr 1; omega, List.range_add,
    List.range_add (n := i) (m := 1)]
  simp

theorem flatMap_eq {α : Type} {f g : Nat → List α} {l : List Nat} (h : ∀ j ∈ l, f j = g j) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

section
variable [AllocModel]

/-- Entry `j` of the stream vector at `y`. -/
def sE (d : DataMem) (y : BitVec 64) (j : Nat) : BitVec 64 := ptrAt d y + BitVec.ofNat 64 (24 * j)

/-- A stream's entries: a vector of 24-byte entries at `y`, entry `j` a vector holding `es[j]`. -/
def StrAt (d : DataMem) (y : BitVec 64) (es : List (List V)) : Prop :=
  VecAt d y 24 ∧ lenAt d y = es.length ∧ ∀ j (hj : j < es.length), VecAt d (sE d y j) 16 ∧ vecV d (sE d y j) = es[j]

/-- A hints entry at `x`: its name a byte vector holding `s.1`, its stream at `x + 24` holding `s.2`. -/
def EntAt (d : DataMem) (x : BitVec 64) (s : Strm) : Prop :=
  VecAt d x 1 ∧ bytesAt d (ptrAt d x) (lenAt d x) = s.1 ∧ StrAt d (x + BitVec.ofNat 64 24) s.2

/-- A stream's blocks. -/
def sBlks (d : DataMem) (y : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) :=
  blkR d y 24 :: (List.range n).map fun j => blkR d (sE d y j) 16

/-- A hints entry's blocks. -/
def eBlks (d : DataMem) (x : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) :=
  blkR d x 1 :: sBlks d (x + BitVec.ofNat 64 24) n

theorem hintsAt_iff {d : DataMem} {v : BitVec 64} {hs : List Strm} :
    HintsAt d v hs ↔ VecAt d v 48 ∧ lenAt d v = hs.length ∧ ∀ i (hi : i < hs.length), EntAt d (hEnt d v i) hs[i] :=
  Iff.rfl

omit [AllocModel] in
theorem hBlks_eq (d : DataMem) (v : BitVec 64) (ns : Nat) (es : Nat → Nat) :
    hBlks d v ns es = blkR d v 48 :: (List.range ns).flatMap fun i => eBlks d (hEnt d v i) (es i) := rfl

/-- The entries' counts of `hs`. -/
def cnt (hs : List Strm) (i : Nat) : Nat := (hs.getD i ([], [])).2.length

omit [AllocModel] in
theorem hBlksOf_eq (d : DataMem) (v : BitVec 64) (hs : List Strm) :
    hBlksOf d v hs = blkR d v 48 :: (List.range hs.length).flatMap fun i => eBlks d (hEnt d v i) (cnt hs i) := rfl

omit [AllocModel] in
theorem cnt_of {hs : List Strm} {i : Nat} (hi : i < hs.length) : cnt hs i = hs[i].2.length := by
  unfold cnt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

end

end

end X86.Pilot.STHPush
