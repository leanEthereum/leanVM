module

/-!
# XOR expressions over atoms

An XOR of terms is equal to the XOR of the terms that occur an odd number of times, in any order. `XorEx` is
such an expression over atoms (indices into a list of terms), `XorEx.nf` its normal form (the atoms of odd
multiplicity, sorted), and `XorEx.denote_eq_of_nf` says that two expressions with one normal form are equal.
`X86.Sym.XorNorm` uses them.
-/

namespace X86

/-- An XOR of atoms. -/
public inductive XorEx
  | atom (i : Nat)
  | xor (a b : XorEx)
  | zero
  deriving DecidableEq

namespace XorEx

@[expose] public section

/-- Its atoms with multiplicity. -/
def toList : XorEx → List Nat
  | atom i => [i]
  | xor a b => a.toList ++ b.toList
  | zero => []

/-- A sorted list without pairs of equal neighbours. -/
def cancelPairs : List Nat → List Nat
  | a :: b :: l => if a = b then cancelPairs l else a :: cancelPairs (b :: l)
  | l => l

/-- `a` inserted into a sorted list. -/
def insertSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertSorted a l

/-- The list sorted, by insertion: structural, for the kernel. -/
def isort : List Nat → List Nat
  | [] => []
  | a :: l => insertSorted a (isort l)

theorem insertSorted_perm (a : Nat) : ∀ l : List Nat, (insertSorted a l).Perm (a :: l)
  | [] => .refl _
  | b :: l => by
    unfold insertSorted
    split
    · exact .refl _
    · exact ((insertSorted_perm a l).cons b).trans (.swap a b l)

theorem isort_perm : ∀ l : List Nat, (isort l).Perm l
  | [] => .refl _
  | a :: l => (insertSorted_perm a (isort l)).trans ((isort_perm l).cons a)

/-- The atoms of odd multiplicity, sorted. -/
def nf (e : XorEx) : List Nat := cancelPairs (isort e.toList)

variable {n : Nat}

/-- Its value, atom `i` being `ats[i]`. -/
def denote (ats : List (BitVec n)) : XorEx → BitVec n
  | atom i => ats.getD i 0
  | xor a b => a.denote ats ^^^ b.denote ats
  | zero => 0

/-- The XOR of the atoms a list names. -/
def denoteList (ats : List (BitVec n)) (l : List Nat) : BitVec n := l.foldr (fun i acc => ats.getD i 0 ^^^ acc) 0

theorem denoteList_append (ats : List (BitVec n)) (l l' : List Nat) :
    denoteList ats (l ++ l') = denoteList ats l ^^^ denoteList ats l' := by
  induction l with
  | nil => simp [denoteList]
  | cons a l ih =>
    simp only [denoteList, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, BitVec.xor_assoc]

theorem denote_eq_denoteList (ats : List (BitVec n)) (e : XorEx) : e.denote ats = denoteList ats e.toList := by
  induction e with
  | atom i => simp [denote, toList, denoteList]
  | xor a b iha ihb => rw [denote, toList, denoteList_append, iha, ihb]
  | zero => rfl

theorem denoteList_perm (ats : List (BitVec n)) {l l' : List Nat} (h : l.Perm l') :
    denoteList ats l = denoteList ats l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [denoteList, List.foldr_cons] at ih ⊢; rw [ih]
  | swap a b l =>
    simp only [denoteList, List.foldr_cons]
    rw [← BitVec.xor_assoc, BitVec.xor_comm (ats.getD b 0), BitVec.xor_assoc]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem denoteList_cancelPairs (ats : List (BitVec n)) :
    ∀ l : List Nat, denoteList ats (cancelPairs l) = denoteList ats l
  | a :: b :: l => by
    unfold cancelPairs
    split
    · rename_i hab
      subst hab
      rw [denoteList_cancelPairs ats l]
      simp only [denoteList, List.foldr_cons]
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · have := denoteList_cancelPairs ats (b :: l)
      simp only [denoteList, List.foldr_cons] at this ⊢
      rw [this]
  | [a] => rfl
  | [] => rfl

theorem denote_eq_nf (ats : List (BitVec n)) (e : XorEx) : e.denote ats = denoteList ats e.nf := by
  rw [denote_eq_denoteList, nf, denoteList_cancelPairs]
  exact denoteList_perm ats (isort_perm _).symm

/-- **Two XORs with one normal form are equal.** -/
theorem denote_eq_of_nf (ats : List (BitVec n)) {e e' : XorEx} (h : e.nf = e'.nf) :
    e.denote ats = e'.denote ats := by
  rw [denote_eq_nf, denote_eq_nf, h]

end

end XorEx

end X86
