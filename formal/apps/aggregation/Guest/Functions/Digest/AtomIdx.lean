/-
  Guest.Functions.Digest.AtomIdx

  A body's atoms indexed by the value each is searched by, and the kernel's forms of the chain,
  load and product checks reading the index, equal to the checks.
-/

module

public import Guest.Functions.Digest.Steps
public import Guest.BytecodeLevel.KernelList
import Guest.TrieFacts
public import Guest.Check

/-!
# Searches by key

The checkers search a body's atoms for the one defining a value (`atoms.any (isLoadAt x p o)`,
`mulOf atoms x`, …), a pass over the body each. `atomIdx atoms` holds the atoms by their key
`searchKey` (the value an atom defines, a `KECCAK`'s first output, a range check's value), each
bucket in the body's order (`cands_eq`), so a search reads one bucket (`any_cands`,
`findSome_cands`). The kernel's forms (`ChainSpec.checkK`, `stLoadsOkK`, `monoIsK`, …) search the
buckets; `ChainSpec.checkK_eq`, `stLoadsOkK_eq`, … equal them to the checks, which proofs read.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open Common.Parameters

open scoped VDec

@[expose] public section

/-! ## The index -/

/-- The value an atom is searched by. -/
def searchKey : Atom → Option ℕ
  | .const d _ | .add d _ _ | .mul d _ _ | .copy d _ | .load d _ _ => some d.idx
  | .keccak _ outs _ => outs.head?.map V.idx
  | .rangeCheck x _ _ _ _ => some x.idx
  | _ => none

/-- The bucket of key `k`. -/
noncomputable def cands (T : Exec.Trie (List Atom)) (k : ℕ) : List Atom :=
  Option.rec (motive := fun _ => List Atom) [] (fun b => b) (Check.getF T k)

/-- The bucket of the value `x`. -/
noncomputable def bucket (T : Exec.Trie (List Atom)) (x : V) : List Atom := cands T x.idx

/-- An atom added in front of its key's bucket. -/
noncomputable def idxAdd (a : Atom) (t : Exec.Trie (List Atom)) : Exec.Trie (List Atom) :=
  Option.rec (motive := fun _ => Exec.Trie (List Atom)) t
    (fun k => Check.setF (a :: cands t k) (Nat.succ k) t k) (searchKey a)

/-- The atoms of `l` added in order, each trie evaluated. -/
noncomputable def idxGo (l : List Atom) : Exec.Trie (List Atom) → Exec.Trie (List Atom) :=
  List.rec (motive := fun _ => Exec.Trie (List Atom) → Exec.Trie (List Atom)) (fun t => t)
    (fun a _ ih t => (idxAdd a t).seq ih) l

/-- **The index**: the atoms added from the last, so that each bucket is in the body's order. -/
noncomputable def atomIdx (atoms : List Atom) : Exec.Trie (List Atom) := idxGo atoms.reverse .nil

theorem cands_def (T : Exec.Trie (List Atom)) (k : ℕ) : cands T k = (Check.getF T k).getD [] := by
  unfold cands; cases Check.getF T k <;> rfl

theorem cands_idxAdd (a : Atom) (t : Exec.Trie (List Atom)) (k : ℕ) :
    cands (idxAdd a t) k = (if searchKey a = some k then [a] else []) ++ cands t k := by
  unfold idxAdd
  cases h : searchKey a with
  | none => simp
  | some n =>
    simp only [cands_def, Check.getF_eq, Check.setF_eq]
    rw [Check.get_set_eq _ _ _ _ _ (Nat.lt_two_pow_self (n := n + 1))]
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk, Ne.symm hk]

theorem cands_idxGo (l : List Atom) (t : Exec.Trie (List Atom)) (k : ℕ) :
    cands (idxGo l t) k = (l.reverse.filter fun a => searchKey a == some k) ++ cands t k := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    show cands ((idxAdd a t).seq (idxGo l)) k = _
    rw [Exec.Trie.seq_eq, ih, cands_idxAdd, List.reverse_cons, List.filter_append]
    by_cases h : searchKey a = some k <;> simp [h]

/-- **The buckets**: the atoms of each key, in order. -/
theorem cands_eq (atoms : List Atom) (k : ℕ) :
    cands (atomIdx atoms) k = atoms.filter fun a => searchKey a == some k := by
  rw [atomIdx, cands_idxGo, List.reverse_reverse]
  exact List.append_nil _

theorem any_cands {atoms : List Atom} {k : ℕ} {p : Atom → Bool}
    (hp : ∀ a, p a = true → searchKey a = some k) : (cands (atomIdx atoms) k).any p = atoms.any p := by
  rw [cands_eq]
  induction atoms with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : searchKey a = some k
    · simp [ha, ih]
    · have : p a = false := Bool.eq_false_iff.mpr fun h => ha (hp a h)
      simp [ha, ih, this]

theorem findSome_cands {β : Type} {atoms : List Atom} {k : ℕ} {f : Atom → Option β}
    (hf : ∀ a b, f a = some b → searchKey a = some k) :
    (cands (atomIdx atoms) k).findSome? f = atoms.findSome? f := by
  rw [cands_eq]
  induction atoms with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : searchKey a = some k
    · simp [ha, ih, List.findSome?_cons]
    · have : f a = none := by
        cases h : f a with
        | none => rfl
        | some b => exact absurd (hf a b h) ha
      simp [ha, ih, this]

/-! ## Searches by key -/

variable {atoms : List Atom}

@[simp] theorem any_isConstAt (x : V) (lo hi : ℕ) :
    (bucket (atomIdx atoms) x).any (isConstAt x lo hi) = atoms.any (isConstAt x lo hi) :=
  any_cands fun a h => by cases a <;> simp_all [isConstAt, searchKey]

@[simp] theorem any_isCopyAt (x y : V) :
    (bucket (atomIdx atoms) x).any (isCopyAt x y) = atoms.any (isCopyAt x y) :=
  any_cands fun a h => by cases a <;> simp_all [isCopyAt, searchKey]

@[simp] theorem any_isLoadAt (x p : V) (o : ℕ) :
    (bucket (atomIdx atoms) x).any (isLoadAt x p o) = atoms.any (isLoadAt x p o) :=
  any_cands fun a h => by cases a <;> simp_all [isLoadAt, searchKey]

theorem any_isKeccakAt (ins : List V) (v : V) (vs : List V) (fl : KeccakFlags) :
    (bucket (atomIdx atoms) v).any (isKeccakAt ins (v :: vs) fl) =
      atoms.any (isKeccakAt ins (v :: vs) fl) :=
  any_cands fun a h => by cases a <;> simp_all [isKeccakAt, searchKey]

@[simp] theorem addWith_cands (x : V) (f : V → V → Bool) :
    addWith (bucket (atomIdx atoms) x) x f = addWith atoms x f :=
  any_cands fun a h => by cases a <;> simp_all [searchKey]

@[simp] theorem mulOf_cands (x : V) : mulOf (bucket (atomIdx atoms) x) x = mulOf atoms x :=
  findSome_cands fun a b h => by
    cases a <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hd; simp [searchKey, hd]
    · simp at h

@[simp] theorem addOf_cands (x : V) : addOf (bucket (atomIdx atoms) x) x = addOf atoms x :=
  findSome_cands fun a b h => by
    cases a <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hd; simp [searchKey, hd]
    · simp at h

/-! ## Membership -/

theorem atomEqb_self (a : Atom) : atomEqb a a = true := by
  cases a <;> simp [atomEqb, vEqb_iff, vsEqb_iff, eEqb]

/-- `a ∈ L`, compared by `atomEqb` with the bucket of `a`'s key in the index `T` of `L`, or with
`L` for an atom no search reads. -/
noncomputable def memK (T : Exec.Trie (List Atom)) (L : List Atom) (a : Atom) : Bool :=
  Option.rec (motive := fun _ => Bool) (L.any (atomEqb a)) (fun k => (cands T k).any (atomEqb a))
    (searchKey a)

/-- **Membership in a list of atoms, by its index**, whatever the instance deciding atoms' equality. -/
theorem decide_mem_eq [DecidableEq Atom] (L : List Atom) (a : Atom) :
    decide (a ∈ L) = memK (atomIdx L) L a := by
  have e : decide (a ∈ L) = L.any (atomEqb a) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true]
    exact ⟨fun h => ⟨a, h, atomEqb_self a⟩, fun ⟨b, hb, h⟩ => atomEqb_sound h ▸ hb⟩
  rw [e, memK]
  rcases h : searchKey a with _ | k
  · rfl
  · exact (any_cands fun b hb => (atomEqb_sound hb) ▸ h).symm

/-! ## The chain check on the index -/

/-- `evalP`, searching the index. -/
noncomputable def evalPK (T : Exec.Trie (List Atom)) (x : V) (src : Option V) (lo hi : ℕ) : Bool :=
  match src with
  | some v => (lo == 0 && hi == 0 && decide (x = v)) ||
      addWith (bucket T x) x fun p q => (decide (p = v) && (bucket T q).any (isConstAt q lo hi)) ||
        (decide (q = v) && (bucket T p).any (isConstAt p lo hi))
  | none => (bucket T x).any (isConstAt x lo hi)

theorem evalPK_eq (x : V) (src : Option V) (lo hi : ℕ) :
    evalPK (atomIdx atoms) x src lo hi = evalP atoms x src lo hi := by
  cases src <;> simp only [evalPK, evalP, any_isConstAt, addWith_cands]

/-- `rateOk`, searching the index. -/
noncomputable def rateOkK (T : Exec.Trie (List Atom)) (x : V) (y : Option V) (src : Option V)
    (lo hi : ℕ) : Bool :=
  match y with
  | none => evalPK T x src lo hi
  | some y =>
    (src.isNone && lo == 0 && hi == 0 && (decide (x = y) || (bucket T x).any (isCopyAt x y))) ||
    addWith (bucket T x) x fun p q => (decide (p = y) && evalPK T q src lo hi) ||
      (decide (q = y) && evalPK T p src lo hi)

theorem rateOkK_eq (x : V) (y src : Option V) (lo hi : ℕ) :
    rateOkK (atomIdx atoms) x y src lo hi = rateOk atoms x y src lo hi := by
  cases y <;> simp only [rateOkK, rateOk, evalPK_eq, any_isCopyAt, addWith_cands]

namespace ChainSpec

variable (s : ChainSpec)

/-- `blockOk`, searching the index by the block's first output value (`atoms` itself for a block
that writes none). -/
noncomputable def blockOkK (T : Exec.Trie (List Atom)) (atoms : List Atom) (k : ℕ) : Bool :=
  (s.blk k).1.length == 17 && (k + 1 == s.nb || (s.outsV k).length == 13) &&
    (match s.outsV k with
     | [] => atoms
     | v :: _ => bucket T v).any (isKeccakAt (s.blk k).1 (s.outsV k)
      (chainFlags s.final s.lastOuts.length s.nb k))

theorem blockOkK_eq (k : ℕ) : s.blockOkK (atomIdx atoms) atoms k = s.blockOk atoms k := by
  unfold blockOkK blockOk
  cases h : s.outsV k with
  | nil => rfl
  | cons v vs => simp only [any_isKeccakAt]

/-- `rateAt`, searching the index. -/
noncomputable def rateAtK (T : Exec.Trie (List Atom)) (k c : ℕ) : Bool :=
  rateOkK T (s.inV k c) (s.prevV k c) ((BytecodeLevel.dropR s.msg (17 * k / 2)).getD c none)
    (s.pad (17 * k / 2 + c)).1 (s.pad (17 * k / 2 + c)).2

theorem rateAtK_eq (k : ℕ) : s.rateAtK (atomIdx atoms) k = s.rateAt atoms k :=
  funext fun _ => rateOkK_eq ..

/-- `capAt`, searching the index. -/
noncomputable def capAtK (T : Exec.Trie (List Atom)) (k c : ℕ) : Bool :=
  match s.prevV k c with
  | none => (bucket T (s.inV k c)).any (isConstAt (s.inV k c) 0 0)
  | some y => decide (s.inV k c = y)

theorem capAtK_eq (k : ℕ) : s.capAtK (atomIdx atoms) k = s.capAt atoms k := by
  funext c
  unfold capAtK capAt
  cases s.prevV k c with
  | none => exact any_isConstAt ..
  | some y => rfl

/-- `slotAt`, searching the index. -/
noncomputable def slotAtK (T : Exec.Trie (List Atom)) (k c : ℕ) : Bool :=
  (bucket T (s.inV k c)).any (isConstAt (s.inV k c) 0 0)

theorem slotAtK_eq (k : ℕ) : s.slotAtK (atomIdx atoms) k = s.slotAt atoms k :=
  funext fun _ => any_isConstAt ..

/-- **`check`, searching the index `T` of `atoms`.** -/
noncomputable def checkK (T : Exec.Trie (List Atom)) (atoms : List Atom) : Bool :=
  s.shapeOk && (List.range s.nb).all fun k =>
    s.blockOkK T atoms k && (List.range 9).all (s.rateAtK T k) &&
      (List.range 4).all (fun j => s.capAtK T k (9 + j)) &&
      (List.range 4).all fun j => s.slotAtK T k (13 + j)

theorem checkK_eq : s.checkK (atomIdx atoms) atoms = s.check atoms := by
  simp only [checkK, check, blockOkK_eq, rateAtK_eq, capAtK_eq, slotAtK_eq]

end ChainSpec

/-! ## Loads and products on the index -/

/-- The values `vs` loaded through `p`, value `c` at offset `off + c`. -/
def stLoadsOk (atoms : List Atom) (p : V) (vs : List V) (off : ℕ) : Bool :=
  (List.range vs.length).all fun c => atoms.any (isLoadAt (vs.getD c default) p (off + c))

/-- `stLoadsOk`, searching the index. -/
noncomputable def stLoadsOkK (T : Exec.Trie (List Atom)) (p : V) (vs : List V) (off : ℕ) : Bool :=
  (List.range vs.length).all fun c =>
    (bucket T (vs.getD c default)).any (isLoadAt (vs.getD c default) p (off + c))

theorem stLoadsOkK_eq (p : V) (vs : List V) (off : ℕ) :
    stLoadsOkK (atomIdx atoms) p vs off = stLoadsOk atoms p vs off := by
  simp only [stLoadsOkK, stLoadsOk, any_isLoadAt]

/-- Message cell `i`, read by `dropR`: cells read in order share their suffixes. -/
noncomputable def msgAt (msg : List (Option V)) (i : ℕ) : Option V := (BytecodeLevel.dropR msg i).headD none

theorem msgAt_eq (msg : List (Option V)) (i : ℕ) : msgAt msg i = msg.getD i none := by
  rw [msgAt, BytecodeLevel.dropR_eq, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

/-- `loadsOk`, searching the index. -/
noncomputable def loadsOkK (T : Exec.Trie (List Atom)) (p : V) (msg : List (Option V)) : Bool :=
  (List.range msg.length).all fun i => match msgAt msg i with
    | some v => (bucket T v).any (isLoadAt v p i)
    | none => false

theorem loadsOkK_eq (p : V) (msg : List (Option V)) :
    loadsOkK (atomIdx atoms) p msg = loadsOk atoms p msg := by
  unfold loadsOkK loadsOk
  congr 1; funext i
  rw [msgAt_eq]
  rcases h : msg.getD i none with _ | v <;> simp only [any_isLoadAt]

/-- `retOk`, searching the index. -/
noncomputable def retOkK (T : Exec.Trie (List Atom)) (s : ChainSpec) (r0 r1 : V) : Bool :=
  (bucket T r0).any (isCopyAt r0 (s.lastOuts.getD 0 default)) &&
    (bucket T r1).any (isCopyAt r1 (s.lastOuts.getD 1 default))

theorem retOkK_eq (s : ChainSpec) (r0 r1 : V) : retOkK (atomIdx atoms) s r0 r1 = retOk atoms s r0 r1 := by
  simp only [retOkK, retOk, any_isCopyAt]

/-- `monoOf`, searching the index. -/
noncomputable def monoOfK (T : Exec.Trie (List Atom)) : ℕ → V → List V
  | 0, v => [v]
  | fuel + 1, v => match mulOf (bucket T v) v with
    | some (p, q) => monoOfK T fuel p ++ monoOfK T fuel q
    | none => [v]

theorem monoOfK_eq : ∀ (fuel : ℕ) (v : V), monoOfK (atomIdx atoms) fuel v = monoOf atoms fuel v
  | 0, _ => rfl
  | fuel + 1, v => by
    unfold monoOfK monoOf
    rw [mulOf_cands]
    rcases mulOf atoms v with _ | ⟨p, q⟩ <;> first | rfl | simp only [monoOfK_eq fuel]

/-- `monoIs`, searching the index. -/
noncomputable def monoIsK (T : Exec.Trie (List Atom)) (x base y : V) (e : ℕ) : Bool :=
  (monoOfK T 40 x).isPerm (base :: List.replicate e y)

theorem monoIsK_eq (x base y : V) (e : ℕ) : monoIsK (atomIdx atoms) x base y e = monoIs atoms x base y e := by
  simp only [monoIsK, monoIs, monoOfK_eq]

/-- `genMulOk`, searching the index. -/
noncomputable def genMulOkK (T : Exec.Trie (List Atom)) (x p : V) : Bool :=
  match mulOf (bucket T x) x with
  | some (a, b) => decide (a = p) && (bucket T b).any (isConstAt b 2 0)
  | none => false

theorem genMulOkK_eq (x p : V) : genMulOkK (atomIdx atoms) x p = genMulOk atoms x p := by
  unfold genMulOkK genMulOk
  rw [mulOf_cands]
  rcases mulOf atoms x with _ | ⟨a, b⟩ <;> first | rfl | simp only [any_isConstAt]

/-- `loopShape`, searching the index `T` of the loop's atoms. -/
noncomputable def loopShapeK (T : Exec.Trie (List Atom)) (fn : Fn) (f : FnId) : Bool :=
  decide (2 ≤ fn.params.length) && decide (fn.params = (List.range fn.params.length).map V.n) &&
  match splitLoop fn.body with
  | some (_, c, g, args) =>
    g == f && decide (args.length = fn.params.length) && decide (args.tail = fn.params.tail) &&
      genMulOkK T (args.headD default) (V.n 0) &&
      (match addOf (bucket T c) c with
       | some (p, q) => genMulOkK T p (V.n 0) && decide (q = V.n 1)
       | none => false)
  | none => false

theorem loopShapeK_eq (fn : Fn) (f : FnId) :
    loopShapeK (atomIdx (loopAtoms fn)) fn f = loopShape fn f := by
  unfold loopShapeK loopShape
  cases h : splitLoop fn.body with
  | none => rfl
  | some r =>
    obtain ⟨as, c, g, args⟩ := r
    have hl : loopAtoms fn = as := by simp [loopAtoms, h]
    rw [hl]
    simp only [genMulOkK_eq, addOf_cands]
    rcases addOf as c with _ | ⟨p, q⟩ <;> rfl

/-! ## Range checks and loads by value -/

/-- The bound of the first range check of `x`. -/
def rcOf (atoms : List Atom) (x : V) : Option V :=
  atoms.findSome? fun a => match a with
    | .rangeCheck x' _ _ _ k => if x' = x then some k else none
    | _ => none

/-- The pointer and offset of the first load into `x`. -/
def loadOf (atoms : List Atom) (x : V) : Option (V × ℕ) :=
  atoms.findSome? fun a => match a with
    | .load d p off => if d = x then some (p, off) else none
    | _ => none

theorem rcOf_cands {atoms : List Atom} (x : V) : rcOf (bucket (atomIdx atoms) x) x = rcOf atoms x :=
  findSome_cands fun a b h => by
    cases a <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hd; simp [searchKey, hd]
    · simp at h

theorem rcOf_sound {rd : Reader} {σ : Val} {atoms : List Atom} {x k : V}
    (h : rcOf atoms x = some k) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    ∃ y t1 t2 : E, LoadHolds rd (σ x) 0 t1 ∧ σ k = σ x * y ∧ LoadHolds rd y 0 t2 := by
  obtain ⟨a, ha, hs⟩ := List.exists_of_findSome?_eq_some h
  have := hat a ha
  cases a <;> simp only [reduceCtorEq] at hs
  rename_i x' y t1 t2 k'
  split at hs
  · rename_i hd
    obtain rfl := Option.some.inj hs
    subst hd
    exact ⟨σ y, σ t1, σ t2, this⟩
  · exact absurd hs (by simp)

end
end LeanVM.Guest.Functions.Digest
