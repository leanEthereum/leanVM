/-
  LeanVM.Guest.CoreMode.HeapBase

  What the core route's heap checks evaluate in the kernel besides the core IR: tries keyed by `ℕ`,
  search trees of powers of `g`, the evaluation-order helpers, and every statement of a body.
-/

module

public import LeanVM.Core.Pow
public import LeanVM.Core.Memory.Eval

/-!
# The heap checks' base

The heap checks (`CoreMode/Heap.lean`, `CoreMode/HeapC.lean`) are structural recursion over the core IR and
tries keyed by `ℕ`, written for the kernel, which evaluates each once per function (`decide +kernel`): the hot
functions use the recursors directly (hence `noncomputable`; compiled code runs their structural twins, linked
by `@[csimp]`), and a walk passes its state evaluated (`seq`), the kernel sharing no evaluation between the
copies of a term. A function's constants that are powers of `g` are given as a search tree (`PowTree`),
checked by the kernel (`PowTree.okW_of_okWB`).
-/

namespace LeanVM.Guest.Exec

open LeanVM.Parameters LeanVM.Core

@[expose] public section

/-! ## Evaluation order

The kernel evaluates by substitution and does not share the evaluation of a term between its
copies, so a value that a walk inspects at every step is passed on evaluated: each `seq`
evaluates its argument to a constructor and hands that on, and the functions that build the
walk's state build it evaluated. Each `seq` is the identity (`seq_eq`). -/

section

variable {α β : Type}

/-- `k n`, `n` evaluated first: by the recursor, the successor handed on as `Nat.succ m`, which the kernel
computes on a literal at once, where `m + 1` would unfold the instances of `+` at every use. -/
def natSeq (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ ↦ β) (k 0) (fun m _ ↦ k (Nat.succ m)) n

/-- `k o`, `o` evaluated first. -/
def optSeq (o : Option α) (k : Option α → β) : β :=
  match o with
  | none => k none
  | some a => k (some a)

/-- `k l`, the spine of `l` evaluated first. -/
def listSeq : List α → (List α → β) → β
  | [], k => k []
  | a :: as, k => listSeq as fun as ↦ k (a :: as)

theorem natSeq_eq (n : ℕ) (k : ℕ → β) : natSeq n k = k n := by cases n <;> rfl

theorem optSeq_eq (o : Option α) (k : Option α → β) : optSeq o k = k o := by cases o <;> rfl

theorem listSeq_eq (l : List α) (k : List α → β) : listSeq l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih => exact ih _

end

/-! ## Tries keyed by `ℕ` -/

/-- A map from `ℕ`: key `0` at the root, `2m+1` at key `m` of the left child, `2m+2` at key `m`
of the right one. -/
inductive Trie (α : Type) where
  | nil
  | node (v : Option α) (l r : Trie α)

namespace Trie

variable {α β : Type}

/-- `k t`, `t` evaluated first, by the recursor (`seqC` compiled). -/
noncomputable def seq (t : Trie α) (k : Trie α → β) : β :=
  Trie.rec (motive := fun _ ↦ β) (k nil) (fun v l r _ _ ↦ k (node v l r)) t

/-- `seq` by a `match`. -/
def seqC (t : Trie α) (k : Trie α → β) : β :=
  match t with
  | nil => k nil
  | node v l r => k (node v l r)

@[csimp] theorem seq_eq_seqC : @seq = @seqC := by
  funext α β t k; cases t <;> rfl

theorem seq_eq (t : Trie α) (k : Trie α → β) : t.seq k = k t := by cases t <;> rfl

/-- The root value. -/
def val : Trie α → Option α
  | nil => none
  | node v _ _ => v

/-- The left child. -/
def left : Trie α → Trie α
  | nil => nil
  | node _ l _ => l

/-- The right child. -/
def right : Trie α → Trie α
  | nil => nil
  | node _ _ r => r

/-! Written with the recursors, which the kernel reduces much faster than the compiled form of
structural recursion; hence `noncomputable`: compiled code runs their structural twins instead
(`getC`, …, `@[csimp]`), which the kernel never unfolds. -/

/-- The value at key `n`, on the kernel's own operations of literals, branching by `Bool.rec` (`cond` would
unfold through its matcher at every level). -/
noncomputable def get (t : Trie α) : ℕ → Option α :=
  Trie.rec (motive := fun _ ↦ ℕ → Option α) (fun _ ↦ none)
    (fun v _ _ gl gr n ↦ Bool.rec (motive := fun _ ↦ Option α)
      (Bool.rec (motive := fun _ ↦ Option α) (gr (Nat.sub (Nat.div n 2) 1)) (gl (Nat.div n 2)) (Nat.beq (Nat.mod n 2) 1))
      v (Nat.beq n 0)) t

/-- Store `a` at key `n`, within `d` levels (a deeper key is dropped), on the kernel's own operations of literals,
branching as `get`. -/
noncomputable def set (a : α) (d : ℕ) : Trie α → ℕ → Trie α :=
  Nat.rec (motive := fun _ ↦ Trie α → ℕ → Trie α) (fun t _ ↦ t)
    (fun _ s t n ↦ Trie.casesOn (motive := fun _ ↦ Trie α) t
      (Bool.rec (motive := fun _ ↦ Trie α)
        (Bool.rec (motive := fun _ ↦ Trie α) ((s nil (Nat.sub (Nat.div n 2) 1)).seq fun r ↦ node none nil r)
          ((s nil (Nat.div n 2)).seq fun l ↦ node none l nil) (Nat.beq (Nat.mod n 2) 1))
        (node (some a) nil nil) (Nat.beq n 0))
      (fun v l r ↦ Bool.rec (motive := fun _ ↦ Trie α)
        (Bool.rec (motive := fun _ ↦ Trie α) ((s r (Nat.sub (Nat.div n 2) 1)).seq fun r ↦ node v l r)
          ((s l (Nat.div n 2)).seq fun l ↦ node v l r) (Nat.beq (Nat.mod n 2) 1))
        (node (some a) l r) (Nat.beq n 0))) d

/-- The value two roots agree on. -/
def meet (eq : α → α → Bool) : Option α → Option α → Option α
  | some x, some y => bif eq x y then some x else none
  | _, _ => none

/-- The entries on which two tries agree, `eq` deciding equality of values. -/
noncomputable def inter (eq : α → α → Bool) (a : Trie α) : Trie α → Trie α :=
  Trie.rec (motive := fun _ ↦ Trie α → Trie α) (fun _ ↦ nil)
    (fun v _ _ il ir b ↦ Trie.casesOn (motive := fun _ ↦ Trie α) b nil
      (fun v' l' r' ↦ (il l').seq fun l ↦ (ir r').seq fun r ↦
        optSeq (meet eq v v') fun v ↦ node v l r)) a

/-- Every entry of the first trie is one of the second, `eq` deciding equality of values. -/
noncomputable def sub (eq : α → α → Bool) (a : Trie α) : Trie α → Bool :=
  Trie.rec (motive := fun _ ↦ Trie α → Bool) (fun _ ↦ true)
    (fun v _ _ sl sr b ↦
      (match v, b.val with
        | none, _ => true
        | some x, some y => eq x y
        | some _, none => false) && sl b.left && sr b.right) a

/-! ### The compiled twins -/

/-- `get` by structural recursion. -/
def getC : Trie α → ℕ → Option α
  | nil, _ => none
  | node v l r, n => bif Nat.beq n 0 then v
      else bif Nat.beq (Nat.mod n 2) 1 then getC l (Nat.div n 2) else getC r (Nat.sub (Nat.div n 2) 1)

@[csimp] theorem get_eq_getC : @get = @getC := by
  funext α t n
  induction t generalizing n with
  | nil => rfl
  | node v l r ihl ihr =>
    simp only [get, getC] at ihl ihr ⊢; rw [ihl, ihr]
    cases Nat.beq n 0 <;> cases Nat.beq (Nat.mod n 2) 1 <;> rfl

/-- `set` by structural recursion. -/
def setC (a : α) : ℕ → Trie α → ℕ → Trie α
  | 0, t, _ => t
  | d + 1, nil, n => bif Nat.beq n 0 then node (some a) nil nil
      else bif Nat.beq (Nat.mod n 2) 1 then (setC a d nil (Nat.div n 2)).seq fun l ↦ node none l nil
      else (setC a d nil (Nat.sub (Nat.div n 2) 1)).seq fun r ↦ node none nil r
  | d + 1, node v l r, n => bif Nat.beq n 0 then node (some a) l r
      else bif Nat.beq (Nat.mod n 2) 1 then (setC a d l (Nat.div n 2)).seq fun l ↦ node v l r
      else (setC a d r (Nat.sub (Nat.div n 2) 1)).seq fun r ↦ node v l r

@[csimp] theorem set_eq_setC : @set = @setC := by
  funext α a d t n
  induction d generalizing t n with
  | zero => rfl
  | succ d ih =>
    cases t <;> simp only [set, setC] at ih ⊢ <;> simp only [ih] <;>
      cases Nat.beq n 0 <;> cases Nat.beq (Nat.mod n 2) 1 <;> rfl

/-- `inter` by structural recursion. -/
def interC (eq : α → α → Bool) : Trie α → Trie α → Trie α
  | nil, _ => nil
  | node _ _ _, nil => nil
  | node v l r, node v' l' r' => (interC eq l l').seq fun l ↦ (interC eq r r').seq fun r ↦
      optSeq (meet eq v v') fun v ↦ node v l r

@[csimp] theorem inter_eq_interC : @inter = @interC := by
  funext α eq a b
  induction a generalizing b with
  | nil => rfl
  | node v l r ihl ihr =>
    cases b with
    | nil => rfl
    | node v' l' r' => simp only [inter, interC] at ihl ihr ⊢; simp only [ihl, ihr]

/-- `sub` by structural recursion. -/
def subC (eq : α → α → Bool) : Trie α → Trie α → Bool
  | nil, _ => true
  | node v l r, b =>
    (match v, b.val with
      | none, _ => true
      | some x, some y => eq x y
      | some _, none => false) && subC eq l b.left && subC eq r b.right

@[csimp] theorem sub_eq_subC : @sub = @subC := by
  funext α eq a b
  induction a generalizing b with
  | nil => rfl
  | node v l r ihl ihr => simp only [sub, subC] at ihl ihr ⊢; simp only [ihl, ihr]

end Trie

/-- The levels of an environment: frame offsets below `2^13`. -/
def envDepth : ℕ := 14

/-- The levels of a segment index: offsets below `2^19`. -/
def indexDepth : ℕ := 20

/-- Pairs `(k, e)`, `K.ofBits k = g^e`, as a search tree by `k`. -/
inductive PowTree where
  | leaf
  | node (k e : ℕ) (l r : PowTree)

/-- The exponent the tree gives the bits `k`. -/
noncomputable def PowTree.find (t : PowTree) (k : ℕ) : Option ℕ :=
  PowTree.rec (motive := fun _ ↦ Option ℕ) none
    (fun k' e _ _ fl fr ↦ bif k == k' then some e else bif Nat.blt k k' then fl else fr) t

/-- `PowTree.find` by structural recursion, for compiled code. -/
def PowTree.findC : PowTree → ℕ → Option ℕ
  | .leaf, _ => none
  | .node k' e l r, k => bif k == k' then some e else bif Nat.blt k k' then findC l k else findC r k

@[csimp] theorem PowTree.find_eq_findC : @PowTree.find = @PowTree.findC := by
  funext t k
  induction t with
  | leaf => rfl
  | node k' e l r ihl ihr => simp only [PowTree.find, PowTree.findC] at ihl ihr ⊢; rw [ihl, ihr]

/-- Every pair of the tree is a power of `g` (decided by the kernel). -/
def PowTree.Ok : PowTree → Prop
  | .leaf => True
  | .node k e l r => K.ofBits k = addressOfIndex e ∧ l.Ok ∧ r.Ok

instance PowTree.decOk : (t : PowTree) → Decidable t.Ok
  | .leaf => isTrue trivial
  | .node k e l r =>
    haveI := PowTree.decOk l
    haveI := PowTree.decOk r
    inferInstanceAs (Decidable (K.ofBits k = addressOfIndex e ∧ l.Ok ∧ r.Ok))

/-! ## Tries: lemmas -/

namespace Trie

variable {α : Type}

/-- A branch by the recursor is one by `cond`. -/
theorem rec_eq_cond {β : Type} (c : Bool) (t e : β) : Bool.rec (motive := fun _ ↦ β) e t c = cond c t e := by
  cases c <;> rfl

theorem get_node (v : Option α) (l r : Trie α) (n : ℕ) :
    (node v l r).get n =
      if n = 0 then v else if n % 2 = 1 then l.get (n / 2) else r.get (n / 2 - 1) := by
  have : (node v l r).get n = Bool.rec (motive := fun _ ↦ Option α)
      (Bool.rec (motive := fun _ ↦ Option α) (r.get (n / 2 - 1)) (l.get (n / 2)) (n % 2 == 1)) v (n == 0) := rfl
  rw [this]
  simp only [rec_eq_cond, Bool.cond_eq_ite, beq_iff_eq]

@[simp] theorem get_nil (n : ℕ) : (nil : Trie α).get n = none := rfl

/-- Every trie reads as a node. -/
theorem get_eq_node (t : Trie α) (n : ℕ) : t.get n = (node t.val t.left t.right).get n := by
  cases t with
  | nil => simp [get_node, val, left, right]
  | node v l r => rfl

theorem set_succ (a : α) (d : ℕ) (t : Trie α) (n : ℕ) :
    t.set a (d + 1) n =
      if n = 0 then node (some a) t.left t.right
      else if n % 2 = 1 then node t.val (t.left.set a d (n / 2)) t.right
      else node t.val t.left (t.right.set a d (n / 2 - 1)) := by
  cases t with
  | nil =>
    have : (nil : Trie α).set a (d + 1) n = Bool.rec (motive := fun _ ↦ Trie α)
        (Bool.rec (motive := fun _ ↦ Trie α) ((nil.set a d (n / 2 - 1)).seq fun r ↦ node none nil r)
          ((nil.set a d (n / 2)).seq fun l ↦ node none l nil) (n % 2 == 1))
        (node (some a) nil nil) (n == 0) := rfl
    rw [this]
    simp only [rec_eq_cond, Bool.cond_eq_ite, beq_iff_eq, seq_eq]
    rfl
  | node v l r =>
    have : (node v l r).set a (d + 1) n = Bool.rec (motive := fun _ ↦ Trie α)
        (Bool.rec (motive := fun _ ↦ Trie α) ((r.set a d (n / 2 - 1)).seq fun r ↦ node v l r)
          ((l.set a d (n / 2)).seq fun l ↦ node v l r) (n % 2 == 1))
        (node (some a) l r) (n == 0) := rfl
    rw [this]
    simp only [rec_eq_cond, Bool.cond_eq_ite, beq_iff_eq, seq_eq]
    rfl

/-- A read after a store reads the stored value or what was there. -/
theorem get_set {a b : α} : ∀ {d : ℕ} {t : Trie α} {n m : ℕ},
    (t.set a d n).get m = some b → (m = n ∧ b = a) ∨ t.get m = some b
  | 0, _, _, _, h => Or.inr h
  | d + 1, t, n, m, h => by
    rw [set_succ] at h
    rw [get_eq_node t m, get_node]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, get_node] at h
      by_cases hm : m = 0
      · rw [ite_eq_left hm] at h
        exact Or.inl ⟨by omega, (Option.some.inj h).symm⟩
      · rw [ite_eq_right hm] at h ⊢
        exact Or.inr h
    · rw [ite_eq_right h0] at h
      by_cases h1 : n % 2 = 1
      · rw [ite_eq_left h1, get_node] at h
        by_cases hm : m = 0
        · rw [ite_eq_left hm] at h ⊢
          exact Or.inr h
        · rw [ite_eq_right hm] at h ⊢
          by_cases hm1 : m % 2 = 1
          · rw [ite_eq_left hm1] at h ⊢
            rcases get_set h with ⟨he, rfl⟩ | h'
            · exact Or.inl ⟨by omega, rfl⟩
            · exact Or.inr h'
          · rw [ite_eq_right hm1] at h ⊢
            exact Or.inr h
      · rw [ite_eq_right h1, get_node] at h
        by_cases hm : m = 0
        · rw [ite_eq_left hm] at h ⊢
          exact Or.inr h
        · rw [ite_eq_right hm] at h ⊢
          by_cases hm1 : m % 2 = 1
          · rw [ite_eq_left hm1] at h ⊢
            exact Or.inr h
          · rw [ite_eq_right hm1] at h ⊢
            rcases get_set h with ⟨he, rfl⟩ | h'
            · exact Or.inl ⟨by omega, rfl⟩
            · exact Or.inr h'

theorem inter_nil (eq : α → α → Bool) (b : Trie α) : inter eq nil b = nil := rfl

theorem inter_node_nil (eq : α → α → Bool) (v : Option α) (l r : Trie α) :
    inter eq (node v l r) nil = nil := rfl

theorem inter_node_node (eq : α → α → Bool) (v v' : Option α) (l r l' r' : Trie α) :
    inter eq (node v l r) (node v' l' r') =
      node (meet eq v v') (inter eq l l') (inter eq r r') := by
  have : inter eq (node v l r) (node v' l' r') =
      ((inter eq l l').seq fun l ↦ (inter eq r r').seq fun r ↦
        optSeq (meet eq v v') fun v ↦ node v l r) := rfl
  rw [this]
  simp only [seq_eq, optSeq_eq]

/-- What the intersection holds, both hold. -/
theorem get_inter {eq : α → α → Bool} (heq : ∀ x y, eq x y = true → x = y) :
    ∀ {a b : Trie α} {n : ℕ} {x : α}, (inter eq a b).get n = some x →
      a.get n = some x ∧ b.get n = some x
  | nil, _, _, _, h => by simp [inter_nil] at h
  | node _ _ _, nil, _, _, h => by simp [inter_node_nil] at h
  | node v l r, node v' l' r', n, x, h => by
    rw [inter_node_node, get_node] at h
    rw [get_node, get_node]
    split_ifs at h ⊢ with h0 h1
    · rcases v with _ | v <;> rcases v' with _ | v' <;> simp only [meet, reduceCtorEq] at h
      · simp only [Bool.cond_eq_ite] at h
        split_ifs at h with hv
        obtain rfl := Option.some.inj h
        exact ⟨rfl, by rw [heq _ _ hv]⟩
    · exact get_inter heq h
    · exact get_inter heq h

theorem sub_eq (eq : α → α → Bool) (v : Option α) (l r b : Trie α) :
    sub eq (node v l r) b =
      ((match v, b.val with
        | none, _ => true
        | some x, some y => eq x y
        | some _, none => false) && sub eq l b.left && sub eq r b.right) := rfl

/-- What the first holds, the second does. -/
theorem get_of_sub {eq : α → α → Bool} (heq : ∀ x y, eq x y = true → x = y) :
    ∀ {a b : Trie α} {n : ℕ} {x : α}, sub eq a b = true → a.get n = some x → b.get n = some x
  | nil, _, _, _, _, h => by simp at h
  | node v l r, b, n, x, hs, h => by
    rw [sub_eq] at hs
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨hv, hl⟩, hr⟩ := hs
    rw [get_node] at h
    rw [get_eq_node, get_node]
    split_ifs at h ⊢ with h0 h1
    · subst h
      revert hv
      rcases b.val with _ | y
      · simp
      · intro hv
        exact congrArg some (heq _ _ hv).symm
    · exact get_of_sub heq hl h
    · exact get_of_sub heq hr h

end Trie

/-- Every value of a trie passes `p`. -/
noncomputable def trieAll {α : Type} (p : α → Bool) : Trie α → Bool :=
  Trie.rec (motive := fun _ ↦ Bool) true (fun v _ _ al ar ↦ v.all p && al && ar)

theorem trieAll_get {α : Type} {p : α → Bool} :
    ∀ {t : Trie α} {n : ℕ} {v : α}, trieAll p t = true → t.get n = some v → p v = true
  | .nil, _, _, _, h => by simp at h
  | .node w l r, n, v, ha, h => by
    have ha' : w.all p = true ∧ trieAll p l = true ∧ trieAll p r = true := by
      simpa [trieAll, Bool.and_eq_true, and_assoc] using ha
    rw [Trie.get_node] at h
    split at h
    · subst h; simpa using ha'.1
    · split at h
      · exact trieAll_get ha'.2.1 h
      · exact trieAll_get ha'.2.2 h

section Pow

open LeanVM.Core.Pow

theorem PowTree.find_ok {t : PowTree} (ht : t.Ok) {k e : ℕ} (h : t.find k = some e) :
    K.ofBits k = addressOfIndex e := by
  induction t with
  | leaf => exact absurd h (by simp [PowTree.find])
  | node k' e' l r ihl ihr =>
    have hf : (PowTree.node k' e' l r).find k =
        (bif k == k' then some e' else bif Nat.blt k k' then l.find k else r.find k) := rfl
    rw [hf] at h
    simp only [Bool.cond_eq_ite, beq_iff_eq] at h
    split_ifs at h with h1 h2
    · subst h1
      obtain rfl := Option.some.inj h
      exact ht.1
    · exact ihl ht.2.1 h
    · exact ihr ht.2.2 h

/-- Every pair of the tree is a power of `g` below `2^20`, by digits. -/
def PowTree.OkW : PowTree → Prop
  | .leaf => True
  | .node k e l r => e < 2 ^ 20 ∧ K.ofBits k = gpowW e ∧ l.OkW ∧ r.OkW

/-- `PowTree.OkW` is decided pair by pair. -/
def PowTree.decOkW : (t : PowTree) → Decidable t.OkW
  | .leaf => isTrue trivial
  | .node k e l r =>
    haveI := PowTree.decOkW l
    haveI := PowTree.decOkW r
    inferInstanceAs (Decidable (e < 2 ^ 20 ∧ K.ofBits k = gpowW e ∧ l.OkW ∧ r.OkW))

instance (t : PowTree) : Decidable t.OkW := PowTree.decOkW t

/-- `PowTree.OkW` as a `Bool`, on words in `ℕ` (`gpowN`). -/
def PowTree.okWB : PowTree → Bool
  | .leaf => true
  | .node k e l r => Nat.blt e 1048576 && Nat.beq k (gpowN e) && l.okWB && r.okWB

/-- A pair checked on words is a power of `g` by digits. -/
theorem gpowW_of_beq {k e : ℕ} (h : Nat.beq k (gpowN e) = true) : K.ofBits k = gpowW e := by
  rw [Nat.eq_of_beq_eq_true h, ofBits_gpowN]

/-- **`PowTree.OkW`, decided on words.** -/
theorem PowTree.okW_of_okWB : ∀ {t : PowTree}, t.okWB = true → t.OkW
  | .leaf, _ => trivial
  | .node _ _ _ _, h => by
    simp only [okWB, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨he, hk⟩, hl⟩, hr⟩ := h
    exact ⟨he, gpowW_of_beq hk, okW_of_okWB hl, okW_of_okWB hr⟩

theorem PowTree.ok_of_okW : ∀ {t : PowTree}, t.OkW → t.Ok
  | .leaf, _ => trivial
  | .node _ _ _ _, ⟨he, hk, hl, hr⟩ => ⟨hk.trans (gpowW_eq he), ok_of_okW hl, ok_of_okW hr⟩

end Pow

end

end LeanVM.Guest.Exec

namespace LeanVM.Guest.Check

open LeanVM.Parameters LeanVM.Core LeanVM.Guest.Exec

@[expose] public section

/-! ## Fast tries

`Trie.get` and `Trie.set` on the recursors and raw `Nat` operations, which the kernel evaluates
several times faster than the instance-based forms; equal to them (`getF_eq`, `setF_eq`). -/

section Fast

variable {α : Type}

/-- `Trie.get`, for the kernel. -/
noncomputable def getF (t : Trie α) : ℕ → Option α :=
  Trie.rec (motive := fun _ ↦ ℕ → Option α) (fun _ ↦ none)
    (fun v _ _ gl gr n ↦ Nat.rec (motive := fun _ ↦ Option α) v
      (fun m _ ↦ Bool.rec (gr (Nat.div m 2)) (gl (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 0)) n) t

/-- `Trie.set`, for the kernel. -/
noncomputable def setF (a : α) (d : ℕ) : Trie α → ℕ → Trie α :=
  Nat.rec (motive := fun _ ↦ Trie α → ℕ → Trie α) (fun t _ ↦ t)
    (fun _ s t n ↦ Trie.casesOn (motive := fun _ ↦ Trie α) t
      (Nat.rec (motive := fun _ ↦ Trie α) (.node (some a) .nil .nil)
        (fun m _ ↦ Bool.rec ((s .nil (Nat.div m 2)).seq fun r ↦ .node none .nil r)
          ((s .nil (Nat.div m 2)).seq fun l ↦ .node none l .nil) (Nat.beq (Nat.mod m 2) 0)) n)
      (fun v l r ↦ Nat.rec (motive := fun _ ↦ Trie α) (.node (some a) l r)
        (fun m _ ↦ Bool.rec ((s r (Nat.div m 2)).seq fun r ↦ .node v l r)
          ((s l (Nat.div m 2)).seq fun l ↦ .node v l r) (Nat.beq (Nat.mod m 2) 0)) n)) d

/-- The child a key `m + 1` goes to: the left one at `m` even, the right one otherwise, at
`m / 2`. -/
theorem key_succ (m : ℕ) : (Nat.beq (Nat.mod m 2) 0 = true ∧ (m + 1) % 2 = 1 ∧ (m + 1) / 2 = m / 2) ∨
    (Nat.beq (Nat.mod m 2) 0 = false ∧ (m + 1) % 2 ≠ 1 ∧ (m + 1) / 2 - 1 = m / 2) := by
  cases hb : Nat.beq (Nat.mod m 2) 0
  · have h : m % 2 ≠ 0 := Nat.ne_of_beq_eq_false hb
    exact Or.inr ⟨rfl, by omega, by omega⟩
  · have h : m % 2 = 0 := Nat.eq_of_beq_eq_true hb
    exact Or.inl ⟨rfl, by omega, by omega⟩

theorem getF_eq (t : Trie α) (n : ℕ) : getF t n = t.get n := by
  induction t generalizing n with
  | nil => rfl
  | node v l r ihl ihr =>
    rw [Trie.get_node]
    cases n with
    | zero => rfl
    | succ m =>
      show @Bool.rec (fun _ ↦ Option α) (getF r (Nat.div m 2)) (getF l (Nat.div m 2))
        (Nat.beq (Nat.mod m 2) 0) = _
      rw [ihl, ihr, ite_eq_right (Nat.succ_ne_zero m)]
      rcases key_succ m with ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩
      · rw [hb, ite_eq_left h1, h2]
        rfl
      · rw [hb, ite_eq_right h1, h2]
        rfl

theorem setF_eq (a : α) (d : ℕ) : ∀ (t : Trie α) (n : ℕ), setF a d t n = t.set a d n := by
  induction d with
  | zero => intro t n; rfl
  | succ d ih =>
    intro t n
    rw [Trie.set_succ]
    cases t with
    | nil =>
      cases n with
      | zero => rfl
      | succ m =>
        show @Bool.rec (fun _ ↦ Trie α) ((setF a d .nil (Nat.div m 2)).seq fun r ↦ Trie.node none .nil r)
          ((setF a d .nil (Nat.div m 2)).seq fun l ↦ Trie.node none l .nil)
          (Nat.beq (Nat.mod m 2) 0) = _
        rw [ih, Trie.seq_eq, Trie.seq_eq, ite_eq_right (Nat.succ_ne_zero m)]
        rcases key_succ m with ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩
        · rw [hb, ite_eq_left h1, h2]
          rfl
        · rw [hb, ite_eq_right h1, h2]
          rfl
    | node v l r =>
      cases n with
      | zero => rfl
      | succ m =>
        show @Bool.rec (fun _ ↦ Trie α) ((setF a d r (Nat.div m 2)).seq fun r ↦ Trie.node v l r)
          ((setF a d l (Nat.div m 2)).seq fun l ↦ Trie.node v l r)
          (Nat.beq (Nat.mod m 2) 0) = _
        rw [ih, ih, Trie.seq_eq, Trie.seq_eq, ite_eq_right (Nat.succ_ne_zero m)]
        rcases key_succ m with ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩
        · rw [hb, ite_eq_left h1, h2]
          rfl
        · rw [hb, ite_eq_right h1, h2]
          rfl

end Fast

/-- The bits of a limb. -/
def limbNat (x : E) (i : Fin 2) : ℕ := (x.limb i).toBitVec.toNat

end
end LeanVM.Guest.Check

namespace LeanVM.Guest.Bridge

open LeanVM.Core

@[expose] public section

mutual
/-- Every statement of a block, nested ones included. -/
def stmtsOf : List Stmt → List Stmt
  | [] => []
  | s :: ss => s :: (stmtsSub s ++ stmtsOf ss)

/-- The statements nested in a statement. -/
def stmtsSub : Stmt → List Stmt
  | .ite _ z n => stmtsOf z ++ stmtsOf n
  | .match_ _ arms => stmtsArms arms
  | _ => []

/-- The statements of arms. -/
def stmtsArms : List (List Stmt) → List Stmt
  | [] => []
  | a :: as => stmtsOf a ++ stmtsArms as
end

end
end LeanVM.Guest.Bridge
