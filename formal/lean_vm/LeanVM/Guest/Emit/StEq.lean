/-
  LeanVM.Guest.Emit.StEq

  Equality of the emitter's states as a kernel check: a window's end state against a printed
  literal.
-/

module

public import LeanVM.Guest.Emit.EmitK

/-!
# The emitter's states, compared

A window of a function (`Emit/WinK.lean`) ends in a state the generator prints as a literal; the
kernel checks the window's walk reaches it with `stEqK`, a `Bool` on the recursors and `Nat.beq`
that holds only of equal states up to their output and sites (`stEqK_sound`), which the next window
replaces. Its cost is the size of the states.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

section Generic

variable {α β : Type}

/-- Two lists, equal by `e`. -/
def listEqK (e : α → α → Bool) : List α → List α → Bool :=
  List.rec (motive := fun _ ↦ List α → Bool) (fun l ↦ List.casesOn (motive := fun _ ↦ Bool) l true fun _ _ ↦ false)
    (fun x _ r l ↦ List.casesOn (motive := fun _ ↦ Bool) l false fun y ys ↦ e x y && r ys)

theorem listEqK_sound {e : α → α → Bool} (he : ∀ a b, e a b = true → a = b) :
    ∀ (xs ys : List α), listEqK e xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listEqK] at h
  | _ :: _, [], h => by simp [listEqK] at h
  | x :: xs, y :: ys, h => by
      have h' : (e x y && listEqK e xs ys) = true := h
      rw [Bool.and_eq_true] at h'
      rw [he x y h'.1, listEqK_sound he xs ys h'.2]

/-- Two options, equal by `e`. -/
def optEqK (e : α → α → Bool) (a b : Option α) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) a (Option.casesOn (motive := fun _ ↦ Bool) b true fun _ ↦ false)
    fun x ↦ Option.casesOn (motive := fun _ ↦ Bool) b false fun y ↦ e x y

theorem optEqK_sound {e : α → α → Bool} (he : ∀ a b, e a b = true → a = b) :
    ∀ (a b : Option α), optEqK e a b = true → a = b
  | none, none, _ => rfl
  | none, some _, h => by simp [optEqK] at h
  | some _, none, h => by simp [optEqK] at h
  | some x, some y, h => by rw [he x y h]

/-- Two tries, equal by `e`. -/
noncomputable def trieEqK (e : α → α → Bool) : Trie α → Trie α → Bool :=
  Trie.rec (motive := fun _ ↦ Trie α → Bool) (fun t ↦ Trie.casesOn (motive := fun _ ↦ Bool) t true fun _ _ _ ↦ false)
    (fun v _ _ il ir t ↦ Trie.casesOn (motive := fun _ ↦ Bool) t false fun v' l' r' ↦
      optEqK e v v' && il l' && ir r')

theorem trieEqK_sound {e : α → α → Bool} (he : ∀ a b, e a b = true → a = b) :
    ∀ (s t : Trie α), trieEqK e s t = true → s = t
  | .nil, .nil, _ => rfl
  | .nil, .node _ _ _, h => by simp [trieEqK] at h
  | .node _ _ _, .nil, h => by simp [trieEqK] at h
  | .node v l r, .node v' l' r', h => by
      have h' : (optEqK e v v' && trieEqK e l l' && trieEqK e r r') = true := h
      simp only [Bool.and_eq_true] at h'
      rw [optEqK_sound he v v' h'.1.1, trieEqK_sound he l l' h'.1.2, trieEqK_sound he r r' h'.2]

/-- Two pairs, equal by `e` and `f`. -/
def pairEqK (e : α → α → Bool) (f : β → β → Bool) (a b : α × β) : Bool := e a.1 b.1 && f a.2 b.2

theorem pairEqK_sound {e : α → α → Bool} {f : β → β → Bool} (he : ∀ a b, e a b = true → a = b)
    (hf : ∀ a b, f a b = true → a = b) (a b : α × β) (h : pairEqK e f a b = true) : a = b := by
  simp only [pairEqK, Bool.and_eq_true] at h
  exact Prod.ext (he _ _ h.1) (hf _ _ h.2)

end Generic

theorem natBeq_sound (a b : ℕ) (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-- Two `Bool`s, equal. -/
def boolEqK (a b : Bool) : Bool := Bool.rec (Bool.rec true false b) (Bool.rec false true b) a

theorem boolEqK_iff : ∀ (a b : Bool), boolEqK a b = true ↔ a = b := by decide

theorem boolEqK_sound (a b : Bool) (h : boolEqK a b = true) : a = b := (boolEqK_iff a b).mp h

/-- Two immediates, equal (`strEqK` on callee names). -/
def immEqK : Imm → Imm → Bool
  | .lit a b, .lit c d => Nat.beq a c && Nat.beq b d
  | .gp a, .gp b => Nat.beq a b
  | .pc a, .pc b => Nat.beq a b
  | .entry f, .entry g => strEqK f g
  | .halt, .halt => true
  | _, _ => false

theorem immEqK_iff (a b : Imm) : immEqK a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [immEqK, strEqK_eq]

theorem immEqK_sound (a b : Imm) (h : immEqK a b = true) : a = b := (immEqK_iff a b).mp h

/-- Two `DEREF` modes, equal. -/
def modeEqK : DerefMode → DerefMode → Bool
  | .cell, .cell => true
  | .pc, .pc => true
  | .fp, .fp => true
  | _, _ => false

theorem modeEqK_iff (a b : DerefMode) : modeEqK a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [modeEqK]

/-- Two `KECCAK` output widths, equal. -/
def outEqK : KeccakOutputCells → KeccakOutputCells → Bool
  | .one, .one => true
  | .two, .two => true
  | .all, .all => true
  | _, _ => false

theorem outEqK_iff (a b : KeccakOutputCells) : outEqK a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [outEqK]

/-- Two emitted instructions, equal. -/
def instrEqK : EInstr → EInstr → Bool
  | .xor a b c, .xor x y z => Nat.beq a x && Nat.beq b y && Nat.beq c z
  | .mul a b c, .mul x y z => Nat.beq a x && Nat.beq b y && Nat.beq c z
  | .set o k, .set o' k' => Nat.beq o o' && immEqK k k'
  | .deref a b c m, .deref x y z m' => Nat.beq a x && Nat.beq b y && Nat.beq c z && modeEqK m m'
  | .slot a b c, .slot x y z => Nat.beq a x && Nat.beq b y && Nat.beq c z
  | .jump a b c, .jump x y z => Nat.beq a x && Nat.beq b y && Nat.beq c z
  | .keccak m0 m1 m2 m3 t b8 cap out iO oO oc, .keccak n0 n1 n2 n3 t' b8' cap' out' iO' oO' oc' =>
      Nat.beq m0 n0 && Nat.beq m1 n1 && Nat.beq m2 n2 && Nat.beq m3 n3 && Nat.beq t t' &&
        Nat.beq b8 b8' && Nat.beq cap cap' && Nat.beq out out' && boolEqK iO iO' && boolEqK oO oO' && outEqK oc oc'
  | .fail a, .fail b => Nat.beq a b
  | _, _ => false

theorem instrEqK_sound (a b : EInstr) (h : instrEqK a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [instrEqK, immEqK_iff, modeEqK_iff, outEqK_iff, boolEqK_iff]

/-- Two scopes, equal. -/
noncomputable def scopeEqK (a b : Scope) : Bool :=
  Nat.beq a.fp b.fp && trieEqK instrEqK a.avail b.avail &&
    trieEqK (listEqK (pairEqK Nat.beq Nat.beq)) a.loads b.loads &&
    trieEqK (pairEqK Nat.beq (pairEqK Nat.beq boolEqK)) a.fa b.fa

theorem scopeEqK_sound (a b : Scope) (h : scopeEqK a b = true) : a = b := by
  simp only [scopeEqK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hp := pairEqK_sound natBeq_sound natBeq_sound
  have hq := pairEqK_sound natBeq_sound (pairEqK_sound natBeq_sound boolEqK_sound)
  cases a; cases b
  simp only at h1 h2 h3 h4
  rw [natBeq_sound _ _ h1, trieEqK_sound instrEqK_sound _ _ h2, trieEqK_sound (listEqK_sound hp) _ _ h3,
    trieEqK_sound hq _ _ h4]

/-- **Two states, equal up to their output and sites.** -/
noncomputable def stEqK (a b : St) : Bool :=
  Nat.beq a.pc b.pc && scopeEqK a.sc b.sc && listEqK (pairEqK Nat.beq immEqK) a.tbl b.tbl &&
    Nat.beq a.may b.may && Nat.beq a.must b.must && Nat.beq a.bad b.bad && listEqK Nat.beq a.chain b.chain &&
    boolEqK a.tail b.tail && listEqK Nat.beq a.fas b.fas && listEqK Nat.beq a.fasOut b.fasOut

theorem stEqK_sound (a b : St) (h : stEqK a b = true) :
    { a with out := [], sites := [] } = { b with out := [], sites := [] } := by
  simp only [stEqK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [natBeq_sound _ _ h1, scopeEqK_sound _ _ h2, listEqK_sound (pairEqK_sound natBeq_sound immEqK_sound) _ _ h3,
    natBeq_sound _ _ h4, natBeq_sound _ _ h5, natBeq_sound _ _ h6, listEqK_sound natBeq_sound _ _ h7,
    boolEqK_sound _ _ h8, listEqK_sound natBeq_sound _ _ h9, listEqK_sound natBeq_sound _ _ h10]

end
end LeanVM.Guest.Emit
