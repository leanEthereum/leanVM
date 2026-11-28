/-
  LeanVM.Guest.Local.Book

  The window checker's book, built in proofs from a local certificate's witnesses, so the window
  checker's soundness lemmas apply to the local checks unchanged.
-/

module

public import LeanVM.Guest.CheckSound
public import LeanVM.Guest.Local.Step

/-!
# The witness book

The window checker (`Check.lean`) files every atom it passes in a book (`Check.Book`, searched
by `look`) and its tests search it: `setImm`, `xorIn`, `mulOk`, `loadOk`, `inKOk`, `keccakOk`,
`bounceOk`, `storesOk`, and the bound, selector, table, sem and call tests built on them, each
with a soundness lemma in `CheckSound.lean` from `BookHolds`. A local certificate names instead
the instructions a fact rests on, its witnesses. `bookW ws` is the book of the witnesses' atoms
`ws`, built only in proofs: it holds when they do (`bookW_holds`), and it files each under its
keys (`mem_bookW`), so a test that finds a witness of the right shape passes on it (`setImm_of`,
`xorIn_of`, `mulOk_of`, `loadOk_of`, `inKOk_of`, `keccakOk_of`, `storesOk_of`, …) and the
window checker's lemma gives the fact.

`bookW` files an atom with `Trie.set` at a depth that fits its key (`addK`), unlike `addFact`'s
fixed `envDepth`, so filing never drops a key: `look_addK`.

`witAtom pc ins` is the atom of an instruction a run passed at pc `pc`: a `JUMP`'s `Atom.jump`,
any other `Atom.instr` (`witAtom_holds`: it holds when the offset does).
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- The atom of an instruction the run passed at pc `pc`. -/
def witAtom (pc : ℕ) : OffsetInstruction → Exec.Atom
  | .jump oc od of => .jump oc od of
  | .xor a b c => .instr pc (.xor a b c)
  | .mul a b c => .instr pc (.mul a b c)
  | .set o k0 k1 => .instr pc (.set o k0 k1)
  | .deref o1 o2 o3 m => .instr pc (.deref o1 o2 o3 m)
  | .keccak m0 m1 m2 m3 tail b8 cap out iO oO oC => .instr pc (.keccak m0 m1 m2 m3 tail b8 cap out iO oO oC)

/-- File `a` under `o`, at a depth that fits `o`. -/
noncomputable def addK (a : Exec.Atom) (B : Book) (o : ℕ) : Book := B.set (a :: look B o) (o + 1) o

/-- File `a` under each of its keys. -/
noncomputable def addW (B : Book) (a : Exec.Atom) : Book := (keys a).foldl (addK a) B

/-- **The book of witnesses' atoms.** -/
noncomputable def bookW (ws : List Exec.Atom) : Book := ws.foldl addW .nil

end

end LeanVM.Guest.Local

namespace LeanVM.Guest.Exec.Trie

public section

variable {α : Type} {a : α}

/-- A key that fits the depth reads what was stored. -/
theorem get_set_self : ∀ {d : ℕ} {t : Trie α} {n : ℕ}, n + 1 < 2 ^ d → (t.set a d n).get n = some a
  | 0, _, _, h => by simp at h
  | d + 1, t, n, h => by
    rw [Trie.set_succ]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, Trie.get_node, ite_eq_left h0]
    · rw [ite_eq_right h0]
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      by_cases h1 : n % 2 = 1
      · rw [ite_eq_left h1, Trie.get_node, ite_eq_right h0, ite_eq_left h1]
        exact get_set_self (by omega)
      · rw [ite_eq_right h1, Trie.get_node, ite_eq_right h0, ite_eq_right h1]
        exact get_set_self (by omega)

/-- Another key reads what was there. -/
theorem get_set_ne : ∀ {d : ℕ} {t : Trie α} {n m : ℕ}, m ≠ n → (t.set a d n).get m = t.get m
  | 0, _, _, _, _ => rfl
  | d + 1, t, n, m, h => by
    rw [Trie.set_succ, Trie.get_eq_node t m]
    by_cases h0 : n = 0
    · have hm : m ≠ 0 := by omega
      rw [ite_eq_left h0, Trie.get_node, Trie.get_node, ite_eq_right hm, ite_eq_right hm]
    · rw [ite_eq_right h0]
      by_cases hm : m = 0
      · split_ifs <;> simp [Trie.get_node, hm]
      · by_cases h1 : n % 2 = 1
        · rw [ite_eq_left h1, Trie.get_node, Trie.get_node, ite_eq_right hm, ite_eq_right hm]
          by_cases hm1 : m % 2 = 1
          · rw [ite_eq_left hm1, ite_eq_left hm1]; exact get_set_ne (by omega)
          · rw [ite_eq_right hm1, ite_eq_right hm1]
        · rw [ite_eq_right h1, Trie.get_node, Trie.get_node, ite_eq_right hm, ite_eq_right hm]
          by_cases hm1 : m % 2 = 1
          · rw [ite_eq_left hm1, ite_eq_left hm1]
          · rw [ite_eq_right hm1, ite_eq_right hm1]; exact get_set_ne (by omega)

end

end LeanVM.Guest.Exec.Trie

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

public section

theorem look_addK (a : Exec.Atom) (B : Book) (o o' : ℕ) :
    look (addK a B o) o' = if o' = o then a :: look B o else look B o' := by
  unfold addK
  split_ifs with h
  · subst h
    simp only [look, getF_eq]
    rw [Trie.get_set_self (Nat.lt_two_pow_self)]
    rfl
  · simp only [look, getF_eq]
    rw [Trie.get_set_ne h]

theorem look_addK_sub {a : Exec.Atom} {B : Book} {o o' : ℕ} {b : Exec.Atom} (h : b ∈ look B o') :
    b ∈ look (addK a B o) o' := by
  rw [look_addK]
  split_ifs with he
  · subst he; exact List.mem_cons_of_mem _ h
  · exact h

theorem foldl_addK_sub {a b : Exec.Atom} {o' : ℕ} : ∀ (ks : List ℕ) {B : Book}, b ∈ look B o' →
    b ∈ look (ks.foldl (addK a) B) o'
  | [], _, h => h
  | _ :: ks, _, h => foldl_addK_sub ks (look_addK_sub h)

theorem foldl_addK_mem {a : Exec.Atom} {o : ℕ} : ∀ (ks : List ℕ) {B : Book}, o ∈ ks →
    a ∈ look (ks.foldl (addK a) B) o
  | o' :: ks, B, h => by
    rcases List.mem_cons.mp h with rfl | h
    · refine foldl_addK_sub ks ?_
      rw [look_addK, ite_eq_left rfl]
      exact List.mem_cons_self
    · exact foldl_addK_mem ks h

theorem foldl_addW_sub {b : Exec.Atom} {o' : ℕ} : ∀ (ws : List Exec.Atom) {B : Book}, b ∈ look B o' →
    b ∈ look (ws.foldl addW B) o'
  | [], _, h => h
  | a :: ws, _, h => foldl_addW_sub ws (foldl_addK_sub (a := a) (keys a) h)

theorem foldl_addW_mem {a : Exec.Atom} {o : ℕ} (ho : o ∈ keys a) : ∀ (ws : List Exec.Atom) {B : Book},
    a ∈ ws → a ∈ look (ws.foldl addW B) o
  | b :: ws, B, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact foldl_addW_sub ws (foldl_addK_mem _ ho)
    · exact foldl_addW_mem ho ws h

/-- **The book files each witness under each of its keys.** -/
theorem mem_bookW {a : Exec.Atom} {ws : List Exec.Atom} (ha : a ∈ ws) {o : ℕ} (ho : o ∈ keys a) :
    a ∈ look (bookW ws) o :=
  foldl_addW_mem ho ws ha

section Holds

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

theorem bookHolds_addK {B : Book} (hB : BookHolds L fp B) {a : Exec.Atom} (ha : a.Holds L fp) (o : ℕ) :
    BookHolds L fp (Local.addK a B o) := by
  intro o' b hb
  rw [look_addK] at hb
  split_ifs at hb with he
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hB o b hb
  · exact hB o' b hb

theorem bookHolds_addW {B : Book} (hB : BookHolds L fp B) {a : Exec.Atom} (ha : a.Holds L fp) :
    BookHolds L fp (Local.addW B a) := by
  unfold Local.addW
  generalize keys a = ks
  induction ks generalizing B with
  | nil => exact hB
  | cons o ks ih => exact ih (bookHolds_addK hB ha o)

/-- **The witness book holds when its atoms do.** -/
theorem bookW_holds {ws : List Exec.Atom} (h : ∀ a ∈ ws, a.Holds L fp) : BookHolds L fp (bookW ws) := by
  unfold bookW
  suffices ∀ (ws : List Exec.Atom) (B : Book), BookHolds L fp B → (∀ a ∈ ws, a.Holds L fp) →
      BookHolds L fp (ws.foldl Local.addW B) from this ws .nil BookHolds.nil h
  intro ws
  induction ws with
  | nil => exact fun _ hB _ ↦ hB
  | cons a ws ih =>
    intro B hB h
    exact ih _ (bookHolds_addW hB (h a List.mem_cons_self)) fun b hb ↦ h b (List.mem_cons_of_mem _ hb)

/-- A witness's atom holds when its offset does. -/
theorem witAtom_holds {pc : ℕ} {ins : OffsetInstruction} (h : InsHolds L fp pc ins) :
    (witAtom pc ins).Holds L fp := by
  cases ins <;> exact h

end Holds

/-! ## The window checker's tests on the witness book -/

section Intro

variable {ws : List Exec.Atom} {pc : ℕ}

theorem setImm_of {c l0 l1 : ℕ} (h : .instr pc (.set c l0 l1) ∈ ws) : setImm (bookW ws) c l0 l1 = true :=
  List.any_eq_true.mpr ⟨_, mem_bookW h (by simp [keys]), by simp⟩

theorem xorIn_of {x y z p q r : ℕ} (h : .instr pc (.xor x y z) ∈ ws) (hp : perm3 x y z p q r = true) :
    xorIn (bookW ws) z p q r = true :=
  List.any_eq_true.mpr ⟨_, mem_bookW h (by simp [keys]), hp⟩

theorem mulOk_of {x y z a b : ℕ} (h : .instr pc (.mul x y z) ∈ ws)
    (hab : (x = a ∧ y = b) ∨ (x = b ∧ y = a)) : mulOk (bookW ws) z a b = true :=
  List.any_eq_true.mpr ⟨_, mem_bookW h (by simp [keys]), by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩

theorem loadOk_of {d p off : ℕ} (h : .instr pc (.deref p off d .cell) ∈ ws) : loadOk (bookW ws) d p off = true :=
  List.any_eq_true.mpr ⟨_, mem_bookW h (by simp [keys]), by simp⟩

theorem inKOk_of {oc a b : ℕ} (h : .jump oc a b ∈ ws) : inKOk (bookW ws) a b = true :=
  List.any_eq_true.mpr ⟨_, mem_bookW h (by simp [keys]), by simp⟩

theorem sameOk_of_copy {d s : ℕ} (h : .copy d s ∈ ws) : sameOk (bookW ws) d s = true := by
  simp only [sameOk, Bool.or_eq_true]
  exact Or.inr (List.any_eq_true.mpr ⟨_, mem_bookW h (by simp [keys]), by simp⟩)

theorem sameOk_of_eq {a b : ℕ} (h : .eq a b ∈ ws) : sameOk (bookW ws) a b = true := by
  simp only [sameOk, Bool.or_eq_true]
  exact Or.inr (List.any_eq_true.mpr ⟨_, mem_bookW h (by simp [keys]), by simp⟩)

theorem keccakOk_of {m0 m1 m2 m3 tail b8 cap out : ℕ} {iO oO : Bool} {oC : KeccakOutputCells}
    (h : .instr pc (.keccak m0 m1 m2 m3 tail b8 cap out iO oO oC) ∈ ws) :
    keccakOk (bookW ws) (keccakIns m0 m1 m2 m3 tail b8 cap) (keccakOuts out oC.cellCount) iO oO = true := by
  have hh : (keccakOuts out oC.cellCount).head? = some out := by
    obtain ⟨m, hm⟩ : ∃ m, oC.cellCount = m + 1 := by cases oC <;> exact ⟨_, rfl⟩
    rw [hm, keccakOuts, List.range_succ_eq_map]; simp
  unfold keccakOk
  split
  · rename_i he; rw [he] at hh; cases hh
  · rename_i o rest he
    rw [he] at hh
    obtain rfl : o = out := by simpa using hh
    exact List.any_eq_true.mpr ⟨_, mem_bookW h (by simp [keys]), by simp [he]⟩

theorem bounceOk_of {h0 x pc' f : ℕ} (h1 : .instr pc (.deref h0 0 x .cell) ∈ ws)
    (h2 : .instr pc' (.deref h0 0 f .fp) ∈ ws) : bounceOk (bookW ws) x = true :=
  List.any_eq_true.mpr ⟨_, mem_bookW h1 (by simp [keys]), by
    simp only [beq_self_eq_true, Bool.true_and]
    exact List.any_eq_true.mpr ⟨_, mem_bookW h2 (by simp [keys]), by simp⟩⟩

/-- Argument stores `DEREF fp[q]·g^(o + i) ← fp[cs[i]]`, one witness each. -/
theorem storesOk_of {q : ℕ} : ∀ {o : ℕ} {cs : List ℕ},
    (∀ i (hi : i < cs.length), ∃ pc, .instr pc (.deref q (o + i) cs[i] .cell) ∈ ws) →
      storesOk (bookW ws) q o cs = true
  | _, [], _ => rfl
  | o, c :: cs, h => by
    simp only [storesOk, Bool.and_eq_true]
    obtain ⟨pc, hm⟩ := h 0 (by simp)
    refine ⟨loadOk_of (by simpa using hm), storesOk_of fun i hi ↦ ?_⟩
    obtain ⟨pc', hm'⟩ := h (i + 1) (by simpa using hi)
    exact ⟨pc', by simpa [show o + (i + 1) = o + 1 + i by omega] using hm'⟩

end Intro

end

end LeanVM.Guest.Local
