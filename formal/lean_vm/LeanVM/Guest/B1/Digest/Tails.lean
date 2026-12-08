/-
  LeanVM.Guest.B1.Digest.Tails

  A claim slot's tail cells, rebuilt from two hinted bytes each where the claim is hinted
  (`claim_tails`): the check of the atoms that do it, and its soundness, the slot's tail cells
  canonical.
-/

module

public import LeanVM.Guest.B1.Digest.AtomIdx
public import LeanVM.Guest.B1.Digest.Interface
import LeanVM.Guest.B1.Digest.Range
public import LeanVM.Guest.B1.Sig.Bytes
import Mathlib.Data.List.GetD
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.Tower
public import LeanVM.Guest.B1.Fwd.Eval

/-!
# A claim's tail cells

`claim_tails(claim, byte_bits)` (`lean_ethereum.py`), inlined after each claim slot's
`hint_witness`, hints two bytes for each of the claim's 18-byte values, each in the exponent,
range checks them below `256`, reads them off the byte table and stores the low byte plus `256`
times the high one over the value's tail cell (cells `1` and `3` of the slot). In the core IR the
two marks are consecutive values `b`, `b + 1`, and the seventeen values from `b` are the store's
atoms (`tailAtoms`); a slot's two tails are thirty-four values, a slot after another the next
thirty-four (`tailsOk`, `tailsOkK` on the index).

* `byte_sound`: a mark range checked against `g^255` and read off the byte table is a byte's word;
* `tail_sound`: the stored cell is the word of a number below `2^16`;
* `claimTailsAt_of`: such tail cells are canonical (`Sig.ClaimTailsAt`);
* `tailsOk_sound`: every slot a body's check covers holds canonical tail cells.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

open scoped VDec

@[expose] public section

/-- `g^255`, the bound a byte's mark is range checked against. -/
def bound255W : E := word 9223372036854810629 0

/-- The atoms storing the tail cell at `ep · g^off` from the marks `b`, `b + 1` (the low byte's,
the high byte's) and the byte table `bb`. -/
def tailAtoms (bb ep : V) (b off : ℕ) : List Atom :=
  [.const (.n (b + 2)) bound255W, .rangeCheck (.n (b + 1)) (.n (b + 3)) (.n (b + 4)) (.n (b + 5)) (.n (b + 2)),
   .mul (.n (b + 6)) bb (.n (b + 1)), .load (.n (b + 7)) (.n (b + 6)) 0,
   .const (.n (b + 8)) bound255W, .rangeCheck (.n b) (.n (b + 9)) (.n (b + 10)) (.n (b + 11)) (.n (b + 8)),
   .mul (.n (b + 12)) bb (.n b), .load (.n (b + 13)) (.n (b + 12)) 0,
   .const (.n (b + 14)) (word 256 0), .mul (.n (b + 15)) (.n (b + 7)) (.n (b + 14)),
   .add (.n (b + 16)) (.n (b + 13)) (.n (b + 15)), .load (.n (b + 16)) ep off]

/-- The tails of the `m` slots at `ep`, the first slot's marks from `c`: slot `j`'s cell `1` from
the marks `c + 34 j`, its cell `3` from `c + 34 j + 17`. -/
def tailsOk (atoms : List Atom) (bb ep : V) (c m : ℕ) : Bool :=
  (List.range m).all fun j =>
    (tailAtoms bb ep (c + 34 * j) (6 * j + 1) ++ tailAtoms bb ep (c + 34 * j + 17) (6 * j + 3)).all
      fun a => decide (a ∈ atoms)

/-- `tailsOk`, searching the index `T` of `atoms` (`tailsOkK_eq`). -/
noncomputable def tailsOkK (T : Exec.Trie (List Atom)) (atoms : List Atom) (bb ep : V) (c m : ℕ) : Bool :=
  (List.range m).all fun j =>
    (tailAtoms bb ep (c + 34 * j) (6 * j + 1) ++ tailAtoms bb ep (c + 34 * j + 17) (6 * j + 3)).all
      (memK T atoms)

theorem tailsOkK_eq (atoms : List Atom) (bb ep : V) (c m : ℕ) :
    tailsOkK (atomIdx atoms) atoms bb ep c m = tailsOk atoms bb ep c m := by
  simp only [tailsOk, tailsOkK, decide_mem_eq]

theorem bound255W_eq : bound255W = gen ^ 255 := by
  rw [bound255W, word, K.ofBits_zero, ← ofK_eq_ofLimbs, gen_pow_eq_ofK]
  exact congrArg ofK (by decide +kernel)

theorem word_eOfNat' (n : ℕ) : word n 0 = eOfNat n := by
  simp only [word, eOfNat, K.ofBits_zero]
  exact (ofK_eq_ofLimbs _).symm

/-- Two bytes, the low one plus `256` times the high one, are the word of their number. -/
theorem word_bytes {e0 e1 : ℕ} (he0 : e0 < 256) (he1 : e1 < 256) :
    word e0 0 + word e1 0 * word 256 0 = word (2 ^ 8 * e1 + e0) 0 := by
  rw [word_eOfNat', word_eOfNat', word_eOfNat', word_eOfNat', show (256 : ℕ) = 2 ^ 8 from rfl,
    mul_comm, eOfNat_two_pow_mul (by omega), add_comm, eOfNat_add_of_lt (by omega)]

/-- **A byte**: a mark `m` range checked against `g^255` and read off the byte table at `bb` is
the word of a byte. -/
theorem byte_sound {rd : Reader} {σ : Val} (hm : MemOk rd) {bb m y t1 t2 k p d : V}
    (hbb : Sig.ByteBits rd (σ bb)) (hk : σ k = bound255W) (hr : (Atom.rangeCheck m y t1 t2 k).Holds rd σ)
    (hp : (Atom.mul p bb m).Holds rd σ) (hl : (Atom.load d p 0).Holds rd σ) :
    ∃ e < 256, σ d = word e 0 := by
  obtain ⟨e, he, hme⟩ := rc_const hm (c := 255) (by norm_num) (hk.trans bound255W_eq) hr
  have hl' : LoadHolds rd (σ bb * gen ^ e) 0 (σ d) := by
    have hp' : σ p = σ bb * σ m := hp
    have hl0 : LoadHolds rd (σ p) 0 (σ d) := hl
    rwa [hp', hme] at hl0
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at hl'
  exact ⟨e, by omega, loadHolds_unique hl' (hbb e (by omega))⟩

/-- **A tail cell**: the atoms of `tailAtoms` store at `ep · g^off` the word of a number below
`2^16`. -/
theorem tail_sound {rd : Reader} {σ : Val} {atoms : List Atom} (hm : MemOk rd)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) {bb ep : V} {b off : ℕ} (hbb : Sig.ByteBits rd (σ bb))
    (h : ∀ a ∈ tailAtoms bb ep b off, a ∈ atoms) :
    ∃ t < 2 ^ 16, LoadHolds rd (σ ep) off (word t 0) := by
  have H : ∀ a ∈ tailAtoms bb ep b off, a.Holds rd σ := fun a ha => hat a (h a ha)
  simp only [tailAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H
  obtain ⟨c2, r1, m6, l7, c8, r0, m12, l13, c14, m15, a16, s16⟩ := H
  obtain ⟨e1, he1, h7⟩ := byte_sound hm hbb c2 r1 m6 l7
  obtain ⟨e0, he0, h13⟩ := byte_sound hm hbb c8 r0 m12 l13
  have hv : σ (.n (b + 16)) = word (2 ^ 8 * e1 + e0) 0 := by
    have ha : σ (.n (b + 16)) = σ (.n (b + 13)) + σ (.n (b + 15)) := a16
    have hu : σ (.n (b + 15)) = σ (.n (b + 7)) * σ (.n (b + 14)) := m15
    have hc : σ (.n (b + 14)) = word 256 0 := c14
    rw [ha, hu, hc, h7, h13, word_bytes he0 he1]
  exact ⟨2 ^ 8 * e1 + e0, by omega, hv ▸ s16⟩

/-- **A tail cell holding a number below `2^16` is canonical**: its value's canonical tail cell. -/
theorem tail_canon (a : E) {t : ℕ} (ht : t < 2 ^ 16) :
    word t 0 = (Sig.valueCellsOf (Sig.valueOf a (word t 0))).2 := by
  have hn : Sig.cellNat (word t 0) = t := by
    rw [word_eOfNat', Sig.cellNat_eOfNat (by omega)]
  have ha := Sig.cellNat_lt a
  conv_lhs => rw [← Sig.cellOf128_cellVal (word t 0)]
  unfold Sig.valueCellsOf
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Sig.toNat_valueOf, Sig.toNat_cellVal, hn,
    Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ha]
  omega

/-- **A slot whose tail cells hold numbers below `2^16` holds canonical tail cells.** -/
theorem claimTailsAt_of {rd : Reader} {p : E}
    (h1 : ∃ t < 2 ^ 16, LoadHolds rd p 1 (word t 0)) (h3 : ∃ t < 2 ^ 16, LoadHolds rd p 3 (word t 0)) :
    Sig.ClaimTailsAt rd p := by
  intro a b c d _ hb _ hd
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨u, hu, h3⟩ := h3
  rw [← loadHolds_unique h1 hb, ← loadHolds_unique h3 hd]
  exact ⟨tail_canon a ht, tail_canon c hu⟩

/-- **The checked slots hold canonical tail cells**: slot `j < m` at `ep · g^(6j)`. -/
theorem tailsOk_sound {rd : Reader} {σ : Val} {atoms : List Atom} (hm : MemOk rd)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) {bb ep : V} {c m : ℕ} (hbb : Sig.ByteBits rd (σ bb))
    (h : tailsOk atoms bb ep c m = true) : ∀ j < m, Sig.ClaimTailsAt rd (σ ep * gen ^ (6 * j)) := by
  intro j hj
  have hj' := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [List.all_eq_true, List.mem_append, decide_eq_true_eq] at hj'
  obtain ⟨t, ht, h1⟩ := tail_sound hm hat hbb fun a ha => hj' a (.inl ha)
  obtain ⟨u, hu, h3⟩ := tail_sound hm hat hbb fun a ha => hj' a (.inr ha)
  exact claimTailsAt_of ⟨t, ht, (loadHolds_mul_gen_pow _ _ _ _ _).mpr h1⟩
    ⟨u, hu, (loadHolds_mul_gen_pow _ _ _ _ _).mpr h3⟩

/-- **Two runs of slots, one after the other**: the first's `n1` slots, then `n2` from
`entries · g^(6 n1)`. -/
theorem claimTailsOut_append {rd : Reader} {entries bb : E} {n1 n2 : ℕ}
    (h1 : ClaimTailsOut rd entries bb n1) (h2 : ClaimTailsOut rd (entries * gen ^ (6 * n1)) bb n2) :
    ClaimTailsOut rd entries bb (n1 + n2) := by
  intro hbb j hj
  by_cases hj1 : j < n1
  · exact h1 hbb j hj1
  · have := h2 hbb (j - n1) (by omega)
    rwa [mul_assoc, ← pow_add, show 6 * n1 + 6 * (j - n1) = 6 * j by omega] at this

/-! ## Completeness: a tail's atoms, evaluated (`Fwd.Good`) on canonical cells -/

/-- A word read at `g^e`, `e < 256`, of a memory holding the first `256` addresses. -/
theorem load_gpow_of {rd : Reader} (hmem : Sig.MemOK rd 256) {e : ℕ} (he : e < 256) {v : E}
    (hv : v = Fwd.rdAt rd (gen ^ e) 0) : LoadHolds rd (gen ^ e) 0 v := by
  refine Fwd.load_of_rdAt hv (by rw [gen_pow_eq_ofK]; exact ofK_isInK _) ?_
  have := hmem e he
  simpa [gen_pow_eq_ofK, Parameters.addressOfIndex] using this

/-- A product of earlier values, evaluated, holds. -/
theorem mul_holds_of {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d x y : V}
    (h : x.idx < d.idx ∧ y.idx < d.idx) (g : Fwd.Good rd S w σ (.mul d x y)) : (Atom.mul d x y).Holds rd σ := by
  simp only [Fwd.Good] at g
  rw [ite_pos' h] at g
  exact g

/-- **A byte, evaluated**: a mark `g^e`, `e < 256`, range checked against `g^255` and read off the
byte table, every atom holding; the byte read is `e`'s word. -/
theorem byte_holds {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {bb m y t1 t2 k p d : V}
    {e : ℕ} (he : e < 256) (hbb : Sig.ByteBits rd (σ bb)) (hmem : Sig.MemOK rd 256)
    (hm : σ m = gen ^ e) (hky : k.idx < y.idx) (hp : bb.idx < p.idx ∧ m.idx < p.idx)
    (hdS : Atom.load d p 0 ∉ S) (gk : Fwd.Good rd S w σ (.const k bound255W))
    (gr : Fwd.Good rd S w σ (.rangeCheck m y t1 t2 k)) (gp : Fwd.Good rd S w σ (.mul p bb m))
    (gl : Fwd.Good rd S w σ (.load d p 0)) :
    (Atom.rangeCheck m y t1 t2 k).Holds rd σ ∧ (Atom.load d p 0).Holds rd σ ∧ σ d = word e 0 := by
  have hk : σ k = gen ^ 255 := by rw [← bound255W_eq]; exact gk
  obtain ⟨ht1, ht2, hy⟩ := gr
  rw [ite_pos' hky, hk, hm] at hy
  have hy' : σ y = gen ^ (255 - e) := by
    rw [hy, show (255 : ℕ) = (255 - e) + e by omega, pow_add,
      mul_inv_cancel_right₀ (gen_pow_ne_zero e), show 255 - e + e - e = 255 - e by omega]
  have hp' : σ p = σ bb * gen ^ e := by
    have : σ p = σ bb * σ m := mul_holds_of hp gp
    rw [this, hm]
  have hl : σ d = Fwd.rdAt rd (σ p) 0 := by
    rcases gl with h | h
    · exact absurd h hdS
    · exact h
  have hbe : LoadHolds rd (σ p) 0 (word e 0) := by
    rw [hp', loadHolds_mul_gen_pow, Nat.add_zero]; exact hbb e he
  have hd : σ d = word e 0 := by rw [hl, Fwd.rdAt, hbe.2]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, show LoadHolds rd (σ p) 0 (σ d) by rw [hd]; exact hbe, hd⟩
  · rw [hm]; exact load_gpow_of hmem he (by rw [← hm]; exact ht1)
  · rw [hk, hm, hy', ← pow_add, show e + (255 - e) = 255 by omega]
  · rw [hy']; exact load_gpow_of hmem (by omega) (by rw [← hy']; exact ht2)

/-- **A tail cell, evaluated**: on a canonical tail cell `word n 0` at `ep · g^off`, `n < 2^16`, its
marks the powers of `g` at its low and high bytes, every atom of `tailAtoms` holds. -/
theorem tailAtoms_holds {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {bb ep : V} {b off n : ℕ}
    (hbbi : bb.idx < b) (hg : ∀ a ∈ tailAtoms bb ep b off, Fwd.Good rd S w σ a)
    (h7 : Atom.load (.n (b + 7)) (.n (b + 6)) 0 ∉ S) (h13 : Atom.load (.n (b + 13)) (.n (b + 12)) 0 ∉ S)
    (hbb : Sig.ByteBits rd (σ bb)) (hmem : Sig.MemOK rd 256) (hn : n < 2 ^ 16)
    (hlo : σ (.n b) = gen ^ (n % 256)) (hhi : σ (.n (b + 1)) = gen ^ (n / 256))
    (hc : LoadHolds rd (σ ep) off (word n 0)) :
    ∀ a ∈ tailAtoms bb ep b off, a.Holds rd σ := by
  have G := hg
  simp only [tailAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at G
  obtain ⟨g2, r1, m6, l7, g8, r0, m12, l13, g14, m15, a16, -⟩ := G
  obtain ⟨hr1, hl7, v7⟩ := byte_holds (Nat.div_lt_of_lt_mul (by omega)) hbb hmem hhi (by simp)
    (by simp; omega) h7 g2 r1 m6 l7
  obtain ⟨hr0, hl13, v13⟩ := byte_holds (Nat.mod_lt _ (by norm_num)) hbb hmem hlo (by simp)
    (by simp; omega) h13 g8 r0 m12 l13
  have v16 : σ (.n (b + 16)) = word n 0 := by
    have ha : σ (.n (b + 16)) = σ (.n (b + 13)) + σ (.n (b + 15)) := a16
    have hu : σ (.n (b + 15)) = σ (.n (b + 7)) * σ (.n (b + 14)) := mul_holds_of (by simp) m15
    have hc14 : σ (.n (b + 14)) = word 256 0 := g14
    rw [ha, hu, hc14, v7, v13, word_bytes (Nat.mod_lt _ (by norm_num)) (Nat.div_lt_of_lt_mul (by omega)),
      show 2 ^ 8 * (n / 256) + n % 256 = n by omega]
  intro a ha
  simp only [tailAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2
  · exact hr1
  · exact mul_holds_of (by simp; omega) m6
  · exact hl7
  · exact g8
  · exact hr0
  · exact mul_holds_of (by simp; omega) m12
  · exact hl13
  · exact g14
  · exact mul_holds_of (by simp) m15
  · exact a16
  · show LoadHolds rd (σ ep) off (σ (.n (b + 16)))
    rw [v16]; exact hc

/-! ## Completeness: the slots of a body -/

/-- The hint of a tail's two marks, from `.n b`. -/
def tailHint (b : ℕ) : Atom := .hint (.witness "claim_tail" (.stack [.n b, .n (b + 1)]))

/-- The atoms of the tails of `m` slots at `ep`, the first's marks from `c` (`tailsOk`), with their
hints. -/
def tailsAll (bb ep : V) (c m : ℕ) : List Atom :=
  (List.range m).flatMap fun j => tailHint (c + 34 * j) :: tailHint (c + 34 * j + 17) ::
    (tailAtoms bb ep (c + 34 * j) (6 * j + 1) ++ tailAtoms bb ep (c + 34 * j + 17) (6 * j + 3))

/-- The stores of those tails: each tail cell's, over the cell hinted with the slot. -/
def tailStores (ep : V) (c m : ℕ) : List Atom :=
  (List.range m).flatMap fun j =>
    [.load (.n (c + 34 * j + 16)) ep (6 * j + 1), .load (.n (c + 34 * j + 33)) ep (6 * j + 3)]

theorem tailStores_sub {bb ep : V} {c m : ℕ} {a : Atom} (h : a ∈ tailStores ep c m) :
    a ∈ tailsAll bb ep c m := by
  simp only [tailStores, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at h
  obtain ⟨j, hj, rfl | rfl⟩ := h
  · simp only [tailsAll, List.mem_flatMap, List.mem_range]
    exact ⟨j, hj, by simp [tailAtoms]⟩
  · simp only [tailsAll, List.mem_flatMap, List.mem_range]
    exact ⟨j, hj, by simp [tailAtoms]⟩

theorem mem_tailStores {ep : V} {c m : ℕ} {a : Atom} (h : a ∈ tailStores ep c m) :
    ∃ d o, a = .load (.n d) ep o ∧ c ≤ d ∧ d < c + 34 * m := by
  simp only [tailStores, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at h
  obtain ⟨j, hj, rfl | rfl⟩ := h
  · exact ⟨_, _, rfl, by omega, by omega⟩
  · exact ⟨_, _, rfl, by omega, by omega⟩

/-- The `m` slots' tail cells are words of numbers below `2^16`, as `claim_tails` stores them. -/
def TailWords (cells : List E) (m : ℕ) : Prop :=
  ∀ j < m, ∀ v < 2, ∃ n < 2 ^ 16, cells.getD (6 * j + 2 * v + 1) 0 = word n 0

/-- The marks the honest prover hints for the tails of the slots `cells`, the first's from `c`: at
`c + 34 j + 17 v` and the next value, the powers of `g` at the low and high bytes of slot `j`'s
cell `2 v + 1`. -/
noncomputable def tailOrc (cells : List E) (c i : ℕ) : E :=
  let j := (i - c) / 34
  let r := (i - c) % 34
  let t := fun v => Sig.cellNat (cells.getD (6 * j + 2 * v + 1) 0)
  if r = 0 then gen ^ (t 0 % 256) else if r = 1 then gen ^ (t 0 / 256)
  else if r = 17 then gen ^ (t 1 % 256) else if r = 18 then gen ^ (t 1 / 256) else 0

theorem cellNat_word {n : ℕ} (hn : n < 2 ^ 16) : Sig.cellNat (word n 0) = n := by
  rw [word_eOfNat', Sig.cellNat_eOfNat (by omega)]

/-- A body whose stores are the tail cells' (or through pointers below `c`) stores nothing through
a value from `c`. -/
theorem tailStores_notS {S : List Atom} {ep : V} {c m : ℕ} (hep : ep.idx < c)
    (hS : ∀ a ∈ S, a ∈ tailStores ep c m) : ∀ d (p : V) o, c ≤ p.idx → Atom.load d p o ∉ S :=
  fun d p o hp h => by
    obtain ⟨_, _, he, -⟩ := mem_tailStores (hS _ h)
    simp only [Atom.load.injEq] at he
    rw [he.2.1] at hp; omega

theorem mem_tailsAll {bb ep : V} {c m j : ℕ} (hj : j < m) {a : Atom}
    (h : a = tailHint (c + 34 * j) ∨ a = tailHint (c + 34 * j + 17) ∨
      a ∈ tailAtoms bb ep (c + 34 * j) (6 * j + 1) ∨ a ∈ tailAtoms bb ep (c + 34 * j + 17) (6 * j + 3)) :
    a ∈ tailsAll bb ep c m := by
  simp only [tailsAll, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_append]
  exact ⟨j, hj, h⟩

/-- **The tails of a body's slots, evaluated** (`Fwd.Good`): with the honest marks (`tailOrc`), on
slots at `ep` whose tail cells are words below `2^16`, every atom of `tailsAll` holds, when the
body stores nothing through the marks' products (`tailStores_notS`). -/
theorem tailsAll_holds {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {bb ep : V} {c m : ℕ}
    {cells : List E} (hbbi : bb.idx < c)
    (hg : ∀ a ∈ tailsAll bb ep c m, Fwd.Good rd S w σ a)
    (hnS : ∀ d (p : V) o, c ≤ p.idx → Atom.load d p o ∉ S)
    (hw : ∀ i, c ≤ i → w i = tailOrc cells c i) (hbb : Sig.ByteBits rd (σ bb))
    (hmem : Sig.MemOK rd 256) (hr : ReadsAt rd (σ ep) cells) (hl : 6 * m ≤ cells.length)
    (hcan : TailWords cells m) : ∀ a ∈ tailsAll bb ep c m, a.Holds rd σ := by
  intro a ha
  simp only [tailsAll, List.mem_flatMap, List.mem_range] at ha
  obtain ⟨j, hj, ha⟩ := ha
  have one : ∀ v < 2, ∀ b off, b = c + 34 * j + 17 * v → off = 6 * j + 2 * v + 1 →
      tailHint b ∈ tailsAll bb ep c m → (∀ a ∈ tailAtoms bb ep b off, a ∈ tailsAll bb ep c m) →
      ∀ a ∈ tailAtoms bb ep b off, a.Holds rd σ := by
    intro v hv b off hb hoff hhint hmem'
    obtain ⟨n, hn, hcell⟩ := hcan j hj v hv
    have hgb := hg _ hhint
    simp only [tailHint, Fwd.Good, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hgb
    obtain ⟨hb0, hb1⟩ := hgb
    have ht : Sig.cellNat (cells.getD (6 * j + 2 * v + 1) 0) = n := by rw [hcell, cellNat_word hn]
    refine tailAtoms_holds (by omega) (fun a ha => hg a (hmem' a ha)) (hnS _ _ _ (by simp; omega))
      (hnS _ _ _ (by simp; omega)) hbb hmem hn ?_ ?_ ?_
    · rw [hb0, hw _ (by omega)]
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · have h1 : (b - c) / 34 = j := by omega
        have h2 : (b - c) % 34 = 0 := by omega
        simp (config := {decide := true}) only [tailOrc, h1, h2, ite_true, ite_false, ht]
      · have h1 : (b - c) / 34 = j := by omega
        have h2 : (b - c) % 34 = 17 := by omega
        simp (config := {decide := true}) only [tailOrc, h1, h2, ite_true, ite_false, ht]
    · rw [hb1, hw _ (by omega)]
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · have h1 : (b + 1 - c) / 34 = j := by omega
        have h2 : (b + 1 - c) % 34 = 1 := by omega
        simp (config := {decide := true}) only [tailOrc, h1, h2, ite_true, ite_false, ht]
      · have h1 : (b + 1 - c) / 34 = j := by omega
        have h2 : (b + 1 - c) % 34 = 18 := by omega
        simp (config := {decide := true}) only [tailOrc, h1, h2, ite_true, ite_false, ht]
    · have := hr (6 * j + 2 * v + 1) (by omega)
      rw [← List.getD_eq_getElem _ 0 (by omega), hcell] at this
      rwa [hoff]
  simp only [List.mem_cons, List.mem_append] at ha
  rcases ha with rfl | rfl | ha | ha
  · trivial
  · trivial
  · exact one 0 (by omega) _ _ (by omega) (by omega) (mem_tailsAll hj (.inl rfl))
      (fun a h => mem_tailsAll hj (.inr (.inr (.inl h)))) a ha
  · exact one 1 (by omega) _ _ (by omega) (by omega) (mem_tailsAll hj (.inr (.inl rfl)))
      (fun a h => mem_tailsAll hj (.inr (.inr (.inr h)))) a ha

/-! ## The marks and the loads of an evaluated body -/

theorem tailOrc_lo (cells : List E) (c j v : ℕ) (hv : v < 2) :
    tailOrc cells c (c + 34 * j + 17 * v) = gen ^ (Sig.cellNat (cells.getD (6 * j + 2 * v + 1) 0) % 256) := by
  have h1 : (c + 34 * j + 17 * v - c) / 34 = j := by omega
  have h2 : (c + 34 * j + 17 * v - c) % 34 = 17 * v := by omega
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
    simp (config := {decide := true}) only [tailOrc, h1, h2, ite_true, ite_false]

theorem tailOrc_hi (cells : List E) (c j v : ℕ) (hv : v < 2) :
    tailOrc cells c (c + 34 * j + 17 * v + 1) = gen ^ (Sig.cellNat (cells.getD (6 * j + 2 * v + 1) 0) / 256) := by
  have h1 : (c + 34 * j + 17 * v + 1 - c) / 34 = j := by omega
  have h2 : (c + 34 * j + 17 * v + 1 - c) % 34 = 17 * v + 1 := by omega
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
    simp (config := {decide := true}) only [tailOrc, h1, h2, ite_true, ite_false]

/-- **The marks of an evaluated body** (`Fwd.Good`, the honest oracle `tailOrc`): slot `j`'s value `v`'s two marks
are the powers of `g` at its tail cell's low and high bytes. -/
theorem tailsAll_marks {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {bb ep : V} {c m : ℕ}
    {cells : List E} (hg : ∀ a ∈ tailsAll bb ep c m, Fwd.Good rd S w σ a)
    (hw : ∀ i, c ≤ i → w i = tailOrc cells c i) :
    ∀ j < m, ∀ v < 2,
      σ (.n (c + 34 * j + 17 * v)) = gen ^ (Sig.cellNat (cells.getD (6 * j + 2 * v + 1) 0) % 256) ∧
      σ (.n (c + 34 * j + 17 * v + 1)) = gen ^ (Sig.cellNat (cells.getD (6 * j + 2 * v + 1) 0) / 256) := by
  intro j hj v hv
  have hh : tailHint (c + 34 * j + 17 * v) ∈ tailsAll bb ep c m := by
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · exact mem_tailsAll hj (.inl rfl)
    · exact mem_tailsAll hj (.inr (.inl rfl))
  have hgb := hg _ hh
  simp only [tailHint, Fwd.Good, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hgb
  obtain ⟨hb0, hb1⟩ := hgb
  exact ⟨by rw [hb0, hw _ (by omega), tailOrc_lo _ _ _ _ hv],
    by rw [hb1, hw _ (by omega), tailOrc_hi _ _ _ _ hv]⟩

theorem mem_tailAtoms_load {bb ep : V} {b off : ℕ} {d p : V} {o : ℕ} (h : Atom.load d p o ∈ tailAtoms bb ep b off) :
    (p = ep ∧ o = off) ∨ (o = 0 ∧ (p = .n (b + 6) ∨ p = .n (b + 12))) := by
  simp only [tailAtoms, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Atom.load.injEq] at h
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact .inr ⟨rfl, .inl rfl⟩
  · exact .inr ⟨rfl, .inr rfl⟩
  · exact .inl ⟨rfl, rfl⟩

/-- **The loads of a body's tails**: a tail cell's store through `ep` below `6m`, or a byte table read at `bb · g^e`,
`e < 256`, when the atoms hold and the marks are bytes in the exponent. -/
theorem tailsAll_load {rd : Reader} {σ : Val} {bb ep : V} {c m : ℕ}
    (hat : ∀ a ∈ tailsAll bb ep c m, a.Holds rd σ)
    (hmk : ∀ j < m, ∀ v < 2, (∃ e < 256, σ (.n (c + 34 * j + 17 * v)) = gen ^ e) ∧
      ∃ e < 256, σ (.n (c + 34 * j + 17 * v + 1)) = gen ^ e)
    {d p : V} {o : ℕ} (h : Atom.load d p o ∈ tailsAll bb ep c m) :
    (p = ep ∧ o < 6 * m) ∨ (o = 0 ∧ ∃ e < 256, σ p = σ bb * gen ^ e) := by
  simp only [tailsAll, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_append, tailHint,
    reduceCtorEq, false_or] at h
  obtain ⟨j, hj, h⟩ := h
  have one : ∀ v < 2, Atom.load d p o ∈ tailAtoms bb ep (c + 34 * j + 17 * v) (6 * j + 2 * v + 1) →
      (p = ep ∧ o < 6 * m) ∨ (o = 0 ∧ ∃ e < 256, σ p = σ bb * gen ^ e) := by
    intro v hv hl
    have hmem : ∀ a ∈ tailAtoms bb ep (c + 34 * j + 17 * v) (6 * j + 2 * v + 1), a.Holds rd σ := fun a ha =>
      hat a (mem_tailsAll hj (by
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
        · exact .inr (.inr (.inl ha))
        · exact .inr (.inr (.inr ha))))
    obtain ⟨⟨e0, he0, h0⟩, ⟨e1, he1, h1⟩⟩ := hmk j hj v hv
    rcases mem_tailAtoms_load hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact .inl ⟨rfl, by omega⟩
    · refine .inr ⟨rfl, e1, he1, ?_⟩
      have : σ (.n (c + 34 * j + 17 * v + 6)) = σ bb * σ (.n (c + 34 * j + 17 * v + 1)) :=
        hmem (.mul (.n (c + 34 * j + 17 * v + 6)) bb (.n (c + 34 * j + 17 * v + 1))) (by simp [tailAtoms])
      rw [this, h1]
    · refine .inr ⟨rfl, e0, he0, ?_⟩
      have : σ (.n (c + 34 * j + 17 * v + 12)) = σ bb * σ (.n (c + 34 * j + 17 * v)) :=
        hmem (.mul (.n (c + 34 * j + 17 * v + 12)) bb (.n (c + 34 * j + 17 * v))) (by simp [tailAtoms])
      rw [this, h0]
  rcases h with h | h
  · exact one 0 (by norm_num) h
  · exact one 1 (by norm_num) (by simpa [Nat.add_assoc] using h)

end
end LeanVM.Guest.B1.Digest
