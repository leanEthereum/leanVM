/-
  LeanVM.Guest.B1.Bits.QueryWindows

  B1 for `decode_query_windows`: tiled sums of digits, the atoms of its template, and a squeezed
  word's bits as query positions and their windows.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.LitRef
import LeanVM.Guest.Data.ValNames.decode_query_windows__L
import LeanVM.Guest.Value.FieldBits
public import LeanVM.Guest.B1.Bits.QueryWindowsT
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.Bits
import LeanVM.Parameters.Generator
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Tiled sums, and the template's blocks

* `tS s v n = Σ_{t<n} 2^(s t)·v t`, the digits `v t < 2^(s (t+1) - s t)` on the tiles `[s t, s (t+1))`
  of a monotone `s`: `tS_lt` (below `2^(s n)`), `tS_mod` (a prefix is the sum modulo its tile's
  start), `tS_get` (each digit read back), `eOfNat192_tS` (the sum of the digits' words, shifted).
* `qwAH rd σ ss`: every atom of the block holds. Every block of `qwBody` is atoms only
  (`qwBody_atoms`), so its relation is that (`holdsList_atoms`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Tiled sums -/

/-- `Σ_{t<n} 2^(s t)·v t`. -/
def tS (s v : ℕ → ℕ) (n : ℕ) : ℕ := ∑ t ∈ Finset.range n, 2 ^ s t * v t

/-- The digits fit their tiles, of a monotone `s`, up to `m`. -/
def Tiled (s v : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ t < m, s t ≤ s (t + 1) ∧ v t < 2 ^ (s (t + 1) - s t)

theorem tS_succ (s v : ℕ → ℕ) (n : ℕ) : tS s v (n + 1) = tS s v n + 2 ^ s n * v n := by
  rw [tS, Finset.sum_range_succ]; rfl

theorem tS_lt {s v : ℕ → ℕ} {m : ℕ} (h : Tiled s v m) : ∀ n ≤ m, tS s v n < 2 ^ s n
  | 0, _ => by simp [tS]
  | n + 1, hn => by
    obtain ⟨hs, hv⟩ := h n (by omega)
    have ih := tS_lt h n (by omega)
    rw [tS_succ]
    have hp : 2 ^ s (n + 1) = 2 ^ s n * 2 ^ (s (n + 1) - s n) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hs]
    rw [hp]
    calc tS s v n + 2 ^ s n * v n < 2 ^ s n + 2 ^ s n * v n := by omega
      _ = 2 ^ s n * (v n + 1) := by ring
      _ ≤ 2 ^ s n * 2 ^ (s (n + 1) - s n) := Nat.mul_le_mul_left _ hv

theorem tS_mod {s v : ℕ → ℕ} {m : ℕ} (h : Tiled s v m) {n : ℕ} (hn : n ≤ m) :
    ∀ k, n + k ≤ m → tS s v (n + k) % 2 ^ s n = tS s v n
  | 0, _ => by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (tS_lt h n hn)
  | k + 1, hk => by
    have ih := tS_mod h hn k (by omega)
    rw [← Nat.add_assoc, tS_succ]
    have hle : s n ≤ s (n + k) := by
      clear ih
      induction k with
      | zero => rfl
      | succ k ihk => exact le_trans (ihk (by omega)) ((h (n + k) (by omega)).1)
    have hd : 2 ^ s n ∣ 2 ^ s (n + k) := Nat.pow_dvd_pow 2 hle
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.mul_assoc, Nat.add_mul_mod_self_left, ih]

theorem tS_get {s v : ℕ → ℕ} {m : ℕ} (h : Tiled s v m) {i : ℕ} (hi : i < m) :
    tS s v m / 2 ^ s i % 2 ^ (s (i + 1) - s i) = v i := by
  obtain ⟨hs, hv⟩ := h i hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add, Nat.add_sub_cancel' hs]
  have := tS_mod h (n := i + 1) (by omega) (m - (i + 1)) (by omega)
  rw [show i + 1 + (m - (i + 1)) = m by omega] at this
  rw [this, tS_succ, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (tS_lt h i (by omega)), Nat.zero_add]

/-- Two words of disjoint bits add as their integers: `a < 2^s`. -/
theorem eOfNat192_add_shift {a s b : ℕ} (ha : a < 2 ^ s) :
    eOfNat192 a + eOfNat192 (2 ^ s * b) = eOfNat192 (a + 2 ^ s * b) := by
  rw [← eOfNat192_xor, Nat.xor_comm, two_pow_mul_xor ha, Nat.add_comm]

theorem eOfNat192_tS {s v : ℕ → ℕ} {m : ℕ} (h : Tiled s v m) : ∀ n ≤ m,
    ∑ t ∈ Finset.range n, eOfNat192 (2 ^ s t * v t) = eOfNat192 (tS s v n)
  | 0, _ => by simp [tS, eOfNat192_zero]
  | n + 1, hn => by
    rw [Finset.sum_range_succ, eOfNat192_tS h n (by omega), eOfNat192_add_shift
      (tS_lt h n (by omega)), tS_succ]

/-! ## Values of optional sums -/

/-- The value of a running sum, `0` while the compiler folds it. -/
def qwOpt (σ : Val) : Option V → E
  | none => 0
  | some v => σ v

/-! ## Atom blocks -/

/-- Every atom of the block holds. -/
def qwAH (rd : Reader) (σ : Val) (ss : List Stmt) : Prop := ∀ a, Stmt.atom a ∈ ss → a.Holds rd σ

theorem qwAH_append {rd : Reader} {σ : Val} {xs ys : List Stmt} :
    qwAH rd σ (xs ++ ys) ↔ qwAH rd σ xs ∧ qwAH rd σ ys := by
  simp only [qwAH, List.mem_append]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun h a ha ↦ ha.elim (h.1 a) (h.2 a)⟩

theorem qwAH_cons {rd : Reader} {σ : Val} {a : Atom} {ss : List Stmt} :
    qwAH rd σ (.atom a :: ss) ↔ a.Holds rd σ ∧ qwAH rd σ ss := by
  simp only [qwAH, List.mem_cons, Stmt.atom.injEq]
  exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun b hb ↦ h b (Or.inr hb)⟩,
    fun h b hb ↦ hb.elim (fun e ↦ e ▸ h.1) (h.2 b)⟩

theorem qwAH_nil {rd : Reader} {σ : Val} : qwAH rd σ [] ↔ True := by simp [qwAH]

/-- A statement is an atom. -/
def isAtomB : Stmt → Bool
  | .atom _ => true
  | _ => false

theorem allAtoms_of_all {ss : List Stmt} (h : ss.all isAtomB = true) : AllAtoms ss := fun s hs ↦ by
  have := List.all_eq_true.mp h s hs
  cases s with
  | atom a => exact ⟨a, rfl⟩
  | _ => simp [isAtomB] at this

theorem qwScale_atoms (x : V) (c k : ℕ) : (qwScale x c k).1.all isAtomB = true := by
  unfold qwScale; split <;> simp [isAtomB]

theorem qwAcc_atoms (acc : Option V) (t : V) (k : ℕ) : (qwAcc acc t k).1.all isAtomB = true := by
  cases acc <;> simp [qwAcc, isAtomB]

theorem qwRead_atoms (c : V) (start w k : ℕ) : (qwRead c start w k).1.all isAtomB = true := by
  simp [qwRead, isAtomB]

theorem qwSquares_atoms (x : V) : ∀ a k, (qwSquares x a k).1.all isAtomB = true
  | 0, _ => rfl
  | a + 1, k => by
    simp only [qwSquares, List.all_cons, isAtomB, Bool.true_and]
    exact qwSquares_atoms _ a _

theorem qwSplit_atoms (c : V) (start a w k : ℕ) : (qwSplit c start a w k).1.all isAtomB = true := by
  simp only [qwSplit, List.all_append, qwSquares_atoms, List.all_cons, List.all_nil, isAtomB,
    Bool.and_true]

theorem qwWindow_atoms (d cd base cut at0 : ℕ) (w0 : Option ℕ) (i k : ℕ) (lo hi : Option V) :
    (qwWindow d cd base cut at0 w0 i k lo hi).1.all isAtomB = true := by
  simp only [qwWindow]
  split_ifs <;> simp only [List.all_append, qwRead_atoms, qwScale_atoms, qwAcc_atoms,
    qwSplit_atoms, Bool.and_true]

theorem qwWindows_atoms (d cd base cut at0 : ℕ) (w0 : Option ℕ) : ∀ i n k lo hi,
    (qwWindows d cd base cut at0 w0 i n k lo hi).1.all isAtomB = true
  | _, 0, _, _, _ => rfl
  | i, n + 1, k, lo, hi => by
    simp only [qwWindows, List.all_append, qwWindow_atoms, qwWindows_atoms, Bool.and_true]

theorem qwPr_atoms (j base cut d k : ℕ) (lo hi : V) (recon : Option V) :
    (qwPr j base cut d k lo hi recon).1.all isAtomB = true := by
  unfold qwPr; split
  · simp [isAtomB]
  · split <;> simp [isAtomB]

theorem qwPtr_atoms (j k : ℕ) (run : List V) : (qwPtr j k run).1.all isAtomB = true := by
  simp [qwPtr, isAtomB]

theorem qwPos_atoms (d cd : ℕ) (w0 : Option ℕ) (j k : ℕ) (recon : Option V) :
    (qwPos d cd w0 j k recon).1.all isAtomB = true := by
  simp only [qwPos, qwPosPr, List.all_append, qwWindows_atoms, qwPr_atoms, qwPtr_atoms, Bool.and_true]

theorem qwPositions_atoms (d cd : ℕ) (w0 : Option ℕ) : ∀ j n k recon,
    (qwPositions d cd w0 j n k recon).1.all isAtomB = true
  | _, 0, _, _ => rfl
  | j, n + 1, k, recon => by
    simp only [qwPositions, List.all_append, qwPos_atoms, qwPositions_atoms, Bool.and_true]

theorem qwRest_atoms (d : ℕ) : ∀ i n k recon, (qwRest d i n k recon).1.all isAtomB = true
  | _, 0, _, _ => rfl
  | i, n + 1, k, recon => by
    simp only [qwRest, List.all_append, qwRead_atoms, qwScale_atoms, qwAcc_atoms, qwRest_atoms,
      Bool.and_true]

/-! ## The blocks' values -/

theorem cbWord_zero' : cbWord 0 = 1 := by rw [cbWord]; exact word_one

theorem cbWord_eq' (i : ℕ) : cbWord i = coordBasis i := by
  simp only [cbWord, word, K.ofBits_mod]; rfl

theorem qwScale_val {rd : Reader} {σ : Val} {x : V} {c k : ℕ} (h : qwAH rd σ (qwScale x c k).1) :
    σ (qwScale x c k).2.2 = σ x * cbWord c := by
  by_cases hc : c = 0
  · simp only [qwScale, hc, ↓reduceIte, cbWord_zero', mul_one]
  · simp only [qwScale, hc, ↓reduceIte, qwAH_cons, qwAH_nil, Atom.Holds] at h ⊢
    rw [h.2.1, h.1]

theorem qwAcc_val {rd : Reader} {σ : Val} {acc : Option V} {t : V} {k : ℕ}
    (h : qwAH rd σ (qwAcc acc t k).1) : qwOpt σ (qwAcc acc t k).2.2 = qwOpt σ acc + σ t := by
  cases acc with
  | none => simp [qwAcc, qwOpt]
  | some a =>
    simp only [qwAcc, qwAH_cons, qwAH_nil, Atom.Holds] at h
    simp [qwAcc, qwOpt, h.1]

theorem qwSquares_val {rd : Reader} {σ : Val} : ∀ {x : V} {a k : ℕ},
    qwAH rd σ (qwSquares x a k).1 → σ (qwSquares x a k).2 = σ x ^ (2 ^ a)
  | _, 0, _, _ => by simp [qwSquares]
  | x, a + 1, k, h => by
    simp only [qwSquares, qwAH_cons, Atom.Holds] at h ⊢
    rw [qwSquares_val h.2, h.1, pow_succ, pow_mul, sq, mul_pow]

end
end LeanVM.Guest.B1

/-!
# `decode_query_windows` (`guests/lean_ethereum.py`)

`decode_query_windows(word, queries, tabs, d, cd)` (template `qwBody d cd`) hints the squeezed
word's bits in windows, each `g^n` range checked below `2^w` and read back through `tabs`, and
asserts that the positions' windows and the 7-bit windows above them rebuild the word. On a memory
of at most `2^32` words, with `tabs[g^n] = n` (`WinTabs`, the table `open_stacked` takes), its
meaning (`MeaningDecodeQueryWindows`): position `j` is the word's `d` bits from `j·d` (one chunk
of `sampleQueriesAux`), stored in query `j`'s record at `queries[j]`, and its windows (`qwWin`:
the path six bits at a time from the bottom, then the cap leaf's index) are `g^`(their bits) in
the frame run `p` from `j·qwN`, the pointer `p·g^(j·qwN)` stored at `queries[qWins + j]`.

The proof: each window's cell is `g^n` with `n` below its bound (`qw_rc`, the range check on a
memory of at most `2^32` words) and its pattern `n` (`qwRead_sound`, `qwSplit_sound`); a
position's runs are the windows' tiled sum split at the limb boundary (`qwSums`), its store and
reconstruction term the sum and its shift (`qwPr_sound`); the reconstruction is the tiled sum of
the positions and the rest windows (`tS`), so each digit is the word's (`tS_get`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The meaning -/

/-- Position `j` of depth `d` of a word: its bits `j·d ..< (j + 1)·d`. -/
def qwPosOf (d : ℕ) (w : E) (j : ℕ) : ℕ := (eToNat w >>> (j * d)) % 2 ^ d

/-- **`decode_query_windows(word, queries, tabs, d, cd)`**: for each position `j < 192 / d`,
`queries[j]` is position `j` of the word and `queries[qWins + j]` names a frame run holding the
position's windows `g^(qwVal)`. -/
def MeaningDecodeQueryWindows (d cd : ℕ) (rd : K → Option E) : List E → List E → Prop
  | [w, queries, _], rets => rets = [] ∧ ∀ j < 192 / d,
      LoadHolds rd queries j (eOfNat (qwPosOf d w j)) ∧
      ∃ p : E, LoadHolds rd queries (qWins + j) p ∧
        FrameRun rd p (qwN d cd) fun i ↦ gen ^ qwVal d cd (qwPosOf d w j) i
  | _, _ => False

/-- `P`'s relation at `decode_query_windows__L{d}_L{cd}` establishes its meaning, on a memory
image of at most `2^32` words holding the window table at `tabs`. -/
def decode_query_windows_SpecP (P : Program) (name : FnId) (d cd : ℕ) : Prop :=
  ∀ {κ : ℕ}, κ ≤ 32 → ∀ (L : MemoryImage κ) (rd : Reader), rd = L.read → ∀ (args rets : List E),
    WinTabs L.read (args.getD 2 0) → P.Rel rd name args rets → MeaningDecodeQueryWindows d cd L.read args rets

/-- Every deployed specialization. -/
def decode_query_windows_all_SpecP (P : Program) : Prop :=
  ∀ p ∈ queryWindowsShapes, decode_query_windows_SpecP P p.1 p.2.1 p.2.2

/-! ## The shapes -/

/-- Window `i`'s start, `d` past the last. -/
def qwOff (d cd i : ℕ) : ℕ := if i < qwN d cd then (qwWin d cd i).1 else d

/-- The tiles of the reconstruction: the positions, then the rest windows, `192` past them. -/
def qwTop (d t : ℕ) : ℕ := if t < 192 / d then t * d else min 192 (192 / d * d + 7 * (t - 192 / d))

/-- What the proof needs of a shape, decided for the deployed ones. -/
def QwShape (d cd : ℕ) : Prop :=
  12 ≤ d ∧ d ≤ 28 ∧ 192 / d * qwN d cd ≤ lit% qwCap ∧ qwOff d cd 0 = 0 ∧ qwN d cd ≤ 8 ∧
    (∀ i < qwN d cd, 1 ≤ (qwWin d cd i).2 ∧ (qwWin d cd i).2 ≤ 8 ∧
      qwOff d cd i + (qwWin d cd i).2 = qwOff d cd (i + 1) ∧
      (qwWin d cd i).1 + (qwWin d cd i).2 ≤ d) ∧
    (∀ r < qwRestN d, (qwRestWin d r).1 = qwTop d (192 / d + r) ∧
      (qwRestWin d r).1 + (qwRestWin d r).2 = qwTop d (192 / d + r + 1) ∧
      1 ≤ (qwRestWin d r).2 ∧ (qwRestWin d r).2 ≤ 7 ∧
      (qwRestWin d r).1 + (qwRestWin d r).2 ≤ 192 ∧
      (qwRestWin d r).1 % 64 + (qwRestWin d r).2 ≤ 64) ∧
    qwTop d (192 / d + qwRestN d) = 192

instance (d cd : ℕ) : Decidable (QwShape d cd) := by unfold QwShape; infer_instance

theorem qwShape_all : ∀ p ∈ queryWindowsShapes, QwShape p.2.1 p.2.2 := by native_decide

/-! ## Range checks and table reads -/

theorem qwBound_eq {w : ℕ} (hw : w ≤ 11) :
    qwBound w = ofK (Parameters.addressOfIndex (2 ^ w - 1)) := by
  have : 2 ^ w ≤ 2 ^ 11 := Nat.pow_le_pow_right (by native_decide) hw
  rw [qwBound, gpowK_eq (by unfold u128Bound; omega), ofK_eq_ofLimbs]

/-- A range check against `g^(K-1)` on a memory of at most `2^32` words: `x = g^e`, `e < K`. -/
theorem qw_rc {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {x y t1 t2 : E} {K : ℕ} (hK1 : 1 ≤ K)
    (hK : K ≤ 2 ^ 11) (h1 : LoadHolds L.read x 0 t1)
    (hk : ofK (Parameters.addressOfIndex (K - 1)) = x * y) (h3 : LoadHolds L.read y 0 t2) :
    ∃ e < K, x = gen ^ e := by
  have hκ64 : κ < 64 := by omega
  have h32 : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by native_decide) hκ
  obtain ⟨hx, h1⟩ := h1
  obtain ⟨hy, h2⟩ := h3
  rw [Parameters.addressOfIndex, pow_zero, mul_one] at h1 h2
  obtain ⟨i, hi, -⟩ := (read_some_iff hκ64 L _ _).mp h1
  obtain ⟨j, hj, -⟩ := (read_some_iff hκ64 L _ _).mp h2
  have ex : x = ofK (Parameters.addressOfIndex i) := by rw [eq_ofK_limb hx, hi]
  have ey : y = ofK (Parameters.addressOfIndex j) := by rw [eq_ofK_limb hy, hj]
  rw [ex, ey, ← ofK_mul, Parameters.addressOfIndex, Parameters.addressOfIndex,
    Parameters.addressOfIndex, ← pow_add] at hk
  have hij := gpow_injOn (by have := i.isLt; have := j.isLt; simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) (ofK_injective hk).symm
  exact ⟨i, by omega, by rw [ex, gen_pow_eq_ofK]⟩

section reads

variable {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader} (hrd : rd = L.read) {σ : Val} (hT : WinTabs L.read (σ (.n (valf% «decode_query_windows» "tabs"))))
include hκ hrd hT

theorem qwRead_sound {c : V} {start w k : ℕ} (hw : w ≤ 11)
    (h : qwAH rd σ (qwRead c start w k).1) :
    ∃ n < 2 ^ w, σ c = gen ^ n ∧ σ (qwRead c start w k).2.2 = eOfNat n := by
  simp only [qwRead, qwAH_cons, qwAH_nil, Atom.Holds, hrd] at h ⊢
  obtain ⟨-, hk, ⟨r1, r2, r3⟩, hm, hl, -⟩ := h
  have h2w : 2 ^ w ≤ 2 ^ 11 := Nat.pow_le_pow_right (by native_decide) hw
  obtain ⟨n, hn, hc⟩ := qw_rc hκ L (K := 2 ^ w) Nat.one_le_two_pow h2w r1
    (by rw [← qwBound_eq hw, ← hk, r2]) r3
  refine ⟨n, hn, hc, ?_⟩
  rw [hm, hc, loadHolds_mul_gen_pow, Nat.add_zero] at hl
  exact loadHolds_unique hl (hT n (lt_of_lt_of_le hn h2w))

theorem qwSplit_sound {c : V} {start a w k : ℕ} (ha1 : 1 ≤ a) (ha : a < w) (hw : w ≤ 11)
    (h : qwAH rd σ (qwSplit c start a w k).1) :
    ∃ n1 < 2 ^ a, ∃ n2 < 2 ^ (w - a), σ c = gen ^ (n1 + 2 ^ a * n2) ∧
      σ (qwSplit c start a w k).2.2.1 = eOfNat n1 ∧ σ (qwSplit c start a w k).2.2.2 = eOfNat n2 := by
  simp only [qwSplit, qwAH_append, qwAH_cons, qwAH_nil, Atom.Holds, hrd] at h ⊢
  obtain ⟨⟨⟨-, -, hk2, ⟨r1, r2, r3⟩, hk6, ⟨s1, s2, s3⟩, -⟩, hsq⟩, hc, hm1, hl1, hm2, hl2, -⟩ := h
  have hsv := qwSquares_val hsq
  have h2a : 2 ^ a ≤ 2 ^ 11 := Nat.pow_le_pow_right (by native_decide) (by omega)
  have h2b : 2 ^ (w - a) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by native_decide) (by omega)
  obtain ⟨n1, hn1, hc1⟩ := qw_rc hκ L (K := 2 ^ a) Nat.one_le_two_pow h2a r1
    (by rw [← qwBound_eq (by omega), ← hk2, r2]) r3
  obtain ⟨n2, hn2, hc2⟩ := qw_rc hκ L (K := 2 ^ (w - a)) Nat.one_le_two_pow h2b s1
    (by rw [← qwBound_eq (by omega), ← hk6, s2]) s3
  refine ⟨n1, hn1, n2, hn2, ?_, ?_, ?_⟩
  · rw [hc, hsv, hc1, hc2, ← pow_mul, ← pow_add, Nat.mul_comm]
  · rw [hm1, hc1, loadHolds_mul_gen_pow, Nat.add_zero] at hl1
    exact loadHolds_unique hl1 (hT n1 (lt_of_lt_of_le hn1 h2a))
  · rw [hm2, hc2, loadHolds_mul_gen_pow, Nat.add_zero] at hl2
    exact loadHolds_unique hl2 (hT n2 (lt_of_lt_of_le hn2 h2b))

end reads

/-! ## A window -/

/-- A window's term in the position's low run (below the limb boundary `cut`). -/
def qwLoT (off w cut n : ℕ) : E :=
  if off + w ≤ cut then eOfNat n * cbWord off
  else if off < cut then eOfNat (n % 2 ^ (cut - off)) * cbWord off else 0

/-- A window's term in the position's high run. -/
def qwHiT (off w cut n : ℕ) : E :=
  if off + w ≤ cut then 0
  else if off < cut then eOfNat (n / 2 ^ (cut - off)) else eOfNat n * cbWord (off - cut)

theorem qwWindow_sound {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {σ : Val}
    (hT : WinTabs L.read (σ (.n (valf% «decode_query_windows» "tabs")))) {d cd base cut at0 : ℕ}
    {w0 : Option ℕ} {i k : ℕ} {lo hi : Option V}
    (hw : (qwWin d cd i).2 ≤ 11)
    (h : qwAH rd σ (qwWindow d cd base cut at0 w0 i k lo hi).1) :
    ∃ n < 2 ^ (qwWin d cd i).2, σ (qwCell w0 at0 i k) = gen ^ n ∧
      qwOpt σ (qwWindow d cd base cut at0 w0 i k lo hi).2.2.1 =
        qwOpt σ lo + qwLoT (qwWin d cd i).1 (qwWin d cd i).2 cut n ∧
      qwOpt σ (qwWindow d cd base cut at0 w0 i k lo hi).2.2.2 =
        qwOpt σ hi + qwHiT (qwWin d cd i).1 (qwWin d cd i).2 cut n := by
  set off := (qwWin d cd i).1
  set w := (qwWin d cd i).2
  unfold qwWindow at h ⊢
  simp only at h ⊢
  by_cases h1 : off + w ≤ cut
  · rw [ite_pos' h1] at h ⊢
    simp only [qwAH_append] at h
    obtain ⟨⟨hr, hs⟩, ha⟩ := h
    obtain ⟨n, hn, hc, hv⟩ := qwRead_sound hκ L hrd hT hw hr
    refine ⟨n, hn, hc, ?_, ?_⟩
    · rw [qwAcc_val ha, qwScale_val hs, hv, qwLoT, ite_pos' h1]
    · rw [qwHiT, ite_pos' h1, add_zero]
  · rw [ite_neg' h1] at h ⊢
    by_cases h2 : off < cut
    · rw [ite_pos' h2] at h ⊢
      simp only [qwAH_append] at h
      obtain ⟨⟨⟨hr, hs⟩, ha⟩, hb⟩ := h
      obtain ⟨n1, hn1, n2, hn2, hc, hv1, hv2⟩ :=
        qwSplit_sound hκ L hrd hT (a := cut - off) (w := w) (by omega) (by omega) hw hr
      have hlt : n1 + 2 ^ (cut - off) * n2 < 2 ^ w := by
        have : 2 ^ w = 2 ^ (cut - off) * 2 ^ (w - (cut - off)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [this]
        calc n1 + 2 ^ (cut - off) * n2 < 2 ^ (cut - off) + 2 ^ (cut - off) * n2 := by omega
          _ = 2 ^ (cut - off) * (n2 + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hn2
      have hm : (n1 + 2 ^ (cut - off) * n2) % 2 ^ (cut - off) = n1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn1]
      have hd : (n1 + 2 ^ (cut - off) * n2) / 2 ^ (cut - off) = n2 := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hn1, Nat.zero_add]
      refine ⟨_, hlt, hc, ?_, ?_⟩
      · rw [qwAcc_val ha, qwScale_val hs, hv1, qwLoT, ite_neg' h1, ite_pos' h2, hm]
      · rw [qwAcc_val hb, hv2, qwHiT, ite_neg' h1, ite_pos' h2, hd]
    · rw [ite_neg' h2] at h ⊢
      simp only [qwAH_append] at h
      obtain ⟨⟨hr, hs⟩, ha⟩ := h
      obtain ⟨n, hn, hc, hv⟩ := qwRead_sound hκ L hrd hT hw hr
      refine ⟨n, hn, hc, ?_, ?_⟩
      · rw [qwLoT, ite_neg' h1, ite_neg' h2, add_zero]
      · rw [qwAcc_val ha, qwScale_val hs, hv, qwHiT, ite_neg' h1, ite_neg' h2]

theorem qwWindows_sound {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {σ : Val}
    (hT : WinTabs L.read (σ (.n (valf% «decode_query_windows» "tabs")))) {d cd base cut at0 : ℕ}
    {w0 : Option ℕ} :
    ∀ (i m k : ℕ) (lo hi : Option V),
      (∀ t < m, 1 ≤ (qwWin d cd (i + t)).2 ∧ (qwWin d cd (i + t)).2 ≤ 11) →
      qwAH rd σ (qwWindows d cd base cut at0 w0 i m k lo hi).1 →
      ∃ ns : ℕ → ℕ, (∀ t < m, ns t < 2 ^ (qwWin d cd (i + t)).2 ∧
          σ ((qwCells d cd base cut at0 w0 i m k lo hi).getD t (.n 0)) = gen ^ ns t) ∧
        qwOpt σ (qwWindows d cd base cut at0 w0 i m k lo hi).2.2.1 = qwOpt σ lo +
          ∑ t ∈ Finset.range m, qwLoT (qwWin d cd (i + t)).1 (qwWin d cd (i + t)).2 cut (ns t) ∧
        qwOpt σ (qwWindows d cd base cut at0 w0 i m k lo hi).2.2.2 = qwOpt σ hi +
          ∑ t ∈ Finset.range m, qwHiT (qwWin d cd (i + t)).1 (qwWin d cd (i + t)).2 cut (ns t)
  | _, 0, _, _, _, _, _ => ⟨fun _ ↦ 0, fun _ h ↦ absurd h (by omega), by simp [qwWindows],
      by simp [qwWindows]⟩
  | i, m + 1, k, lo, hi, hw, h => by
    simp only [qwWindows, qwCells, qwAH_append] at h ⊢
    obtain ⟨hwin, hrest⟩ := h
    have hw0 := hw 0 (by omega)
    rw [Nat.add_zero] at hw0
    obtain ⟨n, hn, hc, hlo, hhi⟩ := qwWindow_sound hκ L hrd hT hw0.2 hwin
    obtain ⟨ns, hns, elo, ehi⟩ := qwWindows_sound hκ L hrd hT (i + 1) m _ _ _
      (fun t ht ↦ by rw [show i + 1 + t = i + (t + 1) by omega]; exact hw (t + 1) (by omega)) hrest
    refine ⟨fun t ↦ if t = 0 then n else ns (t - 1), fun t ht ↦ ?_, ?_, ?_⟩
    · rcases t with _ | t
      · rw [Nat.add_zero]; exact ⟨hn, hc⟩
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_succ]
        have := hns t (by omega)
        rwa [show i + 1 + t = i + (t + 1) by omega] at this
    · rw [elo, hlo, Finset.sum_range_succ', add_assoc]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_zero]
      congr 1; rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun t _ ↦ by rw [show i + 1 + t = i + (t + 1) by omega]
    · rw [ehi, hhi, Finset.sum_range_succ', add_assoc]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_zero]
      congr 1; rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun t _ ↦ by rw [show i + 1 + t = i + (t + 1) by omega]

/-! ## A position's runs -/

theorem nat_split {X Y c : ℕ} (h : X < 2 ^ c) : (X + 2 ^ c * Y) % 2 ^ c = X ∧ (X + 2 ^ c * Y) / 2 ^ c = Y :=
  ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h],
    by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, Nat.zero_add]⟩

/-- A pattern shifted inside a limb is its integer shifted. -/
theorem eOfNat_mul_cbWord {s w n : ℕ} (hn : n < 2 ^ w) (hw : 1 ≤ w) (h : s + w ≤ 64) :
    eOfNat n * cbWord s = eOfNat (2 ^ s * n) := by
  have hs : 2 ^ s * n < 2 ^ 64 :=
    calc 2 ^ s * n < 2 ^ s * 2 ^ w := Nat.mul_lt_mul_of_pos_left hn (by positivity)
      _ = 2 ^ (s + w) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by native_decide) h
  rw [cbWord_eq', coordBasis_of_lt (by omega), mul_comm, eOfNat_two_pow_mul hs]

theorem qwOff_lt {d cd i : ℕ} (h : i < qwN d cd) : qwOff d cd i = (qwWin d cd i).1 := by
  rw [qwOff, ite_pos' h]

theorem qwOff_top (d cd : ℕ) : qwOff d cd (qwN d cd) = d := by rw [qwOff, ite_neg' (lt_irrefl _)]

theorem qw_tiled {d cd : ℕ} (hs : QwShape d cd) {ns : ℕ → ℕ}
    (hns : ∀ t < qwN d cd, ns t < 2 ^ (qwWin d cd t).2) : Tiled (qwOff d cd) ns (qwN d cd) :=
  fun t ht ↦ by
    obtain ⟨-, -, he, -⟩ := hs.2.2.2.2.2.1 t ht
    exact ⟨by omega, by rw [← he, Nat.add_sub_cancel_left]; exact hns t ht⟩

/-- **A position's runs**: the windows' low and high terms sum to the tiled sum below the limb
boundary and above it. -/
theorem qwSums {d cd cut : ℕ} (hs : QwShape d cd) (hc : cut ≤ 64) {ns : ℕ → ℕ}
    (hns : ∀ t < qwN d cd, ns t < 2 ^ (qwWin d cd t).2) : ∀ m ≤ qwN d cd,
    ∑ t ∈ Finset.range m, qwLoT (qwWin d cd t).1 (qwWin d cd t).2 cut (ns t) =
        eOfNat (tS (qwOff d cd) ns m % 2 ^ cut) ∧
      ∑ t ∈ Finset.range m, qwHiT (qwWin d cd t).1 (qwWin d cd t).2 cut (ns t) =
        eOfNat (tS (qwOff d cd) ns m / 2 ^ cut)
  | 0, _ => by simp [tS, eOfNat_zero]
  | m + 1, hm => by
    obtain ⟨ih1, ih2⟩ := qwSums hs hc hns m (by omega)
    have ht := qw_tiled hs hns
    obtain ⟨hw1, hw7, he, hd⟩ := hs.2.2.2.2.2.1 m (by omega)
    have hd26 := hs.2.1
    have hS := tS_lt ht m (by omega)
    rw [qwOff_lt (by omega)] at hS
    set off := (qwWin d cd m).1
    set w := (qwWin d cd m).2
    set S := tS (qwOff d cd) ns m
    have hn := hns m (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih1, ih2, tS_succ, qwOff_lt (by omega)]
    by_cases h1 : off + w ≤ cut
    · have hlt : S + 2 ^ off * ns m < 2 ^ cut :=
        calc S + 2 ^ off * ns m < 2 ^ off + 2 ^ off * ns m := by omega
          _ = 2 ^ off * (ns m + 1) := by ring
          _ ≤ 2 ^ off * 2 ^ w := Nat.mul_le_mul_left _ hn
          _ = 2 ^ (off + w) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ cut := Nat.pow_le_pow_right (by native_decide) h1
      have hS' : S < 2 ^ cut := by omega
      rw [qwLoT, qwHiT, ite_pos' h1, ite_pos' h1, Nat.mod_eq_of_lt hS', Nat.mod_eq_of_lt hlt,
        Nat.div_eq_of_lt hS', Nat.div_eq_of_lt hlt, add_zero, eOfNat_mul_cbWord hn hw1 (by omega),
        add_comm, eOfNat_add_of_lt hS, Nat.add_comm]
      exact ⟨rfl, rfl⟩
    · by_cases h2 : off < cut
      · set a := cut - off
        have hca : 2 ^ cut = 2 ^ off * 2 ^ a := by rw [← Nat.pow_add]; congr 1; omega
        have hX : S + 2 ^ off * (ns m % 2 ^ a) < 2 ^ cut := by
          have := Nat.mod_lt (ns m) (show 0 < 2 ^ a by positivity)
          rw [hca]
          calc S + 2 ^ off * (ns m % 2 ^ a) < 2 ^ off + 2 ^ off * (ns m % 2 ^ a) := by omega
            _ = 2 ^ off * (ns m % 2 ^ a + 1) := by ring
            _ ≤ 2 ^ off * 2 ^ a := Nat.mul_le_mul_left _ this
        have hsum : S + 2 ^ off * ns m = S + 2 ^ off * (ns m % 2 ^ a) + 2 ^ cut * (ns m / 2 ^ a) := by
          rw [hca]
          conv_lhs => rw [← Nat.mod_add_div (ns m) (2 ^ a)]
          ring
        obtain ⟨e1, e2⟩ := nat_split (Y := ns m / 2 ^ a) hX
        have hS' : S < 2 ^ cut := by omega
        rw [qwLoT, qwHiT, ite_neg' h1, ite_neg' h1, ite_pos' h2, ite_pos' h2, hsum, e1, e2,
          Nat.mod_eq_of_lt hS', Nat.div_eq_of_lt hS', eOfNat_zero, zero_add,
          eOfNat_mul_cbWord (Nat.mod_lt _ (by positivity)) (show 1 ≤ a by omega)
            (show off + a ≤ 64 by omega), add_comm,
          eOfNat_add_of_lt hS, Nat.add_comm]
        exact ⟨rfl, rfl⟩
      · have hc' : 2 ^ off * ns m = 2 ^ cut * (2 ^ (off - cut) * ns m) := by
          rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
        have hSd : S / 2 ^ cut < 2 ^ (off - cut) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
          rwa [show off - cut + cut = off by omega]
        rw [qwLoT, qwHiT, ite_neg' h1, ite_neg' h1, ite_neg' h2, ite_neg' h2, add_zero, hc',
          Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity),
          eOfNat_mul_cbWord hn hw1 (by omega), add_comm, eOfNat_add_of_lt hSd, Nat.add_comm]
        exact ⟨rfl, rfl⟩

/-! ## A position's store, its reconstruction term and its pointer -/

theorem qwPr_sound {rd : Reader} {σ : Val} {j base cut d k : ℕ} {lo hi : V} {recon : Option V}
    (h : qwAH rd σ (qwPr j base cut d k lo hi recon).1) (hrec : recon = none → base = 0)
    {P : ℕ} (hP : P < 2 ^ d) (hd : 1 ≤ d) (hd26 : d ≤ 28) (hbase : base + d ≤ 192)
    (hcut : cut = 64 - base % 64) (hlo : σ lo = eOfNat (P % 2 ^ cut))
    (hhi : cut < d → σ hi = eOfNat (P / 2 ^ cut)) :
    LoadHolds rd (σ (.n (valf% «decode_query_windows» "queries"))) j (eOfNat P) ∧
      qwOpt σ (qwPr j base cut d k lo hi recon).2.2 = qwOpt σ recon + eOfNat192 (2 ^ base * P) := by
  have hb64 : base % 64 < 64 := Nat.mod_lt _ (by native_decide)
  unfold qwPr at h ⊢
  by_cases hc : cut < d
  · rw [ite_pos' hc] at h ⊢
    simp only [qwAH_cons, qwAH_nil, Atom.Holds] at h
    obtain ⟨e0, e1, e2, l2, e3, e4, e5, e6, e7, e8, -⟩ := h
    have hY : P / 2 ^ cut < 2 ^ (d - cut) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, Nat.sub_add_cancel hc.le]
      exact hP
    have hX : P % 2 ^ cut < 2 ^ cut := Nat.mod_lt _ (by positivity)
    have hpos : σ (.n (k + 2)) = eOfNat P := by
      rw [e2, e1, e0, hlo, hhi hc, mul_comm, eOfNat_mul_cbWord hY (by omega) (by omega), add_comm,
        eOfNat_add_of_lt hX, Nat.div_add_mod]
    have hbase0 : base ≠ 0 := by intro h0; rw [h0] at hcut; omega
    obtain ⟨rc, rfl⟩ : ∃ rc, recon = some rc := by
      cases recon with
      | none => exact absurd (hrec rfl) hbase0
      | some rc => exact ⟨rc, rfl⟩
    refine ⟨hpos ▸ l2, ?_⟩
    have hb1 : base < 192 := by omega
    have hbc : base + cut < 192 := by omega
    have hbc64 : (base + cut) % 64 = 0 := by omega
    have t1 : σ (.n (k + 4)) = eOfNat192 (2 ^ base * (P % 2 ^ cut)) := by
      rw [e4, e3, hlo, cbWord_eq', coordBasis_mul_eOfNat hb1]
      calc 2 ^ (base % 64) * (P % 2 ^ cut) < 2 ^ (base % 64) * 2 ^ cut :=
            Nat.mul_lt_mul_of_pos_left hX (by positivity)
        _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    have t2 : σ (.n (k + 6)) = eOfNat192 (2 ^ (base + cut) * (P / 2 ^ cut)) := by
      rw [e6, e5, hhi hc, cbWord_eq', coordBasis_mul_eOfNat hbc]
      rw [hbc64, pow_zero, one_mul]
      exact lt_of_lt_of_le hY (Nat.pow_le_pow_right (by native_decide) (by omega))
    have hlt : 2 ^ base * (P % 2 ^ cut) < 2 ^ (base + cut) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_left hX (by positivity)
    simp only [qwOpt]
    rw [e8, e7, t1, t2, eOfNat192_add_shift hlt, Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add,
      Nat.mod_add_div]
    rfl
  · rw [ite_neg' hc] at h ⊢
    have hPc : P < 2 ^ cut := lt_of_lt_of_le hP (Nat.pow_le_pow_right (by native_decide) (by omega))
    rw [Nat.mod_eq_of_lt hPc] at hlo
    have hb1 : base < 192 := by omega
    have hm : 2 ^ (base % 64) * P < 2 ^ 64 :=
      calc 2 ^ (base % 64) * P < 2 ^ (base % 64) * 2 ^ cut :=
            Nat.mul_lt_mul_of_pos_left hPc (by positivity)
        _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    cases recon with
    | none =>
      simp only [qwAH_cons, qwAH_nil, Atom.Holds] at h
      obtain ⟨l, -⟩ := h
      have hb0 := hrec rfl
      refine ⟨hlo ▸ l, ?_⟩
      simp only [qwOpt]
      rw [hlo, hb0, pow_zero, one_mul, zero_add,
        eOfNat192_of_lt (lt_of_lt_of_le hPc (Nat.pow_le_pow_right (by native_decide) (by omega)))]
    | some rc =>
      simp only [qwAH_cons, qwAH_nil, Atom.Holds] at h
      obtain ⟨l, e0, e1, e2, -⟩ := h
      refine ⟨hlo ▸ l, ?_⟩
      simp only [qwOpt]
      rw [e2, e1, e0, hlo, cbWord_eq', coordBasis_mul_eOfNat hb1 hm]

theorem gw_eq {n : ℕ} (h : n < 2 ^ 64) : E.ofLimbs (gpowK n) 0 0 = gen ^ n := by
  rw [gpowK_eq (by unfold u128Bound; omega), ← ofK_eq_ofLimbs, gen_pow_eq_ofK]

theorem qwPtr_sound {rd : Reader} {σ : Val} {j k n : ℕ} {run : List V} (hn : n ≤ run.length)
    (h : qwAH rd σ (qwPtr j k run).1) :
    LoadHolds rd (σ (.n (valf% «decode_query_windows» "queries"))) (qWins + j) (σ (.n (qwPtr j k run).2.2)) ∧
      FrameRun rd (σ (.n (qwPtr j k run).2.2)) n fun i ↦ σ (run.getD i (.n 0)) := by
  simp only [qwPtr, qwAH_cons, qwAH_nil, Atom.Holds] at h ⊢
  obtain ⟨⟨hk, hr⟩, l, -⟩ := h
  refine ⟨l, hk, fun i hi v hv ↦ ?_⟩
  show v = σ (run.getD i (.n 0))
  rw [hr i (by omega) v hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    Option.getD_some]

theorem length_qwCells (d cd base cut at0 : ℕ) (w0 : Option ℕ) : ∀ i m k lo hi,
    (qwCells d cd base cut at0 w0 i m k lo hi).length = m
  | _, 0, _, _, _ => rfl
  | i, m + 1, k, lo, hi => by simp only [qwCells, List.length_cons, length_qwCells]

theorem qw_getD_append {l l' : List V} {i : ℕ} (h : i < l.length) (v : V) :
    (l ++ l').getD i v = l.getD i v := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-! ## Some sums are certainly there -/

theorem qwAcc_isSome (acc : Option V) (t : V) (k : ℕ) : (qwAcc acc t k).2.2.isSome = true := by
  cases acc <;> rfl

theorem qwWindow_lo_isSome {d cd base cut at0 : ℕ} {w0 : Option ℕ} {i k : ℕ} {lo hi : Option V}
    (h : lo.isSome = true ∨ (qwWin d cd i).1 < cut) :
    (qwWindow d cd base cut at0 w0 i k lo hi).2.2.1.isSome = true := by
  unfold qwWindow
  simp only
  split_ifs with h1 h2
  · exact qwAcc_isSome _ _ _
  · exact qwAcc_isSome _ _ _
  · rcases h with h | h
    · exact h
    · omega

theorem qwWindow_hi_isSome {d cd base cut at0 : ℕ} {w0 : Option ℕ} {i k : ℕ} {lo hi : Option V}
    (h : hi.isSome = true ∨ cut < (qwWin d cd i).1 + (qwWin d cd i).2) :
    (qwWindow d cd base cut at0 w0 i k lo hi).2.2.2.isSome = true := by
  unfold qwWindow
  simp only
  split_ifs with h1 h2
  · rcases h with h | h
    · exact h
    · omega
  · exact qwAcc_isSome _ _ _
  · exact qwAcc_isSome _ _ _

theorem qwWindows_isSome {d cd base cut at0 : ℕ} {w0 : Option ℕ} : ∀ (i m k : ℕ) (lo hi : Option V),
    ((lo.isSome = true ∨ ∃ t < m, (qwWin d cd (i + t)).1 < cut) →
      (qwWindows d cd base cut at0 w0 i m k lo hi).2.2.1.isSome = true) ∧
    ((hi.isSome = true ∨ ∃ t < m, cut < (qwWin d cd (i + t)).1 + (qwWin d cd (i + t)).2) →
      (qwWindows d cd base cut at0 w0 i m k lo hi).2.2.2.isSome = true)
  | _, 0, _, lo, hi => ⟨fun h ↦ h.elim id (fun ⟨_, h, _⟩ ↦ absurd h (by omega)),
      fun h ↦ h.elim id (fun ⟨_, h, _⟩ ↦ absurd h (by omega))⟩
  | i, m + 1, k, lo, hi => by
    simp only [qwWindows]
    have ih := qwWindows_isSome (d := d) (cd := cd) (base := base) (cut := cut) (at0 := at0)
      (w0 := w0) (i + 1) m (qwWindow d cd base cut at0 w0 i k lo hi).2.1
      (qwWindow d cd base cut at0 w0 i k lo hi).2.2.1 (qwWindow d cd base cut at0 w0 i k lo hi).2.2.2
    refine ⟨fun h ↦ ih.1 ?_, fun h ↦ ih.2 ?_⟩
    · rcases h with h | ⟨t, ht, hc⟩
      · exact Or.inl (qwWindow_lo_isSome (Or.inl h))
      · rcases t with _ | t
        · exact Or.inl (qwWindow_lo_isSome (Or.inr hc))
        · exact Or.inr ⟨t, by omega, by rwa [show i + 1 + t = i + (t + 1) by omega]⟩
    · rcases h with h | ⟨t, ht, hc⟩
      · exact Or.inl (qwWindow_hi_isSome (Or.inl h))
      · rcases t with _ | t
        · exact Or.inl (qwWindow_hi_isSome (Or.inr hc))
        · exact Or.inr ⟨t, by omega, by rwa [show i + 1 + t = i + (t + 1) by omega]⟩

theorem qwOpt_getD {σ : Val} {o : Option V} (h : o.isSome = true) (v : V) :
    σ (o.getD v) = qwOpt σ o := by
  cases o with
  | none => simp at h
  | some _ => rfl

/-! ## A position -/

theorem qwPos_sound {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {σ : Val}
    (hT : WinTabs L.read (σ (.n (valf% «decode_query_windows» "tabs"))))
    {d cd : ℕ} (hs : QwShape d cd) {w0 : Option ℕ} {j k : ℕ}
    {recon : Option V} (hj : j < 192 / d) (hrec : recon = none → j = 0)
    (h : qwAH rd σ (qwPos d cd w0 j k recon).1) :
    ∃ P < 2 ^ d, LoadHolds L.read (σ (.n (valf% «decode_query_windows» "queries"))) j (eOfNat P) ∧
      qwOpt σ (qwPos d cd w0 j k recon).2.2 = qwOpt σ recon + eOfNat192 (2 ^ (j * d) * P) ∧
      (qwPos d cd w0 j k recon).2.2.isSome = true ∧
      ∃ p : E, LoadHolds L.read (σ (.n (valf% «decode_query_windows» "queries"))) (qWins + j) p ∧
        FrameRun L.read p (qwN d cd) fun i ↦ gen ^ ((P >>> (qwWin d cd i).1) % 2 ^ (qwWin d cd i).2) := by
  have hd14 := hs.1
  have hd26 := hs.2.1
  have hwin := hs.2.2.2.2.2.1
  have hN8 := hs.2.2.2.2.1
  have hdpos : 0 < d := by omega
  have hbase : j * d + d ≤ 192 := by
    have := Nat.div_mul_le_self 192 d
    have : (j + 1) * d ≤ 192 / d * d := Nat.mul_le_mul_right _ hj
    nlinarith
  simp only [qwPos, qwPosPr, qwPosRun, qwAH_append] at h ⊢
  obtain ⟨⟨hw, hpr⟩, hpt⟩ := h
  set cut := 64 - j * d % 64
  have hcut : cut ≤ 64 := by omega
  obtain ⟨ns, hns, elo, ehi⟩ := qwWindows_sound hκ L hrd hT 0 (qwN d cd) k none none
    (fun t ht ↦ by rw [Nat.zero_add]; exact ⟨(hwin t ht).1, (hwin t ht).2.1.trans (by native_decide)⟩) hw
  simp only [Nat.zero_add] at hns elo ehi
  have hns' : ∀ t < qwN d cd, ns t < 2 ^ (qwWin d cd t).2 := fun t ht ↦ (hns t ht).1
  have ht := qw_tiled hs hns'
  set P := tS (qwOff d cd) ns (qwN d cd) with hPdef
  have hP : P < 2 ^ d := by have := tS_lt ht _ le_rfl; rwa [qwOff_top] at this
  obtain ⟨sl, sh⟩ := qwSums hs hcut hns' (qwN d cd) le_rfl
  have hN1 : 1 ≤ qwN d cd := by unfold qwN; omega
  have hlos := (qwWindows_isSome (d := d) (cd := cd) (base := j * d) (cut := cut)
    (at0 := j * qwN d cd) (w0 := w0) 0 (qwN d cd) k none none).1 (Or.inr ⟨0, hN1, by
      rw [Nat.zero_add, ← qwOff_lt (by omega), hs.2.2.2.1]; omega⟩)
  have hhis : cut < d → _ := fun hc ↦ (qwWindows_isSome (d := d) (cd := cd) (base := j * d)
    (cut := cut) (at0 := j * qwN d cd) (w0 := w0) 0 (qwN d cd) k none none).2 (Or.inr ⟨qwN d cd - 1,
      by omega, by
        obtain ⟨-, -, he, -⟩ := hwin (qwN d cd - 1) (by omega)
        rw [Nat.zero_add, ← qwOff_lt (by omega), he, Nat.sub_add_cancel hN1, qwOff_top]
        exact hc⟩)
  obtain ⟨hpos, hrc⟩ := qwPr_sound hpr (fun h0 ↦ by rw [hrec h0, Nat.zero_mul]) hP (by omega) hd26
    hbase rfl (by rw [qwOpt_getD (σ := σ) hlos, elo, sl]; simp [qwOpt, P])
    (fun hc ↦ by rw [qwOpt_getD (σ := σ) (hhis hc), ehi, sh]; simp [qwOpt, P])
  have hcl := length_qwCells d cd (j * d) cut (j * qwN d cd) w0 0 (qwN d cd) k none none
  obtain ⟨lp, ⟨pk, pr⟩⟩ := qwPtr_sound (n := qwN d cd)
    (by rw [List.length_append, hcl]; omega) hpt
  rw [hrd] at lp pr hpos
  refine ⟨P, hP, hpos, hrc, ?_, _, lp, pk, fun i hi v hv ↦ ?_⟩
  · unfold qwPr; split
    · rfl
    · split <;> rfl
  · have hv' := pr i hi v hv
    simp only at hv' ⊢
    rw [hv', qw_getD_append (by rw [hcl]; exact hi), (hns i hi).2, Nat.shiftRight_eq_div_pow,
      ← qwOff_lt hi]
    obtain ⟨-, -, he, -⟩ := hwin i hi
    have := tS_get ht hi
    rw [← he, Nat.add_sub_cancel_left] at this
    rw [this]

/-! ## The positions, the rest, the word -/

theorem qwPositions_sound {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {σ : Val}
    (hT : WinTabs L.read (σ (.n (valf% «decode_query_windows» "tabs"))))
    {d cd : ℕ} (hs : QwShape d cd) {w0 : Option ℕ} : ∀ (j m k : ℕ) (recon : Option V), j + m ≤ 192 / d →
      (recon = none → j = 0) → qwAH rd σ (qwPositions d cd w0 j m k recon).1 →
      ∃ Ps : ℕ → ℕ, (∀ t < m, Ps t < 2 ^ d ∧ LoadHolds L.read (σ (.n (valf% «decode_query_windows» "queries"))) (j + t) (eOfNat (Ps t)) ∧
          ∃ p : E, LoadHolds L.read (σ (.n (valf% «decode_query_windows» "queries"))) (qWins + (j + t)) p ∧ FrameRun L.read p (qwN d cd)
            fun i ↦ gen ^ ((Ps t >>> (qwWin d cd i).1) % 2 ^ (qwWin d cd i).2)) ∧
        qwOpt σ (qwPositions d cd w0 j m k recon).2.2 = qwOpt σ recon +
          ∑ t ∈ Finset.range m, eOfNat192 (2 ^ ((j + t) * d) * Ps t) ∧
        (recon.isSome = true ∨ 1 ≤ m → (qwPositions d cd w0 j m k recon).2.2.isSome = true)
  | _, 0, _, recon, _, _, _ => ⟨fun _ ↦ 0, fun _ h ↦ absurd h (by omega), by simp [qwPositions],
      fun h ↦ h.elim id (fun h ↦ absurd h (by omega))⟩
  | j, m + 1, k, recon, hjm, hrec, h => by
    simp only [qwPositions, qwAH_append] at h ⊢
    obtain ⟨hpos, hrest⟩ := h
    obtain ⟨P, hP, hl, hv, hsome, p, lp, fp⟩ := qwPos_sound hκ L hrd hT hs (by omega) hrec hpos
    obtain ⟨Ps, hPs, ev, esome⟩ := qwPositions_sound hκ L hrd hT hs (j + 1) m _ _ (by omega)
      (fun h0 ↦ by rw [h0] at hsome; exact absurd hsome (by native_decide)) hrest
    refine ⟨fun t ↦ if t = 0 then P else Ps (t - 1), fun t ht ↦ ?_, ?_, fun _ ↦ esome (Or.inl hsome)⟩
    · rcases t with _ | t
      · simp only [↓reduceIte, Nat.add_zero]
        exact ⟨hP, hl, p, lp, fp⟩
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        obtain ⟨a, b, c⟩ := hPs t (by omega)
        rw [show j + (t + 1) = j + 1 + t by omega]
        exact ⟨a, b, c⟩
    · rw [ev, hv, Finset.sum_range_succ', add_assoc]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_zero]
      congr 1; rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun t _ ↦ by rw [show j + 1 + t = j + (t + 1) by omega]

theorem qwRest_sound {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {σ : Val}
    (hT : WinTabs L.read (σ (.n (valf% «decode_query_windows» "tabs")))) {d cd : ℕ} (hs : QwShape d cd) :
    ∀ (i m k : ℕ) (recon : Option V), i + m ≤ qwRestN d → qwAH rd σ (qwRest d i m k recon).1 →
      ∃ rs : ℕ → ℕ, (∀ t < m, rs t < 2 ^ (qwRestWin d (i + t)).2) ∧
        qwOpt σ (qwRest d i m k recon).2.2 = qwOpt σ recon +
          ∑ t ∈ Finset.range m, eOfNat192 (2 ^ (qwRestWin d (i + t)).1 * rs t) ∧
        (recon.isSome = true → (qwRest d i m k recon).2.2.isSome = true)
  | _, 0, _, recon, _, _ => ⟨fun _ ↦ 0, fun _ h ↦ absurd h (by omega), by simp [qwRest], id⟩
  | i, m + 1, k, recon, him, h => by
    simp only [qwRest, qwAH_append] at h ⊢
    obtain ⟨⟨⟨hr, hsc⟩, ha⟩, hrest⟩ := h
    obtain ⟨-, -, hw1, hw7, h192, h64⟩ := hs.2.2.2.2.2.2.1 i (by omega)
    obtain ⟨n, hn, -, hv⟩ := qwRead_sound hκ L hrd hT (hw7.trans (by native_decide)) hr
    obtain ⟨rs, hrs, ev, esome⟩ := qwRest_sound hκ L hrd hT hs (i + 1) m _ _ (by omega) hrest
    refine ⟨fun t ↦ if t = 0 then n else rs (t - 1), fun t ht ↦ ?_, ?_,
      fun _ ↦ esome (qwAcc_isSome _ _ _)⟩
    · rcases t with _ | t
      · simpa using hn
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [show i + (t + 1) = i + 1 + t by omega]
        exact hrs t (by omega)
    · have hst : (qwRestWin d i).1 < 192 := by omega
      have hm : 2 ^ ((qwRestWin d i).1 % 64) * n < 2 ^ 64 :=
        calc 2 ^ ((qwRestWin d i).1 % 64) * n < 2 ^ ((qwRestWin d i).1 % 64) * 2 ^ (qwRestWin d i).2 :=
              Nat.mul_lt_mul_of_pos_left hn (by positivity)
          _ = 2 ^ ((qwRestWin d i).1 % 64 + (qwRestWin d i).2) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by native_decide) h64
      rw [ev, qwAcc_val ha, qwScale_val hsc, hv, mul_comm, cbWord_eq', coordBasis_mul_eOfNat hst hm,
        Finset.sum_range_succ', add_assoc]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_zero]
      congr 1; rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun t _ ↦ by rw [show i + 1 + t = i + (t + 1) by omega]

theorem qwBody_atoms (d cd : ℕ) (w0 : Option ℕ) (j m k k' k'' : ℕ) (r r' : Option V) :
    ((qwPos d cd none 0 k none).1 ++ (qwPositions d cd w0 j m k' r).1 ++
      (qwRest d 0 (qwRestN d) k'' r').1).all isAtomB = true := by
  simp only [List.all_append, qwPos_atoms, qwPositions_atoms, qwRest_atoms, Bool.and_true]

/-- **`decode_query_windows` is sound** at a shape of the template. -/
theorem qw_sound {P : Program} {name : FnId} {d cd : ℕ} (hs : QwShape d cd)
    (hq : QwIsP P name (qwBody d cd)) : decode_query_windows_SpecP P name d cd := by
  intro κ hκ L rd hrd args rets hT hrel
  obtain ⟨fn, hfind, hps, hbody⟩ := hq
  rw [rel_iff_sem hfind] at hrel
  obtain ⟨σ, hp, hb⟩ := hrel
  rw [hps] at hp
  rw [hbody] at hb
  subst hp
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at hT
  have hd14 := hs.1
  have hper : 192 / d * d ≤ 192 := Nat.div_mul_le_self 192 d
  have hper1 : 1 ≤ 192 / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by have := hs.2.1; omega)
  set N := 192 / d
  set p0 := qwPos d cd none 0 lit% qwK0 none
  set pp := qwPositions d cd (some (qwBase p0.2.1)) 1 (N - 1) p0.2.1 p0.2.2
  set rr := qwRest d 0 (qwRestN d) pp.2.1 pp.2.2
  unfold qwBody at hb
  simp only at hb
  rw [holdsList_append, holdsList_atoms (allAtoms_of_all (qwBody_atoms d cd _ _ _ _ _ _ _ _))] at hb
  obtain ⟨hA, hT2⟩ := hb
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_nil] at hT2
  obtain ⟨hassert, hret⟩ := hT2
  have hA' : qwAH rd σ (p0.1 ++ pp.1 ++ rr.1) := hA
  rw [qwAH_append, qwAH_append] at hA'
  obtain ⟨⟨hp0A, hpA⟩, hrA⟩ := hA'
  obtain ⟨P0, hP0, hl0, hv0, hsome0, q0, lq0, fq0⟩ :=
    qwPos_sound hκ L hrd hT hs (j := 0) (by omega) (fun _ ↦ rfl) hp0A
  obtain ⟨Ps', hPs', hpv', hpsome'⟩ := qwPositions_sound hκ L hrd hT hs 1 (N - 1) _ _ (by omega)
    (fun h0 ↦ by rw [h0] at hsome0; exact absurd hsome0 (by native_decide)) hpA
  set Ps : ℕ → ℕ := fun t ↦ if t = 0 then P0 else Ps' (t - 1)
  have hPs : ∀ t < N, Ps t < 2 ^ d ∧
      LoadHolds L.read (σ (.n (valf% «decode_query_windows» "queries"))) t (eOfNat (Ps t)) ∧
      ∃ p : E, LoadHolds L.read (σ (.n (valf% «decode_query_windows» "queries"))) (qWins + t) p ∧
        FrameRun L.read p (qwN d cd) fun i ↦ gen ^ ((Ps t >>> (qwWin d cd i).1) % 2 ^ (qwWin d cd i).2) :=
    fun t ht ↦ by
      rcases t with _ | t
      · exact ⟨hP0, hl0, q0, lq0, fq0⟩
      · simp only [Ps, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        obtain ⟨a, b, c⟩ := hPs' t (by omega)
        rw [show 1 + t = t + 1 by omega] at b c
        exact ⟨a, b, c⟩
  have hpv : qwOpt σ pp.2.2 = ∑ t ∈ Finset.range N, eOfNat192 (2 ^ (t * d) * Ps t) := by
    rw [hpv', hv0, show N = N - 1 + 1 by omega, Finset.sum_range_succ']
    simp only [Ps, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ by rw [show 1 + t = t + 1 by omega]
    · simp only [qwOpt, zero_add]
  have hpsome := hpsome' (Or.inl hsome0)
  obtain ⟨rs, hrs, hrv, hrsome⟩ := qwRest_sound hκ L hrd hT hs 0 (qwRestN d) _ _ (by omega) hrA
  set V : ℕ → ℕ := fun t ↦ if t < N then Ps t else rs (t - N)
  have htop : ∀ t ≤ N, qwTop d t = t * d := fun t ht ↦ by
    unfold qwTop
    split_ifs with h
    · rfl
    · rw [show t = N by omega, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      exact Nat.min_eq_right hper
  have hrw := hs.2.2.2.2.2.2.1
  have ht : Tiled (qwTop d) V (N + qwRestN d) := fun t ht ↦ by
    by_cases h : t < N
    · rw [htop t h.le, htop (t + 1) h]
      refine ⟨Nat.mul_le_mul_right _ (by omega), ?_⟩
      simp only [V, h, ↓reduceIte]
      rw [show (t + 1) * d - t * d = d by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]]
      exact (hPs t h).1
    · obtain ⟨e1, e2, -, -, -, -⟩ := hrw (t - N) (by omega)
      rw [show N + (t - N) = t by omega] at e1 e2
      rw [← e1, ← e2]
      refine ⟨by omega, ?_⟩
      simp only [V, h, ↓reduceIte]
      rw [Nat.add_sub_cancel_left]
      have := hrs (t - N) (by omega)
      rwa [Nat.zero_add] at this
  have htot : qwOpt σ rr.2.2 = eOfNat192 (tS (qwTop d) V (N + qwRestN d)) := by
    rw [hrv, hpv, ← eOfNat192_tS ht _ le_rfl, Finset.sum_range_add]
    simp only [zero_add]
    congr 1
    · exact Finset.sum_congr rfl fun t htt ↦ by
        have := Finset.mem_range.mp htt
        simp only [V, this, ↓reduceIte, htop t this.le]
    · exact Finset.sum_congr rfl fun t htt ↦ by
        have := Finset.mem_range.mp htt
        obtain ⟨e1, -⟩ := hrw t this
        simp only [V, show ¬ N + t < N by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [e1]
  have hsome := hrsome hpsome
  rw [← qwOpt_getD hsome (.n (valf% «decode_query_windows» "squeezed_word")), e_add_eq_zero_iff.mp hassert] at htot
  have hW : eToNat (σ (.n (valf% «decode_query_windows» "squeezed_word"))) = tS (qwTop d) V (N + qwRestN d) := by
    rw [htot, eToNat_eOfNat192, Nat.mod_eq_of_lt]
    have := tS_lt ht _ le_rfl
    rwa [hs.2.2.2.2.2.2.2] at this
  refine ⟨hret.symm, fun j hj ↦ ?_⟩
  have hpj : qwPosOf d (σ (.n (valf% «decode_query_windows» "squeezed_word"))) j = Ps j := by
    have := tS_get ht (i := j) (by omega)
    rw [htop j hj.le, htop (j + 1) hj, show (j + 1) * d - j * d = d by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]] at this
    rw [qwPosOf, Nat.shiftRight_eq_div_pow, hW, this]
    simp only [V, show j < N from hj, ↓reduceIte]
  obtain ⟨-, hl, p, lp, fp⟩ := hPs j hj
  refine ⟨hpj ▸ hl, p, lp, fp.1, fun i hi v hv ↦ ?_⟩
  rw [fp.2 i hi v hv, hpj]
  rfl

end
end LeanVM.Guest.B1
