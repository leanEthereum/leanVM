/-
  LeanVM.Guest.B1.Main.Kids

  What each child of `main` establishes, its records named: the digest family's statements
  applied to the calls of `main_loop7`, with `main_loop8`'s check of its proof.
-/

module

public import LeanVM.Guest.B1.Digest.Statement
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.Facts
import LeanVM.Core.Value.Pigeonhole
import LeanVM.Guest.B1.Main.Packing
import LeanVM.Parameters.Generator
import LeanVM.Guest.B1.Main.Basic
import LeanVM.Guest.B1.Digest.Range

/-!
# The coverage marks

The writers of the claim tables' marks are indexed by `m < T`: the raw leanXMSS signatures (`m < RX`), the raw
leanSPHINCS ones (`RX ≤ m < RX + RS`), the raw leanPCS statements (`RX + RS ≤ m < RX + RS + RP`), and child
`c`'s entries, from its base `a c`: its leanXMSS claims, then its leanSPHINCS ones, then its leanPCS statements
(`Segs`). Writer `m` stores the mark `MARK · g^(wmark m)`: its index, except along a gap-walked child list
(`child_claim_list_mono`, `mx c`, `ms c`, `mp c`), whose entries all store the list's first index.

A writer chooses an offset in cells into its region's table (`regionTab`): a window of `SLOT_CELLS` cells, a
claim's `CLAIM_CELLS`, then its mark (`WindowAt`, `Windows`). The claim's cells have a zero top limb, the mark
not: so two windows of one table less than a slot apart would give one cell two values, and so would two
different marks at one offset; along a gap-walked list the offsets are at least a slot apart. So the windows of a
table are disjoint (`Windows.apart`). The three tables are one line, the leanXMSS table's slots first, then the
leanSPHINCS table's, then the leanPCS table's (`lineAt`, `regionLo`, `lineOff`): each window lies in its region,
and there are as many as slots, so each sits on a slot (`Windows.dvd`, `dvd_of_packed`).

In slots (`Writers`): two writers of one slot store one value, so one mark; writers of one mark are
in one gap-walked list, whose slots increase. So no two writers share a slot (`Writers.inj`), and
with as many writers as slots every slot has its writer (`Writers.onto`, by pigeonhole).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

/-! ## Searches over a range -/

/-- The first index below `n` at which a monotone `A` passes `e` is the `c` with
`A c ≤ e < A (c + 1)`. -/
theorem find_first {A : ℕ → ℕ} (hA : Monotone A) {n c e : ℕ} (hc : c < n) (h1 : A c ≤ e)
    (h2 : e < A (c + 1)) :
    ((List.range n).find? fun c' => decide (e < A (c' + 1))).getD 0 = c := by
  have key : (List.range n).find? (fun c' => decide (e < A (c' + 1))) = some c := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using h2, c, by simpa using hc, by simp, fun j hj => ?_⟩
    simp only [List.getElem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      not_lt]
    exact le_trans (hA (show j + 1 ≤ c by omega)) h1
  rw [key]; rfl

/-- A search for the unique index below `n` passing `p`. -/
theorem find_unique {p : ℕ → Bool} {n s : ℕ} (hs : s < n) (hp : p s = true)
    (hu : ∀ t < n, p t = true → t = s) : ((List.range n).find? p).getD 0 = s := by
  have key : (List.range n).find? p = some s := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨hp, s, by simpa using hs, by simp, fun j hj => ?_⟩
    simp only [List.getElem_range]
    by_contra hc
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
    have := hu j (by omega) hc
    omega
  rw [key]; rfl

/-- The indices below `len` passing `P` are a permutation of the images of `j < k` under an
injective `f`. -/
theorem filter_perm {P : ℕ → Bool} {len k : ℕ} (f : ℕ → ℕ) (hf : ∀ j < k, f j < len ∧ P (f j))
    (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (hall : ∀ s < len, P s = true → ∃ j < k, f j = s) :
    ((List.range len).filter P).Perm ((List.range k).map f) := by
  have hnd1 : ((List.range len).filter P).Nodup := (List.nodup_range).filter _
  have hnd2 : ((List.range k).map f).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj h
    exact hinj i (List.mem_range.mp hi) j (List.mem_range.mp hj) h
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro s
  simp only [List.mem_filter, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨hs, hP⟩
    exact hall s hs hP
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(hf j hj).1, (hf j hj).2⟩

/-- The indices below `len` passing `P` are the images of `j < k` under an injective `f`: as many
as `k`. -/
theorem filter_card {P : ℕ → Bool} {len k : ℕ} (f : ℕ → ℕ) (hf : ∀ j < k, f j < len ∧ P (f j))
    (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (hall : ∀ s < len, P s = true → ∃ j < k, f j = s) :
    ((List.range len).filter P).length = k := by
  rw [(filter_perm f hf hinj hall).length_eq, List.length_map, List.length_range]

/-- The indices below `len` passing `P`, in order, are the images of `j < k` under an `f` that
strictly increases. -/
theorem filter_eq_map {P : ℕ → Bool} {len k : ℕ} (f : ℕ → ℕ) (hf : ∀ j < k, f j < len ∧ P (f j))
    (hmono : ∀ i j, i < j → j < k → f i < f j)
    (hall : ∀ s < len, P s = true → ∃ j < k, f j = s) :
    (List.range len).filter P = (List.range k).map f := by
  have hinj : ∀ i < k, ∀ j < k, f i = f j → i = j := by
    intro i hi j hj h
    rcases Nat.lt_trichotomy i j with h' | h' | h'
    · have := hmono i j h' hj; omega
    · exact h'
    · have := hmono j i h' hi; omega
  refine List.Perm.eq_of_sortedLE ?_ ?_ (filter_perm f hf hinj hall)
  · exact List.Pairwise.sortedLE ((List.pairwise_lt_range.filter _).imp le_of_lt)
  · refine List.Pairwise.sortedLE ?_
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {i j} _ hj hij => ?_
    exact le_of_lt (hmono i j hij (List.mem_range.mp hj))

/-! ## The segments -/

/-- The writers' structure: the raw checks' counts, the children's counts and walks. -/
structure Segs where
  RX : ℕ
  RS : ℕ
  RP : ℕ
  NC : ℕ
  ex : ℕ → ℕ
  es : ℕ → ℕ
  ep : ℕ → ℕ
  /-- Child `c`'s leanXMSS list is gap-walked (one mark). -/
  mx : ℕ → Bool
  /-- Child `c`'s leanSPHINCS list is gap-walked (one mark). -/
  ms : ℕ → Bool
  /-- Child `c`'s leanPCS list is gap-walked (one mark). -/
  mp : ℕ → Bool

namespace Segs

variable (S : Segs)

/-- The raw writers: leanXMSS signatures, leanSPHINCS signatures, leanPCS statements. -/
abbrev raws : ℕ := S.RX + S.RS + S.RP

/-- Child `c`'s base: the writers before its segment. -/
def a : ℕ → ℕ
  | 0 => S.raws
  | c + 1 => a c + (S.ex c + S.es c + S.ep c)

theorem a_mono : Monotone S.a := monotone_nat_of_le_succ fun c => by simp [a]

theorem a_succ (c : ℕ) : S.a (c + 1) = S.a c + (S.ex c + S.es c + S.ep c) := rfl

/-- The child whose segment holds the writer `m`. -/
noncomputable def kid (m : ℕ) : ℕ := ((List.range S.NC).find? fun c => decide (m < S.a (c + 1))).getD 0

/-- The region of the writer `m`: `0` leanXMSS, `1` leanSPHINCS, `2` leanPCS. -/
noncomputable def region (m : ℕ) : ℕ :=
  if m < S.RX then 0 else if m < S.RX + S.RS then 1 else if m < S.raws then 2 else
  if m - S.a (S.kid m) < S.ex (S.kid m) then 0
  else if m - S.a (S.kid m) < S.ex (S.kid m) + S.es (S.kid m) then 1 else 2

/-- **The mark writer `m` stores**, as a log: its index, but a gap-walked list's first index along
the list (`child_claim_list_mono` marks every claim with the list's base). -/
noncomputable def wmark (m : ℕ) : ℕ :=
  if m < S.raws then m else
  if m - S.a (S.kid m) < S.ex (S.kid m) then (if S.mx (S.kid m) then S.a (S.kid m) else m)
  else if m - S.a (S.kid m) < S.ex (S.kid m) + S.es (S.kid m) then
    (if S.ms (S.kid m) then S.a (S.kid m) + S.ex (S.kid m) else m)
  else (if S.mp (S.kid m) then S.a (S.kid m) + S.ex (S.kid m) + S.es (S.kid m) else m)

theorem seg_exists {m : ℕ} (h0 : S.a 0 ≤ m) :
    ∀ n, m < S.a n → ∃ c, c < n ∧ S.a c ≤ m ∧ m < S.a (c + 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h1
    by_cases hn : m < S.a n
    · obtain ⟨c, hc, h⟩ := ih hn
      exact ⟨c, by omega, h⟩
    · exact ⟨n, by omega, by omega, h1⟩

theorem kid_spec {m : ℕ} (h0 : S.a 0 ≤ m) (h1 : m < S.a S.NC) :
    S.kid m < S.NC ∧ S.a (S.kid m) ≤ m ∧ m < S.a (S.kid m + 1) := by
  obtain ⟨c, hc, hc1, hc2⟩ := S.seg_exists h0 S.NC h1
  have := find_first S.a_mono hc hc1 hc2
  unfold kid
  rw [this]
  exact ⟨hc, hc1, hc2⟩

theorem kid_eq {c m : ℕ} (hc : c < S.NC) (h1 : S.a c ≤ m) (h2 : m < S.a (c + 1)) :
    S.kid m = c := find_first S.a_mono hc h1 h2

theorem a0_le (c : ℕ) : S.raws ≤ S.a c := S.a_mono (Nat.zero_le c)

/-- A raw writer's mark is its index. -/
theorem wmark_raw {m : ℕ} (h : m < S.raws) : S.wmark m = m := by
  unfold wmark; rw [ite_pos' h]

/-- A child's leanXMSS writer's mark. -/
theorem wmark_x {c m : ℕ} (hc : c < S.NC) (h1 : S.a c ≤ m) (h2 : m < S.a c + S.ex c) :
    S.wmark m = if S.mx c then S.a c else m := by
  have h0 : S.raws ≤ S.a c := S.a0_le c
  have hk := S.kid_eq (m := m) hc h1 (by rw [S.a_succ]; omega)
  have e1 : ¬ m < S.raws := by omega
  have e2 : m - S.a c < S.ex c := by omega
  unfold wmark; rw [ite_neg' e1, hk, ite_pos' e2]

/-- A child's leanSPHINCS writer's mark. -/
theorem wmark_s {c m : ℕ} (hc : c < S.NC) (h1 : S.a c + S.ex c ≤ m)
    (h2 : m < S.a c + S.ex c + S.es c) :
    S.wmark m = if S.ms c then S.a c + S.ex c else m := by
  have h0 : S.raws ≤ S.a c := S.a0_le c
  have hk := S.kid_eq (m := m) hc (by omega) (by rw [S.a_succ]; omega)
  have e1 : ¬ m < S.raws := by omega
  have e2 : ¬ m - S.a c < S.ex c := by omega
  have e3 : m - S.a c < S.ex c + S.es c := by omega
  unfold wmark; rw [ite_neg' e1, hk, ite_neg' e2, ite_pos' e3]

/-- A child's leanPCS writer's mark. -/
theorem wmark_p {c m : ℕ} (hc : c < S.NC) (h1 : S.a c + S.ex c + S.es c ≤ m)
    (h2 : m < S.a (c + 1)) :
    S.wmark m = if S.mp c then S.a c + S.ex c + S.es c else m := by
  have h0 : S.raws ≤ S.a c := S.a0_le c
  have hk := S.kid_eq (m := m) hc (by omega) h2
  have e1 : ¬ m < S.raws := by omega
  have e2 : ¬ m - S.a c < S.ex c := by omega
  have e3 : ¬ m - S.a c < S.ex c + S.es c := by omega
  unfold wmark; rw [ite_neg' e1, hk, ite_neg' e2, ite_neg' e3]

/-- **A writer's mark lies in its own list's range**: at most its index, and at least the
list's first index (a raw writer's list is itself). -/
theorem wmark_range {m : ℕ} (hm : m < S.a S.NC) :
    S.wmark m ≤ m ∧ (m < S.raws → S.wmark m = m) ∧
      (S.raws ≤ m → S.a (S.kid m) ≤ S.wmark m ∧ S.kid m < S.NC ∧ S.a (S.kid m) ≤ m ∧
        m < S.a (S.kid m + 1)) := by
  by_cases hr : m < S.raws
  · rw [S.wmark_raw hr]; exact ⟨le_rfl, fun _ => rfl, fun h => absurd h (by omega)⟩
  · obtain ⟨hc, h1, h2⟩ := S.kid_spec (m := m) (by rw [Segs.a.eq_1]; omega) hm
    set c := S.kid m
    have hs := S.a_succ c
    have key : S.a c ≤ S.wmark m ∧ S.wmark m ≤ m := by
      by_cases hx : m < S.a c + S.ex c
      · rw [S.wmark_x hc h1 hx]; split <;> omega
      · by_cases hy : m < S.a c + S.ex c + S.es c
        · rw [S.wmark_s hc (by omega) hy]; split <;> omega
        · rw [S.wmark_p hc (by omega) h2]; split <;> omega
    exact ⟨key.2, fun h => absurd h hr, fun _ => ⟨key.1, hc, h1, h2⟩⟩

/-- **The writer of a mark in child `c`'s segment** lies in that segment. -/
theorem wmark_seg {c m : ℕ} (hm : m < S.a S.NC) (hc : c < S.NC) (h1 : S.a c ≤ S.wmark m)
    (h2 : S.wmark m < S.a (c + 1)) : S.a c ≤ m ∧ m < S.a (c + 1) := by
  obtain ⟨hle, hraw, hkid⟩ := S.wmark_range hm
  have h0 := S.a0_le c
  by_cases hr : m < S.raws
  · rw [hraw hr] at h1; omega
  · obtain ⟨hk1, hkc, hk2, hk3⟩ := hkid (by omega)
    set k := S.kid m
    rcases Nat.lt_trichotomy k c with h | h | h
    · have := S.a_mono (show k + 1 ≤ c by omega); omega
    · subst h; exact ⟨hk2, hk3⟩
    · have := S.a_mono (show c + 1 ≤ k by omega); omega

/-- A writer whose mark is a raw writer's index is that raw writer. -/
theorem wmark_raw_eq {m : ℕ} (hm : m < S.a S.NC) (h : S.wmark m < S.raws) :
    S.wmark m = m := by
  obtain ⟨-, hraw, hkid⟩ := S.wmark_range hm
  by_cases hr : m < S.raws
  · exact hraw hr
  · have := (hkid (by omega)).1
    have := S.a0_le (S.kid m)
    omega

/-! ### The region of a writer -/

/-- The raw writers' regions: leanXMSS, then leanSPHINCS, then leanPCS. -/
theorem region_raw (m : ℕ) :
    (m < S.RX → S.region m = 0) ∧ (S.RX ≤ m → m < S.RX + S.RS → S.region m = 1) ∧
      (S.RX + S.RS ≤ m → m < S.raws → S.region m = 2) := by
  have hraws : S.raws = S.RX + S.RS + S.RP := rfl
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> unfold Segs.region
  · rw [ite_pos' h]
  · rw [ite_neg' (show ¬ m < S.RX by omega), ite_pos' h2]
  · rw [ite_neg' (show ¬ m < S.RX by omega), ite_neg' (show ¬ m < S.RX + S.RS by omega), ite_pos' h2]

/-- A raw writer of a region is one of that region's raw checks. -/
theorem raw_of_region {m : ℕ} (hm : m < S.raws) :
    (S.region m = 0 → m < S.RX) ∧ (S.region m = 1 → S.RX ≤ m ∧ m < S.RX + S.RS) ∧
      (S.region m = 2 → S.RX + S.RS ≤ m) := by
  have hraws : S.raws = S.RX + S.RS + S.RP := rfl
  obtain ⟨r0, r1, r2⟩ := S.region_raw m
  by_cases h0 : m < S.RX
  · rw [r0 h0]; omega
  · by_cases h1 : m < S.RX + S.RS
    · rw [r1 (by omega) h1]; omega
    · rw [r2 (by omega) hm]; omega

/-- **The region of a writer in child `c`'s segment**: its leanXMSS entries, then its leanSPHINCS
ones, then its leanPCS ones. -/
theorem region_kid {c m : ℕ} (hc : c < S.NC) (h1 : S.a c ≤ m) (h2 : m < S.a (c + 1)) :
    (S.region m = 0 ↔ m < S.a c + S.ex c) ∧
      (S.region m = 1 ↔ S.a c + S.ex c ≤ m ∧ m < S.a c + S.ex c + S.es c) ∧
      (S.region m = 2 ↔ S.a c + S.ex c + S.es c ≤ m) := by
  have hraws : S.raws = S.RX + S.RS + S.RP := rfl
  have h0 : S.raws ≤ S.a c := S.a0_le c
  have hk : S.kid m = c := S.kid_eq hc h1 h2
  have hs := S.a_succ c
  have hr : S.region m = if m - S.a c < S.ex c then 0
      else if m - S.a c < S.ex c + S.es c then 1 else 2 := by
    unfold Segs.region
    rw [ite_neg' (show ¬ m < S.RX by omega), ite_neg' (show ¬ m < S.RX + S.RS by omega),
      ite_neg' (show ¬ m < S.raws by omega), hk]
  by_cases hx : m - S.a c < S.ex c
  · rw [hr, ite_pos' hx]
    exact ⟨⟨fun _ => by omega, fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun h => by omega⟩,
      ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
  · rw [hr, ite_neg' hx]
    by_cases hy : m - S.a c < S.ex c + S.es c
    · rw [ite_pos' hy]
      exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩,
        ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
    · rw [ite_neg' hy]
      exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
        ⟨fun h => absurd h (by decide), fun h => by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩

/-- **Two writers of one mark are in one region**: the later is along a gap-walked list, which holds the
earlier. -/
theorem region_eq_of_wmark {m₁ m₂ : ℕ} (h12 : m₁ < m₂) (hm : m₂ < S.a S.NC)
    (he : S.wmark m₁ = S.wmark m₂) : S.region m₁ = S.region m₂ := by
  have hle := (S.wmark_range (m := m₁) (by omega)).1
  by_cases hr : m₂ < S.raws
  · rw [S.wmark_raw hr] at he; omega
  · obtain ⟨hc, h1, h2⟩ := S.kid_spec (m := m₂) (by rw [Segs.a.eq_1]; omega) hm
    set c := S.kid m₂
    have hs := S.a_succ c
    by_cases hx : m₂ < S.a c + S.ex c
    · rw [S.wmark_x hc h1 hx] at he
      have h1' : S.a c ≤ m₁ := by split at he <;> omega
      rw [(S.region_kid hc h1' (by omega)).1.mpr (by omega), (S.region_kid hc h1 h2).1.mpr hx]
    · by_cases hy : m₂ < S.a c + S.ex c + S.es c
      · rw [S.wmark_s hc (by omega) hy] at he
        have h1' : S.a c + S.ex c ≤ m₁ := by split at he <;> omega
        rw [(S.region_kid hc (by omega) (by omega)).2.1.mpr ⟨h1', by omega⟩,
          (S.region_kid hc h1 h2).2.1.mpr ⟨by omega, hy⟩]
      · rw [S.wmark_p hc (by omega) h2] at he
        have h1' : S.a c + S.ex c + S.es c ≤ m₁ := by split at he <;> omega
        rw [(S.region_kid hc (by omega) (by omega)).2.2.mpr h1', (S.region_kid hc h1 h2).2.2.mpr (by omega)]

end Segs

theorem region_le (S : Segs) (m : ℕ) : S.region m ≤ 2 := by
  unfold Segs.region; split_ifs <;> omega

/-! ## The regions on the tables' line -/

/-- Region `r`'s table: `0` leanXMSS, `1` leanSPHINCS, else leanPCS. -/
def regionTab (lxt lst lpt : E) (r : ℕ) : E := if r = 0 then lxt else if r = 1 then lst else lpt

/-- Region `r`'s first slot on the tables' line: `X` leanXMSS slots, then `Y` leanSPHINCS slots, then the
leanPCS slots. -/
def regionLo (X Y r : ℕ) : ℕ := if r = 0 then 0 else if r = 1 then X else X + Y

/-- Region `r`'s number of slots. -/
def regionLen (X Y Z r : ℕ) : ℕ := if r = 0 then X else if r = 1 then Y else Z

/-- The three regions, in line order. -/
theorem region_cases (X Y Z : ℕ) {r : ℕ} (hr : r ≤ 2) :
    (r = 0 ∧ regionLo X Y r = 0 ∧ regionLen X Y Z r = X) ∨
      (r = 1 ∧ regionLo X Y r = X ∧ regionLen X Y Z r = Y) ∨
      (r = 2 ∧ regionLo X Y r = X + Y ∧ regionLen X Y Z r = Z) := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

/-- **Slot `s` of region `r` is the line's slot `regionLo r + s`**, in the region's table. -/
theorem lineAt_region (lxt lst lpt : E) {X Y Z r s : ℕ} (hr : r ≤ 2) (hs : s < regionLen X Y Z r) :
    lineAt lxt lst lpt X Y (regionLo X Y r + s) = (regionTab lxt lst lpt r, s) := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · rw [show regionLo X Y 0 = 0 from rfl, Nat.zero_add]; exact lineAt_x hs
  · exact lineAt_s hs
  · exact lineAt_p

/-- The slot `s` of the tables' line lies in the region `r`: `LXS` leanXMSS slots, then `LSS` leanSPHINCS
slots, then `LPS` leanPCS slots. -/
def InRegion (LXS LSS LPS : ℕ) (r s : ℕ) : Prop :=
  regionLo LXS LSS r ≤ s ∧ s < regionLo LXS LSS r + regionLen LXS LSS LPS r

/-- The slot of a writer lies in its region's range, and conversely. -/
theorem inRegion_iff {X Y Z r s : ℕ} (h : InRegion X Y Z r s) (hr : r ≤ 2) :
    (s < X ↔ r = 0) ∧ (X ≤ s ∧ s < X + Y ↔ r = 1) ∧ (X + Y ≤ s ∧ s < X + Y + Z ↔ r = 2) := by
  obtain ⟨h1, h2⟩ := h
  rcases region_cases X Y Z hr with ⟨rfl, l, n⟩ | ⟨rfl, l, n⟩ | ⟨rfl, l, n⟩ <;>
    rw [l] at h1 h2 <;> rw [n] at h2 <;> omega

/-! ## The writers -/

/-- **A window of the table at `t`**, of `n` slots, at the offset `p` in cells: inside the table, its claim's
`CLAIM_CELLS` cells with a zero top limb, then the mark `mk`. -/
structure WindowAt (rd : Reader) (t : E) (n p : ℕ) (mk : E) : Prop where
  fits : p + slotCells ≤ slotCells * n
  mark : LoadHolds rd t (p + claimCells) mk
  tops : ∀ c < claimCells, ∃ w, LoadHolds rd t (p + c) w ∧ w.limb 2 = 0

/-- A window's slot is one of its table's. -/
theorem WindowAt.slot_lt {rd : Reader} {t mk : E} {n p : ℕ} (h : WindowAt rd t n p mk) :
    p / slotCells < n := by
  have := h.fits
  simp only [slotCells] at this ⊢
  omega

theorem markE_limb (k : ℕ) : (markE * gen ^ k).limb 0 = addressOfIndex k ∧
    (markE * gen ^ k).limb 2 = addressOfIndex k := by
  rw [gen_pow_eq_ofK]
  constructor <;> · rw [show markE = E.ofLimbs 1 0 1 from rfl, ofLimbs_mul_ofK]; simp

/-- **A mark's top limb is not zero.** -/
theorem markE_top (k : ℕ) : (markE * gen ^ k).limb 2 ≠ 0 := by
  rw [(markE_limb k).2]; exact pow_ne_zero _ Parameters.g_ne_zero

theorem markE_inj {a b : ℕ} (ha : a < 2 ^ 34) (hb : b < 2 ^ 34) (h : markE * gen ^ a = markE * gen ^ b) :
    a = b := by
  refine gen_pow_inj' ha hb ?_
  rw [gen_pow_eq_ofK, gen_pow_eq_ofK, ← (markE_limb a).1, ← (markE_limb b).1, h]

/-- **What the writers establish**, for the three claim tables and the writers' offsets `p`, each in its
region's table: writer `m`'s window (`WindowAt`) holds its mark `MARK · g^(wmark m)`, and writers of one mark (a
gap-walked list) are at least a slot apart, in order. -/
structure Windows (rd : Reader) (lxt lst lpt : E) (S : Segs) (LXS LSS LPS : ℕ) (p : ℕ → ℕ) : Prop where
  win : ∀ m < LXS + LSS + LPS, WindowAt rd (regionTab lxt lst lpt (S.region m))
    (regionLen LXS LSS LPS (S.region m)) (p m) (markE * gen ^ S.wmark m)
  mono : ∀ m₁ m₂, m₁ < m₂ → m₂ < LXS + LSS + LPS → S.wmark m₁ = S.wmark m₂ → p m₁ + slotCells ≤ p m₂
  total : S.a S.NC = LXS + LSS + LPS
  small : LXS + LSS + LPS < 2 ^ 34

/-- Writer `m`'s offset on the tables' line, in cells: its region's cells before it, then its offset in its
table. -/
noncomputable def lineOff (S : Segs) (X Y : ℕ) (p : ℕ → ℕ) (m : ℕ) : ℕ := slotCells * regionLo X Y (S.region m) + p m

/-- Writer `m`'s slot on the tables' line: its region's slots before it, then its offset in its table, in
slots. -/
noncomputable def lineSlot (S : Segs) (X Y : ℕ) (p : ℕ → ℕ) (m : ℕ) : ℕ := regionLo X Y (S.region m) + p m / slotCells

namespace Windows

variable {rd : Reader} {lxt lst lpt : E} {S : Segs} {LXS LSS LPS : ℕ} {p : ℕ → ℕ}

theorem wmark_lt (W : Windows rd lxt lst lpt S LXS LSS LPS p) {m : ℕ} (hm : m < LXS + LSS + LPS) :
    S.wmark m < LXS + LSS + LPS :=
  lt_of_le_of_lt (S.wmark_range (by rw [W.total]; exact hm)).1 hm

/-- A window does not start inside another of its table: its mark would be one of the other's claim cells. -/
private theorem not_inside (W : Windows rd lxt lst lpt S LXS LSS LPS p) {m₁ m₂ : ℕ}
    (h₁ : m₁ < LXS + LSS + LPS) (h₂ : m₂ < LXS + LSS + LPS) (hr : S.region m₁ = S.region m₂) :
    ¬(p m₁ < p m₂ ∧ p m₂ < p m₁ + slotCells) := by
  rintro ⟨hlt, hge⟩
  obtain ⟨w, hw, h0⟩ := (W.win m₂ h₂).tops (p m₁ + claimCells - p m₂)
    (by simp only [slotCells, claimCells] at *; omega)
  rw [show p m₂ + (p m₁ + claimCells - p m₂) = p m₁ + claimCells by
    simp only [slotCells, claimCells] at *; omega, ← hr] at hw
  exact markE_top _ (by rw [loadHolds_unique (W.win m₁ h₁).mark hw]; exact h0)

/-- **The windows of one table are pairwise disjoint.** -/
theorem apart (W : Windows rd lxt lst lpt S LXS LSS LPS p) : ∀ m₁ < LXS + LSS + LPS,
    ∀ m₂ < LXS + LSS + LPS, m₁ ≠ m₂ → S.region m₁ = S.region m₂ →
      p m₁ + slotCells ≤ p m₂ ∨ p m₂ + slotCells ≤ p m₁ := by
  intro m₁ h₁ m₂ h₂ hne hr
  by_contra hcon
  rcases Nat.lt_trichotomy (p m₁) (p m₂) with h | h | h
  · exact W.not_inside h₁ h₂ hr ⟨h, by omega⟩
  · have hs := W.small
    have hk := (W.win m₂ h₂).mark
    rw [← hr, ← h] at hk
    have hmk : S.wmark m₁ = S.wmark m₂ := markE_inj (by have := W.wmark_lt h₁; omega)
      (by have := W.wmark_lt h₂; omega) (loadHolds_unique (W.win m₁ h₁).mark hk)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := W.mono m₁ m₂ hlt h₂ hmk; omega
    · have := W.mono m₂ m₁ hlt h₁ hmk.symm; omega
  · exact W.not_inside h₂ h₁ hr.symm ⟨h, by omega⟩

/-- **Every window sits on a slot of its table**: on the tables' line (`lineOff`) there are as many windows as
slots, disjoint, each inside its region. -/
theorem dvd (W : Windows rd lxt lst lpt S LXS LSS LPS p) {m : ℕ} (hm : m < LXS + LSS + LPS) :
    slotCells * (p m / slotCells) = p m := by
  have hd : slotCells ∣ lineOff S LXS LSS p m := by
    refine dvd_of_packed (by decide) (fun i hi j hj hij => ?_) (fun i hi => ?_) hm
    · by_cases hr : S.region i = S.region j
      · rcases W.apart i hi j hj hij hr with h | h
        · exact Or.inl (by unfold lineOff; rw [hr]; omega)
        · exact Or.inr (by unfold lineOff; rw [hr]; omega)
      · have fi := (W.win i hi).fits
        have fj := (W.win j hj).fits
        unfold lineOff
        rcases region_cases LXS LSS LPS (region_le S i) with ⟨ri, li, ni⟩ | ⟨ri, li, ni⟩ | ⟨ri, li, ni⟩ <;>
          rcases region_cases LXS LSS LPS (region_le S j) with ⟨rj, lj, nj⟩ | ⟨rj, lj, nj⟩ | ⟨rj, lj, nj⟩ <;>
          rw [li, lj] <;> rw [ni] at fi <;> rw [nj] at fj <;> simp only [slotCells] at fi fj ⊢ <;> omega
    · have fi := (W.win i hi).fits
      unfold lineOff
      rcases region_cases LXS LSS LPS (region_le S i) with ⟨-, li, ni⟩ | ⟨-, li, ni⟩ | ⟨-, li, ni⟩ <;>
        rw [li] <;> rw [ni] at fi <;> simp only [slotCells] at fi ⊢ <;> omega
  have hd' : slotCells ∣ slotCells * regionLo LXS LSS (S.region m) + p m := hd
  exact Nat.mul_div_cancel' ((Nat.dvd_add_right (Nat.dvd_mul_right _ _)).mp hd')

end Windows

/-- The mark cell of slot `s` of the tables' line holds `w`. -/
def MarkHolds (rd : Reader) (lxt lst lpt : E) (X Y s : ℕ) (w : E) : Prop :=
  LoadHolds rd (lineAt lxt lst lpt X Y s).1 (slotCells * (lineAt lxt lst lpt X Y s).2 + claimCells) w

theorem MarkHolds.unique {rd : Reader} {lxt lst lpt w w' : E} {X Y s : ℕ}
    (h : MarkHolds rd lxt lst lpt X Y s w) (h' : MarkHolds rd lxt lst lpt X Y s w') : w = w' :=
  loadHolds_unique h h'

theorem markCell_of {rd : Reader} {lxt lst lpt w : E} {X Y s : ℕ} (h : MarkHolds rd lxt lst lpt X Y s w) :
    markCell rd lxt lst lpt X Y s = w := by
  unfold markCell; rw [cellAt_eq_memAt]; exact memAt_of_load h

/-- **The writers in slots**: writer `m` stores its mark in the slot `sl m` of the tables' line, in its
region, and writers of one mark have strictly increasing slots. -/
structure Writers (rd : Reader) (lxt lst lpt : E) (S : Segs) (LXS LSS LPS : ℕ) (sl : ℕ → ℕ) : Prop where
  wr : ∀ m < LXS + LSS + LPS, MarkHolds rd lxt lst lpt LXS LSS (sl m) (markE * gen ^ S.wmark m)
  reg : ∀ m < LXS + LSS + LPS, InRegion LXS LSS LPS (S.region m) (sl m)
  mono : ∀ m₁ m₂, m₁ < m₂ → m₂ < LXS + LSS + LPS → S.wmark m₁ = S.wmark m₂ → sl m₁ < sl m₂
  total : S.a S.NC = LXS + LSS + LPS
  small : LXS + LSS + LPS < 2 ^ 34

/-- **Windows are writers of slots.** -/
theorem Windows.writers {rd : Reader} {lxt lst lpt : E} {S : Segs} {LXS LSS LPS : ℕ} {p : ℕ → ℕ}
    (W : Windows rd lxt lst lpt S LXS LSS LPS p) :
    Writers rd lxt lst lpt S LXS LSS LPS (lineSlot S LXS LSS p) := by
  have hsl : ∀ m < LXS + LSS + LPS, p m / slotCells < regionLen LXS LSS LPS (S.region m) := fun m hm => by
    have := (W.win m hm).fits
    simp only [slotCells] at this ⊢
    omega
  refine ⟨fun m hm => ?_, fun m hm => ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (hsl m hm) _⟩,
    fun m₁ m₂ h12 hm₂ hmk => ?_, W.total, W.small⟩
  · have hk := (W.win m hm).mark
    rw [← W.dvd hm] at hk
    unfold MarkHolds lineSlot
    rw [lineAt_region lxt lst lpt (region_le S m) (hsl m hm)]
    exact hk
  · have hr := S.region_eq_of_wmark h12 (by rw [W.total]; exact hm₂) hmk
    have := W.mono m₁ m₂ h12 hm₂ hmk
    unfold lineSlot
    rw [hr]
    simp only [slotCells] at this ⊢
    omega

namespace Writers

variable {rd : Reader} {lxt lst lpt : E} {S : Segs} {LXS LSS LPS : ℕ} {sl : ℕ → ℕ}

theorem lt (W : Writers rd lxt lst lpt S LXS LSS LPS sl) {m : ℕ} (hm : m < LXS + LSS + LPS) :
    sl m < LXS + LSS + LPS := by
  obtain ⟨-, h⟩ := W.reg m hm
  rcases region_cases LXS LSS LPS (region_le S m) with ⟨-, l, n⟩ | ⟨-, l, n⟩ | ⟨-, l, n⟩ <;>
    rw [l, n] at h <;> omega

theorem wmark_lt (W : Writers rd lxt lst lpt S LXS LSS LPS sl) {m : ℕ} (hm : m < LXS + LSS + LPS) :
    S.wmark m < LXS + LSS + LPS :=
  lt_of_le_of_lt (S.wmark_range (by rw [W.total]; exact hm)).1 hm

/-- **No two writers share a slot.** -/
theorem inj (W : Writers rd lxt lst lpt S LXS LSS LPS sl) :
    ∀ m₁ < LXS + LSS + LPS, ∀ m₂ < LXS + LSS + LPS, sl m₁ = sl m₂ → m₁ = m₂ := by
  intro m₁ h₁ m₂ h₂ h
  have hs := W.small
  have e1 := W.wr m₁ h₁
  rw [h] at e1
  have hmk : S.wmark m₁ = S.wmark m₂ :=
    markE_inj (by have := W.wmark_lt h₁; omega) (by have := W.wmark_lt h₂; omega) (e1.unique (W.wr m₂ h₂))
  rcases Nat.lt_trichotomy m₁ m₂ with hlt | heq | hlt
  · have := W.mono m₁ m₂ hlt h₂ hmk; omega
  · exact heq
  · have := W.mono m₂ m₁ hlt h₁ hmk.symm; omega

/-- **Every slot has its writer** (pigeonhole: as many writers as slots). -/
theorem onto (W : Writers rd lxt lst lpt S LXS LSS LPS sl) :
    ∀ s < LXS + LSS + LPS, ∃ m < LXS + LSS + LPS, sl m = s := by
  intro s hs
  obtain ⟨m, ⟨hm, hms⟩, -⟩ := cover_of_writeOnce (N := LXS + LSS + LPS) (M := LXS + LSS + LPS)
    (slot := sl) (mark := sl) (mem := id) (fun m hm => W.lt hm) W.inj (fun _ _ => rfl) le_rfl s hs
  exact ⟨m, hm, hms⟩

/-- The writer of a raw writer's mark is that raw writer: a slot holding the mark `m`,
`m < RX + RS + RP`, is writer `m`'s. -/
theorem uniq_raw (W : Writers rd lxt lst lpt S LXS LSS LPS sl) {s m : ℕ} (hs : s < LXS + LSS + LPS)
    (hm : m < S.raws) (hl : MarkHolds rd lxt lst lpt LXS LSS s (markE * gen ^ m)) : s = sl m := by
  have hsm := W.small
  have hT := W.total
  have ha := S.a0_le S.NC
  obtain ⟨m', hm', rfl⟩ := W.onto s hs
  have hmk : S.wmark m' = m :=
    markE_inj (by have := W.wmark_lt hm'; omega) (by omega) ((W.wr m' hm').unique hl)
  have := S.wmark_raw_eq (by rw [hT]; exact hm') (by omega)
  rw [← hmk, this]

end Writers

/-- The mark in slot `s` of the tables' line, as a log. -/
noncomputable def markAt (rd : Reader) (lxt lst lpt : E) (X Y s : ℕ) : ℕ := gLog (markCell rd lxt lst lpt X Y s)

theorem gLog_mark {k : ℕ} (hk : k < 2 ^ 34) : gLog (markE * gen ^ k) = k := by
  conv_rhs => rw [← gLog_gen_pow hk]
  unfold gLog
  rw [(markE_limb k).1, gen_pow_eq_ofK, limb_ofK]
  simp

theorem markAt_sl {rd : Reader} {lxt lst lpt : E} {S : Segs} {X Y Z : ℕ} {sl : ℕ → ℕ}
    (W : Writers rd lxt lst lpt S X Y Z sl) {m : ℕ} (hm : m < X + Y + Z) :
    markAt rd lxt lst lpt X Y (sl m) = S.wmark m := by
  have := W.wmark_lt hm
  have := W.small
  unfold markAt; rw [markCell_of (W.wr m hm), gLog_mark (by omega)]

/-- **The slot of a raw writer's mark** is its writer's. -/
theorem slot_raw {rd : Reader} {lxt lst lpt : E} {S : Segs} {X Y Z : ℕ} {sl : ℕ → ℕ}
    (W : Writers rd lxt lst lpt S X Y Z sl) {t m : ℕ} (ht : t < X + Y + Z) (hm : m < S.raws)
    (h : markAt rd lxt lst lpt X Y t = m) : t = sl m := by
  obtain ⟨m', hm', rfl⟩ := W.onto t ht
  rw [markAt_sl W hm'] at h
  have := S.wmark_raw_eq (by rw [W.total]; exact hm') (by omega)
  rw [← h, this]

end
end LeanVM.Guest.B1.Main

/-!
# The children's records

`KidStepC` (`main_loop7`'s and `main_loop8`'s iterations) names the calls; with the digest family's statements
(`child_claim_list_digest_sound`, `statement_digest_sound`) each child's records are values
(`KidRec`) with their facts (`KidOk`): its three lists, each its entries' offsets and cells, each
cell's top limb zero, and its digest (`KidList`), its DA digest's cells at `da_digests · g^(2c)`,
its statement's digest at `child_pi`, its proof's check, and the running counts.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

/-- A child's records. -/
structure KidRec where
  base : E
  cx0 : E
  cx1 : E
  cs0 : E
  cs1 : E
  cp0 : E
  cp1 : E
  d0 : E
  d1 : E
  p0 : E
  p1 : E
  ex : ℕ
  es : ℕ
  ep : ℕ
  /-- The offsets of its leanXMSS claims in the leanXMSS table, in cells. -/
  px : ℕ → ℕ
  cellsx : List E
  /-- The offsets of its leanSPHINCS claims in the leanSPHINCS table, in cells. -/
  ps : ℕ → ℕ
  cellss : List E
  /-- The offsets of its leanPCS statements in the leanPCS table, in cells. -/
  pp : ℕ → ℕ
  cellsp : List E
  defer : List E
  /-- The leanXMSS list is gap-walked (`child_claim_list_mono`): one mark, its offsets a slot apart. -/
  mx : Bool
  /-- The leanSPHINCS list is gap-walked. -/
  ms : Bool
  /-- The leanPCS list is gap-walked. -/
  mp : Bool

/-- The slot of its leanXMSS claim `j`, the offset a slot's (`Windows.dvd`). -/
def KidRec.ox (k : KidRec) (j : ℕ) : ℕ := k.px j / slotCells

/-- The slot of its leanSPHINCS claim `j`. -/
def KidRec.os (k : KidRec) (j : ℕ) : ℕ := k.ps j / slotCells

/-- The slot of its leanPCS statement `j`. -/
def KidRec.op (k : KidRec) (j : ℕ) : ℕ := k.pp j / slotCells

/-- **A child's list rebuilt in a table**: `n` entries of `claimCells` cells, entry `j` at the offset `o j`
of the table at `table`, in cells, inside the table of `limit`'s log slots (`SlotFits`), its mark after its
cells: the list's first mark `base` along a gap walk (`mono`, the offsets a slot apart), else `base · g^j`; the
entries' cells `cells`, their digest `(d0, d1)`, their top limbs zero. -/
structure KidList (rd : Reader) (table base limit : E) (n : ℕ) (mono : Bool)
    (o : ℕ → ℕ) (cells : List E) (d0 d1 : E) : Prop where
  len : cells.length = claimCells * n
  entry : ∀ j < n, SlotFits limit (o j) ∧
    LoadHolds rd table (o j + claimCells) (base * gen ^ (if mono then 0 else j)) ∧
    ∀ i < claimCells, LoadHolds rd table (o j + i) (cells.getD (claimCells * j + i) 0)
  mono : mono = true → ∀ i j, i < j → j < n → o i + slotCells ≤ o j
  dig : [d0, d1] = digestCells (keccak256 (cellsBytes cells))
  tops : ∀ x ∈ cells, x.limb 2 = 0

/-- Along a gap walk the entries' slots increase. -/
theorem KidList.slot_mono {rd : Reader} {table base limit d0 d1 : E} {n : ℕ} {mono : Bool} {o : ℕ → ℕ}
    {cells : List E} (hl : KidList rd table base limit n mono o cells d0 d1) (hm : mono = true) {i j : ℕ}
    (hij : i < j) (hj : j < n) : o i / slotCells < o j / slotCells := by
  have := hl.mono hm i j hij hj
  simp only [slotCells] at this ⊢
  omega

/-- **What child `c` establishes.** -/
structure KidOk (C : CallRel) (rd : Reader) (σ : Val) (c : ℕ) (k : KidRec) : Prop where
  base : LoadHolds rd (σ (.n (val% «main» "written"))) c k.base
  next : LoadHolds rd (σ (.n (val% «main» "written"))) (c + 1)
    (k.base * (gen ^ k.ex * gen ^ k.es * gen ^ k.ep))
  bounds : k.ex < 2 ^ 32 ∧ k.es < 2 ^ 32 ∧ k.ep < 2 ^ 32
  /-- Its leanXMSS list, in the table of `lx_slots`' log slots. -/
  xlist : KidList rd (σ (.n (val% «main» "lx_table"))) k.base
    (σ (.n (val% «main» "lx_slots_g"))) k.ex k.mx k.px k.cellsx k.cx0 k.cx1
  /-- Its leanSPHINCS list, in the table of `lean_sphincs_slots`' log slots. -/
  slist : KidList rd (σ (.n (val% «main» "lean_sphincs_table")))
    (k.base * gen ^ k.ex) (σ (.n (val% «main» "lean_sphincs_slots_g"))) k.es k.ms k.ps k.cellss k.cs0 k.cs1
  /-- Its leanPCS list, in the table of `pc_slots`' log slots. -/
  plist : KidList rd (σ (.n (val% «main» "pc_table")))
    (k.base * gen ^ k.ex * gen ^ k.es) (σ (.n (val% «main» "pc_slots_g"))) k.ep k.mp k.pp k.cellsp k.cp0 k.cp1
  da0 : LoadHolds rd (σ (.n (val% «main» "da_digests"))) (2 * c) k.d0
  da1 : LoadHolds rd (σ (.n (val% «main» "da_digests"))) (2 * c + 1) k.d1
  deflen : k.defer.length = 24
  defreads : ReadsAt rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) k.defer
  pdig : [k.p0, k.p1] = digestCells (keccak256
    (stmtBytes [σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]")), k.cx0, k.cx1, k.cs0, k.cs1,
      k.cp0, k.cp1, k.d0, k.d1] k.defer))
  pi0 : LoadHolds rd (σ (.n (val% «main» "child_pi"))) (2 * c) k.p0
  pi1 : LoadHolds rd (σ (.n (val% «main» "child_pi"))) (2 * c + 1) k.p1
  sub : C fn_idx% «verify_sub»
    [k.p0, k.p1, σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]")), σ (.n (val% «main» "g_squares")),
      σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c)] []

private theorem gen_pow_pow (q e : ℕ) : (gen ^ q) ^ e = gen ^ (e * q) := by rw [← pow_mul, mul_comm]

theorem loadHolds_gen_pow_iff {rd : Reader} {p : E} {c k : ℕ} {w : E} :
    LoadHolds rd (p * gen ^ c) k w ↔ LoadHolds rd p (c + k) w :=
  loadHolds_mul_gen_pow rd p c k w

/-- A rebuilt list's records, from `child_claim_list_digest`'s meaning. -/
theorem kidList_of_out {rd : Reader} {table base limit d0 d1 : E} {n : ℕ}
    (h : ChildListOut rd table base limit n [d0, d1]) :
    ∃ (mono : Bool) (o : ℕ → ℕ) (cells : List E), KidList rd table base limit n mono o cells d0 d1 := by
  obtain ⟨mono, o, cells, hl, hmono, hrec, hdig, htop⟩ := h
  exact ⟨mono, o, cells, hl, hrec, hmono, hdig, htop⟩

/-- **Each child's records**, given `child_claim_list_digest`'s statement. -/
theorem kid_rec {rd : Reader} (hm : MemOk rd)
    (hccl : Digest.child_claim_list_digest_sound_Spec) {σ : Val} (MF : MainFacts C rd σ) :
    ∀ c < lg σ 9, ∃ k : KidRec, KidOk C rd σ c k := by
  intro c hc
  obtain ⟨p0, p1, ⟨base, cx0, cx1, cs0, cs1, cp0, cp1, d0, d1, ex, es, ep, hb, hex, hes, hep, hcx,
    hcs, hcp, hd0, hd1, hsd, hp0, hp1, hnext⟩, hsub⟩ := MF.children c hc
  obtain ⟨mx, px, cellsx, hX⟩ :=
    kidList_of_out (hccl rd hm _ _ hcx ex (by omega) rfl)
  obtain ⟨ms, ps, cellss, hS⟩ :=
    kidList_of_out (hccl rd hm _ _ hcs es (by omega) rfl)
  obtain ⟨mp, pp, cellsp, hP⟩ :=
    kidList_of_out (hccl rd hm _ _ hcp ep (by omega) rfl)
  -- the statement's digest
  obtain ⟨defer, hdlen, hdefr, hpdig⟩ := (statement_digest_sound rd _ _ hsd)
  refine ⟨⟨base, cx0, cx1, cs0, cs1, cp0, cp1, d0, d1, p0, p1, ex, es, ep, px, cellsx, ps, cellss,
    pp, cellsp, defer, mx, ms, mp⟩, ?_⟩
  refine ⟨?_, ?_, ⟨hex, hes, hep⟩, hX, hS, hP, ?_, ?_, hdlen, ?_, hpdig.2, ?_, ?_, ?_⟩
  · have := loadHolds_gen_pow_iff.mp hb; simpa using this
  · have := loadHolds_gen_pow_iff.mp hnext; exact this
  · rw [gen_pow_pow] at hd0
    have := loadHolds_gen_pow_iff.mp hd0
    simpa using this
  · rw [gen_pow_pow] at hd1
    exact loadHolds_gen_pow_iff.mp hd1
  · rwa [gen_pow_pow] at hdefr
  · rw [gen_pow_pow] at hp0
    have := loadHolds_gen_pow_iff.mp hp0
    simpa using this
  · rw [gen_pow_pow] at hp1
    exact loadHolds_gen_pow_iff.mp hp1
  · rwa [gen_pow_pow] at hsub

end
end LeanVM.Guest.B1.Main
