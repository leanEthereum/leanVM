/-
  LeanVM.Guest.B1.Main.Kids

  What each child of `main` establishes, its records named: the digest family's statements
  applied to the calls of `main_loop4`, with `main_loop5`'s check of its proof.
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

The writers of the claim tables' marks are indexed by
`m < T`: the raw leanXMSS signatures (`m < RX`), the raw leanSPHINCS ones
(`RX ≤ m < RX + RS`), and child `c`'s claims, from its base `a c`: its leanXMSS claims, then its
leanSPHINCS ones (`Segs`). Writer `m` stores the mark `MARK · g^(wmark m)`: its index, except along a
gap-walked child list (`child_claim_list_mono`, `mx c`, `ms c`), whose claims all store the list's
first index.

A writer chooses an offset in cells into its scheme's table: a window of `SLOT_CELLS` cells, a claim's
`CLAIM_CELLS`, then its mark (`Windows`, the two tables one line, the leanXMSS table's `SLOT_CELLS LXS` cells
first, `LineHolds`). The claim's cells have a zero top limb, the mark not: so two windows less than a slot apart
would give one cell two values, and so would two different marks at one offset; along a gap-walked list the
offsets are at least a slot apart. So the windows are disjoint (`Windows.apart`), each lies in its region, and
there are as many as slots: each sits on a slot (`Windows.dvd`, `dvd_of_packed`).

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

/-- The writers' structure: raw signature counts, the children's counts and walks. -/
structure Segs where
  RX : ℕ
  RS : ℕ
  NC : ℕ
  ex : ℕ → ℕ
  es : ℕ → ℕ
  /-- Child `c`'s leanXMSS list is gap-walked (one mark). -/
  mx : ℕ → Bool
  /-- Child `c`'s leanSPHINCS list is gap-walked (one mark). -/
  ms : ℕ → Bool

namespace Segs

variable (S : Segs)

/-- Child `c`'s base: the writers before its segment. -/
def a : ℕ → ℕ
  | 0 => S.RX + S.RS
  | c + 1 => a c + (S.ex c + S.es c)

theorem a_mono : Monotone S.a := monotone_nat_of_le_succ fun c => by simp [a]

theorem a_succ (c : ℕ) : S.a (c + 1) = S.a c + (S.ex c + S.es c) := rfl

/-- The child whose segment holds the writer `m`. -/
noncomputable def kid (m : ℕ) : ℕ := ((List.range S.NC).find? fun c => decide (m < S.a (c + 1))).getD 0

/-- The region of the writer `m`: `0` leanXMSS, `1` leanSPHINCS. -/
noncomputable def region (m : ℕ) : ℕ :=
  if m < S.RX then 0 else if m < S.RX + S.RS then 1 else
  if m - S.a (S.kid m) < S.ex (S.kid m) then 0 else 1

/-- **The mark writer `m` stores**, as a log: its index, but a gap-walked list's first index along
the list (`child_claim_list_mono` marks every claim with the list's base). -/
noncomputable def wmark (m : ℕ) : ℕ :=
  if m < S.RX + S.RS then m else
  if m - S.a (S.kid m) < S.ex (S.kid m) then (if S.mx (S.kid m) then S.a (S.kid m) else m)
  else (if S.ms (S.kid m) then S.a (S.kid m) + S.ex (S.kid m) else m)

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

theorem a0_le (c : ℕ) : S.RX + S.RS ≤ S.a c := S.a_mono (Nat.zero_le c)

/-- A raw writer's mark is its index. -/
theorem wmark_raw {m : ℕ} (h : m < S.RX + S.RS) : S.wmark m = m := by
  unfold wmark; rw [ite_pos' h]

/-- A child's leanXMSS writer's mark. -/
theorem wmark_x {c m : ℕ} (hc : c < S.NC) (h1 : S.a c ≤ m) (h2 : m < S.a c + S.ex c) :
    S.wmark m = if S.mx c then S.a c else m := by
  have h0 := S.a0_le c
  have hk := S.kid_eq hc h1 (by rw [S.a_succ]; omega)
  unfold wmark; rw [ite_neg' (by omega), hk, ite_pos' (by omega)]

/-- A child's leanSPHINCS writer's mark. -/
theorem wmark_s {c m : ℕ} (hc : c < S.NC) (h1 : S.a c + S.ex c ≤ m) (h2 : m < S.a (c + 1)) :
    S.wmark m = if S.ms c then S.a c + S.ex c else m := by
  have h0 := S.a0_le c
  have hk := S.kid_eq hc (by omega) h2
  unfold wmark; rw [ite_neg' (by omega), hk, ite_neg' (by omega)]

/-- **A writer's mark lies in its own list's range**: at most its index, and at least the
list's first index (a raw writer's list is itself). -/
theorem wmark_range {m : ℕ} (hm : m < S.a S.NC) :
    S.wmark m ≤ m ∧ (m < S.RX + S.RS → S.wmark m = m) ∧
      (S.RX + S.RS ≤ m → S.a (S.kid m) ≤ S.wmark m ∧ S.kid m < S.NC ∧ S.a (S.kid m) ≤ m ∧
        m < S.a (S.kid m + 1) ∧
        (m < S.a (S.kid m) + S.ex (S.kid m) → S.wmark m < S.a (S.kid m) + S.ex (S.kid m)) ∧
        (S.a (S.kid m) + S.ex (S.kid m) ≤ m → S.a (S.kid m) + S.ex (S.kid m) ≤ S.wmark m)) := by
  by_cases hr : m < S.RX + S.RS
  · rw [S.wmark_raw hr]; exact ⟨le_rfl, fun _ => rfl, fun h => absurd h (by omega)⟩
  · obtain ⟨hc, h1, h2⟩ := S.kid_spec (m := m) (by simp [a]; omega) hm
    set c := S.kid m
    have hs := S.a_succ c
    refine ⟨?_, fun h => absurd h hr, fun _ => ?_⟩
    · by_cases hx : m < S.a c + S.ex c
      · rw [S.wmark_x hc h1 hx]; split <;> omega
      · rw [S.wmark_s hc (by omega) h2]; split <;> omega
    · by_cases hx : m < S.a c + S.ex c
      · rw [S.wmark_x hc h1 hx]
        refine ⟨by split <;> omega, hc, h1, h2, fun _ => by split <;> omega, fun h => by omega⟩
      · rw [S.wmark_s hc (by omega) h2]
        refine ⟨by split <;> omega, hc, h1, h2, fun h => by omega, fun _ => by split <;> omega⟩

/-- **The writer of a mark in child `c`'s segment** lies in that segment. -/
theorem wmark_seg {c m : ℕ} (hm : m < S.a S.NC) (hc : c < S.NC) (h1 : S.a c ≤ S.wmark m)
    (h2 : S.wmark m < S.a (c + 1)) : S.a c ≤ m ∧ m < S.a (c + 1) := by
  obtain ⟨hle, hraw, hkid⟩ := S.wmark_range hm
  have h0 := S.a0_le c
  by_cases hr : m < S.RX + S.RS
  · rw [hraw hr] at h1; omega
  · obtain ⟨hk1, hkc, hk2, hk3, -, -⟩ := hkid (by omega)
    set k := S.kid m
    rcases Nat.lt_trichotomy k c with h | h | h
    · have := S.a_mono (show k + 1 ≤ c by omega); omega
    · subst h; exact ⟨hk2, hk3⟩
    · have := S.a_mono (show c + 1 ≤ k by omega); omega

/-- A writer whose mark is a raw signature's index is that raw signature. -/
theorem wmark_raw_eq {m : ℕ} (hm : m < S.a S.NC) (h : S.wmark m < S.RX + S.RS) :
    S.wmark m = m := by
  obtain ⟨-, hraw, hkid⟩ := S.wmark_range hm
  by_cases hr : m < S.RX + S.RS
  · exact hraw hr
  · have := (hkid (by omega)).1
    have := S.a0_le (S.kid m)
    omega

end Segs

/-- The slot `s` lies in the region `r` of a table of `LXS` leanXMSS slots, then `LSS`
leanSPHINCS slots. -/
def InRegion (LXS LSS : ℕ) (r s : ℕ) : Prop :=
  (r = 0 → s < LXS) ∧ (r = 1 → LXS ≤ s ∧ s < LXS + LSS)

theorem region_le (S : Segs) (m : ℕ) : S.region m ≤ 1 := by
  unfold Segs.region; split_ifs <;> omega

/-- The slot of a writer lies in its region's range, and conversely. -/
theorem inRegion_iff {X Y r s : ℕ} (h : InRegion X Y r s) (hr : r ≤ 1) :
    (s < X ↔ r = 0) ∧ (X ≤ s ∧ s < X + Y ↔ r = 1) := by
  obtain ⟨h0, h1⟩ := h
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · have := h0 rfl; omega
  · have := h1 rfl; omega

/-! ## The writers -/

/-- **The two claim tables as one line of cells**: cell `p` holds `w`, the leanXMSS table's `SLOT_CELLS X` cells
first. -/
def LineHolds (rd : Reader) (lxt lst : E) (X p : ℕ) (w : E) : Prop :=
  if p < slotCells * X then LoadHolds rd lxt p w else LoadHolds rd lst (p - slotCells * X) w

theorem lineHolds_x {rd : Reader} {lxt lst w : E} {X p : ℕ} (h : p < slotCells * X) :
    LineHolds rd lxt lst X p w ↔ LoadHolds rd lxt p w := by unfold LineHolds; rw [ite_pos' h]

theorem lineHolds_s {rd : Reader} {lxt lst w : E} {X p : ℕ} :
    LineHolds rd lxt lst X (slotCells * X + p) w ↔ LoadHolds rd lst p w := by
  unfold LineHolds; rw [ite_neg' (by omega), Nat.add_sub_cancel_left]

theorem LineHolds.unique {rd : Reader} {lxt lst w w' : E} {X p : ℕ} (h : LineHolds rd lxt lst X p w)
    (h' : LineHolds rd lxt lst X p w') : w = w' := by
  unfold LineHolds at h h'
  split at h
  · rename_i hp; rw [ite_pos' hp] at h'; exact loadHolds_unique h h'
  · rename_i hp; rw [ite_neg' hp] at h'; exact loadHolds_unique h h'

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

/-- **What the writers establish**, for the claim tables at `lxt`, `lst` and the writers' offsets `q` on their
line: writer `m`'s window lies in its region, its claim's cells have a zero top limb, its mark `MARK · g^(wmark m)`
is after them, and writers of one mark (a gap-walked list) are at least a slot apart, in order. -/
structure Windows (rd : Reader) (lxt lst : E) (S : Segs) (LXS LSS : ℕ) (q : ℕ → ℕ) : Prop where
  reg : ∀ m < LXS + LSS, (S.region m = 0 → q m + slotCells ≤ slotCells * LXS) ∧
    (S.region m = 1 → slotCells * LXS ≤ q m ∧ q m + slotCells ≤ slotCells * (LXS + LSS))
  mark : ∀ m < LXS + LSS, LineHolds rd lxt lst LXS (q m + claimCells) (markE * gen ^ S.wmark m)
  tops : ∀ m < LXS + LSS, ∀ c < claimCells, ∃ w, LineHolds rd lxt lst LXS (q m + c) w ∧ w.limb 2 = 0
  mono : ∀ m₁ m₂, m₁ < m₂ → m₂ < LXS + LSS → S.wmark m₁ = S.wmark m₂ → q m₁ + slotCells ≤ q m₂
  total : S.a S.NC = LXS + LSS
  small : LXS + LSS < 2 ^ 34

namespace Windows

variable {rd : Reader} {lxt lst : E} {S : Segs} {LXS LSS : ℕ} {q : ℕ → ℕ}

theorem wmark_lt (W : Windows rd lxt lst S LXS LSS q) {m : ℕ} (hm : m < LXS + LSS) : S.wmark m < LXS + LSS :=
  lt_of_le_of_lt (S.wmark_range (by rw [W.total]; exact hm)).1 hm

/-- A window does not start inside another: its mark would be one of the other's claim cells. -/
private theorem not_inside (W : Windows rd lxt lst S LXS LSS q) {m₁ m₂ : ℕ} (h₁ : m₁ < LXS + LSS)
    (h₂ : m₂ < LXS + LSS) : ¬(q m₁ < q m₂ ∧ q m₂ < q m₁ + slotCells) := by
  rintro ⟨hlt, hge⟩
  obtain ⟨w, hw, h0⟩ := W.tops m₂ h₂ (q m₁ + claimCells - q m₂)
    (by simp only [slotCells, claimCells] at *; omega)
  rw [show q m₂ + (q m₁ + claimCells - q m₂) = q m₁ + claimCells by
    simp only [slotCells, claimCells] at *; omega] at hw
  exact markE_top _ (by rw [(W.mark m₁ h₁).unique hw]; exact h0)

/-- **The windows are pairwise disjoint.** -/
theorem apart (W : Windows rd lxt lst S LXS LSS q) : ∀ m₁ < LXS + LSS, ∀ m₂ < LXS + LSS, m₁ ≠ m₂ →
    q m₁ + slotCells ≤ q m₂ ∨ q m₂ + slotCells ≤ q m₁ := by
  intro m₁ h₁ m₂ h₂ hne
  by_contra hcon
  rcases Nat.lt_trichotomy (q m₁) (q m₂) with h | h | h
  · exact W.not_inside h₁ h₂ ⟨h, by omega⟩
  · have hs := W.small
    have hmk : S.wmark m₁ = S.wmark m₂ := markE_inj (by have := W.wmark_lt h₁; omega)
      (by have := W.wmark_lt h₂; omega) ((W.mark m₁ h₁).unique (by rw [h]; exact W.mark m₂ h₂))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := W.mono m₁ m₂ hlt h₂ hmk; omega
    · have := W.mono m₂ m₁ hlt h₁ hmk.symm; omega
  · exact W.not_inside h₂ h₁ ⟨h, by omega⟩

theorem fits (W : Windows rd lxt lst S LXS LSS q) {m : ℕ} (hm : m < LXS + LSS) :
    q m + slotCells ≤ slotCells * (LXS + LSS) := by
  have := W.reg m hm
  rcases (show S.region m = 0 ∨ S.region m = 1 by have := region_le S m; omega) with h | h
  · have := this.1 h; rw [Nat.mul_add]; omega
  · exact (this.2 h).2

/-- **Every window sits on a slot**: there are as many as slots, disjoint, and each is inside the tables. -/
theorem dvd (W : Windows rd lxt lst S LXS LSS q) {m : ℕ} (hm : m < LXS + LSS) : slotCells * (q m / slotCells) = q m :=
  Nat.mul_div_cancel' (dvd_of_packed (by decide) W.apart (fun _ h => W.fits h) hm)

end Windows

/-- The mark cell of slot `s` holds `w`, the leanXMSS table's `X` slots first. -/
def MarkHolds (rd : Reader) (lxt lst : E) (X s : ℕ) (w : E) : Prop :=
  if s < X then LoadHolds rd lxt (slotCells * s + claimCells) w
  else LoadHolds rd lst (slotCells * (s - X) + claimCells) w

theorem MarkHolds.unique {rd : Reader} {lxt lst w w' : E} {X s : ℕ} (h : MarkHolds rd lxt lst X s w)
    (h' : MarkHolds rd lxt lst X s w') : w = w' := by
  unfold MarkHolds at h h'
  split at h
  · rename_i hp; rw [ite_pos' hp] at h'; exact loadHolds_unique h h'
  · rename_i hp; rw [ite_neg' hp] at h'; exact loadHolds_unique h h'

theorem markCell_of {rd : Reader} {lxt lst w : E} {X s : ℕ} (h : MarkHolds rd lxt lst X s w) :
    markCell rd lxt lst X s = w := by
  unfold MarkHolds at h
  unfold markCell
  split at h
  · rename_i hp; rw [ite_pos' hp, cellAt_eq_memAt]; exact memAt_of_load h
  · rename_i hp; rw [ite_neg' hp, cellAt_eq_memAt]; exact memAt_of_load h

/-- **The writers in slots**: writer `m` stores its mark in the slot `sl m` of its region, and writers of one mark
have strictly increasing slots. -/
structure Writers (rd : Reader) (lxt lst : E) (S : Segs) (LXS LSS : ℕ) (sl : ℕ → ℕ) : Prop where
  wr : ∀ m < LXS + LSS, MarkHolds rd lxt lst LXS (sl m) (markE * gen ^ S.wmark m)
  reg : ∀ m < LXS + LSS, InRegion LXS LSS (S.region m) (sl m)
  mono : ∀ m₁ m₂, m₁ < m₂ → m₂ < LXS + LSS → S.wmark m₁ = S.wmark m₂ → sl m₁ < sl m₂
  total : S.a S.NC = LXS + LSS
  small : LXS + LSS < 2 ^ 34

/-- **Windows are writers of slots.** -/
theorem Windows.writers {rd : Reader} {lxt lst : E} {S : Segs} {LXS LSS : ℕ} {q : ℕ → ℕ}
    (W : Windows rd lxt lst S LXS LSS q) : Writers rd lxt lst S LXS LSS fun m => q m / slotCells := by
  refine ⟨fun m hm => ?_, fun m hm => ⟨fun h => ?_, fun h => ?_⟩, fun m₁ m₂ h12 hm₂ hmk => ?_, W.total, W.small⟩
  · have hd := W.dvd hm
    have hk := W.mark m hm
    generalize q m / slotCells = t at hd
    rw [← hd] at hk
    unfold MarkHolds
    split
    · rename_i ht
      exact (lineHolds_x (by simp only [slotCells, claimCells]; omega)).mp hk
    · rename_i ht
      rw [show slotCells * t + claimCells = slotCells * LXS + (slotCells * (t - LXS) + claimCells) by
        simp only [slotCells, claimCells]; omega] at hk
      exact lineHolds_s.mp hk
  · have := (W.reg m hm).1 h; simp only [slotCells] at *; omega
  · have := (W.reg m hm).2 h; simp only [slotCells] at *; omega
  · have := W.mono m₁ m₂ h12 hm₂ hmk; simp only [slotCells] at *; omega

namespace Writers

variable {rd : Reader} {lxt lst : E} {S : Segs} {LXS LSS : ℕ} {sl : ℕ → ℕ}

theorem lt (W : Writers rd lxt lst S LXS LSS sl) {m : ℕ} (hm : m < LXS + LSS) :
    sl m < LXS + LSS := by
  have := inRegion_iff (W.reg m hm) (region_le S m)
  rcases (show S.region m = 0 ∨ S.region m = 1 by have := region_le S m; omega) with h | h
  · have := this.1.mpr h; omega
  · exact (this.2.mpr h).2

theorem wmark_lt (W : Writers rd lxt lst S LXS LSS sl) {m : ℕ} (hm : m < LXS + LSS) :
    S.wmark m < LXS + LSS :=
  lt_of_le_of_lt (S.wmark_range (by rw [W.total]; exact hm)).1 hm

/-- **No two writers share a slot.** -/
theorem inj (W : Writers rd lxt lst S LXS LSS sl) :
    ∀ m₁ < LXS + LSS, ∀ m₂ < LXS + LSS, sl m₁ = sl m₂ → m₁ = m₂ := by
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
theorem onto (W : Writers rd lxt lst S LXS LSS sl) :
    ∀ s < LXS + LSS, ∃ m < LXS + LSS, sl m = s := by
  intro s hs
  obtain ⟨m, ⟨hm, hms⟩, -⟩ := cover_of_writeOnce (N := LXS + LSS) (M := LXS + LSS) (slot := sl)
    (mark := sl) (mem := id) (fun m hm => W.lt hm) W.inj (fun _ _ => rfl) le_rfl s hs
  exact ⟨m, hm, hms⟩

/-- The writer of a raw signature's mark is that signature: a slot holding the mark `m`,
`m < RX + RS`, is writer `m`'s. -/
theorem uniq_raw (W : Writers rd lxt lst S LXS LSS sl) {s m : ℕ} (hs : s < LXS + LSS)
    (hm : m < S.RX + S.RS) (hl : MarkHolds rd lxt lst LXS s (markE * gen ^ m)) : s = sl m := by
  have hsm := W.small
  have hT := W.total
  have ha := S.a0_le S.NC
  obtain ⟨m', hm', rfl⟩ := W.onto s hs
  have hmk : S.wmark m' = m :=
    markE_inj (by have := W.wmark_lt hm'; omega) (by omega) ((W.wr m' hm').unique hl)
  obtain ⟨-, hraw, hkid⟩ := S.wmark_range (by rw [hT]; exact hm')
  by_cases hr : m' < S.RX + S.RS
  · rw [hraw hr] at hmk; rw [hmk]
  · obtain ⟨hk1, hkc, -⟩ := hkid (by omega)
    have := S.a0_le (S.kid m')
    omega

end Writers

/-- The mark in slot `s`, as a log. -/
noncomputable def markAt (rd : Reader) (lxt lst : E) (X s : ℕ) : ℕ := gLog (markCell rd lxt lst X s)

theorem gLog_mark {k : ℕ} (hk : k < 2 ^ 34) : gLog (markE * gen ^ k) = k := by
  conv_rhs => rw [← gLog_gen_pow hk]
  unfold gLog
  rw [(markE_limb k).1, gen_pow_eq_ofK, limb_ofK]
  simp

theorem markAt_sl {rd : Reader} {lxt lst : E} {S : Segs} {X Y : ℕ} {sl : ℕ → ℕ}
    (W : Writers rd lxt lst S X Y sl) {m : ℕ} (hm : m < X + Y) : markAt rd lxt lst X (sl m) = S.wmark m := by
  have := W.wmark_lt hm
  have := W.small
  unfold markAt; rw [markCell_of (W.wr m hm), gLog_mark (by omega)]

/-- **The slot of a raw signature's mark** is its writer's. -/
theorem slot_raw {rd : Reader} {lxt lst : E} {S : Segs} {X Y : ℕ} {sl : ℕ → ℕ}
    (W : Writers rd lxt lst S X Y sl) {t m : ℕ} (ht : t < X + Y) (hm : m < S.RX + S.RS)
    (h : markAt rd lxt lst X t = m) : t = sl m := by
  obtain ⟨m', hm', rfl⟩ := W.onto t ht
  rw [markAt_sl W hm'] at h
  have := S.wmark_raw_eq (by rw [W.total]; exact hm') (by omega)
  rw [← h, this]

end
end LeanVM.Guest.B1.Main

/-!
# The children's records

`KidStepC` (`main_loop4`'s and `main_loop5`'s iterations) names the calls; with the digest family's statements
(`child_claim_list_digest_sound`, `statement_digest_sound`) each child's records are values
(`KidRec`) with their facts (`KidOk`): its leanXMSS and leanSPHINCS claims' offsets and cells, each
cell's top limb zero, its lists' digests, its DA digest's cells at `da_digests · g^(2c)`, its statement's digest at
`child_pi`, its proof's check, and the running counts.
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
  d0 : E
  d1 : E
  p0 : E
  p1 : E
  ex : ℕ
  es : ℕ
  /-- The offsets of its leanXMSS claims in the leanXMSS table, in cells. -/
  px : ℕ → ℕ
  cellsx : List E
  /-- The offsets of its leanSPHINCS claims in the leanSPHINCS table, in cells. -/
  ps : ℕ → ℕ
  cellss : List E
  defer : List E
  /-- The leanXMSS list is gap-walked (`child_claim_list_mono`): one mark, its offsets a slot apart. -/
  mx : Bool
  /-- The leanSPHINCS list is gap-walked. -/
  ms : Bool

/-- The slot of its leanXMSS claim `j`, the offset a slot's (`Windows.dvd`). -/
def KidRec.ox (k : KidRec) (j : ℕ) : ℕ := k.px j / slotCells

/-- The slot of its leanSPHINCS claim `j`. -/
def KidRec.os (k : KidRec) (j : ℕ) : ℕ := k.ps j / slotCells

/-- **What child `c` establishes.** -/
structure KidOk (C : CallRel) (rd : Reader) (σ : Val) (c : ℕ) (k : KidRec) : Prop where
  base : LoadHolds rd (σ (.n (val% «main» "written"))) c k.base
  next : LoadHolds rd (σ (.n (val% «main» "written"))) (c + 1) (k.base * (gen ^ k.ex * gen ^ k.es))
  bounds : k.ex < 2 ^ 32 ∧ k.es < 2 ^ 32
  xlen : k.cellsx.length = claimCells * k.ex
  xrec : ∀ j < k.ex, SlotFits (σ (.n (val% «main» "lx_slots_g"))) (k.px j) ∧
    LoadHolds rd (σ (.n (val% «main» "lx_table"))) (k.px j + claimCells) (k.base * gen ^ (if k.mx then 0 else j)) ∧
    ∀ i < claimCells, LoadHolds rd (σ (.n (val% «main» "lx_table"))) (k.px j + i)
      (k.cellsx.getD (claimCells * j + i) 0)
  xmono : k.mx = true → ∀ i j, i < j → j < k.ex → k.px i + slotCells ≤ k.px j
  xdig : [k.cx0, k.cx1] = digestCells (keccak256 (cellsBytes k.cellsx))
  xtops : ∀ x ∈ k.cellsx, x.limb 2 = 0
  slen : k.cellss.length = claimCells * k.es
  srec : ∀ j < k.es, SlotFits (σ (.n (val% «main» "lean_sphincs_slots_g"))) (k.ps j) ∧
    LoadHolds rd (σ (.n (val% «main» "lean_sphincs_table"))) (k.ps j + claimCells)
      (k.base * gen ^ k.ex * gen ^ (if k.ms then 0 else j)) ∧
    ∀ i < claimCells, LoadHolds rd (σ (.n (val% «main» "lean_sphincs_table"))) (k.ps j + i)
      (k.cellss.getD (claimCells * j + i) 0)
  smono : k.ms = true → ∀ i j, i < j → j < k.es → k.ps i + slotCells ≤ k.ps j
  sdig : [k.cs0, k.cs1] = digestCells (keccak256 (cellsBytes k.cellss))
  stops : ∀ x ∈ k.cellss, x.limb 2 = 0
  da0 : LoadHolds rd (σ (.n (val% «main» "da_digests"))) (2 * c) k.d0
  da1 : LoadHolds rd (σ (.n (val% «main» "da_digests"))) (2 * c + 1) k.d1
  deflen : k.defer.length = 24
  defreads : ReadsAt rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) k.defer
  pdig : [k.p0, k.p1] = digestCells (keccak256
    (stmtBytes [σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]")), k.cx0, k.cx1, k.cs0, k.cs1, k.d0, k.d1] k.defer))
  pi0 : LoadHolds rd (σ (.n (val% «main» "child_pi"))) (2 * c) k.p0
  pi1 : LoadHolds rd (σ (.n (val% «main» "child_pi"))) (2 * c + 1) k.p1
  sub : C fn_idx% «verify_sub»
    [k.p0, k.p1, σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]")), σ (.n (val% «main» "g_squares")), σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c)] []

private theorem gen_pow_pow (q e : ℕ) : (gen ^ q) ^ e = gen ^ (e * q) := by rw [← pow_mul, mul_comm]

theorem loadHolds_gen_pow_iff {rd : Reader} {p : E} {c k : ℕ} {w : E} :
    LoadHolds rd (p * gen ^ c) k w ↔ LoadHolds rd p (c + k) w :=
  loadHolds_mul_gen_pow rd p c k w

/-- **Each child's records**, given `child_claim_list_digest`'s statement. -/
theorem kid_rec {rd : Reader} (hm : MemOk rd)
    (hccl : Digest.child_claim_list_digest_sound_Spec) {σ : Val} (MF : MainFacts C rd σ) :
    ∀ c < lg σ 6, ∃ k : KidRec, KidOk C rd σ c k := by
  intro c hc
  obtain ⟨p0, p1, ⟨base, cx0, cx1, cs0, cs1, d0, d1, ex, es, hb, hex, hes, hcx, hcs, hd0, hd1, hsd,
    hp0, hp1, hnext⟩, hsub⟩ := MF.children c hc
  -- the leanXMSS records
  obtain ⟨mx, ox, cellsx, hlx, hmonox, hrecx, hdigx, htopx⟩ :=
    hccl rd hm _ _ hcx ex (by omega) rfl
  -- the leanSPHINCS records
  obtain ⟨ms, os, cellss, hls, hmonos, hrecs, hdigs, htops⟩ :=
    hccl rd hm _ _ hcs es (by omega) rfl
  -- the statement's digest
  obtain ⟨defer, hdlen, hdefr, hpdig⟩ := (statement_digest_sound rd _ _ hsd)
  refine ⟨⟨base, cx0, cx1, cs0, cs1, d0, d1, p0, p1, ex, es, ox, cellsx, os, cellss, defer, mx, ms⟩,
    ?_⟩
  refine ⟨?_, ?_, ⟨hex, hes⟩, hlx, hrecx, hmonox, hdigx, htopx, hls, hrecs, hmonos, hdigs, htops,
    ?_, ?_, hdlen, ?_, hpdig.2, ?_, ?_, ?_⟩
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
