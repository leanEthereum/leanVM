module

public import Cost.Size
import Mathlib.Util.CompileInductive
import Mathlib.Tactic.Positivity
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Ring

/-!
# A program's size, length and layout in one walk

`ramSizeOf`, `ramLengthOf`, `termsMax badLiteral` and the layout read the bodies through about
ten walks: six `termsMax`, the literals' cells, limbs and closures, the slots, the sizes and the
lengths. Here two walks written for the kernel (`notes/kernel-cost.md`: the recursors, raw `Nat`
operations, each number forced to a literal) give them all: `statsK` the widths, the tags and the
literals' statistics (`statsK_eq`), `sizeK` a term's size, length and slots (`sizeK_eq`). `evalK`
computes from them the four numbers an evaluation module states (`evalK_eq`), so that module
decides `evalK` alone. The helpers live in namespace `Eval`.
-/

namespace Cost.Ram.Eval

open Cost.Ram.Lang
open Cost.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation limbs_le_iff
  lt_two_pow_limbs one_le_limbs)
open Cost.Machine
open Cost.Machine (limbs)

@[expose] public section

/-- `n` evaluated to a literal before `k` reads it. -/
def seqN {α : Sort _} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ ↦ k (Nat.succ m)) n

theorem seqN_eq {α : Sort _} (n : ℕ) (k : ℕ → α) : seqN n k = k n := by cases n <;> rfl

/-- `max`, by `Nat.ble`. -/
def kmax (a b : ℕ) : ℕ := Bool.rec a b (Nat.ble a b)

theorem kmax_eq (a b : ℕ) : kmax a b = max a b := by
  unfold kmax
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h]; exact (Nat.max_eq_right h).symm
  · rw [Bool.eq_false_iff.2 fun hb ↦ h (Nat.le_of_ble_eq_true hb)]
    show a = max a b
    exact (Nat.max_eq_left (by omega)).symm

/-- A list's length, by its recursor. -/
def klen {α : Type} (l : List α) : ℕ := List.rec 0 (fun _ _ ih ↦ Nat.add ih 1) l

theorem klen_eq {α : Type} (l : List α) : klen l = l.length := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [klen] at ih ⊢; rw [ih]; rfl

/-- The largest entry, by the recursor. -/
def kmaxList (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih ↦ kmax a ih) l

theorem kmaxList_eq (l : List ℕ) : kmaxList l = l.foldr max 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [kmaxList] at ih ⊢; rw [kmax_eq, ih]; rfl

/-! ## Widths, tags and literals -/

/-- The statistics of terms a program's layout and size read: the largest closure width, call
width, closure application width, record width and empty constructor's tag, whether a literal
holds a closure, and the cells and limbs of the literals' records. -/
structure Stats where
  cap : ℕ
  call : ℕ
  apply : ℕ
  record : ℕ
  tag : ℕ
  bad : ℕ
  jt : ℕ
  data : ℕ

/-- Two statistics joined: the largest of each width, the sums of the cells and limbs; each field
evaluated. -/
def Stats.join (a b : Stats) : Stats :=
  Stats.casesOn a fun a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ ↦ Stats.casesOn b fun b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ ↦
    seqN (kmax a₁ b₁) fun c₁ ↦ seqN (kmax a₂ b₂) fun c₂ ↦ seqN (kmax a₃ b₃) fun c₃ ↦
    seqN (kmax a₄ b₄) fun c₄ ↦ seqN (kmax a₅ b₅) fun c₅ ↦ seqN (kmax a₆ b₆) fun c₆ ↦
    seqN (Nat.add a₇ b₇) fun c₇ ↦ seqN (Nat.add a₈ b₈) fun c₈ ↦ ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩

theorem Stats.join_eq (a b : Stats) : a.join b =
    ⟨max a.cap b.cap, max a.call b.call, max a.apply b.apply, max a.record b.record,
      max a.tag b.tag, max a.bad b.bad, a.jt + b.jt, a.data + b.data⟩ := by
  cases a; cases b; simp only [Stats.join, seqN_eq, kmax_eq]; rfl

/-! ## Literals -/

/-- A number past one limb has one more than its quotient by `2^64`. -/
theorem limbs_shiftRight {m : ℕ} (h : 2 ^ 64 ≤ m) : limbs m = limbs (m >>> 64) + 1 := by
  have hs : m >>> 64 = m / 2 ^ 64 := Nat.shiftRight_eq_div_pow m 64
  obtain ⟨k, hk⟩ : ∃ k, limbs (m >>> 64) = k := ⟨_, rfl⟩
  have h1 : 1 ≤ k := hk ▸ one_le_limbs _
  have h0 : m >>> 64 < 2 ^ (64 * k) := hk ▸ lt_two_pow_limbs _
  rw [hs, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add] at h0
  rw [hk]
  apply le_antisymm
  · exact (limbs_le_iff (by omega)).2 (by rwa [show 64 * (k + 1) = 64 * k + 64 by ring])
  · by_contra hlt
    have hm : limbs m ≤ k := by omega
    have h₁ : m < 2 ^ (64 * k) := (limbs_le_iff h1).1 hm
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rw [show k = 1 by omega] at h₁; omega
    · have h₂ : m >>> 64 < 2 ^ (64 * (k - 1)) := by
        rw [hs, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        rwa [show 64 * (k - 1) + 64 = 64 * k by omega]
      have h₃ : limbs (m >>> 64) ≤ k - 1 := (limbs_le_iff (by omega)).2 h₂
      omega

/-- `limbs`, a limb at a time, at most `f` of them past the first. -/
def limbsF (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 1)
    (fun _ ih m ↦ Bool.rec (Nat.succ (ih (Nat.shiftRight m 64))) 1
      (Nat.blt m 18446744073709551616)) f

theorem limbsF_eq : ∀ f m, m ≤ f → limbsF f m = limbs m
  | 0, m, hm => by
    obtain rfl : m = 0 := by omega
    rfl
  | f + 1, m, hm => by
    show Bool.rec (motive := fun _ ↦ ℕ) (Nat.succ (limbsF f (Nat.shiftRight m 64))) 1
      (Nat.blt m 18446744073709551616) = _
    by_cases hlt : m < 2 ^ 64
    · have hb : Nat.blt m 18446744073709551616 = true := by simpa [Nat.blt_eq] using hlt
      rw [hb]
      exact (Cost.Ram.Lang.limbs_of_lt hlt).symm
    · have hb : Nat.blt m 18446744073709551616 = false :=
        Bool.eq_false_iff.2 fun h ↦ hlt (by simpa [Nat.blt_eq] using h)
      rw [hb]
      have hs : m >>> 64 = m / 2 ^ 64 := Nat.shiftRight_eq_div_pow m 64
      have : m >>> 64 ≤ f := by
        rw [hs]; have := Nat.div_lt_self (n := m) (k := 2 ^ 64) (by omega) (by decide); omega
      show Nat.succ _ = _
      rw [limbs_shiftRight (m := m) (by omega), show Nat.shiftRight m 64 = m >>> 64 from rfl,
        limbsF_eq f _ this]

/-- `limbs`, a limb at a time. -/
def limbsK (n : ℕ) : ℕ := limbsF n n

theorem limbsK_eq (n : ℕ) : limbsK n = limbs n := limbsF_eq n n le_rfl

/-- A walk's running statistics: whether a closure was met, the records' cells and limbs. -/
structure VAcc where
  bad : ℕ
  cells : ℕ
  limbs : ℕ

/-- The limbs of a value's word. -/
def wordK (v : MachineValue) : ℕ :=
  @MachineValue.casesOn (fun _ ↦ ℕ) v limbsK (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 1)

theorem wordK_eq (v : MachineValue) : wordK v = wordLimbs v := by
  cases v <;> simp [wordK, wordLimbs, limbsK_eq]

/-- A record's cells (its header's and its `n` fields') and its header's limbs `h` counted, then
its fields walked by `ih`; each number evaluated. -/
def VAcc.record (h n : ℕ) (ih : VAcc → VAcc) (a : VAcc) : VAcc :=
  VAcc.casesOn a fun b c l ↦
    seqN (Nat.add (Nat.add 1 n) c) fun c' ↦ seqN (Nat.add h l) fun l' ↦ ih ⟨b, c', l'⟩

/-- A field's word `w` counted and the field walked by `ih`, then the fields after it, `vs`, by
`ihs`. The last field's walk is the result: with `VAcc.record` a constant, the kernel walks a list
written as nested pairs in its outer loop, not by a call per element. -/
def VAcc.field (vs : List MachineValue) (w : ℕ) (ih ihs : VAcc → VAcc) (a : VAcc) : VAcc :=
  VAcc.casesOn a fun b c l ↦ seqN (Nat.add w l) fun l' ↦
    @List.casesOn MachineValue (fun _ ↦ VAcc) vs (ih ⟨b, c, l'⟩)
      fun _ _ ↦ VAcc.casesOn (ih ⟨b, c, l'⟩) fun b₁ c₁ l₁ ↦ ihs ⟨b₁, c₁, l₁⟩

/-- A closure met. -/
def VAcc.closure (a : VAcc) : VAcc :=
  VAcc.casesOn a fun b c l ↦ seqN (kmax b 1) fun b' ↦ ⟨b', c, l⟩

/-- A value's statistics added to the running ones, by the recursor. -/
noncomputable def walkK : MachineValue → VAcc → VAcc :=
  @MachineValue.rec (fun _ ↦ VAcc → VAcc) (fun _ ↦ VAcc → VAcc) (fun _ ↦ VAcc → VAcc)
    (fun _ a ↦ a)
    (fun k fs ih ↦ VAcc.record (limbsK k) (klen fs) ih)
    (fun _ ih ↦ ih)
    (fun _ _ _ ↦ VAcc.closure)
    (fun a ↦ a)
    (fun v vs ih ihs ↦ VAcc.field vs (wordK v) ih ihs)
    (fun xs ih ↦ VAcc.record (limbsK (klen xs)) (klen xs) ih)

/-- A list of values' statistics, with their words' limbs, added to the running ones. -/
noncomputable def walkKs : List MachineValue → VAcc → VAcc :=
  @MachineValue.rec_1 (fun _ ↦ VAcc → VAcc) (fun _ ↦ VAcc → VAcc) (fun _ ↦ VAcc → VAcc)
    (fun _ a ↦ a)
    (fun k fs ih ↦ VAcc.record (limbsK k) (klen fs) ih)
    (fun _ ih ↦ ih)
    (fun _ _ _ ↦ VAcc.closure)
    (fun a ↦ a)
    (fun v vs ih ihs ↦ VAcc.field vs (wordK v) ih ihs)
    (fun xs ih ↦ VAcc.record (limbsK (klen xs)) (klen xs) ih)

theorem VAcc.record_eq (h n : ℕ) (ih : VAcc → VAcc) (b c l : ℕ) :
    VAcc.record h n ih ⟨b, c, l⟩ = ih ⟨b, 1 + n + c, h + l⟩ := by
  simp only [VAcc.record, seqN_eq]; rfl

theorem VAcc.field_eq (vs : List MachineValue) (w : ℕ) (ih ihs : VAcc → VAcc) (b c l : ℕ)
    (hnil : vs = [] → ∀ a, ihs a = a) :
    VAcc.field vs w ih ihs ⟨b, c, l⟩ = ihs (ih ⟨b, c, w + l⟩) := by
  simp only [VAcc.field, seqN_eq]
  cases vs with
  | nil => exact (hnil rfl _).symm
  | cons _ _ => rfl

mutual
theorem walkK_eq : ∀ v b c l, walkK v ⟨b, c, l⟩ =
    ⟨max b (if closureFree v then 0 else 1), c + litCells v, l + litLimbs v⟩
  | .nat n, b, c, l => by
    show (⟨b, c, l⟩ : VAcc) = _
    simp [closureFree, litCells, litLimbs]
  | .constructor k fs, b, c, l => by
    show VAcc.record (limbsK k) (klen fs) (walkKs fs) ⟨b, c, l⟩ = _
    rw [VAcc.record_eq, walkKs_eq fs, limbsK_eq, klen_eq]
    simp only [closureFree, litCells, litLimbs]
    congr 1 <;> omega
  | .array ⟨xs⟩, b, c, l => by
    show VAcc.record (limbsK (klen xs)) (klen xs) (walkKs xs) ⟨b, c, l⟩ = _
    rw [VAcc.record_eq, walkKs_eq xs, limbsK_eq, klen_eq]
    simp only [closureFree, litCells, litLimbs]
    congr 1 <;> omega
  | .closure _ _, b, c, l => by
    show VAcc.closure ⟨b, c, l⟩ = _
    simp [VAcc.closure, seqN_eq, kmax_eq, closureFree, litCells, litLimbs]

theorem walkKs_eq : ∀ vs b c l, walkKs vs ⟨b, c, l⟩ =
    ⟨max b (if closureFreeList vs then 0 else 1), c + litCellsList vs, l + litLimbsList vs⟩
  | [], b, c, l => by
    show (⟨b, c, l⟩ : VAcc) = _
    simp [closureFreeList, litCellsList, litLimbsList]
  | v :: vs, b, c, l => by
    show VAcc.field vs (wordK v) (walkK v) (walkKs vs) ⟨b, c, l⟩ = _
    rw [VAcc.field_eq _ _ _ _ _ _ _ (by rintro rfl a; rfl), walkK_eq v, walkKs_eq vs, wordK_eq]
    cases h₁ : closureFree v <;> cases h₂ : closureFreeList vs <;>
      simp [closureFreeList, litCellsList, litLimbsList, h₁, h₂] <;> omega
end

/-- A literal's statistics: an empty constructor's tag, whether it holds a closure, its records'
cells and limbs (none for a number or an empty constructor, which have no records). -/
noncomputable def litStatsK (v : MachineValue) : Stats :=
  VAcc.casesOn (walkK v ⟨0, 0, 0⟩) fun b c l ↦
    @MachineValue.casesOn (fun _ ↦ Stats) v
      (fun _ ↦ ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
      (fun k fs ↦ @List.casesOn MachineValue (fun _ ↦ Stats) fs ⟨0, 0, 0, 0, k, 0, 0, 0⟩
        fun _ _ ↦ ⟨0, 0, 0, 0, 0, b, c, l⟩)
      (fun _ ↦ ⟨0, 0, 0, 0, 0, b, c, l⟩)
      (fun _ _ ↦ ⟨0, 0, 0, 0, 0, 1, 0, 0⟩)

/-- A literal's statistics, by their definitions. -/
def litStats (v : MachineValue) : Stats :=
  ⟨0, 0, 0, 0, emptyTag (.literal v), badLiteral (.literal v),
    ((termLits (.literal v)).map litCells).sum, ((termLits (.literal v)).map litLimbs).sum⟩

theorem litStatsK_eq (v : MachineValue) : litStatsK v = litStats v := by
  unfold litStatsK
  rw [walkK_eq]
  rcases v with n | ⟨k, _ | ⟨f, fs⟩⟩ | ⟨xs⟩ | ⟨g, us⟩ <;>
    simp [litStats, emptyTag, badLiteral, termLits, isDataLit, closureFree, closureFreeList,
      litCells, litLimbs]

/-- A node's statistics without its children's, at most two of them nonzero. -/
def stat (cap call apply record tag : ℕ) : Stats := ⟨cap, call, apply, record, tag, 0, 0, 0⟩

/-- **The statistics of a term**, in one walk by the recursor. -/
noncomputable def statsK : Term → Stats :=
  @Term.rec (fun _ ↦ Stats) (fun _ ↦ Stats)
    (fun _ ↦ stat 0 0 0 0 0)
    litStatsK
    (fun _ _ ih ↦ ih)
    (fun k ts ih ↦ (stat 0 0 0 (klen ts) (List.casesOn ts k fun _ _ ↦ 0)).join ih)
    (fun i _ ih ↦ (stat 0 0 0 (Nat.succ i) 0).join ih)
    (fun _ _ ars ih ihs ↦ (stat 0 0 0 (kmaxList ars) 0).join (ih.join ihs))
    (fun _ _ ih ihb ↦ ih.join ihb)
    (fun _ ts ih ↦ (stat 0 (klen ts) 0 0 0).join ih)
    (fun _ ts ih ↦ (stat (klen ts) 0 0 (klen ts) 0).join ih)
    (fun _ ts ih ihs ↦ (stat 0 0 (klen ts) 0 0).join (ih.join ihs))
    (stat 0 0 0 0 0)
    (fun _ _ ih ihs ↦ ih.join ihs)

/-- The statistics of terms. -/
noncomputable def statsKs : List Term → Stats :=
  @Term.rec_1 (fun _ ↦ Stats) (fun _ ↦ Stats)
    (fun _ ↦ stat 0 0 0 0 0)
    litStatsK
    (fun _ _ ih ↦ ih)
    (fun k ts ih ↦ (stat 0 0 0 (klen ts) (List.casesOn ts k fun _ _ ↦ 0)).join ih)
    (fun i _ ih ↦ (stat 0 0 0 (Nat.succ i) 0).join ih)
    (fun _ _ ars ih ihs ↦ (stat 0 0 0 (kmaxList ars) 0).join (ih.join ihs))
    (fun _ _ ih ihb ↦ ih.join ihb)
    (fun _ ts ih ↦ (stat 0 (klen ts) 0 0 0).join ih)
    (fun _ ts ih ↦ (stat (klen ts) 0 0 (klen ts) 0).join ih)
    (fun _ ts ih ihs ↦ (stat 0 0 (klen ts) 0 0).join (ih.join ihs))
    (stat 0 0 0 0 0)
    (fun _ _ ih ihs ↦ ih.join ihs)

/-- The statistics, by their definitions. -/
def statsOf (t : Term) : Stats :=
  ⟨termMax closureWidth t, termMax callWidth t, termMax applyWidth t, termMax recordWidth t,
    termMax emptyTag t, termMax badLiteral t, ((termLits t).map litCells).sum,
    ((termLits t).map litLimbs).sum⟩

/-- The statistics of terms, by their definitions. -/
def statsOfList (ts : List Term) : Stats :=
  ⟨termsMax closureWidth ts, termsMax callWidth ts, termsMax applyWidth ts,
    termsMax recordWidth ts, termsMax emptyTag ts, termsMax badLiteral ts,
    ((termsLits ts).map litCells).sum, ((termsLits ts).map litLimbs).sum⟩

mutual
theorem statsK_eq : ∀ t, statsK t = statsOf t
  | .position _ => by simp [statsK, statsOf, stat, termMax, closureWidth, callWidth, applyWidth,
      recordWidth, emptyTag, badLiteral, termLits]
  | .literal v => by
    show litStatsK v = _
    rw [litStatsK_eq]
    simp only [litStats, statsOf, termMax, closureWidth, callWidth, applyWidth, recordWidth]
  | .primitive o ts => by
    show statsKs ts = _
    rw [statsKs_eq ts]
    simp [statsOfList, statsOf, termMax, termLits, closureWidth, callWidth, applyWidth,
      recordWidth, emptyTag, badLiteral]
  | .constructor k ts => by
    show (stat 0 0 0 (klen ts) (List.casesOn ts k fun _ _ ↦ 0)).join (statsKs ts) = _
    rw [statsKs_eq ts, Stats.join_eq]
    cases ts <;> simp [stat, statsOfList, statsOf, termMax, termLits, closureWidth, callWidth,
      applyWidth, recordWidth, emptyTag, badLiteral, klen_eq]
  | .field i t => by
    show (stat 0 0 0 (Nat.succ i) 0).join (statsK t) = _
    rw [statsK_eq t, Stats.join_eq]
    simp [stat, statsOf, termMax, termLits, closureWidth, callWidth, applyWidth, recordWidth,
      emptyTag, badLiteral]
  | .case t alts ars => by
    show (stat 0 0 0 (kmaxList ars) 0).join ((statsK t).join (statsKs alts)) = _
    rw [statsK_eq t, statsKs_eq alts, Stats.join_eq, Stats.join_eq]
    simp [stat, statsOf, statsOfList, termMax, termLits, closureWidth, callWidth, applyWidth,
      recordWidth, emptyTag, badLiteral, kmaxList_eq]
  | .letIn t b => by
    show (statsK t).join (statsK b) = _
    rw [statsK_eq t, statsK_eq b, Stats.join_eq]
    simp [statsOf, termMax, termLits, closureWidth, callWidth, applyWidth, recordWidth, emptyTag,
      badLiteral]
  | .call f ts => by
    show (stat 0 (klen ts) 0 0 0).join (statsKs ts) = _
    rw [statsKs_eq ts, Stats.join_eq]
    simp [stat, statsOf, statsOfList, termMax, termLits, closureWidth, callWidth, applyWidth,
      recordWidth, emptyTag, badLiteral, klen_eq]
  | .closure f ts => by
    show (stat (klen ts) 0 0 (klen ts) 0).join (statsKs ts) = _
    rw [statsKs_eq ts, Stats.join_eq]
    simp [stat, statsOf, statsOfList, termMax, termLits, closureWidth, callWidth, applyWidth,
      recordWidth, emptyTag, badLiteral, klen_eq]
  | .applyClosure t ts => by
    show (stat 0 0 (klen ts) 0 0).join ((statsK t).join (statsKs ts)) = _
    rw [statsK_eq t, statsKs_eq ts, Stats.join_eq, Stats.join_eq]
    simp [stat, statsOf, statsOfList, termMax, termLits, closureWidth, callWidth, applyWidth,
      recordWidth, emptyTag, badLiteral, klen_eq]

theorem statsKs_eq : ∀ ts, statsKs ts = statsOfList ts
  | [] => rfl
  | t :: ts => by
    show (statsK t).join (statsKs ts) = _
    rw [statsK_eq t, statsKs_eq ts, Stats.join_eq]
    simp [statsOf, statsOfList, termsMax, termsLits]
end

/-! ## Sizes, lengths and slots -/

/-- A list's entry or a default, by the recursor. -/
def kgetD {α : Type} (l : List α) (i : ℕ) (d : α) : α :=
  List.rec (motive := fun _ ↦ ℕ → α) (fun _ ↦ d) (fun a _ ih j ↦ Nat.casesOn j a ih) l i

theorem kgetD_eq {α : Type} (l : List α) (i : ℕ) (d : α) : kgetD l i d = l.getD i d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i <;> simp only [kgetD] at ih ⊢ <;> simp [ih]

/-- A term's code: its size (into `rRes` if asked) and length, its fresh slots; as a child,
whether it is a leaf, its fetch's size and whether its operand is a slot. -/
structure TStat where
  size : ℕ
  len : ℕ
  slots : ℕ
  leaf : Bool
  sub : ℕ
  subSlot : Bool

/-- Arguments' code: sizes, lengths and slots of the non-leaves, the forwards' sizes and lengths,
the sums of the first one, two, three fetches' sizes and lengths. -/
structure AStat where
  size : ℕ
  len : ℕ
  slots : ℕ
  fwdS : ℕ
  fwdL : ℕ
  f₁ : ℕ
  f₂ : ℕ
  f₃ : ℕ
  g₁ : ℕ
  g₂ : ℕ
  g₃ : ℕ

/-- Terms read as arguments (in an environment) or as a `case`'s alternatives (also with the
destination and the arities): the size, length and slots of their code. -/
structure LStat where
  args : List ℕ → List Bool → AStat
  alts : List ℕ → List Bool → Bool → List ℕ → ℕ × ℕ × ℕ

/-- `putSize`. -/
def kput (res : Bool) : ℕ := Bool.rec 5 4 res

/-- `flOf`. -/
def kfl (b : Bool) : ℕ := Bool.rec 1 2 b

/-- A non-leaf child's own code, `0` for a leaf. -/
def kown (leaf : Bool) (n : ℕ) : ℕ := Bool.rec n 0 leaf

/-- A term's statistics, its numbers evaluated. -/
def TStat.mk' (size len slots : ℕ) (leaf : Bool) (sub : ℕ) (subSlot : Bool) : TStat :=
  seqN size fun a ↦ seqN len fun b ↦ seqN slots fun c ↦ seqN sub fun d ↦ ⟨a, b, c, leaf, d, subSlot⟩

/-- A non-leaf node's statistics: its fetch a slot's. -/
def node (size len slots : ℕ) : TStat := TStat.mk' size len slots false 5 true

/-- A leaf's statistics: its fetch's size `f` and whether it reads a slot. -/
def leafK (f : ℕ) (sl : Bool) (res : Bool) : TStat :=
  TStat.mk' (Nat.add f (kput res)) (Nat.add (kfl sl) 2) 0 true f sl

/-- The motive on terms: environment's fetch sizes and slots, destination `rRes`. -/
abbrev TFun : Type := List ℕ → List Bool → Bool → TStat

/-- A position. -/
def posK (i : ℕ) : TFun := fun ks kb res ↦ leafK (kgetD ks i 2) (kgetD kb i false) res

/-- A literal. -/
def litK (v : MachineValue) : TFun := fun _ _ res ↦
  leafK (@MachineValue.casesOn (fun _ ↦ ℕ) v (fun n ↦ Nat.add 1 (limbsK n)) (fun _ _ ↦ 2)
    (fun _ ↦ 2) (fun _ _ ↦ 2)) false res

/-- A primitive. -/
def primK (o : PrimitiveOperation) (ih : LStat) : TFun := fun ks kb res ↦
  AStat.casesOn (motive := fun _ ↦ TStat) (ih.args ks kb) fun s l sl _ _ _ _ f₃ _ _ g₃ ↦
    node (Nat.add (Nat.add (Nat.add s f₃) (primBodySize o)) (kput res))
      (Nat.add (Nat.add l g₃) (primBodyLen o)) sl

/-- A constructor. -/
def ctorK (k : ℕ) (ts : List Term) (ih : LStat) : TFun := fun ks kb res ↦
  @List.casesOn Term (fun _ ↦ TStat) ts (leafK 2 false res) fun _ _ ↦
    AStat.casesOn (motive := fun _ ↦ TStat) (ih.args ks kb) fun s l sl fs fl _ _ _ _ _ _ ↦
      node (Nat.add (Nat.add (Nat.add (Nat.add s fs) (limbsK k)) (kput res)) 6)
        (Nat.add (Nat.add l fl) 5) sl

/-- A field. -/
def fieldK (ih : TFun) : TFun := fun ks kb res ↦
  TStat.casesOn (motive := fun _ ↦ TStat) (ih ks kb false) fun s l sl lf f fsl ↦
    node (Nat.add (Nat.add (Nat.add (kown lf s) f) 5) (kput res))
      (Nat.add (Nat.add (kown lf l) (kfl fsl)) 4) (kown lf (Nat.succ sl))

/-- A `case` on `n` alternatives. -/
def caseK (n : ℕ) (ars : List ℕ) (ih : TFun) (ihs : LStat) : TFun := fun ks kb res ↦
  TStat.casesOn (motive := fun _ ↦ TStat) (ih ks kb false) fun s l sl lf f fsl ↦
    Prod.casesOn (motive := fun _ ↦ TStat) (ihs.alts ks kb res ars) fun sa p ↦
      Prod.casesOn (motive := fun _ ↦ TStat) p fun la sla ↦
        node (Nat.add (Nat.add (Nat.add (Nat.add (kown lf s) f) 2) (dispatchSize n)) sa)
          (Nat.add (Nat.add (Nat.add (Nat.add (kown lf l) (kfl fsl)) 1) (dispatchLen n)) la)
          (Nat.add (kown lf (Nat.succ sl)) sla)

/-- A `let`. -/
def letK (ih ihb : TFun) : TFun := fun ks kb res ↦
  TStat.casesOn (motive := fun _ ↦ TStat) (ih ks kb false) fun s l sl lf f fsl ↦
    TStat.casesOn (motive := fun _ ↦ TStat) (ihb (f :: ks) (fsl :: kb) res)
      fun s' l' sl' _ _ _ ↦
        node (Nat.add (kown lf s) s') (Nat.add (kown lf l) l') (Nat.add (kown lf (Nat.succ sl)) sl')

/-- A call (`cS`, `cL` `16`, `9`) or a closure (`14`, `8`). -/
def fwdK (cS cL : ℕ) (ih : LStat) : TFun := fun ks kb res ↦
  AStat.casesOn (motive := fun _ ↦ TStat) (ih.args ks kb) fun s l sl fs fl _ _ _ _ _ _ ↦
    node (Nat.add (Nat.add (Nat.add s fs) cS) (kput res)) (Nat.add (Nat.add l fl) cL) sl

/-- A closure application. -/
def appK (ih : TFun) (ihs : LStat) : TFun := fun ks kb res ↦
  TStat.casesOn (motive := fun _ ↦ TStat) (ih ks kb false) fun s l sl lf f fsl ↦
    AStat.casesOn (motive := fun _ ↦ TStat) (ihs.args ks kb) fun sa la sla fs fl _ _ _ _ _ _ ↦
      node (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (kown lf s) sa) f) fs) 51) (kput res))
        (Nat.add (Nat.add (Nat.add (Nat.add (kown lf l) la) (kfl fsl)) fl) 23)
        (Nat.add (kown lf (Nat.succ sl)) sla)

/-- No terms. -/
def nilK : LStat := ⟨fun _ _ ↦ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun _ _ _ _ ↦ (0, 0, 0)⟩

/-- Terms read as arguments, from the first's and the rest's. -/
def consArgsK (ih : TFun) (ihs : LStat) (ks : List ℕ) (kb : List Bool) : AStat :=
  TStat.casesOn (motive := fun _ ↦ AStat) (ih ks kb false) fun s l sl lf f fsl ↦
    AStat.casesOn (motive := fun _ ↦ AStat) (ihs.args ks kb)
      fun s' l' sl' fs fl f₁ f₂ _ g₁ g₂ _ ↦
        seqN (Nat.add (kown lf s) s') fun a ↦ seqN (Nat.add (kown lf l) l') fun b ↦
        seqN (Nat.add (kown lf (Nat.succ sl)) sl') fun c ↦
        seqN (Nat.add (Nat.add f 5) fs) fun d ↦ seqN (Nat.add (Nat.add (kfl fsl) 2) fl) fun e ↦
        seqN (Nat.add f f₁) fun h₂ ↦ seqN (Nat.add f f₂) fun h₃ ↦
        seqN (Nat.add (kfl fsl) g₁) fun k₂ ↦ seqN (Nat.add (kfl fsl) g₂) fun k₃ ↦
          ⟨a, b, c, d, e, f, h₂, h₃, kfl fsl, k₂, k₃⟩

/-- Terms read as alternatives, from the first's and the rest's. -/
def consAltsK (ih : TFun) (ihs : LStat) (ks : List ℕ) (kb : List Bool) (res : Bool)
    (ars : List ℕ) : ℕ × ℕ × ℕ :=
  seqN (kgetD ars 0 0) fun n ↦
    TStat.casesOn (motive := fun _ ↦ ℕ × ℕ × ℕ)
      (ih (List.replicate n 5 ++ ks) (List.replicate n true ++ kb) res) fun s l sl _ _ _ ↦
      Prod.casesOn (motive := fun _ ↦ ℕ × ℕ × ℕ) (ihs.alts ks kb res ars.tail) fun sa p ↦
        Prod.casesOn (motive := fun _ ↦ ℕ × ℕ × ℕ) p fun la sla ↦
          seqN (Nat.add (Nat.add (Nat.add (Nat.mul 10 n) s) 4) sa) fun x ↦
          seqN (Nat.add (Nat.add (Nat.add (Nat.mul 4 n) l) 2) la) fun y ↦
          seqN (Nat.add (Nat.add n sl) sla) fun z ↦ (x, y, z)

/-- **A term's code, in one walk** by the recursor. -/
noncomputable def sizeK : Term → TFun :=
  @Term.rec (fun _ ↦ TFun) (fun _ ↦ LStat) posK litK (fun o _ ih ↦ primK o ih) ctorK
    (fun _ _ ih ↦ fieldK ih) (fun _ alts ars ih ihs ↦ caseK (klen alts) ars ih ihs)
    (fun _ _ ih ihb ↦ letK ih ihb) (fun _ _ ih ↦ fwdK 16 9 ih) (fun _ _ ih ↦ fwdK 14 8 ih)
    (fun _ _ ih ihs ↦ appK ih ihs) nilK
    (fun _ _ ih ihs ↦ ⟨consArgsK ih ihs, consAltsK ih ihs⟩)

/-- Terms' code. -/
noncomputable def sizeKs : List Term → LStat :=
  @Term.rec_1 (fun _ ↦ TFun) (fun _ ↦ LStat) posK litK (fun o _ ih ↦ primK o ih) ctorK
    (fun _ _ ih ↦ fieldK ih) (fun _ alts ars ih ihs ↦ caseK (klen alts) ars ih ihs)
    (fun _ _ ih ihb ↦ letK ih ihb) (fun _ _ ih ↦ fwdK 16 9 ih) (fun _ _ ih ↦ fwdK 14 8 ih)
    (fun _ _ ih ihs ↦ appK ih ihs) nilK
    (fun _ _ ih ihs ↦ ⟨consArgsK ih ihs, consAltsK ih ihs⟩)

/-! ### `sizeK` is the definitions' -/

/-- A term's statistics, by their definitions. -/
def tspec (t : Term) (ks : List ℕ) (kb : List Bool) (res : Bool) : TStat :=
  ⟨sizeTerm ks res t, lenTerm kb t, slotsTerm t, isLeaf t, subSize ks t, subSlot kb t⟩

/-- Arguments' statistics, by their definitions. -/
def aspec (ts : List Term) (ks : List ℕ) (kb : List Bool) : AStat :=
  ⟨sizeArgs ks ts, lenArgs kb ts, slotsArgs ts, fwdSize (ts.map (subSize ks)),
    fwdLen (ts.map (subSlot kb)), ((ts.map (subSize ks)).take 1).sum,
    ((ts.map (subSize ks)).take 2).sum, ((ts.map (subSize ks)).take 3).sum,
    (((ts.map (subSlot kb)).take 1).map flOf).sum, (((ts.map (subSlot kb)).take 2).map flOf).sum,
    (((ts.map (subSlot kb)).take 3).map flOf).sum⟩

theorem kput_eq (res : Bool) : kput res = putSize res := by cases res <;> rfl

theorem kfl_eq (b : Bool) : kfl b = flOf b := by cases b <;> rfl

theorem kown_eq (lf : Bool) (n : ℕ) : kown lf n = if lf then 0 else n := by cases lf <;> rfl

theorem TStat.mk'_eq (a b c : ℕ) (lf : Bool) (d : ℕ) (e : Bool) :
    TStat.mk' a b c lf d e = ⟨a, b, c, lf, d, e⟩ := by simp only [TStat.mk', seqN_eq]

theorem fetchAllSize_eq (l : List ℕ) : fetchAllSize l = (l.take 3).sum := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [fetchAllSize, Nat.add_assoc]

theorem fetchAllLen_eq (l : List Bool) : fetchAllLen l = ((l.take 3).map flOf).sum := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [fetchAllLen, Nat.add_assoc]

theorem kgetD_zero (ars : List ℕ) : kgetD ars 0 0 = ars.headD 0 := by
  rw [kgetD_eq]; cases ars <;> rfl

attribute [local simp] kput_eq kfl_eq kown_eq TStat.mk'_eq kgetD_eq klen_eq limbsK_eq node leafK
  flOf

section Nodes

variable {o : PrimitiveOperation} {k i f : ℕ} {t b u : Term} {ts alts : List Term} {ars : List ℕ}

/-- A node with code is no leaf. -/
theorem isLeaf_primitive : isLeaf (.primitive o ts) = false := rfl
theorem isLeaf_ctor : isLeaf (.constructor k (u :: ts)) = false := rfl
theorem isLeaf_field : isLeaf (.field i t) = false := rfl
theorem isLeaf_case : isLeaf (.case t alts ars) = false := rfl
theorem isLeaf_letIn : isLeaf (.letIn t b) = false := rfl
theorem isLeaf_call : isLeaf (.call f ts) = false := rfl
theorem isLeaf_closure : isLeaf (.closure f ts) = false := rfl
theorem isLeaf_apply : isLeaf (.applyClosure t ts) = false := rfl

end Nodes

attribute [local simp] isLeaf_primitive isLeaf_ctor isLeaf_field isLeaf_case isLeaf_letIn
  isLeaf_call isLeaf_closure isLeaf_apply

mutual
theorem sizeK_eq : ∀ t ks kb res, sizeK t ks kb res = tspec t ks kb res
  | .position i, ks, kb, res => by
    simp [sizeK, posK, tspec, sizeTerm, lenTerm, slotsTerm, isLeaf, subSize, subSlot, leafSize,
      leafSlot]
  | .literal v, ks, kb, res => by
    rcases v with n | ⟨k, fs⟩ | xs | ⟨g, us⟩ <;>
      simp [sizeK, litK, tspec, sizeTerm, lenTerm, slotsTerm, isLeaf, subSize, subSlot, leafSize,
        leafSlot]
  | .primitive o ts, ks, kb, res => by
    show primK o (sizeKs ts) ks kb res = _
    simp only [primK, sizeKs_args ts ks kb, aspec, tspec]
    simp [sizeTerm, lenTerm, slotsTerm, subSize, subSlot, fetchAllSize_eq, fetchAllLen_eq,
      Nat.add_assoc]
  | .constructor k ts, ks, kb, res => by
    show ctorK k ts (sizeKs ts) ks kb res = _
    rcases ts with _ | ⟨t, ts⟩
    · simp [ctorK, tspec, sizeTerm, lenTerm, slotsTerm, isLeaf, subSize, subSlot, leafSize,
        leafSlot, slotsArgs]
    · simp only [ctorK, sizeKs_args (t :: ts) ks kb, aspec, tspec]
      simp [sizeTerm, lenTerm, slotsTerm, subSize, subSlot, Nat.add_assoc]
  | .field i t, ks, kb, res => by
    show fieldK (sizeK t) ks kb res = _
    simp only [fieldK, sizeK_eq t ks kb false, tspec]
    simp [sizeTerm, lenTerm, slotsTerm, subSize, subSlot]
  | .case t alts ars, ks, kb, res => by
    show caseK (klen alts) ars (sizeK t) (sizeKs alts) ks kb res = _
    simp only [caseK, sizeK_eq t ks kb false, sizeKs_alts alts ks kb res ars, tspec]
    simp [sizeTerm, lenTerm, slotsTerm, subSize, subSlot, Nat.add_assoc]
  | .letIn t b, ks, kb, res => by
    show letK (sizeK t) (sizeK b) ks kb res = _
    simp only [letK, sizeK_eq t ks kb false, tspec]
    simp only [sizeK_eq b, tspec]
    simp [sizeTerm, lenTerm, slotsTerm, subSize, subSlot]
  | .call f ts, ks, kb, res => by
    show fwdK 16 9 (sizeKs ts) ks kb res = _
    simp only [fwdK, sizeKs_args ts ks kb, aspec, tspec]
    simp [sizeTerm, lenTerm, slotsTerm, subSize, subSlot, Nat.add_assoc]
  | .closure f ts, ks, kb, res => by
    show fwdK 14 8 (sizeKs ts) ks kb res = _
    simp only [fwdK, sizeKs_args ts ks kb, aspec, tspec]
    simp [sizeTerm, lenTerm, slotsTerm, subSize, subSlot, Nat.add_assoc]
  | .applyClosure t ts, ks, kb, res => by
    show appK (sizeK t) (sizeKs ts) ks kb res = _
    simp only [appK, sizeK_eq t ks kb false, sizeKs_args ts ks kb, aspec, tspec]
    simp [sizeTerm, lenTerm, slotsTerm, subSize, subSlot, Nat.add_assoc]

theorem sizeKs_args : ∀ ts ks kb, (sizeKs ts).args ks kb = aspec ts ks kb
  | [], _, _ => rfl
  | t :: ts, ks, kb => by
    show consArgsK (sizeK t) (sizeKs ts) ks kb = _
    simp only [consArgsK, sizeK_eq t ks kb false, sizeKs_args ts ks kb, aspec, tspec, seqN_eq]
    simp [sizeArgs, lenArgs, slotsArgs, fwdSize, fwdLen, Nat.add_assoc]

theorem sizeKs_alts : ∀ ts ks kb res ars, (sizeKs ts).alts ks kb res ars =
    (sizeAlts ks res ars ts, lenAlts kb ars ts, slotsAlts ars ts)
  | [], _, _, _, _ => rfl
  | t :: ts, ks, kb, res, ars => by
    show consAltsK (sizeK t) (sizeKs ts) ks kb res ars = _
    simp only [consAltsK, kgetD_zero, seqN_eq, sizeK_eq t, sizeKs_alts ts ks kb res ars.tail,
      tspec]
    simp [sizeAlts, lenAlts, slotsAlts, Nat.add_assoc]
end

/-- The bodies' sizes (each with its prologue and return), lengths, and largest fresh slots, the
arguments `argCap`. -/
noncomputable def bodiesK (argCap : ℕ) (bs : List Term) : ℕ × ℕ × ℕ :=
  List.rec (motive := fun _ ↦ ℕ × ℕ × ℕ) (0, 0, 0) (fun b _ ih ↦
    TStat.casesOn (motive := fun _ ↦ ℕ × ℕ × ℕ)
      (sizeK b (List.replicate argCap 5) (List.replicate argCap true) true) fun s l sl _ _ _ ↦
      Prod.casesOn (motive := fun _ ↦ ℕ × ℕ × ℕ) ih fun s' p ↦
        Prod.casesOn (motive := fun _ ↦ ℕ × ℕ × ℕ) p fun l' sl' ↦
          seqN (Nat.add (Nat.add s 12) s') fun x ↦ seqN (Nat.add (Nat.add l 5) l') fun y ↦
          seqN (kmax sl sl') fun z ↦ (x, y, z)) bs

theorem bodiesK_eq (argCap : ℕ) (bs : List Term) : bodiesK argCap bs =
    ((bs.map fun b ↦ sizeTerm (List.replicate argCap 5) true b + 12).sum,
      (bs.map (bodyLen argCap)).sum, slotsMax bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bodiesK] at ih ⊢
    rw [ih, sizeK_eq]
    simp [tspec, seqN_eq, kmax_eq, bodyLen, slotsMax]
    omega

/-- The size, the length, whether a literal holds a closure, and the heap's base plus the largest
frame of the program of bodies `bs`, from `statsKs` and `bodiesK`. -/
noncomputable def evalK (bs : List Term) : ℕ × ℕ × ℕ × ℕ :=
  Stats.casesOn (statsKs bs) fun cap call apply record tag bad jt data ↦
    seqN (kmax 1 (kmax call (Nat.add cap apply))) fun argCap ↦
    Prod.casesOn (bodiesK argCap bs) fun size p ↦ Prod.casesOn p fun len slots ↦
    seqN (Nat.add (Nat.add 2 argCap) slots) fun maxFrame ↦
    seqN (Nat.add (Nat.add maxFrame record) 3) fun poolSize ↦
    seqN (Nat.add 2 tag) fun tagCount ↦
    (2 * poolSize + 2 * tagCount + 89 + size + jt + data,
      poolSize + tagCount + 27 + epilogueLen + len + jt, bad,
      regEnd + poolSize + tagCount + jt + maxFrame)

/-- **`evalK` gives the numbers an evaluation module states.** -/
theorem evalK_eq (bs : List Term) : evalK bs = (ramSizeOf bs, ramLengthOf bs,
    termsMax badLiteral bs, (layoutOf ⟨bs⟩).heapBase + (layoutOf ⟨bs⟩).maxFrame) := by
  unfold evalK
  rw [statsKs_eq bs]
  simp only [statsOfList, seqN_eq, kmax_eq]
  rw [bodiesK_eq]
  simp only [ramSizeOf, sizeCore, ramLengthOf, lengthCore, jtSizeOf, dataSizeOf, layoutOf]
  rfl

end

end Cost.Ram.Eval
