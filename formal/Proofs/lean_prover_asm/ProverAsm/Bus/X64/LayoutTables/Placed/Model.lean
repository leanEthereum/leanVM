module

public import ProverAsm.Bus.X64.LayoutTables.Placed.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.FormAdd
public import ProverAsm.Bus.X64.LayoutTables.Term.Entry

/-!
# `placed`'s model, step by step

`keccakPlacedRs place base k` as the loop computes it: the form after the first `c` placed writes (`accF`), one
write's step (`stepF`), the last `accF 8` (`accF_eight`). A step's terms `keccak_place_limb(c, k)` (`limb_*`: the
fill columns, else the output word from the switch table, the input words' columns), and the sum of their products
after the first `i` of the four entries (`sumP`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open ProverAsm.Model.Layout.Verifier LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- Write `c`'s step: if its cells reach limb `k`, the output word `out(k)` and `keccak_place_limb(c, k)`'s terms
under `place[c]`. -/
def stepF (place : List Nat) (k : Nat) (form : FormRs) (c : Nat) : FormRs :=
  if k < 2 * placedCellsRs (2 * c) then
    (form.add (prod (place.getD c 0) (keccakOutRs + k) 0)).add
      (FormRs.sum ((keccakPlaceLimbRs c k).map (prod (place.getD c 0) · 0)))
  else form

/-- The form after the first `c` placed writes. -/
def accF (place : List Nat) (fb : FormRs) (k c : Nat) : FormRs := (List.range c).foldl (stepF place k) fb

theorem accF_zero (place : List Nat) (fb : FormRs) (k : Nat) : accF place fb k 0 = fb := rfl

theorem accF_succ (place : List Nat) (fb : FormRs) (k c : Nat) :
    accF place fb k (c + 1) = stepF place k (accF place fb k c) c := by
  simp [accF, List.range_succ, List.foldl_append]

theorem foldl_filter' {α β : Type} (p : α → Bool) (f : β → α → β) :
    ∀ (l : List α) (b : β), (l.filter p).foldl f b = l.foldl (fun b a => if p a then f b a else b) b
  | [], _ => rfl
  | a :: l, b => by
    by_cases h : p a <;> simp [h, foldl_filter' p f l]

/-- **The loop's form after the eight writes** is `keccakPlacedRs`. -/
theorem accF_eight {place : List Nat} (hl : place.length = 8) (fb : FormRs) (k : Nat) :
    accF place fb k 8 = keccakPlacedRs place fb k := by
  unfold keccakPlacedRs
  rw [foldl_filter']
  match place, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    simp only [accF, stepF, List.range, List.range.loop, List.zipIdx, List.foldl, decide_eq_true_eq,
      List.getD_cons_zero, List.getD_cons_succ]

/-- `keccak_place_limb`'s terms are at most four. -/
theorem limb_len (c k : Nat) : (keccakPlaceLimbRs c k).length ≤ 4 := by
  unfold keccakPlaceLimbRs
  dsimp only
  split
  · simp
  · split
    · simp
    · refine (List.length_filterMap_le _ _).trans ?_
      simp

/-- A sum of one-term forms has at most their count of terms. -/
theorem sum_prods_len (f : Nat) (l : List Nat) : (FormRs.sum (l.map (prod f · 0))).terms.length ≤ l.length := by
  suffices h : ∀ (l : List Nat) (a : FormRs),
      ((l.map (prod f · 0)).foldl FormRs.add a).terms.length ≤ a.terms.length + l.length by
    have := h l {}
    have h0 : ({} : FormRs).terms.length = 0 := rfl
    unfold FormRs.sum
    omega
  intro l
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    have h1 := ih (a.add (prod f x 0))
    have h2 := Tables.FormRs.add_length_le a (prod f x 0)
    have h3 : (prod f x 0).terms.length = 1 := rfl
    simp only [List.map_cons, List.foldl_cons, List.length_cons]
    omega

/-- A step adds at most five terms. -/
theorem stepF_len (place : List Nat) (k : Nat) (form : FormRs) (c : Nat) :
    (stepF place k form c).terms.length ≤ form.terms.length + 5 := by
  unfold stepF
  split
  · have h1 := Tables.FormRs.add_length_le (form.add (prod (place.getD c 0) (keccakOutRs + k) 0))
      (FormRs.sum ((keccakPlaceLimbRs c k).map (prod (place.getD c 0) · 0)))
    have h2 := Tables.FormRs.add_length_le form (prod (place.getD c 0) (keccakOutRs + k) 0)
    have h3 := sum_prods_len (place.getD c 0) (keccakPlaceLimbRs c k)
    have h4 := limb_len c k
    have : (prod (place.getD c 0) (keccakOutRs + k) 0).terms.length = 1 := rfl
    omega
  · omega

theorem accF_len (place : List Nat) (fb : FormRs) (k : Nat) :
    ∀ c, (accF place fb k c).terms.length ≤ fb.terms.length + 5 * c
  | 0 => by simp [accF_zero]
  | c + 1 => by
    rw [accF_succ]
    have := stepF_len place k (accF place fb k c) c
    have := accF_len place fb k c
    omega

theorem accF_sorted (place : List Nat) {fb : FormRs} (hfb : fb.Sorted) (k : Nat) :
    ∀ c, (accF place fb k c).Sorted
  | 0 => hfb
  | c + 1 => by
    rw [accF_succ]
    unfold stepF
    split
    · exact FormRs.add_sorted (FormRs.add_sorted (accF_sorted place hfb k c) _) _
    · exact accF_sorted place hfb k c

/-! ## Nonempty sums -/

theorem entryAdd_ne_nil : ∀ (ts : List (List Nat × E)) (m : List Nat) (v : E), entryAdd ts m v ≠ []
  | [], _, _ => by simp [entryAdd]
  | (m', c) :: rest, m, v => by
    simp only [entryAdd]
    split <;> simp

theorem foldl_entryAdd_ne_nil (w : E) :
    ∀ (gs ts : List (List Nat × E)), gs ≠ [] → gs.foldl (fun acc t => entryAdd acc t.1 (w * t.2)) ts ≠ []
  | [], _, h => absurd rfl h
  | [t], ts, _ => by simpa using entryAdd_ne_nil ts t.1 (w * t.2)
  | t :: t' :: gs, ts, _ => by
    simp only [List.foldl_cons]
    exact foldl_entryAdd_ne_nil w (t' :: gs) _ (by simp)

theorem foldl_entryAdd_ne_nil' (w : E) :
    ∀ (gs ts : List (List Nat × E)), ts ≠ [] → gs.foldl (fun acc t => entryAdd acc t.1 (w * t.2)) ts ≠ []
  | [], _, h => h
  | t :: gs, ts, _ => by
    simp only [List.foldl_cons]
    exact foldl_entryAdd_ne_nil' w gs _ (entryAdd_ne_nil ts t.1 (w * t.2))

/-- A sum into a nonempty form is nonempty. -/
theorem add_ne_nil_left {f : FormRs} (hf : f.terms ≠ []) (g : FormRs) : (f.add g).terms ≠ [] :=
  foldl_entryAdd_ne_nil' 1 g.terms f.terms hf

/-- **A sum with a nonempty form is nonempty.** -/
theorem add_ne_nil (f : FormRs) {g : FormRs} (hg : g.terms ≠ []) : (f.add g).terms ≠ [] :=
  foldl_entryAdd_ne_nil 1 g.terms f.terms hg

/-- Some write before `c` reaches limb `k`. -/
def Added (k c : Nat) : Prop := ∃ c' < c, k < 2 * placedCellsRs (2 * c')

instance (k c : Nat) : Decidable (Added k c) := by unfold Added; infer_instance

/-- Before any write reaches limb `k`, the form is `base`. -/
theorem accF_base (place : List Nat) (fb : FormRs) (k : Nat) :
    ∀ c, ¬Added k c → accF place fb k c = fb
  | 0, _ => rfl
  | c + 1, h => by
    rw [accF_succ, accF_base place fb k c fun ⟨c', hc', hk⟩ => h ⟨c', by omega, hk⟩]
    have hk : ¬k < 2 * placedCellsRs (2 * c) := fun hk => h ⟨c, by omega, hk⟩
    unfold stepF
    simp [hk]

/-- After a write reaches limb `k`, the form is nonempty. -/
theorem accF_ne_nil (place : List Nat) (fb : FormRs) (k : Nat) :
    ∀ c, Added k c → (accF place fb k c).terms ≠ []
  | 0, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | c + 1, h => by
    rw [accF_succ]
    unfold stepF
    split
    · exact add_ne_nil_left (add_ne_nil _ (by simp [prod, FormRs.term])) _
    · obtain ⟨c', hc', hk⟩ := h
      rcases Nat.lt_or_ge c' c with h' | h'
      · exact accF_ne_nil place fb k c ⟨c', h', hk⟩
      · obtain rfl : c' = c := by omega
        contradiction

/-- A one-entry form's term, the monomial `[min(a, b), max(a, b)]` with value `E::ONE`: `prod(a, b, 0)`. -/
theorem term_prod (a b : Nat) : FormRs.term [min a b, max a b] (eNew 1 0 0) = prod a b 0 := by
  show _ = FormRs.term [min a b, max a b] (gpowRs 0)
  rw [← Term.one_eq_gpow0]
  rfl

/-! ## `keccak_place_limb` -/

/-- The table's entries: `(tag, value)`, a term when its tag's low 32 bits are `1`. -/
def entSel (e : Nat × Nat) : Option Nat := if e.1 % 2 ^ 32 = 1 then some e.2 else none

/-- The sum of the products of `f` with the terms among the first `i` entries. -/
def sumP (f : Nat) (es : List (Nat × Nat)) (i : Nat) : FormRs :=
  FormRs.sum (((es.take i).filterMap entSel).map (prod f · 0))

theorem sumP_zero (f : Nat) (es : List (Nat × Nat)) : sumP f es 0 = {} := rfl

theorem sumP_succ (f : Nat) (es : List (Nat × Nat)) {i : Nat} (hi : i < es.length) :
    sumP f es (i + 1) = match entSel es[i] with
      | some v => (sumP f es i).add (prod f v 0)
      | none => sumP f es i := by
  unfold sumP
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  split <;> simp_all [FormRs.sum, List.foldl_append]

theorem sumP_sorted (f : Nat) (es : List (Nat × Nat)) (i : Nat) : (sumP f es i).Sorted := FormRs.sum_sorted _

/-- `out(k)`'s column. -/
theorem outRs : keccakOutRs = 43 := by decide +kernel

/-- **The limb below the write**: `fill_b`. -/
theorem limb_below : ∀ c < 8, ∀ k < 26, 8 * k + 8 ≤ 2 * c → keccakPlaceLimbRs c k = [16] := by decide +kernel

/-- **The limb past the write**: `fill_a`. -/
theorem limb_past : ∀ c < 8, ∀ k < 26, 2 * c < 8 * k + 8 → 2 * c + 20 ≤ 8 * k → keccakPlaceLimbRs c k = [17] := by
  decide +kernel

/-- **The limb the write covers**: the output word from the switch table at `8k - 2c + 6`, the first input word's
column when the limb starts below the write, `part_a` and the last input word's column when it ends past it. -/
theorem limb_mid : ∀ c < 8, ∀ k < 26, 2 * c < 8 * k + 8 → 8 * k < 2 * c + 20 →
    keccakPlaceLimbRs c k = swBytes.getD (8 * k + 6 - 2 * c) 0 :: ((if 8 * k < 2 * c then [99 + (2 * c - 8 * k) / 2]
      else []) ++ (if 2 * c + 20 < 8 * k + 8 then [4, 102 + (8 - (8 * k + 8 - (2 * c + 20))) / 2] else [])) := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Placed
