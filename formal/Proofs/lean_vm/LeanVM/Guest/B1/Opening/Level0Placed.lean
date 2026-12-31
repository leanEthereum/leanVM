/-
  LeanVM.Guest.B1.Opening.Level0Placed

  `level0_row` and `level0_rows` placed with their pops (`RelAtInP`): each row pops its leaf's
  cells.
-/

module

public import LeanVM.Guest.B1.Opening.Level0Fns
public import LeanVM.Guest.B1.Opening.LeafPops
public import LeanVM.Guest.B1.Main.RelAtInP
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import LeanVM.Guest.B1.Sig.BlockPops
import LeanVM.Core.Value.Conjugate

/-!
# The level-0 rows, placed

* `relAtInP_of_run`: a leaf run (`runOk`) placed on its frame alone, at a valuation satisfying its
  atoms from the hints' words, its loads and stores in the caller's region, its stores holding
  and its checks in `K` once its other atoms do;
* `l0Prep_late`, `l0Fold_late`: the checks in `K` hold where the hinted cells are an honest row's and the
  hinted limbs their word's;
* `l0Row_relAtInP`, `l0Rows_relAtInP`: a specialization on an honest leaf (`l0Lanes z` words), the weights
  at `eqw` and its fold at the query's cell `qFold`, returns the leaf's digest, popping its cells
  (`l0RowPop`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- A list literal of atoms. -/
local macro "l0_atoms" : tactic => `(tactic| (repeat' apply allAtoms_cons) <;> exact allAtoms_nil)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader} {σ : Val}

/-! ## A leaf run, placed -/

/-- **A leaf run, placed** on its frame: on arguments whose pointers `spec` names are in `K` and
readable in the region `R`, the cells `sts` names in `R`, a valuation satisfies its atoms, its
witness hints' cells holding `h`'s words (those checked in `K` one limb), when its late atoms (`isLate`) hold at every valuation on those
arguments and hints, the limb hints' cells their words' limbs, that satisfies its other atoms. -/
theorem relAtInP_of_run {P : Program} (hP : P.Wf) {f : FnId} {fn : Fn} (hf : P.find? f = some fn)
    {spec : List (ℕ × ℕ × ℕ)} {sts : List (ℕ × ℕ)} {k : ℕ}
    (hpar : fn.params = (List.range k).map V.n) (hok : runOk spec sts fn.body k [] [] = true)
    (hspk : ∀ q ∈ spec, q.1 < k) (hstk : ∀ s ∈ sts, s.1 < k) {R : ℕ → Prop}
    {args : List E} (hargs : args.length = k) {h : Val} (hK : ∀ v, (h v).limb 2 = 0)
    (hL : ∀ x y, Stmt.atom (.assertInK x y) ∈ fn.body → (h x).limb 1 = 0)
    (hptr : ∀ q ∈ spec, IsInK (args.getD q.1 0) ∧ ∀ off, q.2.1 ≤ off → off < q.2.2 →
      (rd ((args.getD q.1 0).limb 0 * addressOfIndex off)).isSome ∧
        ∃ i, (args.getD q.1 0).limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hsreg : ∀ s ∈ sts, ∃ i, (args.getD s.1 0).limb 0 * addressOfIndex s.2 = addressOfIndex i ∧ R i)
    (hst : ∀ τ : Val, fn.params.map τ = args →
      (∀ a, Stmt.atom a ∈ fn.body → isLate sts a = false → a.Holds rd τ) →
      (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ fn.body →
        ∀ v ∈ cells, τ v = h v) →
      (∀ w cells, Stmt.atom (.hint (.limbs w cells)) ∈ fn.body →
        ∀ c (hc : c < cells.length), τ cells[c] = limbWord (τ w) c) →
      ∀ a, Stmt.atom a ∈ fn.body → isLate sts a = true → a.Holds rd τ) (fp : ℕ) :
    ∃ (τ : Val) (es : List Ev) (vs : List V), fn.params.map τ = args ∧
      walk τ fn.body = .ret es vs ∧ (∀ a, Stmt.atom a ∈ fn.body → a.Holds rd τ) ∧
      (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ fn.body → ∀ v ∈ cells, τ v = h v) ∧
      RelAtInP P fs cert rd R (fun _ ↦ False) fp (fs f) f args (vs.map τ) (evPops rd τ es) := by
  obtain ⟨A, vs, hbody, hA⟩ := runOk_atoms _ _ _ _ hok
  have hI : RunInv rd h spec sts [] [] k (fun v ↦ args.getD v.idx 0) :=
    ⟨hspk, hstk, fun q hq ↦ ⟨(hptr q hq).1, fun off hlo hhi ↦ ((hptr q hq).2 off hlo hhi).1⟩,
      fun j hj ↦ absurd hj (by simp), fun r hr ↦ absurd hr (by simp)⟩
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_run hK fn.body k [] [] _ hok hL hI
  have hp : fn.params.map τ = args := by
    rw [hpar, List.map_map]
    refine List.ext_getElem (by simp [hargs]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [h1 i (by simpa using hi1)]
    exact List.getD_eq_getElem _ _ hi2
  have hall : ∀ a, Stmt.atom a ∈ fn.body → a.Holds rd τ := fun a ha ↦ by
    cases hs : isLate sts a
    · exact h2 a ha hs
    · exact hst τ hp h2 h3 h4 a ha hs
  have hw : walk τ fn.body = .ret (A.map Ev.atom) vs := by rw [hbody]; exact walk_atoms τ A vs
  have hno : A.all (fun a ↦ !atomAllocB a) = true := List.all_eq_true.mpr fun a ha ↦ by
    obtain ⟨k', zs', ts', hk⟩ := hA a ha
    rw [(atomOk_kind hk).1]; rfl
  have hal : allocs τ (A.map Ev.atom) = [] := allocs_atoms τ hno
  have hrel := relAtInP_of_walk (P := P) (fs := fs) (cert := cert) (σ := τ) (rd := rd) hP (R := R)
    (D := fun _ ↦ False) (Dk := fun _ ↦ False) (fp := fp) (N := 0) (pss := [])
    (ps := evPops rd τ (A.map Ev.atom)) hf (Or.inr (calls_atoms A)) hp hw rfl
    (holds_atoms fun a ha ↦ hall a (by rw [hbody]; simp [ha]))
    (by rw [allocDsts_atoms hno, hal]; rfl)
    (fun q hq ↦ by
      rw [addrs_atoms] at hq
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hq
      obtain ⟨k', zs', ts', hk⟩ := hA a ha
      rw [(atomOk_kind hk).2.1] at he
      cases he)
    (by rw [calls_atoms]; exact ⟨rfl, fun _ h ↦ h⟩)
    (fun B hB ↦ by
      rw [loadAddrs_atoms] at hB
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hB
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hq
      obtain ⟨k', zs', ts', hk⟩ := hA a ha
      rcases (atomOk_kind hk).2.2 q he with ⟨r, hr, e1, e2, e3⟩ | ⟨s, hs, e1, e2⟩
      · rw [e1, h1 r.1 (hspk r hr)]
        obtain ⟨i, hi, hR⟩ := ((hptr r hr).2 q.2 e2 e3).2
        exact ⟨i, hi, Or.inr (Or.inl hR)⟩
      · rw [e1, e2, h1 s.1 (hstk s hs)]
        obtain ⟨i, hi, hR⟩ := hsreg s hs
        exact ⟨i, hi, Or.inr (Or.inl hR)⟩)
    (fun _ h ↦ h.elim) (splice_nil_of_calls _ (calls_atoms A))
  rw [hal] at hrel
  exact ⟨τ, _, vs, hp, hw, hall, h3, by simpa using hrel⟩

/-! ## The rows' pops -/

/-- **A leaf's entry**: its `l0N z` cells, one `merkle_leaf_rows` entry. -/
def l0RowPop (z : ℕ) (row : List K) : Pop := ("merkle_leaf_rows", (List.range (l0N z)).map (rowCell row))

theorem conjT_noWit (v k : ℕ) (c : E) : noWit (conjT v k c) = true := rfl

theorem l0LoadT_noWit (p : V) (k n : ℕ) : noWit (l0LoadT p k n) = true :=
  noWit_iff.mpr fun s hs ↦ by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs; rfl

theorem l0DotT_noWit (z w b D : ℕ) : noWit (l0DotT z w b D) = true :=
  noWit_flatten_map fun g _ ↦ by
    unfold l0GroupT l0SumT
    rw [noWit_append, noWit_flatten_map fun i _ ↦ by split <;> rfl]
    split <;> rfl

theorem l0FoldT_noWit (z w b D : ℕ) : noWit (l0FoldT z w b D) = true := by
  unfold l0FoldT
  rw [noWit_append, noWit_append, noWit_append, l0DotT_noWit, l0DotT_noWit, conjT_noWit]
  rfl

theorem l0PadT_noWit (z b : ℕ) : noWit (l0PadT z b) = true := by
  unfold l0PadT
  split
  · rw [noWit_append]; split <;> rfl
  · rfl

theorem l0PrepT_fallPops (z b : ℕ) : FallPops rd σ (l0PrepT z b) [rowPop σ b (l0N z)] := by
  unfold l0PrepT
  refine Sig.FallPops.congr_pops ((((FallPops.atom _).append (fallPops_noWit σ (by split <;> rfl))).append
    (fallPops_noWit σ (halvesT_noWit _ _ _))).append (fallPops_noWit σ (l0PadT_noWit _ _))) ?_
  simp [Atom.pops, Hint.pops, Dest.words, rowPop]

theorem l0XorT_noWit (z b pr kL k : ℕ) : noWit (l0XorT z b pr kL k) = true := by
  unfold l0XorT
  rw [noWit_append, noWit_map fun _ ↦ rfl]
  split <;> rfl

theorem l0LeafT_noWit (z b pr kL : ℕ) : noWit (l0LeafT z b pr kL) = true :=
  noWit_flatten_map fun k _ ↦ by
    unfold l0BlockT
    split
    · rfl
    · rw [noWit_append, l0XorT_noWit]; rfl

theorem l0RowA_fallPops (z : ℕ) : FallPops rd σ (l0RowA z) [rowPop σ l0B (l0N z)] := by
  unfold l0RowA
  dsimp only
  exact Sig.FallPops.congr_pops ((((((fallPops_noWit σ (l0LoadT_noWit _ _ _)).append
    (l0PrepT_fallPops z l0B)).append (fallPops_noWit σ (ss := oqPadT _) rfl)).append
    (fallPops_noWit σ (l0LeafT_noWit _ _ _ _))).append (fallPops_noWit σ (l0FoldT_noWit _ _ _ _))).append
    (fallPops_noWit σ (ss := [_]) rfl)) (by simp)

theorem l0RowsA_fallPops (z : ℕ) :
    FallPops rd σ (l0RowsA z) [rowPop σ l0B0 (l0N z), rowPop σ (l0B1 z) (l0N z)] := by
  unfold l0RowsA
  dsimp only
  exact Sig.FallPops.congr_pops ((((((((((fallPops_noWit σ (l0LoadT_noWit _ _ _)).append
    (l0PrepT_fallPops z l0B0)).append (fallPops_noWit σ (ss := oqPadT _) rfl)).append
    (fallPops_noWit σ (l0LeafT_noWit _ _ _ _))).append (l0PrepT_fallPops z (l0B1 z))).append
    (fallPops_noWit σ (l0LeafT_noWit _ _ _ _))).append (fallPops_noWit σ (l0FoldT_noWit _ _ _ _))).append
    (fallPops_noWit σ (ss := [_]) rfl)).append (fallPops_noWit σ (l0FoldT_noWit _ _ _ _))).append
    (fallPops_noWit σ (ss := [_]) rfl)) (by simp)

/-- The row's hint is a statement of its preparation. -/
theorem mem_l0PrepT_row (z b : ℕ) : Stmt.atom (.hint (.witness "merkle_leaf_rows"
    (.stack ((List.range (l0N z)).map fun j ↦ .n (b + j))))) ∈ l0PrepT z b := by
  unfold l0PrepT oqRowT
  simp

/-! ## The late atoms but the stores -/

theorem halvesT_noLate (n : ℕ) (pk : ℕ → ℕ) (h : ℕ) : noLate (halvesT n pk h) = true :=
  noLate_flatten_map fun _ _ ↦ rfl

theorem l0PadT_noLate (z b : ℕ) : noLate (l0PadT z b) = true := by
  unfold l0PadT
  split
  · rw [noLate_append]; split <;> rfl
  · rfl

theorem l0XorT_noLate (z b pr kL k : ℕ) : noLate (l0XorT z b pr kL k) = true := by
  unfold l0XorT
  rw [noLate_append, noLate_map fun _ ↦ rfl]
  split <;> rfl

theorem l0LeafT_noLate (z b pr kL : ℕ) : noLate (l0LeafT z b pr kL) = true :=
  noLate_flatten_map fun k _ ↦ by
    unfold l0BlockT
    split
    · rfl
    · rw [noLate_append, l0XorT_noLate]; rfl

theorem l0DotT_noLate (z w b D : ℕ) : noLate (l0DotT z w b D) = true :=
  noLate_flatten_map fun g _ ↦ by
    unfold l0GroupT l0SumT
    rw [noLate_append, noLate_flatten_map fun i _ ↦ by split <;> rfl]
    split <;> rfl

/-- A read through the weights' pointer, parameter `0`, is no store of a query's cell. -/
theorem l0LoadT_notLate {sts : List (ℕ × ℕ)} (hsts : ∀ s ∈ sts, s.1 ≠ 0) {k n : ℕ} {a : Atom}
    (ha : Stmt.atom a ∈ l0LoadT (.n 0) k n) : isLate sts a = false := by
  obtain ⟨c, -, e⟩ := List.mem_map.mp ha
  obtain rfl := Stmt.atom.inj e
  exact List.any_eq_false.mpr fun s hs ↦ by
    have : Nat.beq 0 s.1 = false := by
      cases h : s.1 with
      | zero => exact absurd h (hsts s hs)
      | succ => rfl
    show (Nat.beq 0 s.1 && _) = true → False
    rw [this]; exact Bool.false_ne_true

/-- The limb hints of `ss` hold their words' limbs. -/
def LimbsAt (σ : Val) (ss : List Stmt) : Prop :=
  ∀ w cells, Stmt.atom (.hint (.limbs w cells)) ∈ ss →
    ∀ c (hc : c < cells.length), σ cells[c] = limbWord (σ w) c

/-- **`conjugate`'s checks in `K` hold** at the limbs of its word. -/
theorem conj_late {sts : List (ℕ × ℕ)} {v k : ℕ} {c : E}
    (hA : ∀ a, Stmt.atom a ∈ conjT v k c → isLate sts a = false → a.Holds rd σ)
    (hl : LimbsAt σ (conjT v k c)) : ∀ a, Stmt.atom a ∈ conjT v k c → a.Holds rd σ := by
  have a2 := hA (.add (.n (k + 2)) (.n v) (.n k)) (by simp [conjT]) rfl
  have c3 := hA (.const (.n (k + 3)) (word 1 0 1)) (by simp [conjT]) rfl
  have m4 := hA (.mul (.n (k + 4)) (.n (k + 2)) (.n (k + 3))) (by simp [conjT]) rfl
  have a5 := hA (.add (.n (k + 5)) (.n (k + 4)) (.n (k + 1))) (by simp [conjT]) rfl
  have c6 := hA (.const (.n (k + 6)) (word 1 0 1)) (by simp [conjT]) rfl
  have m7 := hA (.mul (.n (k + 7)) (.n (k + 5)) (.n (k + 6))) (by simp [conjT]) rfl
  simp only [Atom.Holds] at a2 c3 m4 a5 c6 m7
  have h0 : σ (.n k) = ofK ((σ (.n v)).limb 0) :=
    hl (.n v) [.n k, .n (k + 1)] (by simp [conjT]) 0 (by simp)
  have h1 : σ (.n (k + 1)) = ofK ((σ (.n v)).limb 1) :=
    hl (.n v) [.n k, .n (k + 1)] (by simp [conjT]) 1 (by simp)
  have h7 : σ (.n (k + 7)) = ofK ((σ (.n v)).limb 2) := by
    rw [m7, a5, m4, a2, c3, c6, word_y_inv, h0, h1, limbs_top]
  intro a ha
  cases a with
  | assertInK x y =>
    simp only [conjT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq, reduceCtorEq, false_or,
      Atom.assertInK.injEq] at ha
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h0 ▸ ofK_isInK _, h1 ▸ ofK_isInK _⟩
    · exact ⟨h7 ▸ ofK_isInK _, h7 ▸ ofK_isInK _⟩
  | load => simp [conjT] at ha
  | _ => exact hA _ ha rfl

/-- **The fold's checks in `K` hold.** -/
theorem l0Fold_late {sts : List (ℕ × ℕ)} {z w b D : ℕ}
    (hA : ∀ a, Stmt.atom a ∈ l0FoldT z w b D → isLate sts a = false → a.Holds rd σ)
    (hl : LimbsAt σ (l0FoldT z w b D)) : ∀ a, Stmt.atom a ∈ l0FoldT z w b D → a.Holds rd σ := by
  intro a ha
  have ha' := ha
  unfold l0FoldT at ha hA hl
  simp only [List.mem_append] at ha
  rcases ha with ((h | h) | h) | h
  · exact hA a (by simp [h]) (not_late_of_noLate (l0DotT_noLate _ _ _ _) _ h)
  · exact hA a (by simp [h]) (not_late_of_noLate (l0DotT_noLate _ _ _ _) _ h)
  · exact conj_late (fun a h ↦ hA a (by simp [h])) (fun w cells h ↦ hl w cells (by simp [h])) a h
  · exact hA a (by simp only [List.mem_append]; exact Or.inr h) (not_late_of_noLate (ss := [_]) rfl _ h)

/-! ## An honest row in the frame -/

/-- The words a leaf's hint gives the cells from `b`: the leaf's cells. -/
def l0Hint (b : ℕ) (row : List K) : Val := fun v ↦ rowCell row (v.idx - b)

theorem rowCell_limb2 (row : List K) (c : ℕ) : (rowCell row c).limb 2 = 0 := rfl

/-- **The leaf's checks in `K` hold** where its hinted cells are an honest leaf's: an odd count's last cell
is one word. -/
theorem l0Prep_late {sts : List (ℕ × ℕ)} {z b : ℕ} {row : List K}
    (hlen : row.length = l0Lanes z)
    (hA : ∀ a, Stmt.atom a ∈ l0PrepT z b → isLate sts a = false → a.Holds rd σ)
    (hσ : ∀ j < l0N z, σ (.n (b + j)) = rowCell row j) :
    ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ := by
  intro a ha
  have ha' := ha
  unfold l0PrepT oqRowT at ha
  rcases List.mem_append.mp ha with ha | h
  · rcases List.mem_append.mp ha with ha | h
    · rcases List.mem_append.mp ha with h | h
      · exact hA a ha' (not_late_of_noLate (ss := [_]) rfl _ h)
      · split at h
        · -- the last cell, its word `n - 1` and the zero past the leaf
          rename_i hodd
          obtain rfl := Stmt.atom.inj (List.mem_singleton.mp h)
          have hN : l0N z = (l0Lanes z + 1) / 2 := rfl
          have hnone : row.getD (2 * (l0N z - 1) + 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
          have hk : IsInK (σ (.n (b + l0N z - 1))) := by
            rw [show b + l0N z - 1 = b + (l0N z - 1) by omega, hσ _ (by omega), rowCell, isInK_ofLimbs_iff, hnone]
            exact ⟨rfl, rfl⟩
          exact ⟨hk, hk⟩
        · simp at h
    · exact hA a ha' (not_late_of_noLate (halvesT_noLate _ _ _) _ h)
  · exact hA a ha' (not_late_of_noLate (l0PadT_noLate _ _) _ h)

/-! ### The words checked in `K` -/

/-- A block without late atoms checks no word in `K`. -/
theorem not_assert_of_noLate {ss : List Stmt} (h : noLate ss = true) {x y : V} : Stmt.atom (.assertInK x y) ∉ ss :=
  fun hm ↦ absurd (not_late_of_noLate h [] hm) (by simp [isLate])

/-- A leaf's preparation checks its last cell in `K` alone, an odd count's. -/
theorem l0PrepT_assert {z b : ℕ} {x y : V} (h : Stmt.atom (.assertInK x y) ∈ l0PrepT z b) :
    l0Lanes z % 2 = 1 ∧ x = .n (b + l0N z - 1) := by
  unfold l0PrepT oqRowT at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact absurd h (not_assert_of_noLate (ss := [_]) rfl)
      · split at h
        · rename_i hodd
          exact ⟨hodd, (Atom.assertInK.inj (Stmt.atom.inj (List.mem_singleton.mp h))).1⟩
        · simp at h
    · exact absurd h (not_assert_of_noLate (halvesT_noLate _ _ _))
  · exact absurd h (not_assert_of_noLate (l0PadT_noLate _ _))

/-- A fold from `D` checks in `K` values it defines. -/
theorem l0FoldT_assert {z w b D : ℕ} {x y : V} (h : Stmt.atom (.assertInK x y) ∈ l0FoldT z w b D) :
    ∃ j, D ≤ j ∧ x = .n j := by
  have hD : D ≤ l0Cj z D := by unfold l0Cj l0D2 l0DotV l0Tot l0G; omega
  unfold l0FoldT at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact absurd h (not_assert_of_noLate (l0DotT_noLate _ _ _ _))
      · exact absurd h (not_assert_of_noLate (l0DotT_noLate _ _ _ _))
    · simp only [conjT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq, reduceCtorEq, false_or,
        Atom.assertInK.injEq] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, hD, rfl⟩
      · exact ⟨_, by omega, rfl⟩
  · exact absurd h (not_assert_of_noLate (ss := [_]) rfl)

/-- A cell whose second word is past the leaf holds one. -/
theorem rowCell_limb1 {row : List K} {c : ℕ} (h : row.length ≤ 2 * c + 1) : (rowCell row c).limb 1 = 0 :=
  List.getD_eq_default _ _ h

/-- **The leaf a frame holds** is the leaf its hint gave. -/
theorem l0Row_of_hint {z b : ℕ} {row : List K} (hlen : row.length = l0Lanes z)
    (hσ : ∀ j < l0N z, σ (.n (b + j)) = rowCell row j) : l0Row z b σ = row := by
  have hl := length_l0Row z b σ
  refine List.ext_getElem (hl.trans hlen.symm) fun j h1 h2 ↦ ?_
  have hj : j < l0Lanes z := by rwa [hl] at h1
  have hg := getD_l0Row z b σ j
  rw [List.getD_eq_getElem _ _ h1, ite_eq_left hj, hσ _ (by unfold l0N; omega)] at hg
  rw [hg, ← List.getD_eq_getElem row 0 h2, rowCell]
  split
  · rw [ofLimbs_limb0, show 2 * (j / 2) = j by omega]
  · rw [ofLimbs_limb1, show 2 * (j / 2) + 1 = j by omega]

/-- **The entry a frame's row pops** is the row's. -/
theorem rowPop_of_hint {z b : ℕ} {row : List K}
    (hσ : ∀ j < l0N z, σ (.n (b + j)) = rowCell row j) :
    rowPop σ b (l0N z) = l0RowPop z row := by
  unfold rowPop l0RowPop
  congr 1
  exact List.map_congr_left fun j hj ↦ hσ j (List.mem_range.mp hj)

/-- **An honest row's digest and fold**: `L0RowOk` of the honest row, at challenges whose weights
`eqw` holds, gives the row's leaf digest and its fold. -/
theorem L0RowOk.honest {z : ℕ} {eqw d0 d1 v : E} {row rw : List K} {alphas : List E}
    (h : L0RowOk rd z eqw row d0 d1 v) (hrow : row = rw) (hE : FoldTabAt rd 1 eqw alphas)
    (hal : alphas.length = 6) :
    d0 = (digestHalves (merkleLeafDigest rw)).1 ∧ d1 = (digestHalves (merkleLeafDigest rw)).2 ∧
      v = foldRow (lanesOf 0 6 rw) alphas := by
  obtain rfl := hrow
  obtain ⟨-, hdig, hv⟩ := h
  exact ⟨congrArg Prod.fst hdig, congrArg Prod.snd hdig, hv alphas hal hE⟩

/-- The weights' pointer of a row: in `K`, its words readable in the region. -/
theorem l0_ptr {R : ℕ → Prop} {eqw : E} {alphas : List E} (hE : FoldTabAt rd 1 eqw alphas)
    (hal : alphas.length = 6)
    (hreg : ∀ off < 24, ∃ i, eqw.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i) :
    IsInK eqw ∧ ∀ off, 0 ≤ off → off < 24 → (rd (eqw.limb 0 * addressOfIndex off)).isSome ∧
      ∃ i, eqw.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i := by
  have hE' : WordsAt rd eqw (l0Weights alphas) := by simpa [FoldTabAt] using hE
  have hl := length_l0Weights hal
  refine ⟨(hE' 0 (by rw [hl]; decide)).1, fun off _ ho ↦ ⟨?_, hreg off ho⟩⟩
  rw [(hE' off (by rw [hl]; exact ho)).2]
  rfl

/-- **What a row's pieces give at an honest row**, from the atoms that are not late: every atom of its
preparation and of its fold holds, and its leaf digest and its fold are the row's. -/
theorem l0Row_honest {sts : List (ℕ × ℕ)} (hsts : ∀ s ∈ sts, s.1 ≠ 0) {z w b pr kL D : ℕ} (hz : z < zeroLanesCap)
    {eqw : E} (h0 : σ (.n 0) = eqw) {rw : List K} (hlen : rw.length = l0Lanes z)
    {alphas : List E} (hE : FoldTabAt rd 1 eqw alphas)
    (hal : alphas.length = 6)
    (hW : ∀ a, Stmt.atom a ∈ l0LoadT (.n 0) w eqw0 → isLate sts a = false → a.Holds rd σ)
    (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → isLate sts a = false → a.Holds rd σ)
    (hO : ∀ a, Stmt.atom a ∈ oqPadT pr → isLate sts a = false → a.Holds rd σ)
    (hL : ∀ a, Stmt.atom a ∈ l0LeafT z b pr kL → isLate sts a = false → a.Holds rd σ)
    (hD : ∀ a, Stmt.atom a ∈ l0FoldT z w b D → isLate sts a = false → a.Holds rd σ)
    (hl : LimbsAt σ (l0FoldT z w b D))
    (hσ : ∀ j < l0N z, σ (.n (b + j)) = rowCell rw j) :
    (∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ) ∧ (∀ a, Stmt.atom a ∈ l0FoldT z w b D → a.Holds rd σ) ∧
      σ (.n (l0Dig z kL)) = (digestHalves (merkleLeafDigest rw)).1 ∧
      σ (.n (l0Dig z kL + 1)) = (digestHalves (merkleLeafDigest rw)).2 ∧
      σ (.n (l0Val z D)) = foldRow (lanesOf 0 6 rw) alphas := by
  have hP' := l0Prep_late hlen hP hσ
  have hD' := l0Fold_late hD hl
  have hpad := oqPad_values (rd := rd) (σ := σ) (pr := pr) fun a ha ↦
    hO a ha (not_late_of_noLate (ss := oqPadT _) rfl _ ha)
  have hok := l0RowOk_of (rd := rd) (σ := σ) hz (eqw := .n 0) (fun a ha ↦ hW a ha (l0LoadT_notLate hsts ha)) hP'
    (fun a ha ↦ hL a ha (not_late_of_noLate (l0LeafT_noLate _ _ _ _) _ ha)) hpad.1 hpad.2 hD'
  rw [h0] at hok
  exact ⟨hP', hD', hok.honest (l0Row_of_hint hlen hσ) hE hal⟩

/-! ## The rows' functions -/

variable {row rows : List FnId} {R : ℕ → Prop} {z : ℕ} {eqw : E} {alphas : List E}

/-- `level0_row`'s body: its atoms, two copies, the return. -/
theorem l0RowT_eq (z : ℕ) : ∃ tl vs0, l0RowT z = (l0RowA z ++ tl) ++ [.ret vs0] ∧
    noWit tl = true ∧ AllAtoms tl := by
  unfold l0RowT l0RowE
  dsimp only
  exact ⟨[_, _], _, by rw [List.append_assoc]; rfl, rfl, by l0_atoms⟩

/-- `level0_rows`' body: its atoms, four copies, the return. -/
theorem l0RowsT_eq (z : ℕ) : ∃ tl vs0, l0RowsT z = (l0RowsA z ++ tl) ++ [.ret vs0] ∧
    noWit tl = true ∧ AllAtoms tl := by
  unfold l0RowsT l0RowsE
  dsimp only
  exact ⟨[_, _, _, _], _, by rw [List.append_assoc]; rfl, rfl, by l0_atoms⟩

/-- **`level0_row`'s specialization at `z`, placed, popping its row**: on an honest row, the
weights of the level's challenges at `eqw` and the row's fold at its query's cell `qFold`, the cells
in the region, it returns the row's leaf digest. -/
theorem l0Row_relAtInP (hP : coreProgram.Wf) (hrun : L0RunOk) (hz : z < zeroLanesCap)
    (hfn : L0FnsP coreProgram row rows z) {query : E} {rw : List K} (hlen : rw.length = l0Lanes z)
    (hE : FoldTabAt rd 1 eqw alphas) (hal : alphas.length = 6)
    (hreg : ∀ off < 24, ∃ i, eqw.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hv : LoadHolds rd query qFold (foldRow (lanesOf 0 6 rw) alphas))
    (hqreg : ∃ i, query.limb 0 * addressOfIndex qFold = addressOfIndex i ∧ R i) (fp : ℕ) :
    RelAtInP coreProgram fs cert rd R (fun _ ↦ False) fp (fs (row.getD z 1)) (row.getD z 1)
      [eqw, query] [(digestHalves (merkleLeafDigest rw)).1, (digestHalves (merkleLeafDigest rw)).2]
      [l0RowPop z rw] := by
  obtain ⟨fr, -, hfr, hpr, hbr, -⟩ := hfn
  have hmem : ∀ {s}, s ∈ l0RowA z → s ∈ l0RowT z := fun h ↦ List.mem_append_left _ h
  -- the frame's row is the honest one, at a valuation whose hints are the row's
  have hcells : ∀ τ : Val, (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ l0RowT z →
      ∀ v ∈ cells, τ v = l0Hint l0B rw v) → ∀ j < l0N z, τ (.n (l0B + j)) = rowCell rw j :=
    fun τ hH j hj ↦ by
      rw [hH _ _ (hmem (mem_l0RowA_prep (mem_l0PrepT_row z l0B))) (.n (l0B + j))
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
      show rowCell rw (l0B + j - l0B) = _
      rw [Nat.add_sub_cancel_left]
  -- what the atoms that are not late give
  have hval : ∀ τ : Val, τ (.n 0) = eqw →
      (∀ a, Stmt.atom a ∈ l0RowT z → isLate l0RowSts a = false → a.Holds rd τ) → LimbsAt τ (l0RowT z) →
      (∀ j < l0N z, τ (.n (l0B + j)) = rowCell rw j) → _ := fun τ h0 hns hl hc ↦
    l0Row_honest (rd := rd) (σ := τ) (sts := l0RowSts) (by decide) (D := l0F1 z) hz h0 hlen hE hal
      (fun a ha ↦ hns a (hmem (mem_l0RowA_load ha))) (fun a ha ↦ hns a (hmem (mem_l0RowA_prep ha)))
      (fun a ha ↦ hns a (hmem (mem_l0RowA_pad ha))) (fun a ha ↦ hns a (hmem (mem_l0RowA_leaf ha)))
      (fun a ha ↦ hns a (hmem (mem_l0RowA_fold ha))) (fun w cells h ↦ hl w cells (hmem (mem_l0RowA_fold h))) hc
  obtain ⟨τ, es, vs, hp, hw, hA, hH, hrel⟩ := relAtInP_of_run (fs := fs) (cert := cert) (rd := rd)
    hP hfr (spec := l0RowSpec) (sts := l0RowSts) (k := 2) (by rw [hpr]; rfl)
    (by rw [hbr]; exact (hrun z hz).1) (by decide) (by decide) (R := R) (args := [eqw, query])
    rfl (h := l0Hint l0B rw) (fun _ ↦ rowCell_limb2 _ _)
    (fun x y h ↦ by
      rw [hbr] at h
      have hN : l0N z = (l0Lanes z + 1) / 2 := rfl
      have hF : l0B + l0N z ≤ l0F1 z := by unfold l0F1 l0K1 l0Q l0P; split <;> omega
      rcases List.mem_append.mp h with h | h
      · simp only [l0RowA, List.mem_append, List.mem_singleton, Stmt.atom.injEq, reduceCtorEq, or_false] at h
        rcases h with ((((h | h) | h) | h) | h)
        · exact absurd h (by simp [l0LoadT])
        · obtain ⟨hodd, rfl⟩ := l0PrepT_assert h
          exact rowCell_limb1 (c := l0B + l0N z - 1 - l0B) (by omega)
        · exact absurd h (not_assert_of_noLate (ss := oqPadT _) rfl)
        · exact absurd h (not_assert_of_noLate (l0LeafT_noLate _ _ _ _))
        · obtain ⟨j, hj, rfl⟩ := l0FoldT_assert h
          exact rowCell_limb1 (c := j - l0B) (by omega)
      · simp [l0RowE] at h)
    (fun q hq ↦ by
      obtain rfl : q = (0, 0, 24) := by simpa [l0RowSpec] using hq
      exact l0_ptr hE hal hreg)
    (fun s hs ↦ by
      obtain rfl : s = (1, qFold) := by simpa [l0RowSts] using hs
      exact hqreg)
    (fun τ hp hns hH hl a ha hs ↦ by
      rw [hpr] at hp
      simp only [l0RowParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
      rw [hbr] at ha hns hH hl
      obtain ⟨hPr, hFo, -, -, hfold⟩ := hval τ hp.1 hns hl (hcells τ hH)
      rcases List.mem_append.mp ha with ha | ha
      · simp only [l0RowA, List.mem_append, List.mem_singleton, Stmt.atom.injEq] at ha
        rcases ha with ((((h | h) | h) | h) | h) | rfl
        · rw [l0LoadT_notLate (by decide) h] at hs; cases hs
        · exact hPr a h
        · rw [not_late_of_noLate (ss := oqPadT _) rfl _ h] at hs; cases hs
        · rw [not_late_of_noLate (l0LeafT_noLate _ _ _ _) _ h] at hs; cases hs
        · exact hFo a h
        · show LoadHolds rd (τ (.n 1)) qFold (τ (.n (l0Val z (l0F1 z))))
          rw [hp.2, hfold]
          exact hv
      · simp only [l0RowE, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
          reduceCtorEq] at ha
        rcases ha with rfl | rfl <;> cases hs) fp
  rw [hpr] at hp
  simp only [l0RowParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  rw [hbr] at hw hA hH
  have hc := hcells τ hH
  have hok := (l0RowA_sound hz fun a ha ↦ hA a (hmem ha)).2
  rw [hp.1] at hok
  obtain ⟨hd0, hd1, -⟩ := hok.honest
    (l0Row_of_hint hlen hc) hE hal
  -- the pops and the returned values
  obtain ⟨tl, vs0, hbody, hnw, hat⟩ := l0RowT_eq z
  obtain ⟨es', hw', -, hps⟩ := retPops_of_fallPops (rd := rd) (σ := τ) (vs := vs0)
    ((l0RowA_fallPops z).append (fallPops_noWit τ hnw))
  rw [← hbody, hw] at hw'
  obtain ⟨rfl, rfl⟩ : es = es' ∧ vs = vs0 := by simpa using hw'
  have hH' : Stmt.HoldsList (fun _ _ _ ↦ True) rd τ (l0RowT z) False (fun rs ↦ rs = vs.map τ) := by
    rw [hbody, holdsList_append, holdsList_atoms (allAtoms_append (l0RowA_atoms z) hat)]
    exact ⟨fun a ha ↦ hA a (by rw [hbody]; exact List.mem_append_left _ ha), rfl⟩
  unfold l0RowT at hH'
  rw [holdsList_append, holdsList_atoms (l0RowA_atoms z)] at hH'
  simp only [l0RowE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hH'
  obtain ⟨-, c0, c1, hret⟩ := hH'
  rw [← hret, c0, c1, hd0, hd1, hps, List.append_nil, rowPop_of_hint hc] at hrel
  exact hrel

/-- The words `level0_rows`' hints give: the first row's below `l0B1 z`, the second's from it. -/
def l0Hint2 (z : ℕ) (r0 r1 : List K) : Val :=
  fun v ↦ if v.idx < l0B1 z then l0Hint l0B0 r0 v else l0Hint (l0B1 z) r1 v

/-- **`level0_rows`' specialization at `z`, placed, popping its two rows**: on honest rows, the
weights at `eqw` and each row's fold at its query's cell `qFold`, the cells in the region, it returns
the rows' leaf digests. -/
theorem l0Rows_relAtInP (hP : coreProgram.Wf) (hrun : L0RunOk) (hz : z < zeroLanesCap)
    (hfn : L0FnsP coreProgram row rows z) {qa qb : E} {r0 r1 : List K}
    (hl0 : r0.length = l0Lanes z) (hl1 : r1.length = l0Lanes z) (hE : FoldTabAt rd 1 eqw alphas)
    (hal : alphas.length = 6)
    (hreg : ∀ off < 24, ∃ i, eqw.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hv0 : LoadHolds rd qa qFold (foldRow (lanesOf 0 6 r0) alphas))
    (hv1 : LoadHolds rd qb qFold (foldRow (lanesOf 0 6 r1) alphas))
    (hqa : ∃ i, qa.limb 0 * addressOfIndex qFold = addressOfIndex i ∧ R i)
    (hqb : ∃ i, qb.limb 0 * addressOfIndex qFold = addressOfIndex i ∧ R i) (fp : ℕ) :
    RelAtInP coreProgram fs cert rd R (fun _ ↦ False) fp (fs (rows.getD z 1)) (rows.getD z 1)
      [eqw, qa, qb] [(digestHalves (merkleLeafDigest r0)).1,
        (digestHalves (merkleLeafDigest r0)).2, (digestHalves (merkleLeafDigest r1)).1,
        (digestHalves (merkleLeafDigest r1)).2] [l0RowPop z r0, l0RowPop z r1] := by
  obtain ⟨-, frs, -, -, -, hfr, hpr, hbr⟩ := hfn
  have hb1 : l0B0 + l0N z ≤ l0B1 z := by unfold l0B1 l0K1 l0Q l0P; split <;> omega
  have hmem : ∀ {s}, s ∈ l0RowsA z → s ∈ l0RowsT z := fun h ↦ List.mem_append_left _ h
  -- the frame's rows are the honest ones, at a valuation whose hints are the rows'
  have hcells : ∀ τ : Val, (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ l0RowsT z →
      ∀ v ∈ cells, τ v = l0Hint2 z r0 r1 v) →
      (∀ j < l0N z, τ (.n (l0B0 + j)) = rowCell r0 j) ∧
        ∀ j < l0N z, τ (.n (l0B1 z + j)) = rowCell r1 j := fun τ hH ↦ by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hH _ _ (hmem (mem_l0RowsA_prep0 (mem_l0PrepT_row z l0B0))) (.n (l0B0 + j))
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
      show (if l0B0 + j < l0B1 z then rowCell r0 (l0B0 + j - l0B0) else _) = _
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [hH _ _ (hmem (mem_l0RowsA_prep1 (mem_l0PrepT_row z (l0B1 z))))
        (.n (l0B1 z + j)) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
      show (if l0B1 z + j < l0B1 z then _ else rowCell r1 (l0B1 z + j - l0B1 z)) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  -- what the atoms that are not late give of each row
  have hval0 : ∀ τ : Val, τ (.n 0) = eqw →
      (∀ a, Stmt.atom a ∈ l0RowsT z → isLate l0RowsSts a = false → a.Holds rd τ) → LimbsAt τ (l0RowsT z) →
      (∀ j < l0N z, τ (.n (l0B0 + j)) = rowCell r0 j) → _ := fun τ h0 hns hl hc ↦
    l0Row_honest (rd := rd) (σ := τ) (sts := l0RowsSts) (by decide) (D := l0F2 z) hz h0 hl0 hE hal
      (fun a ha ↦ hns a (hmem (mem_l0RowsA_load ha))) (fun a ha ↦ hns a (hmem (mem_l0RowsA_prep0 ha)))
      (fun a ha ↦ hns a (hmem (mem_l0RowsA_pad ha))) (fun a ha ↦ hns a (hmem (mem_l0RowsA_leaf0 ha)))
      (fun a ha ↦ hns a (hmem (mem_l0RowsA_fold0 ha))) (fun w cells h ↦ hl w cells (hmem (mem_l0RowsA_fold0 h))) hc
  have hval1 : ∀ τ : Val, τ (.n 0) = eqw →
      (∀ a, Stmt.atom a ∈ l0RowsT z → isLate l0RowsSts a = false → a.Holds rd τ) → LimbsAt τ (l0RowsT z) →
      (∀ j < l0N z, τ (.n (l0B1 z + j)) = rowCell r1 j) → _ := fun τ h0 hns hl hc ↦
    l0Row_honest (rd := rd) (σ := τ) (sts := l0RowsSts) (by decide) (D := l0F3 z) hz h0 hl1 hE hal
      (fun a ha ↦ hns a (hmem (mem_l0RowsA_load ha))) (fun a ha ↦ hns a (hmem (mem_l0RowsA_prep1 ha)))
      (fun a ha ↦ hns a (hmem (mem_l0RowsA_pad ha))) (fun a ha ↦ hns a (hmem (mem_l0RowsA_leaf1 ha)))
      (fun a ha ↦ hns a (hmem (mem_l0RowsA_fold1 ha))) (fun w cells h ↦ hl w cells (hmem (mem_l0RowsA_fold1 h))) hc
  obtain ⟨τ, es, vs, hp, hw, hA, hH, hrel⟩ := relAtInP_of_run (fs := fs) (cert := cert) (rd := rd)
    hP hfr (spec := l0RowsSpec) (sts := l0RowsSts) (k := 3) (by rw [hpr]; rfl)
    (by rw [hbr]; exact (hrun z hz).2) (by decide) (by decide) (R := R) (args := [eqw, qa, qb])
    rfl (h := l0Hint2 z r0 r1)
    (fun v ↦ by unfold l0Hint2; split <;> exact rowCell_limb2 _ _)
    (fun x y h ↦ by
      rw [hbr] at h
      have hN : l0N z = (l0Lanes z + 1) / 2 := rfl
      have hN9 := lt_l0Lanes hz
      have h2 : l0B1 z + l0N z ≤ l0F2 z := by unfold l0F2 l0K1 l0Q l0P; split <;> omega
      have h3 : l0F2 z ≤ l0F3 z := by unfold l0F3 l0DEnd l0Val l0Cj l0D2 l0DotV l0Tot l0G; omega
      have late : ∀ j, l0F2 z ≤ j → (l0Hint2 z r0 r1 (.n j)).limb 1 = 0 := fun j hj ↦ by
        show (if j < l0B1 z then _ else rowCell r1 (j - l0B1 z)).limb 1 = 0
        rw [ite_eq_right (by omega)]
        exact rowCell_limb1 (by omega)
      rcases List.mem_append.mp h with h | h
      · simp only [l0RowsA, List.mem_append, List.mem_singleton, Stmt.atom.injEq, reduceCtorEq, or_false] at h
        rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
        · exact absurd h (by simp [l0LoadT])
        · obtain ⟨hodd, rfl⟩ := l0PrepT_assert h
          show (if l0B0 + l0N z - 1 < l0B1 z then rowCell r0 (l0B0 + l0N z - 1 - l0B0) else _).limb 1 = 0
          rw [ite_eq_left (by omega)]
          exact rowCell_limb1 (by omega)
        · exact absurd h (not_assert_of_noLate (ss := oqPadT _) rfl)
        · exact absurd h (not_assert_of_noLate (l0LeafT_noLate _ _ _ _))
        · obtain ⟨hodd, rfl⟩ := l0PrepT_assert h
          show (if l0B1 z + l0N z - 1 < l0B1 z then _ else rowCell r1 (l0B1 z + l0N z - 1 - l0B1 z)).limb 1 = 0
          rw [ite_eq_right (by omega)]
          exact rowCell_limb1 (by omega)
        · exact absurd h (not_assert_of_noLate (l0LeafT_noLate _ _ _ _))
        · obtain ⟨j, hj, rfl⟩ := l0FoldT_assert h
          exact late j hj
        · obtain ⟨j, hj, rfl⟩ := l0FoldT_assert h
          exact late j (by omega)
      · simp [l0RowsE] at h)
    (fun q hq ↦ by
      obtain rfl : q = (0, 0, 24) := by simpa [l0RowsSpec] using hq
      exact l0_ptr hE hal hreg)
    (fun s hs ↦ by
      simp only [l0RowsSts, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hqa
      · exact hqb)
    (fun τ hp hns hH hl a ha hs ↦ by
      rw [hpr] at hp
      simp only [l0RowsParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
      rw [hbr] at ha hns hH hl
      obtain ⟨hP0, hF0, -, -, hv0'⟩ := hval0 τ hp.1 hns hl (hcells τ hH).1
      obtain ⟨hP1, hF1, -, -, hv1'⟩ := hval1 τ hp.1 hns hl (hcells τ hH).2
      rcases List.mem_append.mp ha with ha | ha
      · simp only [l0RowsA, List.mem_append, List.mem_singleton, Stmt.atom.injEq] at ha
        rcases ha with ((((((((h | h) | h) | h) | h) | h) | h) | rfl) | h) | rfl
        · rw [l0LoadT_notLate (by decide) h] at hs; cases hs
        · exact hP0 a h
        · rw [not_late_of_noLate (ss := oqPadT _) rfl _ h] at hs; cases hs
        · rw [not_late_of_noLate (l0LeafT_noLate _ _ _ _) _ h] at hs; cases hs
        · exact hP1 a h
        · rw [not_late_of_noLate (l0LeafT_noLate _ _ _ _) _ h] at hs; cases hs
        · exact hF0 a h
        · show LoadHolds rd (τ (.n 1)) qFold (τ (.n (l0Val z (l0F2 z))))
          rw [hp.2.1, hv0']
          exact hv0
        · exact hF1 a h
        · show LoadHolds rd (τ (.n 2)) qFold (τ (.n (l0Val z (l0F3 z))))
          rw [hp.2.2, hv1']
          exact hv1
      · simp only [l0RowsE, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
          reduceCtorEq] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> cases hs) fp
  rw [hpr] at hp
  simp only [l0RowsParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  rw [hbr] at hw hA hH
  obtain ⟨hc0, hc1⟩ := hcells τ hH
  obtain ⟨-, -, hok0, hok1⟩ := l0RowsA_sound hz fun a ha ↦ hA a (hmem ha)
  rw [hp.1] at hok0 hok1
  obtain ⟨ha0, ha1, -⟩ := hok0.honest
    (l0Row_of_hint hl0 hc0) hE hal
  obtain ⟨hb0, hb1', -⟩ := hok1.honest
    (l0Row_of_hint hl1 hc1) hE hal
  -- the pops and the returned values
  obtain ⟨tl, vs0, hbody, hnw, hat⟩ := l0RowsT_eq z
  obtain ⟨es', hw', -, hps⟩ := retPops_of_fallPops (rd := rd) (σ := τ) (vs := vs0)
    ((l0RowsA_fallPops z).append (fallPops_noWit τ hnw))
  rw [← hbody, hw] at hw'
  obtain ⟨rfl, rfl⟩ : es = es' ∧ vs = vs0 := by simpa using hw'
  have hH' : Stmt.HoldsList (fun _ _ _ ↦ True) rd τ (l0RowsT z) False (fun rs ↦ rs = vs.map τ) := by
    rw [hbody, holdsList_append, holdsList_atoms (allAtoms_append (l0RowsA_atoms z) hat)]
    exact ⟨fun a ha ↦ hA a (by rw [hbody]; exact List.mem_append_left _ ha), rfl⟩
  unfold l0RowsT at hH'
  rw [holdsList_append, holdsList_atoms (l0RowsA_atoms z)] at hH'
  simp only [l0RowsE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hH'
  obtain ⟨-, c0, c1, c2, c3, hret⟩ := hH'
  rw [← hret, c0, c1, c2, c3, ha0, ha1, hb0, hb1', hps, List.append_nil, rowPop_of_hint hc0,
    rowPop_of_hint hc1] at hrel
  exact hrel

/-! ## A callee's frame -/

/-- One entered callee, placed, is its caller's callees. -/
theorem kidsFromInP_one {P : Program} {R Rk : ℕ → Prop} {c : Call} {b m : ℕ} {p : List Pop}
    (hR : ∀ i, Rk i → R i) (ht : c.taken = true)
    (h : RelAtInP P fs cert rd Rk (fun _ ↦ False) b m c.f (c.args.map σ) (c.rets.map σ) p) :
    KidsFromInP P fs cert rd σ R (fun _ ↦ False) [c] [p] b m (fun _ ↦ False) := by
  refine ⟨m, 0, Rk, fun _ ↦ False, rfl, fun i hi ↦ Or.inl (hR i hi), ?_, rfl, fun _ h ↦ h.elim⟩
  rw [ite_eq_left ht]
  exact h

end
end LeanVM.Guest.B1
