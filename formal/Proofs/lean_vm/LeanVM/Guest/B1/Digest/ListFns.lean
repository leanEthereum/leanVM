/-
  LeanVM.Guest.B1.Digest.ListFns

  The names of the claim lists' functions at each compiled entry size.
-/

module

public import LeanVM.Guest.Core
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# The claim lists' functions, by entry size

The guest's list functions take the cells of an entry as a constant (`cells: Const`), and are compiled at
two sizes: a signature claim's `CLAIM_CELLS` and a leanPCS statement's `PCS_CELLS`. A function `f` is
`f__L{cells}`, its loop `k` is `f__L{cells}_loop{k}`, and a last digest on `k` entries is `f__L{k}_L{cells}`.

`ListFns` holds one size's names, `listFns5` and `listFns3` are the two sizes, and `listFnsAll` lists them. A
definition that depends only on the entry size takes it as a number `nc`. A definition that names compiled
functions takes a `ListFns`, and a fact about compiled functions is stated for a member of `listFnsAll`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest.Core

@[expose] public section

/-- `CLAIM_CELLS`: a signature claim's cells in a list, its raw key and message bytes (`Claim`). -/
abbrev claimCells : ℕ := guest_const% CLAIM_CELLS

/-- `PCS_CELLS`: a leanPCS statement's cells in a list, its 40 bytes then zero bytes. -/
abbrev pcsCells : ℕ := guest_const% PCS_CELLS

/-- **The claim lists' functions compiled at `cells` cells an entry.** -/
structure ListFns where
  /-- The cells of an entry. -/
  cells : ℕ
  /-- `claim_list_digest`. -/
  digest : FnId
  /-- `claim_list_chain`. -/
  chain : FnId
  /-- `claim_list_chain`'s loop over the big frames. -/
  chainLoop0 : FnId
  /-- `claim_list_chain`'s loop over the groups. -/
  chainLoop1 : FnId
  /-- `claim_list_tail`. -/
  tail : FnId
  /-- `claim_list_last`, at the count `k` of entries left. -/
  last : List FnId
  /-- `child_claim_list_digest`. -/
  childDigest : FnId
  /-- `child_claim_list_any`. -/
  any : FnId
  /-- `child_claim_list_any`'s loop over the big frames. -/
  anyLoop0 : FnId
  /-- `child_claim_list_any`'s loop over the groups. -/
  anyLoop1 : FnId
  /-- `child_claim_list_last`, at the count `k` of entries left. -/
  childLast : List FnId
  /-- `child_claim_list_mono`. -/
  mono : FnId
  /-- `child_claim_list_mono`'s loop over the big frames. -/
  monoLoop0 : FnId
  /-- `child_claim_list_mono`'s loop over the groups. -/
  monoLoop1 : FnId
  /-- `child_claim_list_mono_last`, at the count `k` of entries left. -/
  monoLast : List FnId

/-- Signature claims, `CLAIM_CELLS` cells an entry. -/
def listFns5 : ListFns where
  cells := claimCells
  digest := fn_idx% «claim_list_digest__L5»
  chain := fn_idx% «claim_list_chain__L5»
  chainLoop0 := fn_idx% «claim_list_chain__L5_loop0»
  chainLoop1 := fn_idx% «claim_list_chain__L5_loop1»
  tail := fn_idx% «claim_list_tail__L5»
  last :=
    [fn_idx% «claim_list_last__L0_L5», fn_idx% «claim_list_last__L1_L5», fn_idx% «claim_list_last__L2_L5»,
      fn_idx% «claim_list_last__L3_L5», fn_idx% «claim_list_last__L4_L5», fn_idx% «claim_list_last__L5_L5»,
      fn_idx% «claim_list_last__L6_L5», fn_idx% «claim_list_last__L7_L5», fn_idx% «claim_list_last__L8_L5»,
      fn_idx% «claim_list_last__L9_L5», fn_idx% «claim_list_last__L10_L5», fn_idx% «claim_list_last__L11_L5»,
      fn_idx% «claim_list_last__L12_L5», fn_idx% «claim_list_last__L13_L5», fn_idx% «claim_list_last__L14_L5»,
      fn_idx% «claim_list_last__L15_L5», fn_idx% «claim_list_last__L16_L5»]
  childDigest := fn_idx% «child_claim_list_digest__L5»
  any := fn_idx% «child_claim_list_any__L5»
  anyLoop0 := fn_idx% «child_claim_list_any__L5_loop0»
  anyLoop1 := fn_idx% «child_claim_list_any__L5_loop1»
  childLast :=
    [fn_idx% «child_claim_list_last__L0_L5», fn_idx% «child_claim_list_last__L1_L5»,
      fn_idx% «child_claim_list_last__L2_L5», fn_idx% «child_claim_list_last__L3_L5»,
      fn_idx% «child_claim_list_last__L4_L5», fn_idx% «child_claim_list_last__L5_L5»,
      fn_idx% «child_claim_list_last__L6_L5», fn_idx% «child_claim_list_last__L7_L5»,
      fn_idx% «child_claim_list_last__L8_L5», fn_idx% «child_claim_list_last__L9_L5»,
      fn_idx% «child_claim_list_last__L10_L5», fn_idx% «child_claim_list_last__L11_L5»,
      fn_idx% «child_claim_list_last__L12_L5», fn_idx% «child_claim_list_last__L13_L5»,
      fn_idx% «child_claim_list_last__L14_L5», fn_idx% «child_claim_list_last__L15_L5»,
      fn_idx% «child_claim_list_last__L16_L5»]
  mono := fn_idx% «child_claim_list_mono__L5»
  monoLoop0 := fn_idx% «child_claim_list_mono__L5_loop0»
  monoLoop1 := fn_idx% «child_claim_list_mono__L5_loop1»
  monoLast :=
    [fn_idx% «child_claim_list_mono_last__L0_L5», fn_idx% «child_claim_list_mono_last__L1_L5»,
      fn_idx% «child_claim_list_mono_last__L2_L5», fn_idx% «child_claim_list_mono_last__L3_L5»,
      fn_idx% «child_claim_list_mono_last__L4_L5», fn_idx% «child_claim_list_mono_last__L5_L5»,
      fn_idx% «child_claim_list_mono_last__L6_L5», fn_idx% «child_claim_list_mono_last__L7_L5»,
      fn_idx% «child_claim_list_mono_last__L8_L5», fn_idx% «child_claim_list_mono_last__L9_L5»,
      fn_idx% «child_claim_list_mono_last__L10_L5», fn_idx% «child_claim_list_mono_last__L11_L5»,
      fn_idx% «child_claim_list_mono_last__L12_L5», fn_idx% «child_claim_list_mono_last__L13_L5»,
      fn_idx% «child_claim_list_mono_last__L14_L5», fn_idx% «child_claim_list_mono_last__L15_L5»,
      fn_idx% «child_claim_list_mono_last__L16_L5»]

/-- leanPCS statements, `PCS_CELLS` cells an entry. -/
def listFns3 : ListFns where
  cells := pcsCells
  digest := fn_idx% «claim_list_digest__L3»
  chain := fn_idx% «claim_list_chain__L3»
  chainLoop0 := fn_idx% «claim_list_chain__L3_loop0»
  chainLoop1 := fn_idx% «claim_list_chain__L3_loop1»
  tail := fn_idx% «claim_list_tail__L3»
  last :=
    [fn_idx% «claim_list_last__L0_L3», fn_idx% «claim_list_last__L1_L3», fn_idx% «claim_list_last__L2_L3»,
      fn_idx% «claim_list_last__L3_L3», fn_idx% «claim_list_last__L4_L3», fn_idx% «claim_list_last__L5_L3»,
      fn_idx% «claim_list_last__L6_L3», fn_idx% «claim_list_last__L7_L3», fn_idx% «claim_list_last__L8_L3»,
      fn_idx% «claim_list_last__L9_L3», fn_idx% «claim_list_last__L10_L3», fn_idx% «claim_list_last__L11_L3»,
      fn_idx% «claim_list_last__L12_L3», fn_idx% «claim_list_last__L13_L3», fn_idx% «claim_list_last__L14_L3»,
      fn_idx% «claim_list_last__L15_L3», fn_idx% «claim_list_last__L16_L3»]
  childDigest := fn_idx% «child_claim_list_digest__L3»
  any := fn_idx% «child_claim_list_any__L3»
  anyLoop0 := fn_idx% «child_claim_list_any__L3_loop0»
  anyLoop1 := fn_idx% «child_claim_list_any__L3_loop1»
  childLast :=
    [fn_idx% «child_claim_list_last__L0_L3», fn_idx% «child_claim_list_last__L1_L3»,
      fn_idx% «child_claim_list_last__L2_L3», fn_idx% «child_claim_list_last__L3_L3»,
      fn_idx% «child_claim_list_last__L4_L3», fn_idx% «child_claim_list_last__L5_L3»,
      fn_idx% «child_claim_list_last__L6_L3», fn_idx% «child_claim_list_last__L7_L3»,
      fn_idx% «child_claim_list_last__L8_L3», fn_idx% «child_claim_list_last__L9_L3»,
      fn_idx% «child_claim_list_last__L10_L3», fn_idx% «child_claim_list_last__L11_L3»,
      fn_idx% «child_claim_list_last__L12_L3», fn_idx% «child_claim_list_last__L13_L3»,
      fn_idx% «child_claim_list_last__L14_L3», fn_idx% «child_claim_list_last__L15_L3»,
      fn_idx% «child_claim_list_last__L16_L3»]
  mono := fn_idx% «child_claim_list_mono__L3»
  monoLoop0 := fn_idx% «child_claim_list_mono__L3_loop0»
  monoLoop1 := fn_idx% «child_claim_list_mono__L3_loop1»
  monoLast :=
    [fn_idx% «child_claim_list_mono_last__L0_L3», fn_idx% «child_claim_list_mono_last__L1_L3»,
      fn_idx% «child_claim_list_mono_last__L2_L3», fn_idx% «child_claim_list_mono_last__L3_L3»,
      fn_idx% «child_claim_list_mono_last__L4_L3», fn_idx% «child_claim_list_mono_last__L5_L3»,
      fn_idx% «child_claim_list_mono_last__L6_L3», fn_idx% «child_claim_list_mono_last__L7_L3»,
      fn_idx% «child_claim_list_mono_last__L8_L3», fn_idx% «child_claim_list_mono_last__L9_L3»,
      fn_idx% «child_claim_list_mono_last__L10_L3», fn_idx% «child_claim_list_mono_last__L11_L3»,
      fn_idx% «child_claim_list_mono_last__L12_L3», fn_idx% «child_claim_list_mono_last__L13_L3»,
      fn_idx% «child_claim_list_mono_last__L14_L3», fn_idx% «child_claim_list_mono_last__L15_L3»,
      fn_idx% «child_claim_list_mono_last__L16_L3»]

/-- A value that depends on the entry size: `a5` at a signature claim's cells, `a3` at a leanPCS statement's. A
compiled function's own data (its core function, its link map, a value's number that the size moves) is picked by
it. -/
def ListFns.pick.{u} {α : Sort u} (W : ListFns) (a5 a3 : α) : α := if W.cells = pcsCells then a3 else a5

/-- The compiled entry sizes. -/
def listFnsAll : List ListFns := [listFns5, listFns3]

/-- Signature claims' size is compiled. -/
theorem listFns5_mem : listFns5 ∈ listFnsAll := List.mem_cons_self

/-- leanPCS statements' size is compiled. -/
theorem listFns3_mem : listFns3 ∈ listFnsAll := List.mem_cons_of_mem _ List.mem_cons_self

/-- A compiled size is one of the two. -/
theorem ListFns.eq_of_mem {W : ListFns} (hW : W ∈ listFnsAll) : W = listFns5 ∨ W = listFns3 := by
  rcases List.mem_cons.mp hW with rfl | hW
  · exact Or.inl rfl
  · rcases List.mem_cons.mp hW with rfl | hW
    · exact Or.inr rfl
    · exact absurd hW List.not_mem_nil

/-- A fact of both compiled sizes holds at each. -/
theorem forall_listFnsAll {p : ListFns → Prop} (h5 : p listFns5) (h3 : p listFns3) : ∀ W ∈ listFnsAll, p W := by
  intro W hW
  rcases List.mem_cons.mp hW with rfl | hW
  · exact h5
  · rcases List.mem_cons.mp hW with rfl | hW
    · exact h3
    · exact absurd hW List.not_mem_nil

/-- An entry has a cell. -/
theorem ListFns.cells_pos : ∀ W ∈ listFnsAll, 1 ≤ W.cells :=
  forall_listFnsAll (by decide) (by decide)

/-- An entry has at most a signature claim's cells, which size the functions' stack buffers. -/
theorem ListFns.cells_le : ∀ W ∈ listFnsAll, W.cells ≤ claimCells :=
  forall_listFnsAll (by decide) (by decide)

/-- A size has seventeen `claim_list_last`. -/
theorem ListFns.length_last : ∀ W ∈ listFnsAll, W.last.length = 17 := forall_listFnsAll rfl rfl

/-- A size has seventeen `child_claim_list_last`. -/
theorem ListFns.length_childLast : ∀ W ∈ listFnsAll, W.childLast.length = 17 := forall_listFnsAll rfl rfl

/-- A size has seventeen `child_claim_list_mono_last`. -/
theorem ListFns.length_monoLast : ∀ W ∈ listFnsAll, W.monoLast.length = 17 := forall_listFnsAll rfl rfl

end
end LeanVM.Guest.B1.Digest
