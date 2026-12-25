/-
  LeanVM.Guest.B1.Main.WordsDefs

  The constants of `main`'s words budget (`MainWords.lean`), in the frame sizes `fs` and the static
  bounds `SB`, `SK`: `da_verify`'s, the claim lists' digests', the children's loop's, the raw leanPCS statements'
  loop's and `aggregate_claims`'. Definitions only, so that the deployed numbers (`Count/Deployed*`) need not
  wait for `main`'s proofs.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.B1.Main.IterK
public import LeanVM.Core.Memory.Alloc
public import LeanVM.Guest.B1.Da.VerifyDefs
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Nat

namespace LeanVM.Guest.B1.Main

open LeanVM.Core LeanVM.Core.Memory
open LeanVM.Guest.B1.Digest (ListFns listFnsAll)

@[expose] public section

/-- The bounds `g` of the first `n` names of `names`. -/
def nameSum (g : FnId → ℕ) (names : List FnId) (n : ℕ) : ℕ :=
  ((List.range n).map fun j => g names[j]!).sum

theorem le_nameSum {g : FnId → ℕ} {names : List FnId} {n j : ℕ} (hj : j < n) :
    g names[j]! ≤ nameSum g names n :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

variable (fs SB SK : FnId → ℕ)

/-! ## `da_verify` -/

/-- The words of the tree over the blob roots per row of the padded matrix, at most:
`⌈SB dlTop / DA_MAX_ROWS⌉`. -/
def dlK : ℕ := (SB Da.dlTop + guest_const% DA_MAX_ROWS - 1) / guest_const% DA_MAX_ROWS

/-- `da_verify`'s constant words: its frame, `da_padding`'s frame, `da_vector`'s and `da_weights`'
words, the blob loop's phantom frame, `da_pad`'s and its loop's phantom frame (or its frame when it
does not run): a static loop helper's run is charged its phantom frame once, here, and
`iterK fs SK g` per iteration. -/
def dvC : ℕ :=
  fs fn_idx% «da_verify» + fs fn_idx% «da_padding» + SB fn_idx% «da_vector» + SB fn_idx% «da_weights» +
    fs fn_idx% «da_verify_loop0» + fs fn_idx% «da_pad» + fs fn_idx% «da_pad_loop0»

/-- `da_verify`'s words per blob: the blob loop's iteration past the padding loop's
(`iterK`). -/
def dvS : ℕ := iterK fs SK fn_idx% «da_verify_loop0» - iterK fs SK fn_idx% «da_pad_loop0»

/-- `da_verify`'s words per padded blob: the roots (`4`), the padding loop's iteration, the
levels. -/
def dvP : ℕ := 4 + iterK fs SK fn_idx% «da_pad_loop0» + dlK SB

/-! ## The claim lists

The list functions are compiled at each entry size (`W : ListFns`, `B1.Digest.listFnsAll`). `clCOf`, `clSOf`, `ccCOf`
and `ccSOf` are one size's words; `clC`, `clS`, `ccC` and `ccS`, which `main`'s budget charges for a list of any size,
are the largest (`sizeMax`). -/

/-- The largest of a number of each compiled entry size. -/
def sizeMax (g : ListFns → ℕ) : ℕ := (listFnsAll.map g).foldr max 0

theorem le_sizeMax {g : ListFns → ℕ} {W : ListFns} (hW : W ∈ listFnsAll) : g W ≤ sizeMax g := by
  unfold sizeMax
  generalize listFnsAll = l at hW
  induction l with
  | nil => cases hW
  | cons V l ih =>
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hW with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- A claim list's digest's constant words at one entry size: its frame, its first record (`KECCAK_STATE` words),
`list_split`, `claim_list_chain`'s frame, its two loops' frames (a run's phantom or an untaken call's) and its
tail. -/
def clCOf (W : ListFns) : ℕ :=
  fs W.digest + guest_const% KECCAK_STATE + SB fn_idx% «list_split» +
    fs W.chain + fs W.chainLoop0 + fs W.chainLoop1 + SB W.tail

/-- A claim list's digest's words per entry at one entry size: a record, an iteration of the big frames' loop per
`CLAIM_BIG` entries and one of the groups' per `CLAIM_GROUP`, the loops' runs' phantom frames in the constant
(`clCOf`). -/
def clSOf (W : ListFns) : ℕ :=
  1 + (iterK fs SK W.chainLoop0 + guest_const% CLAIM_BIG - 1) / guest_const% CLAIM_BIG +
    (iterK fs SK W.chainLoop1 + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP

/-- A claim list's digest's constant words, at every entry size. -/
def clC : ℕ := sizeMax (clCOf fs SB)

/-- A claim list's digest's words per entry, at every entry size. -/
def clS : ℕ := sizeMax (clSOf fs SK)

/-- A child's claim list's digest's constant words at one entry size, on either walk: its frame, its chain's first
record (`MONO_REC` words at most), `list_split`, the walk's frame, its two loops' frames twice and its last digests'
frames (`W.childLast`, `W.monoLast`), each the larger of the two walks'. -/
def ccCOf (W : ListFns) : ℕ :=
  fs W.childDigest + guest_const% MONO_REC + SB fn_idx% «list_split» +
    max (fs W.any) (fs W.mono) + 2 * max (fs W.anyLoop0) (fs W.monoLoop0) +
    2 * max (fs W.anyLoop1) (fs W.monoLoop1) +
    max (nameSum (fun g => fs g) W.childLast guest_const% CLAIM_GROUP)
      (nameSum (fun g => fs g) W.monoLast guest_const% CLAIM_GROUP)

/-- A child's claim list's digest's words per entry at one entry size, on either walk: a record, the larger big
loop's frame per `CLAIM_BIG` entries and the larger group loop's frame per `CLAIM_GROUP` entries. -/
def ccSOf (W : ListFns) : ℕ :=
  1 + (max (fs W.anyLoop0) (fs W.monoLoop0) + guest_const% CLAIM_BIG - 1) / guest_const% CLAIM_BIG +
    (max (fs W.anyLoop1) (fs W.monoLoop1) + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP

/-- A child's claim list's digest's constant words, at every entry size. -/
def ccC : ℕ := sizeMax (ccCOf fs SB)

/-- A child's claim list's digest's words per entry, at every entry size. -/
def ccS : ℕ := sizeMax (ccSOf fs)

/-! ## The children's loop -/

/-- A child's constant words in the children's loop: the iteration's frame, its three claim lists'
digests' constants, `statement_digest`. -/
def l5A1 : ℕ := fs fn_idx% «main_loop6» + 3 * ccC fs SB + SB fn_idx% «statement_digest»

/-- The children's loop's words per child's claim. -/
def l5A2 : ℕ := ccS fs

/-- The children's loop's constant words: its last call's phantom. -/
def l5A0 : ℕ := fs (tailKey fn_idx% «main_loop6»)

/-- The children's proofs' loop's constant words: its last call's phantom. -/
def l6A0 : ℕ := fs (tailKey fn_idx% «main_loop7»)

/-! ## The raw leanPCS statements' loop -/

/-- The raw leanPCS statements' loop's constant words: its last call's phantom. -/
def lpA0 : ℕ := fs (tailKey fn_idx% «main_loop5»)

/-! ## `aggregate_claims` -/

/-- `aggregate_claims`' constant words. -/
def agA0 : ℕ := fs fn_idx% «aggregate_claims» + 109 + SB fn_idx% «batch_sumcheck__L23»

/-- `aggregate_claims`' words per child: its buffers', its absorbing loop's frame, its other two loops'
iterations, and each loop's run's phantom frame, which `agA0` would otherwise charge `main` when it has
no child. -/
def agA1 : ℕ := 18 + (fs fn_idx% «aggregate_claims_loop0» + fs fn_idx% «aggregate_claims_loop0») +
  (iterK fs SK fn_idx% «aggregate_claims_loop1» + fs fn_idx% «aggregate_claims_loop1») +
  (iterK fs SK fn_idx% «aggregate_claims_loop2» + fs fn_idx% «aggregate_claims_loop2»)

end
end LeanVM.Guest.B1.Main
