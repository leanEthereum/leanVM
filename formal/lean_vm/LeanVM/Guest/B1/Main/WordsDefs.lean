/-
  LeanVM.Guest.B1.Main.WordsDefs

  The constants of `main`'s words budget (`MainWords.lean`), in the frame sizes `fs` and the static
  bounds `SB`, `SK`: `da_verify`'s, the claim lists' digests', the children's loop's and
  `aggregate_claims`'. Definitions only, so that the deployed numbers (`Count/Deployed*`) need not
  wait for `main`'s proofs.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.B1.Main.IterK
public import LeanVM.Guest.Memory.Alloc
public import LeanVM.Guest.B1.Da.VerifyDefs
public import LeanVM.Guest.B1.Digest.MonoDefs
public import LeanVM.Guest.B1.Digest.ChildListDefs
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Nat

namespace LeanVM.Guest.B1.Main

open LeanVM.Guest.Memory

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

/-! ## The claim lists -/

/-- A claim list's digest's constant words: its frame, its first record (`KECCAK_STATE` words),
`list_split`, `claim_list_chain`'s frame, its three loops' frames (a run's phantom or an untaken
call's) and the larger of its two tails. -/
def clC : ℕ :=
  fs fn_idx% «claim_list_digest» + guest_const% KECCAK_STATE + SB fn_idx% «list_split» +
    fs fn_idx% «claim_list_chain» + fs fn_idx% «claim_list_chain_loop1» + fs fn_idx% «claim_list_chain_loop2» +
    fs fn_idx% «claim_list_chain_loop0» + max (SB fn_idx% «claim_list_tail__L0») (SB fn_idx% «claim_list_tail__L1»)

/-- A claim list's digest's words per claim: a record, a `claim_list_chain_loop1` iteration per
`CLAIM_BIG` claims and the larger of `claim_list_chain_loop2`'s and `claim_list_chain_loop0`'s per
`CLAIM_GROUP`, the loops' runs' phantom frames in the constant (`clC`). -/
def clS : ℕ :=
  1 + (iterK fs SK fn_idx% «claim_list_chain_loop1» + guest_const% CLAIM_BIG - 1) / guest_const% CLAIM_BIG +
    max ((iterK fs SK fn_idx% «claim_list_chain_loop2» + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP)
      ((iterK fs SK fn_idx% «claim_list_chain_loop0» + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP)

/-- A child's claim list's digest's constant words, on either walk: its frame, its chain's first
record (`MONO_REC` words at most), `list_split`, the walk's frame, its three loops' frames twice and
its last digests' frames (`cclNames`, `mlNames`), each the larger of the two walks'. -/
def ccC : ℕ :=
  fs fn_idx% «child_claim_list_digest» + guest_const% MONO_REC + SB fn_idx% «list_split» +
    max (fs fn_idx% «child_claim_list_any») (fs fn_idx% «child_claim_list_mono») +
    2 * max (fs fn_idx% «child_claim_list_any_loop1») (fs fn_idx% «child_claim_list_mono_loop1») +
    2 * max (fs fn_idx% «child_claim_list_any_loop2») (fs fn_idx% «child_claim_list_mono_loop2») +
    2 * max (fs fn_idx% «child_claim_list_any_loop0») (fs fn_idx% «child_claim_list_mono_loop0») +
    max (nameSum (fun g => fs g) B1.Digest.cclNames (2 * guest_const% CLAIM_GROUP))
      (nameSum (fun g => fs g) B1.Digest.mlNames (2 * guest_const% CLAIM_GROUP))

/-- A child's claim list's digest's words per claim, on either walk: a record, a big loop's frame
per `CLAIM_BIG` claims and the larger group loop's frame per `CLAIM_GROUP` claims. -/
def ccS : ℕ :=
  1 + (max (fs fn_idx% «child_claim_list_any_loop1») (fs fn_idx% «child_claim_list_mono_loop1») +
      guest_const% CLAIM_BIG - 1) / guest_const% CLAIM_BIG +
    max ((max (fs fn_idx% «child_claim_list_any_loop2») (fs fn_idx% «child_claim_list_mono_loop2») +
        guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP)
      ((max (fs fn_idx% «child_claim_list_any_loop0») (fs fn_idx% «child_claim_list_mono_loop0») +
        guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP)

/-! ## The children's loop -/

/-- A child's constant words in the children's loop (but `verify_sub`'s): the iteration's frame,
its claim lists' digests' constants, `statement_digest`. -/
def l5A1 : ℕ := fs fn_idx% «main_loop4» + 2 * ccC fs SB + SB fn_idx% «statement_digest»

/-- The children's loop's words per child's claim. -/
def l5A2 : ℕ := ccS fs

/-- The children's loop's constant words: its last call's phantom. -/
def l5A0 : ℕ := fs (tailKey fn_idx% «main_loop4»)

/-! ## `aggregate_claims` -/

/-- `aggregate_claims`' constant words. -/
def agA0 : ℕ := fs fn_idx% «aggregate_claims» + 109 + SB fn_idx% «batch_sumcheck__L23»

/-- `aggregate_claims`' words per child: its buffers' and its three loops' iterations, each with
its run's phantom frame, which `agA0` would otherwise charge `main` when it has no child. -/
def agA1 : ℕ := 18 + (iterK fs SK fn_idx% «aggregate_claims_loop0» + fs
    fn_idx% «aggregate_claims_loop0») + (iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
    fn_idx% «aggregate_claims_loop1») +
  (iterK fs SK fn_idx% «aggregate_claims_loop2» + fs fn_idx% «aggregate_claims_loop2»)

end
end LeanVM.Guest.B1.Main
