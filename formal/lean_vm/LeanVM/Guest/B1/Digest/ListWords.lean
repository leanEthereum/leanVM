/-
  LeanVM.Guest.B1.Digest.ListWords

  The claim lists' digests' words on their trees of honest shape (`ListShapes`). Definitions only.
-/

module

public import LeanVM.Guest.B1.Digest.ListShapes
public import LeanVM.Guest.B1.Main.IterK
public import LeanVM.Guest.Memory.Alloc
public import LeanVM.Guest.B1.Digest.ChildListDefs
public import LeanVM.Guest.B1.Digest.MonoDefs
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.Data.NameStrings
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# The claim lists' words

A call's words are its frame, its `HeapBuf`s and its callees' (`ListShapes`' calls, in order). A loop
called with the count `g^m` runs within `m` iterations: `m · iterK` and its frame for
`claim_list_chain`'s loops (`TotalLeOn` on `LoopPre`), `m` frames and its last frame (`tailKey`)
for a walk's loops (leaves); a loop not called adds its untaken call's frame (`tailKey`).

* `chB fs SB SK n`: `claim_list_chain` on `n` claims; `clB`: `claim_list_digest`'s, with
  `list_split`'s bound `SB`.
* `anyB fs n`, `monoB fs n`: the walks; `ccBM fs SB mono n`: `child_claim_list_digest`'s on the
  walk `mono`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (iterK)

@[expose] public section

/-- A chain loop's words, called with the count `g^m` when `taken`: `m` iterations and its frame;
else its untaken call's frame. -/
def chLoopB (fs SK : FnId → ℕ) (f : FnId) (taken : Bool) (m : ℕ) : ℕ :=
  if taken then m * iterK fs SK f + fs f else fs (tailKey f)

/-- **`claim_list_chain`'s words** on `n` claims: its frame, its chain buffer (`KECCAK_STATE` words a
frame) and its calls' (`chCalls`): the fresh tail, or after a first group `claim_list_chain_loop0`
and the tail, or after a first big frame `claim_list_chain_loop1`, `claim_list_chain_loop2` and the
tail, each tail within `SB`. -/
def chB (fs SB SK : FnId → ℕ) (n : ℕ) : ℕ :=
  fs fn_idx% «claim_list_chain» + guest_const% KECCAK_STATE * frames n +
    if bigsOf n = 0 then
      if groupsOf n = 0 then SB fn_idx% «claim_list_tail__L1» + 0
      else chLoopB fs SK fn_idx% «claim_list_chain_loop0» (decide (groupsOf n ≠ 1)) (groupsOf n) +
        (SB fn_idx% «claim_list_tail__L0» + 0)
    else chLoopB fs SK fn_idx% «claim_list_chain_loop1» (decide (bigsOf n ≠ 1)) (bigsOf n) +
      (chLoopB fs SK fn_idx% «claim_list_chain_loop2» (decide (groupsOf n ≠ 0)) (groupsOf n) +
        (SB fn_idx% «claim_list_tail__L0» + 0))

/-- **`claim_list_digest`'s words** on `n` claims: its frame; when `n ≠ 0`, `list_split`'s bound and
`claim_list_chain`'s words. -/
def clB (fs SB SK : FnId → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then fs fn_idx% «claim_list_digest» else
    fs fn_idx% «claim_list_digest» + (SB fn_idx% «list_split» + (chB fs SB SK n + 0))

/-- A walk's loop's words, run from the count `g^k` to `g^m`: `m - k` frames and its last
(`tailKey`), the untaken call's frame when `m = k`. -/
def walkLoopB (fs : FnId → ℕ) (f : FnId) (k m : ℕ) : ℕ := (m - k) * fs f + fs (tailKey f)

/-- **A walk's words** on `n` claims: its frame `F`, its chain buffer (`rec` words a frame), its
loops (after a first group the group loop from `g`; after a first big frame the big loop from `g`
and the group loop from `1`) and its last claims' frame (`names` at `lastIdx n`). -/
def walkB (fs : FnId → ℕ) (F rec : ℕ) (big group0 group2 : FnId) (names : List FnId) (n : ℕ) : ℕ :=
  F + rec * frames n +
    if bigsOf n = 0 then
      if groupsOf n = 0 then fs (names.getD (lastIdx n) 0) + 0
      else walkLoopB fs group0 1 (groupsOf n) + (fs (names.getD (lastIdx n) 0) + 0)
    else walkLoopB fs big 1 (bigsOf n) +
      (walkLoopB fs group2 0 (groupsOf n) + (fs (names.getD (lastIdx n) 0) + 0))

/-- **`child_claim_list_any`'s words** on `n` claims. -/
def anyB (fs : FnId → ℕ) (n : ℕ) : ℕ :=
  walkB fs (fs fn_idx% «child_claim_list_any») (guest_const% KECCAK_STATE)
    fn_idx% «child_claim_list_any_loop1» fn_idx% «child_claim_list_any_loop0»
    fn_idx% «child_claim_list_any_loop2» cclNames n

/-- **`child_claim_list_mono`'s words** on `n` claims. -/
def monoB (fs : FnId → ℕ) (n : ℕ) : ℕ :=
  walkB fs (fs fn_idx% «child_claim_list_mono») (guest_const% MONO_REC)
    fn_idx% «child_claim_list_mono_loop1» fn_idx% «child_claim_list_mono_loop0»
    fn_idx% «child_claim_list_mono_loop2» mlNames n

/-- **`child_claim_list_digest`'s words** on `n` claims, on the walk `mono`. -/
def ccBM (fs SB : FnId → ℕ) (mono : Bool) (n : ℕ) : ℕ :=
  if n = 0 then fs fn_idx% «child_claim_list_digest» else
    fs fn_idx% «child_claim_list_digest» +
      (SB fn_idx% «list_split» + ((if mono then monoB fs n else anyB fs n) + 0))

end
end LeanVM.Guest.B1.Digest
