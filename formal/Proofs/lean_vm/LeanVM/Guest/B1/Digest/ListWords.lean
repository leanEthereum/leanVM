/-
  LeanVM.Guest.B1.Digest.ListWords

  The claim lists' digests' words on their trees of honest shape (`ListShapes`). Definitions only.
-/

module

public import LeanVM.Guest.B1.Digest.ListShapes
public import LeanVM.Guest.B1.Main.IterK
public import LeanVM.Core.Memory.Alloc
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.Data.NameStrings
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# The claim lists' words

A call's words are its frame, its `HeapBuf`s and its callees' (`ListShapes`' calls, in order). A loop
called with the count `g^m` runs within `m` iterations: `m · iterK` and its frame for
`claim_list_chain`'s loops (`TotalLeOn` on `LoopPre`), `m` frames and its last frame (`tailKey`)
for a walk's loops (leaves); a loop not taken adds its untaken call's frame (`tailKey`).

* `chB W fs SB SK n`: `claim_list_chain` on `n` claims; `clB W`: `claim_list_digest`'s, with
  `list_split`'s bound `SB`.
* `anyB W fs n`, `monoB W fs n`: the walks; `ccBM W fs SB mono n`: `child_claim_list_digest`'s on the
  walk `mono`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (iterK)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-- A chain loop's words, called with the count `g^m` when `taken`: `m` iterations and its frame;
else its untaken call's frame. -/
def chLoopB (fs SK : FnId → ℕ) (f : FnId) (taken : Bool) (m : ℕ) : ℕ :=
  if taken then m * iterK fs SK f + fs f else fs (tailKey f)

/-- **`claim_list_chain`'s words** on `n` claims: its frame, its chain buffer (`KECCAK_STATE` words a
frame) and its calls' (`chCalls`): `claim_list_chain_loop0` over the big frames,
`claim_list_chain_loop1` over the groups and the tail within `SB`. -/
def chB (W : ListFns) (fs SB SK : FnId → ℕ) (n : ℕ) : ℕ :=
  fs W.chain + guest_const% KECCAK_STATE * frames n +
    (chLoopB fs SK W.chainLoop0 (decide (bigsOf n ≠ 0)) (bigsOf n) +
      (chLoopB fs SK W.chainLoop1 (decide (groupsOf n ≠ 0)) (groupsOf n) +
        (SB W.tail + 0)))

/-- **`claim_list_digest`'s words** on `n` claims: its frame; when `n ≠ 0`, `list_split`'s bound and
`claim_list_chain`'s words. -/
def clB (W : ListFns) (fs SB SK : FnId → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then fs W.digest else
    fs W.digest + (SB fn_idx% «list_split» + (chB W fs SB SK n + 0))

/-- A walk's loop's words, run from the count `1` to `g^m`: `m` frames and its last (`tailKey`),
the untaken call's frame when `m = 0`. -/
def walkLoopB (fs : FnId → ℕ) (f : FnId) (m : ℕ) : ℕ := m * fs f + fs (tailKey f)

/-- **A walk's words** on `n` claims: its frame `F`, its chain buffer (`rec` words a frame), its
loops over the big frames and the groups and its last claims' frame (`names` at `lastIdx n`). -/
def walkB (fs : FnId → ℕ) (F rec : ℕ) (big group : FnId) (names : List FnId) (n : ℕ) : ℕ :=
  F + rec * frames n +
    (walkLoopB fs big (bigsOf n) + (walkLoopB fs group (groupsOf n) + (fs (names.getD (lastIdx n) 0) + 0)))

/-- **`child_claim_list_any`'s words** on `n` claims. -/
def anyB (W : ListFns) (fs : FnId → ℕ) (n : ℕ) : ℕ :=
  walkB fs (fs W.any) (guest_const% KECCAK_STATE)
    W.anyLoop0 W.anyLoop1 W.childLast n

/-- **`child_claim_list_mono`'s words** on `n` claims. -/
def monoB (W : ListFns) (fs : FnId → ℕ) (n : ℕ) : ℕ :=
  walkB fs (fs W.mono) (guest_const% MONO_REC)
    W.monoLoop0 W.monoLoop1 W.monoLast n

/-- **`child_claim_list_digest`'s words** on `n` claims, on the walk `mono`. -/
def ccBM (W : ListFns) (fs SB : FnId → ℕ) (mono : Bool) (n : ℕ) : ℕ :=
  if n = 0 then fs W.childDigest else
    fs W.childDigest +
      (SB fn_idx% «list_split» + ((if mono then monoB W fs n else anyB W fs n) + 0))

end
end LeanVM.Guest.B1.Digest
