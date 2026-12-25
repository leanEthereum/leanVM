/-
  LeanVM.Guest.B1.Digest.ListShapes

  The claim lists' digests' trees of honest shape (`Budget.NodeHonest`): `claim_list_digest`,
  `claim_list_chain`, `child_claim_list_digest` and its two walks. Definitions only.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.B1.Digest.ListFns
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«claim_list_digest__L»
import LeanVM.Guest.Data.ValNames.«claim_list_chain__L»
import LeanVM.Guest.Data.ValNames.claim_list_chain__L5
import LeanVM.Guest.Data.ValNames.claim_list_chain__L3
import LeanVM.Guest.Data.ValNames.«child_claim_list_digest__L»
import LeanVM.Guest.Data.ValNames.«child_claim_list_any__L»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono__L»
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# The claim lists' honest shapes

A list of `n = CLAIM_BIG a + CLAIM_GROUP b + c` claims (`c < CLAIM_GROUP`, `list_split`) is hashed
from a zeroed record as `a` big frames, `b` groups and the last `c` claims, each frame continuing the
previous record.

- `chHonest W n`, `clQ`/`clCalls W`/`clBufs`/`clTs W`: `claim_list_chain`'s and `claim_list_digest`'s
  shapes: the loops by the frames' counts (`claim_list_chain_loop0` big, `loop1` the groups), each
  taken when it has a frame, then `claim_list_tail`.
- `anyHonest W n`, `monoHonest W n`: `child_claim_list_any`'s and `child_claim_list_mono`'s, the last
  digest `W.childLast[c]`, `W.monoLast[c]`.
- `ccHonestH W n mono h`: `child_claim_list_digest`'s on the walk `mono` at the hint `h`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-- The big frames of a list of `n` claims, `n / CLAIM_BIG`. -/
def bigsOf (n : ℕ) : ℕ := n / guest_const% CLAIM_BIG

/-- The groups after them, `n % CLAIM_BIG / CLAIM_GROUP`. -/
def groupsOf (n : ℕ) : ℕ := n % guest_const% CLAIM_BIG / guest_const% CLAIM_GROUP

/-- The frames of a list of `n` claims. -/
def frames (n : ℕ) : ℕ := bigsOf n + groupsOf n + 1

/-- The last digest's index in `W.childLast`, `W.monoLast`: the claims after the frames. -/
def lastIdx (n : ℕ) : ℕ := n % guest_const% CLAIM_GROUP

/-! ## `claim_list_chain`, `claim_list_digest` -/

/-! `claim_list_chain`'s values after its first entry step. The step's exponent is `cells · CLAIM_BIG`, which the
compiler raises by a run of products whose length depends on the entry size, so these values' numbers do. -/

/-- The group loop's guard, `1 + groups`. -/
def chvGroupSum (W : ListFns) : ℕ := W.pick (val% «claim_list_chain__L5» "s5#1") (val% «claim_list_chain__L3» "s5#1")

/-- The group loop's first counter, `1`. -/
def chvGroupOne (W : ListFns) : ℕ := W.pick (val% «claim_list_chain__L5» "s5#2") (val% «claim_list_chain__L3» "s5#2")

/-- `mid_entries`, the entries after the big frames. -/
def chvMidEntries (W : ListFns) : ℕ :=
  W.pick (val% «claim_list_chain__L5» "mid_entries") (val% «claim_list_chain__L3» "mid_entries")

/-- The record after the groups, the tail's `state`. -/
def chvLast (W : ListFns) : ℕ := W.pick (val% «claim_list_chain__L5» "s6#7") (val% «claim_list_chain__L3» "s6#7")

/-- The entries after the groups, the tail's `blk`. -/
def chvLastEntries (W : ListFns) : ℕ :=
  W.pick (val% «claim_list_chain__L5» "s6#17") (val% «claim_list_chain__L3» "s6#16")

/-- The tail's first returned cell. -/
def chvD0 (W : ListFns) : ℕ := W.pick (val% «claim_list_chain__L5» "d0") (val% «claim_list_chain__L3» "d0")

/-- The tail's second returned cell. -/
def chvD1 (W : ListFns) : ℕ := W.pick (val% «claim_list_chain__L5» "d1") (val% «claim_list_chain__L3» "d1")

/-- The first returned cell. -/
def chvRet0 (W : ListFns) : ℕ := W.pick (val% «claim_list_chain__L5» "s12#0") (val% «claim_list_chain__L3» "s12#0")

/-- The second returned cell. -/
def chvRet1 (W : ListFns) : ℕ :=
  W.pick (val% «claim_list_chain__L5» "s12#0[1]") (val% «claim_list_chain__L3» "s12#0[1]")

/-- `claim_list_chain`'s words that end its loops and size its buffer: `g^a`, `g^b`, `g^c`, the
chain buffer's size `g^(KECCAK_STATE frames)`, the loops' starts `1`. -/
def chQ (W : ListFns) (n : ℕ) (σ : Val) : Prop :=
  σ (.n (valf% «claim_list_chain» "bigs")) = gen ^ (bigsOf n) ∧
    σ (.n (valf% «claim_list_chain» "groups")) = gen ^ (groupsOf n) ∧
    σ (.n (valf% «claim_list_chain» "rest")) = gen ^ (n % guest_const% CLAIM_GROUP) ∧
    σ (.n (valf% «claim_list_chain» "chain~7")) = gen ^ (guest_const% KECCAK_STATE * frames n) ∧
    σ (.n (valf% «claim_list_chain» "s2#2")) = 1 ∧ σ (.n (chvGroupOne W)) = 1

/-- `claim_list_chain`'s calls: `claim_list_chain_loop0` over the big frames (`a ≠ 0`),
`claim_list_chain_loop1` over the groups (`b ≠ 0`), then `claim_list_tail`. -/
def chCalls (W : ListFns) (n : ℕ) (_ : Val) : List Call :=
  [⟨W.chainLoop0, [.n (valf% «claim_list_chain» "s2#2"), .n (valf% «claim_list_chain» "bigs"),
      .n (valf% «claim_list_chain» "entries_ptr"), .n (valf% «claim_list_chain» "chain")], [], decide (bigsOf n ≠ 0)⟩,
    ⟨W.chainLoop1, [.n (chvGroupOne W), .n (valf% «claim_list_chain» "groups"),
      .n (chvMidEntries W), .n (valf% «claim_list_chain» "mid")], [], decide (groupsOf n ≠ 0)⟩,
    ⟨W.tail, [.n (chvLast W), .n (chvLastEntries W),
      .n (valf% «claim_list_chain» "rest")], [.n (chvD0 W), .n (chvD1 W)],
      true⟩]

/-- `claim_list_chain`'s `HeapBuf`: the chain buffer, a record a frame. -/
def chBufs (n : ℕ) (_ : Val) : List ℕ := [guest_const% KECCAK_STATE * frames n]

/-- No constraint on `claim_list_chain`'s callees. -/
def chTs : List (Tree → Prop) := [fun _ => True, fun _ => True, fun _ => True]

/-- **`claim_list_chain`'s honest shape** on `n` claims. -/
def chHonest (W : ListFns) (n : ℕ) : Tree → Prop :=
  NodeHonest coreProgram W.chain (chQ W n) (chCalls W n) (chBufs n) chTs

/-- `claim_list_digest`'s words that end its callees' loops: the count; when `n ≠ 0`,
`list_split`'s returns; for the empty list, its returned words the empty string's digest. -/
def clQ (n : ℕ) (σ : Val) : Prop :=
  σ (.n (valf% «claim_list_digest» "n_g")) = gen ^ n ∧ (n ≠ 0 →
    σ (.n (valf% «claim_list_digest» "bigs")) = gen ^ (bigsOf n) ∧
    σ (.n (valf% «claim_list_digest» "groups")) = gen ^ (groupsOf n) ∧
    σ (.n (valf% «claim_list_digest» "rest")) = gen ^ (n % guest_const% CLAIM_GROUP)) ∧
  (σ (.n (valf% «claim_list_digest» "n_g")) = 1 → [σ (.n (valf% «claim_list_digest» "s3#0")),
    σ (.n (valf% «claim_list_digest» "s3#0[1]"))] =
      Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 []))

/-- `claim_list_digest`'s calls: none for the empty list; `list_split`, `claim_list_chain`. -/
def clCalls (W : ListFns) (n : ℕ) (_ : Val) : List Call :=
  if n = 0 then [] else
    [⟨fn_idx% «list_split», [.n (valf% «claim_list_digest» "n_g")], [.n (valf% «claim_list_digest» "bigs"),
        .n (valf% «claim_list_digest» "groups"), .n (valf% «claim_list_digest» "rest")], true⟩,
      ⟨W.chain, [.n (valf% «claim_list_digest» "entries_ptr"), .n (valf% «claim_list_digest» "n_g"),
        .n (valf% «claim_list_digest» "bigs"), .n (valf% «claim_list_digest» "groups"),
        .n (valf% «claim_list_digest» "rest")], [.n (valf% «claim_list_digest» "d0"), .n (valf% «claim_list_digest» "d1")],
        true⟩]

/-- The claim list's `HeapBuf`s: none (`claim_list_chain` places the chain buffer). -/
def clBufs (_ : ℕ) (_ : Val) : List ℕ := []

/-- `claim_list_digest`'s callees: `list_split` unconstrained, `claim_list_chain` of honest shape. -/
def clTs (W : ListFns) (n : ℕ) : List (Tree → Prop) := [fun _ => True, chHonest W n]

/-! ## `child_claim_list_any` -/

/-- `child_claim_list_any`'s words that end its loops and size its buffer, as `chQ`. -/
def anyQ (n : ℕ) (σ : Val) : Prop :=
  σ (.n (valf% «child_claim_list_any» "bigs")) = gen ^ (bigsOf n) ∧
    σ (.n (valf% «child_claim_list_any» "groups")) = gen ^ (groupsOf n) ∧
    σ (.n (valf% «child_claim_list_any» "rest")) = gen ^ (n % guest_const% CLAIM_GROUP) ∧
    σ (.n (valf% «child_claim_list_any» "chain~7")) = gen ^ (guest_const% KECCAK_STATE * frames n) ∧
    σ (.n (valf% «child_claim_list_any» "s3#2")) = 1 ∧ σ (.n (valf% «child_claim_list_any» "s6#2")) = 1

/-- `child_claim_list_any`'s last digest's call. -/
def anyLast (W : ListFns) (n : ℕ) : Call :=
  ⟨W.childLast[lastIdx n]!, [.n (valf% «child_claim_list_any» "last"), .n (valf% «child_claim_list_any» "entries_ptr"),
    .n (valf% «child_claim_list_any» "region"), .n (valf% «child_claim_list_any» "s8#6"),
    .n (valf% «child_claim_list_any» "last_g")], [.n (valf% «child_claim_list_any» "d0"),
    .n (valf% «child_claim_list_any» "d1")], true⟩

/-- `child_claim_list_any`'s calls, as `chCalls`: the loops `child_claim_list_any_loop{0,1}`, the
last digest `W.childLast[lastIdx n]`. -/
def anyCalls (W : ListFns) (n : ℕ) (_ : Val) : List Call :=
  [⟨W.anyLoop0, [.n (valf% «child_claim_list_any» "s3#2"),
      .n (valf% «child_claim_list_any» "bigs"), .n (valf% «child_claim_list_any» "entries_ptr"),
      .n (valf% «child_claim_list_any» "region"), .n (valf% «child_claim_list_any» "base"),
      .n (valf% «child_claim_list_any» "last_g"), .n (valf% «child_claim_list_any» "chain")], [],
      decide (bigsOf n ≠ 0)⟩,
    ⟨W.anyLoop1, [.n (valf% «child_claim_list_any» "s6#2"),
      .n (valf% «child_claim_list_any» "groups"), .n (valf% «child_claim_list_any» "entries_ptr"),
      .n (valf% «child_claim_list_any» "region"), .n (valf% «child_claim_list_any» "mid_base"),
      .n (valf% «child_claim_list_any» "last_g"), .n (valf% «child_claim_list_any» "mid")], [],
      decide (groupsOf n ≠ 0)⟩,
    anyLast W n]

/-- `child_claim_list_any`'s `HeapBuf`: the chain buffer, a record a frame. -/
def anyBufs (n : ℕ) (_ : Val) : List ℕ := [guest_const% KECCAK_STATE * frames n]

/-- No constraint on `child_claim_list_any`'s callees. -/
def anyTs : List (Tree → Prop) := [fun _ => True, fun _ => True, fun _ => True]

/-- **`child_claim_list_any`'s honest shape** on `n` claims. -/
def anyHonest (W : ListFns) (n : ℕ) : Tree → Prop :=
  NodeHonest coreProgram W.any (anyQ n) (anyCalls W n) (anyBufs n) anyTs

/-! ## `child_claim_list_mono` -/

/-- `child_claim_list_mono`'s words that end its loops and size its buffer, as `chQ` (a record
`MONO_REC` words). -/
def monoQ (n : ℕ) (σ : Val) : Prop :=
  σ (.n (valf% «child_claim_list_mono» "bigs")) = gen ^ (bigsOf n) ∧
    σ (.n (valf% «child_claim_list_mono» "groups")) = gen ^ (groupsOf n) ∧
    σ (.n (valf% «child_claim_list_mono» "rest")) = gen ^ (n % guest_const% CLAIM_GROUP) ∧
    σ (.n (valf% «child_claim_list_mono» "chain~8")) = gen ^ (guest_const% MONO_REC * frames n) ∧
    σ (.n (valf% «child_claim_list_mono» "s4#2")) = 1 ∧ σ (.n (valf% «child_claim_list_mono» "s6#2")) = 1

/-- `child_claim_list_mono`'s last digest's call, on the last record. -/
def monoLast (W : ListFns) (n : ℕ) : Call :=
  ⟨W.monoLast[lastIdx n]!, [.n (valf% «child_claim_list_mono» "last"), .n (valf% «child_claim_list_mono» "region"),
    .n (valf% «child_claim_list_mono» "base"), .n (valf% «child_claim_list_mono» "limit_g")],
    [.n (valf% «child_claim_list_mono» "d0"), .n (valf% «child_claim_list_mono» "d1")], true⟩

/-- `child_claim_list_mono`'s calls, as `chCalls`: the loops `child_claim_list_mono_loop{0,1}`, the
last digest `W.monoLast[lastIdx n]`. -/
def monoCalls (W : ListFns) (n : ℕ) (_ : Val) : List Call :=
  [⟨W.monoLoop0, [.n (valf% «child_claim_list_mono» "s4#2"),
      .n (valf% «child_claim_list_mono» "bigs"), .n (valf% «child_claim_list_mono» "chain"),
      .n (valf% «child_claim_list_mono» "base")], [], decide (bigsOf n ≠ 0)⟩,
    ⟨W.monoLoop1, [.n (valf% «child_claim_list_mono» "s6#2"),
      .n (valf% «child_claim_list_mono» "groups"), .n (valf% «child_claim_list_mono» "mid"),
      .n (valf% «child_claim_list_mono» "base")], [], decide (groupsOf n ≠ 0)⟩,
    monoLast W n]

/-- `child_claim_list_mono`'s `HeapBuf`: the chain buffer, a record a frame. -/
def monoBufs (n : ℕ) (_ : Val) : List ℕ := [guest_const% MONO_REC * frames n]

/-- No constraint on `child_claim_list_mono`'s callees. -/
def monoTs : List (Tree → Prop) := [fun _ => True, fun _ => True, fun _ => True]

/-- **`child_claim_list_mono`'s honest shape** on `n` claims. -/
def monoHonest (W : ListFns) (n : ℕ) : Tree → Prop :=
  NodeHonest coreProgram W.mono (monoQ n) (monoCalls W n) (monoBufs n) monoTs

/-! ## `child_claim_list_digest` -/

/-- `child_claim_list_digest`'s words that end its callees' loops: the count; when `n ≠ 0`,
`list_split`'s returns and the hint `child_mono = h`; for the empty list, its returned words the empty string's
digest. -/
def ccQH (n : ℕ) (h : E) (σ : Val) : Prop :=
  σ (.n (valf% «child_claim_list_digest» "n_g")) = gen ^ n ∧ (n ≠ 0 →
    σ (.n (valf% «child_claim_list_digest» "bigs")) = gen ^ (bigsOf n) ∧
    σ (.n (valf% «child_claim_list_digest» "groups")) = gen ^ (groupsOf n) ∧
    σ (.n (valf% «child_claim_list_digest» "rest")) = gen ^ (n % guest_const% CLAIM_GROUP) ∧
    σ (.n (valf% «child_claim_list_digest» "mono")) = h) ∧
  (σ (.n (valf% «child_claim_list_digest» "n_g")) = 1 → [σ (.n (valf% «child_claim_list_digest» "s2#0")),
    σ (.n (valf% «child_claim_list_digest» "s2#0[1]"))] =
      Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 []))

/-- The walk's call: `child_claim_list_mono` or `child_claim_list_any`. -/
def ccWalkCall (W : ListFns) (mono : Bool) : Call :=
  if mono then ⟨W.mono, [.n (valf% «child_claim_list_digest» "entries_ptr"),
      .n (valf% «child_claim_list_digest» "region"), .n (valf% «child_claim_list_digest» "base"),
      .n (valf% «child_claim_list_digest» "limit_g"), .n (valf% «child_claim_list_digest» "bigs"),
      .n (valf% «child_claim_list_digest» "groups"), .n (valf% «child_claim_list_digest» "rest")],
      [.n (valf% «child_claim_list_digest» "d0@1"), .n (valf% «child_claim_list_digest» "d1@1")], true⟩
  else ⟨W.any, [.n (valf% «child_claim_list_digest» "entries_ptr"),
      .n (valf% «child_claim_list_digest» "region"), .n (valf% «child_claim_list_digest» "base"),
      .n (valf% «child_claim_list_digest» "limit_g"), .n (valf% «child_claim_list_digest» "bigs"),
      .n (valf% «child_claim_list_digest» "groups"), .n (valf% «child_claim_list_digest» "rest")],
      [.n (valf% «child_claim_list_digest» "d0@2"), .n (valf% «child_claim_list_digest» "d1@2")], true⟩

/-- `child_claim_list_digest`'s calls on either walk: none for the empty list; `list_split`, the
walk. -/
def ccCallsM (W : ListFns) (mono : Bool) (n : ℕ) (_ : Val) : List Call :=
  if n = 0 then [] else [⟨fn_idx% «list_split», [.n (valf% «child_claim_list_digest» "n_g")],
    [.n (valf% «child_claim_list_digest» "bigs"), .n (valf% «child_claim_list_digest» "groups"),
      .n (valf% «child_claim_list_digest» "rest")], true⟩, ccWalkCall W mono]

/-- No `HeapBuf` of its own: the walk places the chain buffer. -/
def ccBufs (_ : ℕ) (_ : Val) : List ℕ := []

/-- The walk's tree of honest shape. -/
def ccTsM (W : ListFns) (mono : Bool) (n : ℕ) : List (Tree → Prop) :=
  [fun _ => True, if mono then monoHonest W n else anyHonest W n]

/-- **`child_claim_list_digest`'s honest shape** on `n` claims, the walk `mono`, the hint `h`. -/
def ccHonestH (W : ListFns) (n : ℕ) (mono : Bool) (h : E) : Tree → Prop :=
  NodeHonest coreProgram W.childDigest (ccQH n h) (ccCallsM W mono n) (ccBufs n)
    (ccTsM W mono n)

/-- `lastIdx n` is below 17. -/
theorem lastIdx_lt (n : ℕ) : lastIdx n < 17 := Nat.mod_lt _ (by decide)

end
end LeanVM.Guest.B1.Digest
