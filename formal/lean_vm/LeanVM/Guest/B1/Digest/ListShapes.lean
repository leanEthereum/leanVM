/-
  LeanVM.Guest.B1.Digest.ListShapes

  The claim lists' digests' trees of honest shape (`Budget.NodeHonest`): `claim_list_digest`,
  `claim_list_chain`, `child_claim_list_digest` and its two walks. Definitions only.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.B1.Digest.ChildListDefs
public import LeanVM.Guest.B1.Digest.MonoDefs
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.claim_list_digest
import LeanVM.Guest.Data.ValNames.claim_list_chain
import LeanVM.Guest.Data.ValNames.child_claim_list_digest
import LeanVM.Guest.Data.ValNames.child_claim_list_any
import LeanVM.Guest.Data.ValNames.child_claim_list_mono
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# The claim lists' honest shapes

A list of `n = CLAIM_BIG a + CLAIM_GROUP b + c` claims (`c < CLAIM_GROUP`, `list_split`) is hashed
as a first frame (`CLAIM_BIG` claims when `a ≠ 0`, else `CLAIM_GROUP` when `b ≠ 0`) and frames
continuing its record's token: `a - 1` big ones and `b` groups (`a ≠ 0`), or `b - 1` groups, then
the last `c` claims, continuing the token, or the whole hash when `a = b = 0` (`fresh`).

- `chHonest n`, `clQ`/`clCalls`/`clBufs`/`clTs`: `claim_list_chain`'s and `claim_list_digest`'s
  shapes: the loops by the frames' counts (`claim_list_chain_loop1` big, `loop2` the groups after
  the big ones, `loop0` the groups after a first group), the tail `claim_list_tail__L{fresh}`.
- `anyHonest n`, `monoHonest n`: `child_claim_list_any`'s and `child_claim_list_mono`'s, the last
  digest `cclNames[17 fresh + c]`, `mlNames[17 fresh + c]`.
- `ccHonestH n mono h`: `child_claim_list_digest`'s on the walk `mono` at the hint `h`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-- The big frames of a list of `n` claims, `n / CLAIM_BIG`. -/
def bigsOf (n : ℕ) : ℕ := n / guest_const% CLAIM_BIG

/-- The groups after them, `n % CLAIM_BIG / CLAIM_GROUP`. -/
def groupsOf (n : ℕ) : ℕ := n % guest_const% CLAIM_BIG / guest_const% CLAIM_GROUP

/-- The frames of a list of `n` claims. -/
def frames (n : ℕ) : ℕ := bigsOf n + groupsOf n + 1

/-- The last digest's index in `cclNames`, `mlNames`: `17 fresh + c`, fresh when no frame precedes. -/
def lastIdx (n : ℕ) : ℕ :=
  if bigsOf n = 0 ∧ groupsOf n = 0 then
    guest_const% CLAIM_GROUP + n % guest_const% CLAIM_GROUP
  else n % guest_const% CLAIM_GROUP

/-! ## `claim_list_chain`, `claim_list_digest` -/

/-- `claim_list_chain`'s words that end its loops and size its buffer: `g^a`, `g^b`, `g^c`, the
chain buffer's size `g^(KECCAK_STATE frames)`, the loops' starts (`g` for the loops after a first
frame, `1` for the groups after the big ones) on the branch that reaches them. -/
def chQ (n : ℕ) (σ : Val) : Prop :=
  σ (.n (val% «claim_list_chain» "bigs")) = gen ^ (bigsOf n) ∧
    σ (.n (val% «claim_list_chain» "groups")) = gen ^ (groupsOf n) ∧
    σ (.n (val% «claim_list_chain» "rest")) = gen ^ (n % guest_const% CLAIM_GROUP) ∧
    σ (.n (val% «claim_list_chain» "chain~4")) = gen ^ (guest_const% KECCAK_STATE * frames n) ∧
    (bigsOf n ≠ 0 → σ (.n (val% «claim_list_chain» "s6.t.s1#2")) = gen ∧
      σ (.n (val% «claim_list_chain» "s6.t.s2#2")) = 1) ∧
    (bigsOf n = 0 → σ (.n (val% «claim_list_chain» "s6.e.s0.t.s1#2")) = gen)

/-- `claim_list_chain`'s calls: the whole hash's tail when `a = b = 0`; else after a first group,
`claim_list_chain_loop0` (`b ≠ 1`) and the tail; else after a first big frame,
`claim_list_chain_loop1` (`a ≠ 1`), `claim_list_chain_loop2` (`b ≠ 0`) and the tail. -/
def chCalls (n : ℕ) (_ : Val) : List Call :=
  if bigsOf n = 0 then
    if groupsOf n = 0 then
      [⟨fn_idx% «claim_list_tail__L1», [.n (val% «claim_list_chain» "last"), .n (val% «claim_list_chain» "tail"),
        .n (val% «claim_list_chain» "rest")], [.n (val% «claim_list_chain» "d0@1"), .n (val% «claim_list_chain» "d1@1")],
        true⟩]
    else
      [⟨fn_idx% «claim_list_chain_loop0», [.n (val% «claim_list_chain» "s6.e.s0.t.s1#2"),
          .n (val% «claim_list_chain» "groups"), .n (val% «claim_list_chain» "chain"),
          .n (val% «claim_list_chain» "entries_ptr")], [], decide (groupsOf n ≠ 1)⟩,
        ⟨fn_idx% «claim_list_tail__L0», [.n (val% «claim_list_chain» "last"), .n (val% «claim_list_chain» "tail"),
          .n (val% «claim_list_chain» "rest")], [.n (val% «claim_list_chain» "d0@2"), .n (val% «claim_list_chain» "d1@2")],
          true⟩]
  else
    [⟨fn_idx% «claim_list_chain_loop1», [.n (val% «claim_list_chain» "s6.t.s1#2"), .n (val% «claim_list_chain» "bigs"),
        .n (val% «claim_list_chain» "chain"), .n (val% «claim_list_chain» "entries_ptr")], [], decide (bigsOf n ≠ 1)⟩,
      ⟨fn_idx% «claim_list_chain_loop2», [.n (val% «claim_list_chain» "s6.t.s2#2"),
        .n (val% «claim_list_chain» "groups"), .n (val% «claim_list_chain» "mid"),
        .n (val% «claim_list_chain» "mid_entries")], [], decide (groupsOf n ≠ 0)⟩,
      ⟨fn_idx% «claim_list_tail__L0», [.n (val% «claim_list_chain» "last"), .n (val% «claim_list_chain» "tail"),
        .n (val% «claim_list_chain» "rest")], [.n (val% «claim_list_chain» "d0@3"), .n (val% «claim_list_chain» "d1@3")],
        true⟩]

/-- `claim_list_chain`'s `HeapBuf`: the chain buffer, a record a frame. -/
def chBufs (n : ℕ) (_ : Val) : List ℕ := [guest_const% KECCAK_STATE * frames n]

/-- No constraint on `claim_list_chain`'s callees. -/
def chTs : List (Tree → Prop) := [fun _ => True, fun _ => True, fun _ => True]

/-- **`claim_list_chain`'s honest shape** on `n` claims. -/
def chHonest (n : ℕ) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «claim_list_chain» (chQ n) (chCalls n) (chBufs n) chTs

/-- `claim_list_digest`'s words that end its callees' loops: the count; when `n ≠ 0`,
`list_split`'s returns; for the empty list, its returned words the empty string's digest. -/
def clQ (n : ℕ) (σ : Val) : Prop :=
  σ (.n (val% «claim_list_digest» "n_g")) = gen ^ n ∧ (n ≠ 0 →
    σ (.n (val% «claim_list_digest» "bigs")) = gen ^ (bigsOf n) ∧
    σ (.n (val% «claim_list_digest» "groups")) = gen ^ (groupsOf n) ∧
    σ (.n (val% «claim_list_digest» "rest")) = gen ^ (n % guest_const% CLAIM_GROUP)) ∧
  (σ (.n (val% «claim_list_digest» "n_g")) = 1 → [σ (.n (val% «claim_list_digest» "s3#0")),
    σ (.n (val% «claim_list_digest» "s3#0[1]"))] =
      Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 []))

/-- `claim_list_digest`'s calls: none for the empty list; `list_split`, `claim_list_chain`. -/
def clCalls (n : ℕ) (_ : Val) : List Call :=
  if n = 0 then [] else
    [⟨fn_idx% «list_split», [.n (val% «claim_list_digest» "n_g")], [.n (val% «claim_list_digest» "bigs"),
        .n (val% «claim_list_digest» "groups"), .n (val% «claim_list_digest» "rest")], true⟩,
      ⟨fn_idx% «claim_list_chain», [.n (val% «claim_list_digest» "entries_ptr"), .n (val% «claim_list_digest» "n_g"),
        .n (val% «claim_list_digest» "bigs"), .n (val% «claim_list_digest» "groups"),
        .n (val% «claim_list_digest» "rest")], [.n (val% «claim_list_digest» "d0"), .n (val% «claim_list_digest» "d1")],
        true⟩]

/-- The claim list's `HeapBuf`s: none (`claim_list_chain` places the chain buffer). -/
def clBufs (_ : ℕ) (_ : Val) : List ℕ := []

/-- `claim_list_digest`'s callees: `list_split` unconstrained, `claim_list_chain` of honest shape. -/
def clTs (n : ℕ) : List (Tree → Prop) := [fun _ => True, chHonest n]

/-! ## `child_claim_list_any` -/

/-- `child_claim_list_any`'s words that end its loops and size its buffer, as `chQ`. -/
def anyQ (n : ℕ) (σ : Val) : Prop :=
  σ (.n (val% «child_claim_list_any» "bigs")) = gen ^ (bigsOf n) ∧
    σ (.n (val% «child_claim_list_any» "groups")) = gen ^ (groupsOf n) ∧
    σ (.n (val% «child_claim_list_any» "rest")) = gen ^ (n % guest_const% CLAIM_GROUP) ∧
    σ (.n (val% «child_claim_list_any» "chain~4")) = gen ^ (guest_const% KECCAK_STATE * frames n) ∧
    (bigsOf n ≠ 0 → σ (.n (val% «child_claim_list_any» "s7.t.s2#2")) = gen ∧
      σ (.n (val% «child_claim_list_any» "s7.t.s3#2")) = 1) ∧
    (bigsOf n = 0 → σ (.n (val% «child_claim_list_any» "s7.e.s0.t.s2#2")) = gen)

/-- `child_claim_list_any`'s last digest's call, returning at `d0`, `d1`. -/
def anyLast (n : ℕ) (d0 d1 : V) : Call :=
  ⟨cclNames[lastIdx n]!, [.n (val% «child_claim_list_any» "last"), .n (val% «child_claim_list_any» "entries_ptr"),
    .n (val% «child_claim_list_any» "region"), .n (val% «child_claim_list_any» "tail_base"),
    .n (val% «child_claim_list_any» "last_g")], [d0, d1], true⟩

/-- `child_claim_list_any`'s calls, as `chCalls`: the loops `child_claim_list_any_loop{0,1,2}`, the
last digest `cclNames[lastIdx n]`. -/
def anyCalls (n : ℕ) (_ : Val) : List Call :=
  if bigsOf n = 0 then
    if groupsOf n = 0 then
      [anyLast n (.n (val% «child_claim_list_any» "d0@1")) (.n (val% «child_claim_list_any» "d1@1"))]
    else
      [⟨fn_idx% «child_claim_list_any_loop0», [.n (val% «child_claim_list_any» "s7.e.s0.t.s2#2"),
          .n (val% «child_claim_list_any» "groups"), .n (val% «child_claim_list_any» "chain"),
          .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
          .n (val% «child_claim_list_any» "base"), .n (val% «child_claim_list_any» "last_g")], [],
          decide (groupsOf n ≠ 1)⟩,
        anyLast n (.n (val% «child_claim_list_any» "d0@2")) (.n (val% «child_claim_list_any» "d1@2"))]
  else
    [⟨fn_idx% «child_claim_list_any_loop1», [.n (val% «child_claim_list_any» "s7.t.s2#2"),
        .n (val% «child_claim_list_any» "bigs"), .n (val% «child_claim_list_any» "chain"),
        .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
        .n (val% «child_claim_list_any» "base"), .n (val% «child_claim_list_any» "last_g")], [],
        decide (bigsOf n ≠ 1)⟩,
      ⟨fn_idx% «child_claim_list_any_loop2», [.n (val% «child_claim_list_any» "s7.t.s3#2"),
        .n (val% «child_claim_list_any» "groups"), .n (val% «child_claim_list_any» "mid"),
        .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
        .n (val% «child_claim_list_any» "mid_base"), .n (val% «child_claim_list_any» "last_g")], [],
        decide (groupsOf n ≠ 0)⟩,
      anyLast n (.n (val% «child_claim_list_any» "d0@3")) (.n (val% «child_claim_list_any» "d1@3"))]

/-- `child_claim_list_any`'s `HeapBuf`: the chain buffer, a record a frame. -/
def anyBufs (n : ℕ) (_ : Val) : List ℕ := [guest_const% KECCAK_STATE * frames n]

/-- No constraint on `child_claim_list_any`'s callees. -/
def anyTs : List (Tree → Prop) := [fun _ => True, fun _ => True, fun _ => True]

/-- **`child_claim_list_any`'s honest shape** on `n` claims. -/
def anyHonest (n : ℕ) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «child_claim_list_any» (anyQ n) (anyCalls n) (anyBufs n) anyTs

/-! ## `child_claim_list_mono` -/

/-- `child_claim_list_mono`'s words that end its loops and size its buffer, as `chQ` (a record
`MONO_REC` words). -/
def monoQ (n : ℕ) (σ : Val) : Prop :=
  σ (.n (val% «child_claim_list_mono» "bigs")) = gen ^ (bigsOf n) ∧
    σ (.n (val% «child_claim_list_mono» "groups")) = gen ^ (groupsOf n) ∧
    σ (.n (val% «child_claim_list_mono» "rest")) = gen ^ (n % guest_const% CLAIM_GROUP) ∧
    σ (.n (val% «child_claim_list_mono» "chain~5")) = gen ^ (guest_const% MONO_REC * frames n) ∧
    (bigsOf n ≠ 0 → σ (.n (val% «child_claim_list_mono» "s4.t.s2#2")) = gen ∧
      σ (.n (val% «child_claim_list_mono» "s4.t.s3#2")) = 1) ∧
    (bigsOf n = 0 → σ (.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#2")) = gen)

/-- `child_claim_list_mono`'s last digest's call: the coverage and entry cells `cov`, `ent`,
returning at `d0`, `d1`. -/
def monoLast (n : ℕ) (cov ent d0 d1 : V) : Call :=
  ⟨mlNames[lastIdx n]!, [.n (val% «child_claim_list_mono» "last"), cov, ent, .n (val% «child_claim_list_mono» "region"),
    .n (val% «child_claim_list_mono» "base"), .n (val% «child_claim_list_mono» "limit_g")], [d0, d1], true⟩

/-- `child_claim_list_mono`'s calls, as `chCalls`: the loops `child_claim_list_mono_loop{0,1,2}`,
the last digest `mlNames[lastIdx n]` (the fresh one on the caller's `region` and `entries_ptr`, the
others on the last record's cells). -/
def monoCalls (n : ℕ) (_ : Val) : List Call :=
  if bigsOf n = 0 then
    if groupsOf n = 0 then
      [monoLast n (.n (val% «child_claim_list_mono» "region")) (.n (val% «child_claim_list_mono» "entries_ptr"))
        (.n (val% «child_claim_list_mono» "d0@1")) (.n (val% «child_claim_list_mono» "d1@1"))]
    else
      [⟨fn_idx% «child_claim_list_mono_loop0», [.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#2"),
          .n (val% «child_claim_list_mono» "groups"), .n (val% «child_claim_list_mono» "chain"),
          .n (val% «child_claim_list_mono» "base")], [], decide (groupsOf n ≠ 1)⟩,
        monoLast n (.n (val% «child_claim_list_mono» "s4.e.s0.t.s3#0")) (.n (val% «child_claim_list_mono» "s4.e.s0.t.s4#0"))
          (.n (val% «child_claim_list_mono» "d0@2")) (.n (val% «child_claim_list_mono» "d1@2"))]
  else
    [⟨fn_idx% «child_claim_list_mono_loop1», [.n (val% «child_claim_list_mono» "s4.t.s2#2"),
        .n (val% «child_claim_list_mono» "bigs"), .n (val% «child_claim_list_mono» "chain"),
        .n (val% «child_claim_list_mono» "base")], [], decide (bigsOf n ≠ 1)⟩,
      ⟨fn_idx% «child_claim_list_mono_loop2», [.n (val% «child_claim_list_mono» "s4.t.s3#2"),
        .n (val% «child_claim_list_mono» "groups"), .n (val% «child_claim_list_mono» "mid"),
        .n (val% «child_claim_list_mono» "base")], [], decide (groupsOf n ≠ 0)⟩,
      monoLast n (.n (val% «child_claim_list_mono» "s4.t.s4#0")) (.n (val% «child_claim_list_mono» "s4.t.s5#0"))
        (.n (val% «child_claim_list_mono» "d0@3")) (.n (val% «child_claim_list_mono» "d1@3"))]

/-- `child_claim_list_mono`'s `HeapBuf`: the chain buffer, a record a frame. -/
def monoBufs (n : ℕ) (_ : Val) : List ℕ := [guest_const% MONO_REC * frames n]

/-- No constraint on `child_claim_list_mono`'s callees. -/
def monoTs : List (Tree → Prop) := [fun _ => True, fun _ => True, fun _ => True]

/-- **`child_claim_list_mono`'s honest shape** on `n` claims. -/
def monoHonest (n : ℕ) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «child_claim_list_mono» (monoQ n) (monoCalls n) (monoBufs n) monoTs

/-! ## `child_claim_list_digest` -/

/-- `child_claim_list_digest`'s words that end its callees' loops: the count; when `n ≠ 0`,
`list_split`'s returns and the hint `child_mono = h`; for the empty list, its returned words the empty string's
digest. -/
def ccQH (n : ℕ) (h : E) (σ : Val) : Prop :=
  σ (.n (val% «child_claim_list_digest» "n_g")) = gen ^ n ∧ (n ≠ 0 →
    σ (.n (val% «child_claim_list_digest» "bigs")) = gen ^ (bigsOf n) ∧
    σ (.n (val% «child_claim_list_digest» "groups")) = gen ^ (groupsOf n) ∧
    σ (.n (val% «child_claim_list_digest» "rest")) = gen ^ (n % guest_const% CLAIM_GROUP) ∧
    σ (.n (val% «child_claim_list_digest» "mono")) = h) ∧
  (σ (.n (val% «child_claim_list_digest» "n_g")) = 1 → [σ (.n (val% «child_claim_list_digest» "s2#0")),
    σ (.n (val% «child_claim_list_digest» "s2#0[1]"))] =
      Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 []))

/-- The walk's call: `child_claim_list_mono` or `child_claim_list_any`. -/
def ccWalkCall (mono : Bool) : Call :=
  if mono then ⟨fn_idx% «child_claim_list_mono», [.n (val% «child_claim_list_digest» "entries_ptr"),
      .n (val% «child_claim_list_digest» "region"), .n (val% «child_claim_list_digest» "base"),
      .n (val% «child_claim_list_digest» "limit_g"), .n (val% «child_claim_list_digest» "bigs"),
      .n (val% «child_claim_list_digest» "groups"), .n (val% «child_claim_list_digest» "rest")],
      [.n (val% «child_claim_list_digest» "d0@1"), .n (val% «child_claim_list_digest» "d1@1")], true⟩
  else ⟨fn_idx% «child_claim_list_any», [.n (val% «child_claim_list_digest» "entries_ptr"),
      .n (val% «child_claim_list_digest» "region"), .n (val% «child_claim_list_digest» "base"),
      .n (val% «child_claim_list_digest» "limit_g"), .n (val% «child_claim_list_digest» "bigs"),
      .n (val% «child_claim_list_digest» "groups"), .n (val% «child_claim_list_digest» "rest")],
      [.n (val% «child_claim_list_digest» "d0@2"), .n (val% «child_claim_list_digest» "d1@2")], true⟩

/-- `child_claim_list_digest`'s calls on either walk: none for the empty list; `list_split`, the
walk. -/
def ccCallsM (mono : Bool) (n : ℕ) (_ : Val) : List Call :=
  if n = 0 then [] else [⟨fn_idx% «list_split», [.n (val% «child_claim_list_digest» "n_g")],
    [.n (val% «child_claim_list_digest» "bigs"), .n (val% «child_claim_list_digest» "groups"),
      .n (val% «child_claim_list_digest» "rest")], true⟩, ccWalkCall mono]

/-- No `HeapBuf` of its own: the walk places the chain buffer. -/
def ccBufs (_ : ℕ) (_ : Val) : List ℕ := []

/-- The walk's tree of honest shape. -/
def ccTsM (mono : Bool) (n : ℕ) : List (Tree → Prop) :=
  [fun _ => True, if mono then monoHonest n else anyHonest n]

/-- **`child_claim_list_digest`'s honest shape** on `n` claims, the walk `mono`, the hint `h`. -/
def ccHonestH (n : ℕ) (mono : Bool) (h : E) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «child_claim_list_digest» (ccQH n h) (ccCallsM mono n) (ccBufs n)
    (ccTsM mono n)

end
end LeanVM.Guest.B1.Digest
