/-
  Rv64mc.Heap.BlockMembers.NewT

  `Bytecode::new`'s whole allocation trace on `linked_list_allocator`'s model, cut where the machine proof of
  `Rv64mc.GenF.Verifier.Bytecode.Bytecode.New` cuts it (`scratchpad/runP1/C-map.md` sections 4 and 5).

  **The function's trace** (`newFullT`): on a valid bytecode (`validEncodingRust`; an invalid one allocates nothing),
  the IV preimage (`TAG` and the words' bytes: `__rust_alloc(9 + 8 len, 1)`), freed after `keccak_hash`, then the
  outer `blocks` vector (`__rust_alloc(24 nb, 8)`, `chunks` being `TrustedLen`), then `block_members` over each block
  in turn (`blocksTE`). `newHeadT` is the part before the blocks. Each block leaves in use its result buffer
  (`kResult`) and one position vector per group (`kPos g`): `keptOf`. `blocksTE` is `Classes.blocksT` exporting those
  buffers.

  **A block's trace cut by region** (`membersOps_split`): the `Filter` collect (`opsC`), the eight passes (`opsS`), the
  grouping loop (`groupOps`), the drop of the pairs (`opsF`), the first `order` (`opsO`), the second `counting_sort`
  (`opsK`), the result (`opsR`) and the final drops (`opsD`). The grouping loop is also given per pair (`groupOpsP`):
  a new word opens a group (`vec![position]`, then `members.push`, growing `members` where full), a repeated word
  pushes its position (growing the group's vector where full); `GroupOpsPEqStmt` says the two agree.

  **Peaks.** `run`'s third component is the highest top after an allocation or a sort, and the final top: it does not
  compose exactly over `++` (a free lowers the final top). The cut lemmas (`run_append`, `blocksTE_append`,
  `idleLoop_add`) are therefore about the hole list and the keys only; the peak is `newFullTSpec`'s business.

  **Statements left to prove** (package P-M), as `Prop`s the machine packages may take as hypotheses meanwhile:
  `GroupOpsPEqStmt`, `RunExactStmt` (`run_spec`'s invariant with the live set exact), `NewFullTSpecStmt`.

  ## Main definitions

  * `projR`, `keysOf`, `keptOf`, `sortedPairs`, `memCap`, `posCap`, `newMemberOps`, `groupOp1`, `groupOpsPAux`,
    `groupOpsP`, `opsC`, `opsS`, `opsF`, `opsO`, `opsK`, `opsR`, `opsD`
  * `blocksTE`, `newHeadT`, `newFullT`
  * `AllocFresh`, `GroupOpsPEqStmt`, `RunExactStmt`, `NewFullTSpecStmt`

  ## Main results

  * `run_append`, `run_append_none`: a trace's hole list and keys over `++`
  * `idleLoop_add`: the idle sort loop's hole list over `+`
  * `groupOpsP_snoc`: the per-pair trace one pair further
  * `groupByWordRust_eq`, `membersOps_split`: the Model's groups from the sorted pairs; the trace by region
  * `blocksTE_append`, `blocksTE_blocksT`: the blocks' trace over `++`, and its projection to `Classes.blocksT`
  * `newFullT_invalid`, `newFullT_valid`: `newFullT` unfolded
-/

import Rv64mc.Heap.Classes

namespace Rv64mc.Heap.BlockMembers

open Rv64mc.Heap.Llff Rv64mc.Heap.Budget Rv64mc.Heap.Classes Rv64mc.Model

/-! ## A trace's hole list and keys over `++` -/

/-- A run's hole list and keys (its peak dropped). -/
def projR (r : HoleList × (Nat → Option Hole) × Nat) : HoleList × (Nat → Option Hole) := (r.1, r.2.1)

/-- **A trace's hole list and keys compose over `++`.** -/
theorem run_append : ∀ (a b : List Op) (l : HoleList) (env : Nat → Option Hole),
    (run (a ++ b) l env).map projR = (run a l env).bind fun r => (run b r.1 r.2.1).map projR
  | [], b, l, env => by simp [run]
  | .alloc k s al :: a, b, l, env => by
    simp only [List.cons_append, run, Option.bind_eq_bind]
    cases l.allocate s al with
    | none => rfl
    | some r =>
      obtain ⟨p, t, l₁⟩ := r
      simp only [Option.bind_some]
      have ih := run_append a b l₁ (Function.update env k (some ⟨p, t⟩))
      cases h₁ : run (a ++ b) l₁ (Function.update env k (some ⟨p, t⟩)) <;>
        cases h₂ : run a l₁ (Function.update env k (some ⟨p, t⟩)) <;> simp_all [projR]
  | .grow k s al :: a, b, l, env => by
    simp only [List.cons_append, run, Option.bind_eq_bind]
    cases l.allocate s al with
    | none => rfl
    | some r =>
      obtain ⟨p, t, l₁⟩ := r
      simp only [Option.bind_some]
      cases freeK l₁ env k with
      | none => rfl
      | some l₂ =>
        simp only [Option.bind_some]
        have ih := run_append a b l₂ (Function.update env k (some ⟨p, t⟩))
        cases h₁ : run (a ++ b) l₂ (Function.update env k (some ⟨p, t⟩)) <;>
          cases h₂ : run a l₂ (Function.update env k (some ⟨p, t⟩)) <;> simp_all [projR]
  | .free k :: a, b, l, env => by
    simp only [List.cons_append, run, Option.bind_eq_bind]
    cases freeK l env k with
    | none => rfl
    | some l₁ => exact run_append a b l₁ _
  | .sort k S :: a, b, l, env => by
    simp only [List.cons_append, run, Option.bind_eq_bind]
    cases env k with
    | some x =>
      simp only
      cases sortLoop S 2056 8 8 l x with
      | none => rfl
      | some r =>
        obtain ⟨l₁, x', pk⟩ := r
        simp only [Option.bind_some]
        have ih := run_append a b l₁ (Function.update env k (some x'))
        cases h₁ : run (a ++ b) l₁ (Function.update env k (some x')) <;>
          cases h₂ : run a l₁ (Function.update env k (some x')) <;> simp_all [projR]
    | none =>
      simp only
      cases idleLoop 2056 8 8 l with
      | none => rfl
      | some r =>
        obtain ⟨l₁, pk⟩ := r
        simp only [Option.bind_some]
        have ih := run_append a b l₁ env
        cases h₁ : run (a ++ b) l₁ env <;> cases h₂ : run a l₁ env <;> simp_all [projR]

/-- A failing prefix fails the whole trace. -/
theorem run_append_none {a : List Op} (b : List Op) {l : HoleList} {env : Nat → Option Hole}
    (h : run a l env = none) : run (a ++ b) l env = none := by
  have := run_append a b l env
  rw [h] at this
  simpa using this

/-- **The idle sort loop's hole list over `+`**: `a` passes, then `b`. -/
theorem idleLoop_add (stS align : Nat) : ∀ (a b : Nat) (l : HoleList),
    (idleLoop stS align (a + b) l).map Prod.fst =
      (idleLoop stS align a l).bind fun r => (idleLoop stS align b r.1).map Prod.fst
  | 0, b, l => by simp [idleLoop]
  | a + 1, b, l => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [idleLoop, Option.bind_eq_bind]
    cases l.allocate stS align with
    | none => rfl
    | some r =>
      obtain ⟨q, t, l₁⟩ := r
      simp only [Option.bind_some]
      cases l₁.deallocate q t with
      | none => rfl
      | some l₂ =>
        simp only [Option.bind_some]
        have ih := idleLoop_add stS align a b l₂
        cases h₁ : idleLoop stS align (a + b) l₂ <;> cases h₂ : idleLoop stS align a l₂ <;> simp_all

/-! ## Keys -/

/-- The blocks named by the keys below `n`, in key order. -/
def keysOf (env : Nat → Option Hole) (n : Nat) : List Hole := (List.range n).filterMap env

/-- **A block's buffers left in use** after `block_members`, `d` its groups: the result, then each group's position
vector. -/
def keptOf (env : Nat → Option Hole) (d : Nat) : List Hole := (kResult :: (List.range d).map kPos).filterMap env

/-! ## The grouping loop, pair by pair -/

/-- The sorted pairs of a block: the eight `counting_sort` passes over its nonzero words with their positions. -/
def sortedPairs (block : List (BitVec 64)) : List (BitVec 64 × BitVec 16) :=
  (List.range 8).foldl (fun pairs byte => countingSortRust pairs 256 (byteKey byte)) (wordPairs block)

/-- `group_by_word` is the grouping fold over the sorted pairs. -/
theorem groupByWordRust_eq (block : List (BitVec 64)) :
    groupByWordRust block = (sortedPairs block).foldl groupStep [] := rfl

/-- The capacity of a `Vec` after `n` pushes from empty (`RawVec`'s minimum 4, then doubling). -/
def memCap : Nat → Nat
  | 0 => 0
  | n + 1 => if n = memCap n then newCap (memCap n) else memCap n

/-- The capacity of a group's position vector holding `n ≥ 1` positions: `vec![position]` gives capacity 1, then
each push grows a full vector (`newCap`). -/
def posCap : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => if n + 1 = posCap (n + 1) then newCap (posCap (n + 1)) else posCap (n + 1)

/-- A new group `i`, `members` at capacity `cm`: `vec![position]`, then `members.push`, growing `members` if full. -/
def newMemberOps (i cm : Nat) : List Op :=
  .alloc (kPos i) 2 2 :: if i = cm then [.grow kMembers (32 * newCap cm) 8] else []

/-- **The grouping loop's operations for one pair**, after the groups `ms`: a repeated word pushes its position onto
the last group's vector (growing it if full), a new word opens a group. -/
def groupOp1 (ms : List (BitVec 64 × List (BitVec 16))) (p : BitVec 64 × BitVec 16) : List Op :=
  match ms.getLast? with
  | some (w, pos) =>
    if w = p.1 then
      (if pos.length = posCap pos.length then [.grow (kPos (ms.length - 1)) (2 * newCap pos.length) 2] else [])
    else newMemberOps ms.length (memCap ms.length)
  | none => newMemberOps ms.length (memCap ms.length)

/-- The grouping loop's operations over the pairs `ps`, after the groups `ms`. -/
def groupOpsPAux : List (BitVec 64 × List (BitVec 16)) → List (BitVec 64 × BitVec 16) → List Op
  | _, [] => []
  | ms, p :: ps => groupOp1 ms p ++ groupOpsPAux (groupStep ms p) ps

/-- **The grouping loop's operations, pair by pair**, from no group. -/
def groupOpsP (ps : List (BitVec 64 × BitVec 16)) : List Op := groupOpsPAux [] ps

theorem groupOpsPAux_snoc : ∀ (ms : List (BitVec 64 × List (BitVec 16))) (ps : List (BitVec 64 × BitVec 16))
    (p : BitVec 64 × BitVec 16), groupOpsPAux ms (ps ++ [p]) = groupOpsPAux ms ps ++ groupOp1 (ps.foldl groupStep ms) p
  | ms, [], p => by simp [groupOpsPAux]
  | ms, q :: ps, p => by
    simp only [List.cons_append, groupOpsPAux, List.foldl_cons, List.append_assoc]
    rw [groupOpsPAux_snoc]

/-- **The per-pair trace one pair further.** -/
theorem groupOpsP_snoc (ps : List (BitVec 64 × BitVec 16)) (p : BitVec 64 × BitVec 16) :
    groupOpsP (ps ++ [p]) = groupOpsP ps ++ groupOp1 (ps.foldl groupStep []) p :=
  groupOpsPAux_snoc [] ps p

/-- **The per-pair grouping trace is `groupOps`** on the groups' position counts, for any pairs (the grouping fold
only compares a pair with the last group). -/
def GroupOpsPEqStmt : Prop :=
  ∀ ps : List (BitVec 64 × BitVec 16), groupOpsP ps = groupOps 0 0 ((ps.foldl groupStep []).map fun g => g.2.length)

/-! ## A block's trace by region -/

/-- The `Filter` collect of `m` pairs (region R8). -/
def opsC (m : Nat) : List Op := pushOps kPairs 16 8 0 0 m
/-- The eight passes over `m` pairs (R9). -/
def opsS (m : Nat) : List Op := [.sort kPairs (16 * m)]
/-- The drop of the pairs (R11). -/
def opsF : List Op := [.free kPairs]
/-- The first `order`, `d` indices (R12). -/
def opsO (d : Nat) : List Op := allocV kOrder (8 * d) 8
/-- The second `counting_sort`, block length `L`: `starts`, `sorted`, `starts` dropped (R13, R14). -/
def opsK (L d : Nat) : List Op := .alloc kStarts (8 * (L + 2)) 8 :: (allocV kSorted (8 * d) 8 ++ [.free kStarts])
/-- The result, `d` members (R15). -/
def opsR (d : Nat) : List Op := allocV kResult (32 * d) 8
/-- The drops of `sorted`, the first `order` and `members` (R15, R16). -/
def opsD : List Op := [.free kSorted, .free kOrder, .free kMembers]

/-- **`block_members`' trace by region.** -/
theorem membersOps_split (cs : List Nat) (L : Nat) :
    membersOps cs L = opsC cs.sum ++ opsS cs.sum ++ groupOps 0 0 cs ++ opsF ++ opsO cs.length ++
      opsK L cs.length ++ opsR cs.length ++ opsD := by
  simp [membersOps, opsC, opsS, opsF, opsO, opsK, opsR, opsD]

/-! ## The blocks and the whole function -/

/-- **`block_members` over each block in turn**, from hole list `l`: the final list, every block's buffers left in
use (`keptOf`, block by block), and the highest top reached. -/
def blocksTE : List (List (BitVec 64)) → HoleList → Option (HoleList × List Hole × Nat)
  | [], l => some (l, [], l.hi)
  | b :: bs, l => do
    let (l₁, env, pk) ← blockMembersT b l
    let (l', kb, m) ← blocksTE bs l₁
    pure (l', keptOf env (groupByWordRust b).length ++ kb, max pk m)

/-- `blocksTE` projects to `Classes.blocksT`. -/
theorem blocksTE_blocksT : ∀ (bs : List (List (BitVec 64))) (l : HoleList),
    (blocksTE bs l).map (fun r => (r.1, r.2.2)) = blocksT bs l
  | [], l => rfl
  | b :: bs, l => by
    simp only [blocksTE, blocksT, Option.bind_eq_bind]
    cases blockMembersT b l with
    | none => rfl
    | some r =>
      obtain ⟨l₁, env, pk⟩ := r
      simp only [Option.bind_some]
      have ih := blocksTE_blocksT bs l₁
      cases h₁ : blocksTE bs l₁ with
      | none => rw [h₁] at ih; rw [← ih]; rfl
      | some r =>
        rw [h₁] at ih; rw [← ih]; rfl

/-- **The blocks' trace over `++`** (the hole list and the buffers kept). -/
theorem blocksTE_append : ∀ (xs ys : List (List (BitVec 64))) (l : HoleList),
    (blocksTE (xs ++ ys) l).map (fun r => (r.1, r.2.1)) =
      (blocksTE xs l).bind fun r => (blocksTE ys r.1).map fun r' => (r'.1, r.2.1 ++ r'.2.1)
  | [], ys, l => by simp [blocksTE]
  | b :: xs, ys, l => by
    simp only [List.cons_append, blocksTE, Option.bind_eq_bind]
    cases blockMembersT b l with
    | none => rfl
    | some r =>
      obtain ⟨l₁, env, pk⟩ := r
      simp only [Option.bind_some]
      have ih := blocksTE_append xs ys l₁
      cases h₁ : blocksTE (xs ++ ys) l₁ <;> cases h₂ : blocksTE xs l₁ <;> simp_all

/-- **`Bytecode::new` before its blocks**: the IV preimage (`9 + 8 len` bytes at alignment 1) allocated and freed,
then the outer `blocks` vector (`24 nb` bytes at 8). The list after, the outer vector, the highest top. -/
def newHeadT (words : List (BitVec 64)) (l : HoleList) : Option (HoleList × Hole × Nat) := do
  let (q, t, l₁) ← l.allocate (9 + 8 * words.length) 1
  let l₂ ← l₁.deallocate q t
  let (p, s, l₃) ← l₂.allocate (24 * (chunksW 16384 words).length) 8
  pure (l₃, ⟨p, s⟩, max l₁.hi l₃.hi)

/-- **`Bytecode::new`'s whole trace**: nothing on an invalid bytecode; else `newHeadT`, then the blocks. The list
after, every buffer the result owns (the outer vector first, then each block's `keptOf`), the highest top. -/
def newFullT (words : List (BitVec 64)) (l : HoleList) : Option (HoleList × List Hole × Nat) :=
  if validEncodingRust words then do
    let (l₁, o, pk₀) ← newHeadT words l
    let (l', kb, pk) ← blocksTE (chunksW 16384 words) l₁
    pure (l', o :: kb, max pk₀ pk)
  else some (l, [], l.hi)

theorem newFullT_invalid {words : List (BitVec 64)} (h : validEncodingRust words = false) (l : HoleList) :
    newFullT words l = some (l, [], l.hi) := by
  simp [newFullT, h]

theorem newFullT_valid {words : List (BitVec 64)} (h : validEncodingRust words = true) (l : HoleList) :
    newFullT words l = (newHeadT words l).bind fun r =>
      (blocksTE (chunksW 16384 words) r.1).map fun r' => (r'.1, r.2.1 :: r'.2.1, max r.2.2 r'.2.2) := by
  simp only [newFullT, h, ite_true, Option.bind_eq_bind]
  cases newHeadT words l with
  | none => rfl
  | some r =>
    obtain ⟨l₁, o, pk₀⟩ := r
    simp only [Option.bind_some]
    cases blocksTE (chunksW 16384 words) l₁ <;> rfl

/-! ## Statements for package P-M -/

/-- **Every `.alloc` finds its key empty**, the keys' occupancy `occ` tracked as `run` changes it (an allocation
under a key in use would leave its old block in use under no key). -/
def AllocFresh : (Nat → Bool) → List Op → Prop
  | _, [] => True
  | occ, .alloc k _ _ :: ops => occ k = false ∧ AllocFresh (Function.update occ k true) ops
  | occ, .grow k _ _ :: ops => AllocFresh (Function.update occ k true) ops
  | occ, .free k :: ops => AllocFresh (Function.update occ k false) ops
  | occ, .sort _ _ :: ops => AllocFresh occ ops

/-- **`run_spec` with the live set exact**: from `Inv` and a live set made of the entry's blocks and the keys'
blocks only, a trace of well-formed operations whose allocations find their keys empty, with room, succeeds within
`U + cost`, and on return the live set is again the entry's blocks and the keys' blocks only. -/
def RunExactStmt : Prop :=
  ∀ (live₀ : List Hole) (T X : Nat) (ops : List Op) (l : HoleList) (live : List Hole) (env : Nat → Option Hole)
    (U : Nat), Inv live₀ T U l live env → (∀ b ∈ live, b ∈ live₀ ∨ ∃ k, env k = some b) →
    AllocFresh (fun k => (env k).isSome) ops → (∀ o ∈ ops, o.Ok) →
    (∀ k S, Op.sort k S ∈ ops → S + 2128 ≤ X) →
    U + cost ops + X + minSize ≤ T →
    ∃ l' live' env' m, run ops l env = some (l', env', m) ∧ m ≤ U + cost ops ∧
      Inv live₀ T (U + cost ops) l' live' env' ∧ ∀ b ∈ live', b ∈ live₀ ∨ ∃ k, env' k = some b

/-- **`Bytecode::new`'s trace succeeds within its bound, and its live set is exact** (map section 5, item 4): for a
valid bytecode of `16 * 2^k` words, from a canonical list (`bottom ≤ top`) whose top is at most `τ`, with room for
`τ + outerBound k + newBound k + 16 blockLen k + 2144` and for the IV preimage (`preimage k`, below the former for
`k < 20`: `Budget.preimage_le`), each with a header: the trace succeeds, its peak is at most `τ + D` or the
preimage's, its final top at most `τ + D` (`D = outerBound k + newBound k`), the blocks in use on return are exactly
the result's buffers and the entry's, each buffer ends at most `τ + D`, and the heap's ends are kept. -/
def NewFullTSpecStmt : Prop :=
  ∀ (words : List (BitVec 64)) (k : Nat), validEncodingRust words = true → words.length = 16 * 2 ^ k →
    ∀ (l : HoleList) (live : List Hole) (τ : Nat), Canon l live → l.bottom ≤ l.top → l.hi ≤ τ →
      τ + outerBound k + newBound k + 16 * blockLen k + 2144 + minSize ≤ l.top →
      τ + preimage k + minSize ≤ l.top →
      ∃ l' bufs pk, newFullT words l = some (l', bufs, pk) ∧
        pk ≤ τ + max (outerBound k + newBound k) (preimage k) ∧
        l'.hi ≤ τ + outerBound k + newBound k ∧ Canon l' (bufs ++ live) ∧
        (∀ b ∈ bufs, b.stop ≤ τ + outerBound k + newBound k) ∧ l'.bottom = l.bottom ∧ l'.top = l.top

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.BlockMembers.run_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_append

/-- info: 'Rv64mc.Heap.BlockMembers.idleLoop_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms idleLoop_add

/-- info: 'Rv64mc.Heap.BlockMembers.blocksTE_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blocksTE_append

/-- info: 'Rv64mc.Heap.BlockMembers.membersOps_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms membersOps_split

end Rv64mc.Heap.BlockMembers
