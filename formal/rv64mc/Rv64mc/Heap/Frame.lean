/-
  Rv64mc.Heap.Frame

  The heap framework's contract shape (F1): what replaces today's bump-pointer frame (`Env.Frame`, `Fits`,
  `BudgetStop`, the word `NEXT`) once the guest allocates with `linked_list_allocator`. Statements and definitions
  only, with the few lemmas that show how contracts compose; `campaign/faithful/heap-framework.md` section 5 is the
  argument.

  **Ghost state.** A contract quantifies, outside `HoldsT`, over a ghost hole list and the list `live` of blocks in use
  (`LHeap`, `List Hole`). `AllocAt` ties them to memory: the allocator's static `Heap` holds the model's `bottom`, `top`
  and `used`, the hole headers are where `HolesAt` says (with `Hole`'s field offsets as the image lays them out), and
  `Canon` holds. The hole list is a function of memory; `live` is not, which is why it is a parameter.

  **A call's heap pre and post** (`HeapPre`, `HeapPost`), conjoined into `HoldsT`'s `Pre` and `Post`:

  * before: `AllocAt` with `live`, the blocks the call may free or grow (`own`, its `&mut Vec` buffers and the values it
    consumes) among `live`, and the top at most `τ`;
  * after: `AllocAt` with **exactly** `new ++ (live minus freed)` (a permutation), `freed ⊆ own`, every new block ending
    at most `τ + D` (so the top is at most `τ + D`, `HeapPost.hi_le`, and nothing leaks), and the function's own
    relation between `freed`, `new` and its result (`spec`).

  **The memory frame** (`FrameH`) replaces `Env.Frame`'s "everything below `NEXT` is kept": a call keeps every word of
  every block in use at entry that it does not own (`Prot`), besides its stack, `Out` and the allocator's statics. Free
  bytes are no longer protected: hole headers move, and a callee may reuse a hole below any line.

  **Abort** (`HeapStop`): the allocator halts with `ABORT` (`a0 = 2`) only where the heap cannot hold the call's peak
  `P` above `τ` (with a header's `minSize`), as `BudgetStop` with `NEXT` replaced by the top. On decodable input the
  budget of `Rv64mc.Heap.Budget` rules it out (`Canon.alloc_ok`).

  **Exact transitions.** `HoleList.allocate` and `HoleList.deallocate` are the model's steps; the functions
  inside `counting_sort` (`alloc`, `alloc_zeroed`, `dealloc`, `realloc`, `RawVec` growth, `to_vec`, drops) state their
  post as the exact composition of these (`countingSortT` for `counting_sort` itself), because the sort loop's bound
  (`sortLoop_hi`) needs the exact placements; summaries `(P, D)` start at `group_by_word`.

  ## Main definitions

  * `AllocEnv`, `memNat`, `AllocAt`, `Prot`, `HeapPre`, `HeapPost`, `FrameH`, `HeapStop`, `countingSortT`

  ## Main results

  * `HeapPost.hi_le`: on return the top is at most `τ + D`
  * `FrameH.trans`: frames compose when the callee's protected blocks include the caller's
  * `countingSortT_sortLoop`: eight `countingSortT` passes and the caller's drops are `sortLoop`'s
-/

import Rv64mc.Core.HoldsB
import Rv64mc.Heap.SortLoop

namespace Rv64mc.Heap

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff

/-- Where the allocator lives in the image, fixed at link time: the static `ALLOCATOR` and the offsets of its
fields (`HoleList`'s `first.next`, `bottom`, `top`, and `Heap`'s `used`), `Hole`'s field offsets, and the heap. -/
structure AllocEnv where
  heap : Nat
  firstNextOff : Nat
  bottomOff : Nat
  topOff : Nat
  usedOff : Nat
  sizeOff : Nat
  nextOff : Nat
  bottom : Nat
  top : Nat

/-- The guest's heap. -/
def AllocEnv.Guest (ae : AllocEnv) : Prop := ae.bottom = 0x20000000 ∧ ae.top = 0x78000000

/-- Memory as `Nat` words. -/
def memNat (m : MachineState) (a : Nat) : Nat := (m.getMem (BitVec.ofNat 64 a)).toNat

/-- **The ghost allocator state is the one in memory**: the statics hold `bottom`, `top` and `used`, the headers
form the hole list, the list is canonical with `live`, and `used` counts the bytes in use. -/
def AllocAt (ae : AllocEnv) (m : MachineState) (h : LHeap) (live : List Hole) : Prop :=
  h.list.bottom = ae.bottom ∧ h.list.top = ae.top ∧ Canon h.list live ∧
    h.used = (live.map Hole.size).sum ∧
    memNat m (ae.heap + ae.bottomOff) = ae.bottom ∧ memNat m (ae.heap + ae.topOff) = ae.top ∧
    memNat m (ae.heap + ae.usedOff) = h.used ∧
    HolesAt (memNat m) ae.sizeOff ae.nextOff (ae.heap + ae.firstNextOff) h.list.holes

/-- The words a call must keep: those of the blocks in use at entry that it does not own. -/
def Prot (live own : List Hole) (a : Nat) : Prop := ∃ b ∈ live, b ∉ own ∧ b.Mem a

/-- **A call's heap precondition**, for the ghost `live` (in use at entry), `own` (what it may free or grow) and the
entry top bound `τ`. -/
def HeapPre (ae : AllocEnv) (live own : List Hole) (τ : Nat) (m : MachineState) : Prop :=
  ∃ h, AllocAt ae m h live ∧ (∀ b ∈ own, b ∈ live) ∧ h.list.hi ≤ τ

/-- **A call's heap postcondition**: the blocks in use are exactly the new ones and the entry's minus the freed ones,
the freed among the owned, every new block ending at most `τ + D`, and `spec freed new` (the function's own relation
to its result). -/
def HeapPost (ae : AllocEnv) (live own : List Hole) (τ D : Nat) (spec : List Hole → List Hole → Prop)
    (m' : MachineState) : Prop :=
  ∃ h' freed new live', AllocAt ae m' h' live' ∧ live'.Perm (new ++ live.filter (· ∉ freed)) ∧
    (∀ b ∈ freed, b ∈ own) ∧ (∀ b ∈ new, b.stop ≤ τ + D) ∧ spec freed new

/-- **The memory frame**: every word the call may not write is kept. It may write its stack `[stackLimit, top)`,
`out`, the allocator's statics and headers (anything not protected), never a protected word. -/
def FrameH (env : Env) (live own : List Hole) (top : Word) (out : Word → Prop) (m m' : MachineState) : Prop :=
  ∀ a : Word, Prot live own a.toNat → ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) → ¬ out a →
    m'.getMem a = m.getMem a

/-- **The abort**: `a0 = 2`, only where the heap cannot hold the call's peak `P` above `τ`. -/
def HeapStop (ae : AllocEnv) (τ P : Nat) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  r' .x10 = 2 ∧ ae.top < τ + P + minSize

/-- **On return the top is at most `τ + D`**: the entry's blocks end below `τ`, the new ones below `τ + D`. -/
theorem HeapPost.hi_le {ae : AllocEnv} {live own : List Hole} {τ D : Nat} {spec : List Hole → List Hole → Prop}
    {m m' : MachineState} (hpre : HeapPre ae live own τ m) (hpost : HeapPost ae live own τ D spec m')
    (hroom : τ + D ≤ ae.top) (hb : ae.bottom ≤ τ) :
    ∃ h' live', AllocAt ae m' h' live' ∧ h'.list.hi ≤ τ + D := by
  obtain ⟨h, ⟨-, -, hc, -⟩, -, hτ⟩ := hpre
  obtain ⟨h', freed, new, live', hat, hperm, -, hnew, -⟩ := hpost
  refine ⟨h', live', hat, hat.2.2.1.hi_le (by rw [hat.1]; omega) (by rw [hat.2.1]; omega) fun b hb' => ?_⟩
  rcases List.mem_append.1 (hperm.mem_iff.1 hb') with hn | ho
  · exact hnew b hn
  · have := hc.stop_le_hi (List.mem_filter.1 ho).1; omega

/-- **Frames compose**: a callee protecting at least what the caller protects, from a stack top no higher, writing
`out'` among the caller's `out`. -/
theorem FrameH.trans {env : Env} {live own live₁ own₁ : List Hole} {top top' : Word} {out out' : Word → Prop}
    {m m₁ m₂ : MachineState} (h₁ : FrameH env live own top out m m₁) (h₂ : FrameH env live₁ own₁ top' out' m₁ m₂)
    (hprot : ∀ a, Prot live own a → Prot live₁ own₁ a) (htop : top'.toNat ≤ top.toNat)
    (hout : ∀ a, out' a → out a) : FrameH env live own top out m m₂ := fun a hp hs ho => by
  rw [h₂ a (hprot _ hp) (fun h => hs ⟨h.1, by omega⟩) (fun h => ho (hout a h)), h₁ a hp hs ho]

/-- **`counting_sort`'s exact transition**: `starts` (`keysBytes`), the copy (`S` bytes), `starts` dropped; the copy
and the highest top after either allocation. (For an empty input `to_vec` allocates nothing: not this shape.) -/
def countingSortT (l : HoleList) (keysBytes S align : Nat) : Option (HoleList × Hole × Nat) := do
  let (q, t, l₁) ← l.allocate keysBytes align
  let (p, s, l₂) ← l₁.allocate S align
  let l₃ ← l₂.deallocate q t
  pure (l₃, ⟨p, s⟩, max l₁.hi l₂.hi)

/-- **The sort loop is `counting_sort` then the caller's drop**, pass by pass: what `group_by_word`'s contract
composes from `counting_sort`'s exact transition, and what `sortLoop_hi` bounds. -/
theorem countingSortT_sortLoop (S stS align k : Nat) (l : HoleList) (x : Hole) :
    sortLoop S stS align (k + 1) l x = (do
      let (l₃, y, pk) ← countingSortT l stS S align
      let l₄ ← l₃.deallocate x.addr x.size
      let (l', x', m) ← sortLoop S stS align k l₄ y
      pure (l', x', max pk m)) := by
  simp only [sortLoop, countingSortT, Option.bind_eq_bind, Option.bind_assoc, Option.pure_def, Option.bind_some]

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.HeapPost.hi_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeapPost.hi_le

/-- info: 'Rv64mc.Heap.FrameH.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FrameH.trans

/-- info: 'Rv64mc.Heap.countingSortT_sortLoop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countingSortT_sortLoop

end Rv64mc.Heap
