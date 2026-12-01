/-
  Rv64mc.Heap.Frame

  The heap framework's contract shape: what replaces today's bump-pointer frame (`Env.Frame`, `Fits`, `BudgetStop`,
  the word `NEXT`) once the guest allocates with `linked_list_allocator`. `campaign/faithful/heap-framework.md`
  section 5 is the argument; this module states the definitions and proves how they compose, on the model.

  **Ghost state.** A contract quantifies, outside `HoldsT`, over the ghost allocator `h : LHeap` and the blocks in
  use `live`. `GhostOk` is the model half (the heap's ends, `Canon`, `used` the sum of the sizes); `AllocAt` adds
  memory: the static `Heap` holds `bottom`, `top`, `used`, `first.size = 0` and `pending_extend = 0`, and the hole
  headers are where `HolesAt` says. Memory determines `h` (`AllocAt.unique`); `live` is not in memory, which is why it
  is a parameter.

  **The live set** (`PostRel`): a call from `live` owning `own`, entered with the top at most `τ`, returns with any
  `live'` such that every unowned block survives and every block not in `live` ends at most `τ + D`. It names no
  `freed` or `new` list: a block freed and allocated again at the same place is simply in both `live` and `live'`, so
  the relation is canonical, and `spec` (a predicate of `live'`) is stable under it. `PostRel.trans` composes two
  calls (transients cancel), `PostRel.hi_le` bounds the top, and `ghost_alloc`, `ghost_dealloc` are the one-step
  instances of the model.

  **The memory frame** (`FrameH`): a call keeps every word outside its write set, which is its own stack below the
  entry stack pointer, `out`, the allocator's static, and the heap `[bottom, top)` minus the protected blocks (in use
  at entry and not owned, `Prot`). Outside the heap it is today's `Env.Frame` (the caller's stack, the static data,
  the input region are kept, `FrameH.keeps`). `FrameH.trans` composes frames.

  **Room and abort.** `Room ae τ P`: the heap holds the call's peak `P` above `τ` with a header to spare, today's
  `Fits`. A no-abort contract has `Room` in its precondition; the total contract instead allows `HeapStop`, an
  `ABORT` (`a0 = 2`) only without room.

  **Exact transitions.** `countingSortT` is `counting_sort`'s exact step on the model; `countingSortT_sortLoop`
  identifies eight of them and the caller's drops with `sortLoop`.

  ## Main definitions

  * `AllocEnv`, `AllocEnv.Ok`, `memNat`, `GhostOk`, `AllocAt`, `Prot`, `PostRel`, `HeapPre`, `HeapPost`, `MayWriteH`,
    `FrameH`, `Room`, `HeapStop`, `countingSortT`

  ## Main results

  * `AllocAt.unique`: memory determines the ghost allocator
  * `PostRel.hi_le`, `HeapPost.hi_le`: on return the top is at most `τ + D`
  * `PostRel.trans`, `HeapPost.trans`: two calls compose into one, the second's owned blocks the caller's or new
  * `ghost_alloc`, `ghost_dealloc`: `allocate` and `deallocate` as one-step `PostRel`s
  * `FrameH.trans`, `FrameH.keeps`: frames compose, and keep everything outside the heap and the write set
  * `countingSortT_sortLoop`
-/

import LprogRiscV.Lsym
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Rv64mc.Heap.SortLoop

namespace Rv64mc.Heap

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff

/-- Where the allocator lives in the image, fixed at link time: the static `ALLOCATOR` (`statSize` bytes) and the
offsets of its fields (`HoleList`'s `first.size`, `first.next`, `bottom`, `top`, `pending_extend`, and `Heap`'s
`used`), `Hole`'s field offsets, and the heap `[bottom, top)`. -/
structure AllocEnv where
  heap : Nat
  statSize : Nat
  firstSizeOff : Nat
  firstNextOff : Nat
  bottomOff : Nat
  topOff : Nat
  pendingOff : Nat
  usedOff : Nat
  sizeOff : Nat
  nextOff : Nat
  bottom : Nat
  top : Nat

/-- The allocator's layout is sane for an environment whose stack reaches down to `stackLimit` and whose static data
lie in `[staticLo, staticHi)`: the heap starts above `0`, the static lies outside the heap, below the stack and outside
the static data. Over the three words rather than an `Env`, so that an `Env` can carry it as a field. -/
def AllocEnv.Ok (stackLimit staticLo staticHi : Word) (ae : AllocEnv) : Prop :=
  0 < ae.bottom ∧ ae.bottom ≤ ae.top ∧ (ae.heap + ae.statSize ≤ ae.bottom ∨ ae.top ≤ ae.heap) ∧
    ae.heap + ae.statSize ≤ stackLimit.toNat ∧
    (ae.heap + ae.statSize ≤ staticLo.toNat ∨ staticHi.toNat ≤ ae.heap)

/-- The guest's heap. -/
def AllocEnv.Guest (ae : AllocEnv) : Prop := ae.bottom = 0x20000000 ∧ ae.top = 0x78000000

/-- Memory as `Nat` words. -/
def memNat (m : MachineState) (a : Nat) : Nat := (m.getMem (BitVec.ofNat 64 a)).toNat

/-- **The ghost allocator's model half**: the heap's ends, the canonical form, `used` the bytes in use. -/
def GhostOk (ae : AllocEnv) (h : LHeap) (live : List Hole) : Prop :=
  h.list.bottom = ae.bottom ∧ h.list.top = ae.top ∧ Canon h.list live ∧ h.used = (live.map Hole.size).sum

/-- **The ghost allocator is the one in memory**: `GhostOk`, the statics (`first.size = 0`, `pending_extend = 0` in
its low byte, `bottom`, `top`, `used`), and the hole headers. -/
def AllocAt (ae : AllocEnv) (m : MachineState) (h : LHeap) (live : List Hole) : Prop :=
  GhostOk ae h live ∧
    memNat m (ae.heap + ae.firstSizeOff) = 0 ∧ memNat m (ae.heap + ae.pendingOff) % 256 = 0 ∧
    memNat m (ae.heap + ae.bottomOff) = ae.bottom ∧ memNat m (ae.heap + ae.topOff) = ae.top ∧
    memNat m (ae.heap + ae.usedOff) = h.used ∧
    HolesAt (memNat m) ae.sizeOff ae.nextOff (ae.heap + ae.firstNextOff) h.list.holes

/-- `HolesAt` determines the hole list when no hole sits at address `0`. -/
theorem holesAt_unique {mem : Nat → Nat} {so no : Nat} :
    ∀ {f : Nat} {hs hs' : List Hole}, HolesAt mem so no f hs → HolesAt mem so no f hs' →
      (∀ g ∈ hs, 0 < g.addr) → (∀ g ∈ hs', 0 < g.addr) → hs = hs'
  | _, [], [], _, _, _, _ => rfl
  | _, [], g :: _, h, h', _, hp' => by
    have := hp' g (by simp); simp only [HolesAt] at h h'; omega
  | _, g :: _, [], h, h', hp, _ => by
    have := hp g (by simp); simp only [HolesAt] at h h'; omega
  | _, g :: t, g' :: t', h, h', hp, hp' => by
    obtain ⟨ha, hs, ht⟩ := h
    obtain ⟨ha', hs', ht'⟩ := h'
    have hga : g.addr = g'.addr := by rw [← ha, ← ha']
    have hgs : g.size = g'.size := by rw [← hs, ← hs', hga]
    have hg : g = g' := by cases g; cases g'; simp_all
    subst hg
    rw [holesAt_unique ht ht' (fun x hx => hp x (by simp [hx])) (fun x hx => hp' x (by simp [hx]))]

/-- **Memory determines the ghost allocator.** -/
theorem AllocAt.unique {ae : AllocEnv} {m : MachineState} {h h' : LHeap} {live live' : List Hole}
    (hb : 0 < ae.bottom) (h₁ : AllocAt ae m h live) (h₂ : AllocAt ae m h' live') : h = h' := by
  obtain ⟨⟨hb₁, ht₁, hc₁, -⟩, -, -, -, -, hu₁, hh₁⟩ := h₁
  obtain ⟨⟨hb₂, ht₂, hc₂, -⟩, -, -, -, -, hu₂, hh₂⟩ := h₂
  have hl : h.list.holes = h'.list.holes := holesAt_unique hh₁ hh₂
    (fun g hg => by have := (hc₁.hole g hg).2.2.2.1; omega) (fun g hg => by have := (hc₂.hole g hg).2.2.2.1; omega)
  obtain ⟨⟨hs, b, t⟩, u⟩ := h
  obtain ⟨⟨hs', b', t'⟩, u'⟩ := h'
  simp only at hl hb₁ ht₁ hb₂ ht₂ hu₁ hu₂ ⊢
  subst hl; congr <;> omega

/-! ## The live set -/

/-- The words a call must keep in the heap: those of the blocks in use at entry that it does not own. -/
def Prot (live own : List Hole) (a : Nat) : Prop := ∃ b ∈ live, b ∉ own ∧ b.Mem a

/-- **A call's effect on the blocks in use**: every unowned block survives, and every block not in use at entry ends
at most `τ + D`. -/
def PostRel (live own : List Hole) (τ D : Nat) (live' : List Hole) : Prop :=
  (∀ b ∈ live, b ∉ own → b ∈ live') ∧ ∀ b ∈ live', b ∉ live → b.stop ≤ τ + D

/-- **Two calls compose**: the second, entered at `τ + D₁`, owning only the caller's blocks or blocks new since the
caller's entry. The first call's transients (new, then freed by the second) need no mention. -/
theorem PostRel.trans {live own own₂ live₁ live₂ : List Hole} {τ D₁ D₂ : Nat}
    (h₁ : PostRel live own τ D₁ live₁) (h₂ : PostRel live₁ own₂ (τ + D₁) D₂ live₂)
    (hown : ∀ b ∈ own₂, b ∈ own ∨ b ∉ live) : PostRel live own τ (D₁ + D₂) live₂ := by
  refine ⟨fun b hb hbo => h₂.1 b (h₁.1 b hb hbo) fun hb₂ => ?_, fun b hb hbl => ?_⟩
  · rcases hown b hb₂ with h | h
    · exact hbo h
    · exact h hb
  · by_cases hb₁ : b ∈ live₁
    · have := h₁.2 b hb₁ hbl; omega
    · have := h₂.2 b hb hb₁; omega

/-- On return the top is at most `τ + D`, given the entry's blocks end below `τ`. -/
theorem PostRel.hi_le {ae : AllocEnv} {h h' : LHeap} {live own live' : List Hole} {τ D : Nat}
    (hg : GhostOk ae h live) (hτ : h.list.hi ≤ τ) (hg' : GhostOk ae h' live') (hr : PostRel live own τ D live')
    (hroom : τ + D ≤ ae.top) (hb : ae.bottom ≤ τ) : h'.list.hi ≤ τ + D := by
  refine hg'.2.2.1.hi_le (by rw [hg'.1]; omega) (by rw [hg'.2.1]; omega) fun b hb' => ?_
  by_cases hbl : b ∈ live
  · have := hg.2.2.1.stop_le_hi hbl; omega
  · exact hr.2 b hb' hbl

/-- **One allocation as a call**: `allocate` keeps `GhostOk` with the new block in use, and its effect is a
`PostRel` with `D` the aligned size. -/
theorem ghost_alloc {ae : AllocEnv} {h h' : LHeap} {live own : List Hole} {τ size align p : Nat}
    (hg : GhostOk ae h live) (hτ : h.list.hi ≤ τ) (hal : align ∣ 8) (ha : h.alloc size align = some (p, h')) :
    GhostOk ae h' (⟨p, alignSize size⟩ :: live) ∧
      PostRel live own τ (alignSize size) (⟨p, alignSize size⟩ :: live) := by
  obtain ⟨hb, ht, hc, hu⟩ := hg
  unfold LHeap.alloc at ha
  obtain ⟨⟨p', s, l'⟩, hl, he⟩ := Option.map_eq_some_iff.1 ha
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, hb', ht', -⟩ := hc.alloc_spec hal hl
  have hc' := allocate_canon _ _ _ _ _ _ _ hc (pow_of_dvd_eight hal) hl
  have hhi := hc.alloc_hi hal hl
  refine ⟨⟨by rw [hb', hb], by rw [ht', ht], hc', by simp [hu]; omega⟩, fun b hb _ => List.mem_cons_of_mem _ hb,
    fun b hb' hbl => ?_⟩
  rcases List.mem_cons.1 hb' with rfl | hb'
  · simp only [Hole.stop]; omega
  · exact absurd hb' hbl

theorem alignSize_eq {s : Nat} (h8 : 8 ∣ s) (h16 : minSize ≤ s) : alignSize s = s := by
  unfold alignSize alignUp minSize at *; rw [Nat.max_eq_left h16]; omega

/-- **One free as a call**: freeing an owned block never panics, keeps `GhostOk` without it, and is a `PostRel`
with `D = 0`. -/
theorem ghost_dealloc {ae : AllocEnv} {h : LHeap} {live own : List Hole} {τ : Nat} {b : Hole}
    (hg : GhostOk ae h live) (hb : b ∈ own) (hown : ∀ c ∈ own, c ∈ live) :
    ∃ h', h.dealloc b.addr b.size = some h' ∧ GhostOk ae h' (live.erase b) ∧
      PostRel live own τ 0 (live.erase b) := by
  obtain ⟨hbot, htop, hc, hu⟩ := hg
  have hbl := hown b hb
  have hk := hc.block b hbl
  obtain ⟨l', hd, hc', hb', ht'⟩ := deallocate_canon _ _ b hc hbl
  have ha := alignSize_eq hk.2.2.1 hk.1
  refine ⟨⟨l', h.used - b.size⟩, by unfold LHeap.dealloc; rw [ha, hd]; rfl,
    ⟨by rw [hb', hbot], by rw [ht', htop], hc', ?_⟩, fun c hc₁ hco => ?_, fun c hc₁ hcl => ?_⟩
  · have := ((List.perm_cons_erase hbl).map Hole.size).sum_eq
    simp only [List.map_cons, List.sum_cons] at this
    simp only; omega
  · exact (List.mem_erase_of_ne (fun h => hco (by rw [h]; exact hb))).2 hc₁
  · exact absurd (List.mem_of_mem_erase hc₁) hcl

/-- **A call's heap precondition**: the ghost allocator in memory, the owned blocks in use, the top at most `τ`. -/
def HeapPre (ae : AllocEnv) (live own : List Hole) (τ : Nat) (m : MachineState) : Prop :=
  ∃ h, AllocAt ae m h live ∧ (∀ b ∈ own, b ∈ live) ∧ h.list.hi ≤ τ

/-- **A call's heap postcondition**: some ghost allocator in memory whose blocks in use are a `PostRel` of the
entry's, and `spec` of them (the function's relation to its result, a predicate of the live set). -/
def HeapPost (ae : AllocEnv) (live own : List Hole) (τ D : Nat) (spec : List Hole → Prop) (m' : MachineState) :
    Prop :=
  ∃ h' live', AllocAt ae m' h' live' ∧ PostRel live own τ D live' ∧ spec live'

/-- **On return the top is at most `τ + D`.** -/
theorem HeapPost.hi_le {ae : AllocEnv} {live own : List Hole} {τ D : Nat} {spec : List Hole → Prop}
    {m m' : MachineState} (hpre : HeapPre ae live own τ m) (hpost : HeapPost ae live own τ D spec m')
    (hroom : τ + D ≤ ae.top) (hb : ae.bottom ≤ τ) :
    ∃ h' live', AllocAt ae m' h' live' ∧ PostRel live own τ D live' ∧ spec live' ∧ h'.list.hi ≤ τ + D := by
  obtain ⟨h, hat, -, hτ⟩ := hpre
  obtain ⟨h', live', hat', hr, hs⟩ := hpost
  exact ⟨h', live', hat', hr, hs, hr.hi_le hat.1 hτ hat'.1 hroom hb⟩

/-- **Two calls' heap posts compose**: the first's post gives the second's pre at `τ + D₁`, and the composite is a
post at `D₁ + D₂` with the second's `spec`. -/
theorem HeapPost.trans {ae : AllocEnv} {live own : List Hole} {τ D₁ D₂ : Nat} {spec₁ spec₂ : List Hole → Prop}
    {own₂ : List Hole → List Hole} {m m₁ m₂ : MachineState} (hpre : HeapPre ae live own τ m)
    (h₁ : HeapPost ae live own τ D₁ spec₁ m₁) (hroom : τ + D₁ ≤ ae.top) (hb : ae.bottom ≤ τ)
    (hown₂ : ∀ live₁, PostRel live own τ D₁ live₁ → spec₁ live₁ →
      ∀ b ∈ own₂ live₁, b ∈ live₁ ∧ (b ∈ own ∨ b ∉ live))
    (h₂ : ∀ live₁, HeapPre ae live₁ (own₂ live₁) (τ + D₁) m₁ → PostRel live own τ D₁ live₁ → spec₁ live₁ →
      HeapPost ae live₁ (own₂ live₁) (τ + D₁) D₂ spec₂ m₂) :
    HeapPost ae live own τ (D₁ + D₂) spec₂ m₂ := by
  obtain ⟨h', live₁, hat, hr, hs, hhi⟩ := HeapPost.hi_le hpre h₁ hroom hb
  have ho := hown₂ live₁ hr hs
  obtain ⟨h'', live₂, hat₂, hr₂, hs₂⟩ :=
    h₂ live₁ ⟨h', hat, fun b hb => (ho b hb).1, hhi⟩ hr hs
  exact ⟨h'', live₂, hat₂, hr.trans hr₂ fun b hb => (ho b hb).2, hs₂⟩

/-! ## The memory frame -/

/-- The words a call may write: its own stack below the entry stack pointer `top`, `out`, the allocator's static,
and the heap's words outside the protected blocks. -/
def MayWriteH (stackLimit : Word) (ae : AllocEnv) (live own : List Hole) (top : Word) (out : Word → Prop)
    (a : Word) : Prop :=
  (stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ∨ out a ∨
    (ae.heap ≤ a.toNat ∧ a.toNat < ae.heap + ae.statSize) ∨
    (ae.bottom ≤ a.toNat ∧ a.toNat < ae.top ∧ ¬ Prot live own a.toNat)

/-- **The memory frame**: every word outside the write set is kept. Outside the heap and the allocator's static this
is `Env.Frame`'s; inside the heap only the protected blocks are kept. -/
def FrameH (stackLimit : Word) (ae : AllocEnv) (live own : List Hole) (top : Word) (out : Word → Prop)
    (m m' : MachineState) : Prop :=
  ∀ a, ¬ MayWriteH stackLimit ae live own top out a → m'.getMem a = m.getMem a

/-- **Frames compose**: a callee protecting at least what the caller protects, from a stack top no higher, writing
`out'` within the caller's write set. -/
theorem FrameH.trans {stackLimit : Word} {ae : AllocEnv} {live own live₁ own₁ : List Hole} {top top' : Word}
    {out out' : Word → Prop} {m m₁ m₂ : MachineState} (h₁ : FrameH stackLimit ae live own top out m m₁)
    (h₂ : FrameH stackLimit ae live₁ own₁ top' out' m₁ m₂) (hprot : ∀ a, Prot live own a → Prot live₁ own₁ a)
    (htop : top'.toNat ≤ top.toNat) (hout : ∀ a, out' a → MayWriteH stackLimit ae live own top out a) :
    FrameH stackLimit ae live own top out m m₂ := fun a ha => by
  rw [← h₁ a ha]
  refine h₂ a fun hw => ha ?_
  rcases hw with h | h | h | ⟨hl, hh, hp⟩
  · exact Or.inl ⟨h.1, by omega⟩
  · exact hout a h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨hl, hh, fun hp' => hp (hprot _ hp')⟩))

/-- A word outside the heap and the allocator's static, the stack below `top` and `out` is kept: `Env.Frame`'s
guarantee for the caller's stack, the static data and the input region. -/
theorem FrameH.keeps {stackLimit : Word} {ae : AllocEnv} {live own : List Hole} {top : Word}
    {out : Word → Prop} {m m' : MachineState} (h : FrameH stackLimit ae live own top out m m') {a : Word}
    (hs : ¬ (stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat)) (ho : ¬ out a)
    (hh : a.toNat < ae.bottom ∨ ae.top ≤ a.toNat) (hst : a.toNat < ae.heap ∨ ae.heap + ae.statSize ≤ a.toNat) :
    m'.getMem a = m.getMem a :=
  h a fun hw => by rcases hw with h | h | h | h <;> first | exact hs h | exact ho h | omega

/-! ## Room and abort -/

/-- **Room**: the heap holds the call's peak `P` above `τ`, with a header to spare (today's `Fits`). -/
def Room (ae : AllocEnv) (τ P : Nat) : Prop := τ + P + minSize ≤ ae.top

/-- **The abort**: `a0 = 2`, only where there is no `Room` for the call's peak above `τ`. -/
def HeapStop (ae : AllocEnv) (τ P : Nat) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  r' .x10 = 2 ∧ ¬ Room ae τ P

/-! ## Exact transitions -/

/-- **`counting_sort`'s exact transition**: `starts` (`keysBytes`), the copy (`S` bytes), `starts` dropped; the copy
and the highest top after either allocation. (For an empty input `to_vec` allocates nothing: not this shape.) -/
def countingSortT (l : HoleList) (keysBytes S align : Nat) : Option (HoleList × Hole × Nat) := do
  let (q, t, l₁) ← l.allocate keysBytes align
  let (p, s, l₂) ← l₁.allocate S align
  let l₃ ← l₂.deallocate q t
  pure (l₃, ⟨p, s⟩, max l₁.hi l₂.hi)

/-- **The sort loop is `counting_sort` then the caller's drop**, pass by pass. -/
theorem countingSortT_sortLoop (S stS align k : Nat) (l : HoleList) (x : Hole) :
    sortLoop S stS align (k + 1) l x = (do
      let (l₃, y, pk) ← countingSortT l stS S align
      let l₄ ← l₃.deallocate x.addr x.size
      let (l', x', m) ← sortLoop S stS align k l₄ y
      pure (l', x', max pk m)) := by
  simp only [sortLoop, countingSortT, Option.bind_eq_bind, Option.bind_assoc, Option.pure_def, Option.bind_some]

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.AllocAt.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AllocAt.unique

/-- info: 'Rv64mc.Heap.PostRel.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PostRel.trans

/-- info: 'Rv64mc.Heap.PostRel.hi_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PostRel.hi_le

/-- info: 'Rv64mc.Heap.ghost_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ghost_alloc

/-- info: 'Rv64mc.Heap.ghost_dealloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ghost_dealloc

/-- info: 'Rv64mc.Heap.HeapPost.hi_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeapPost.hi_le

/-- info: 'Rv64mc.Heap.HeapPost.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeapPost.trans

/-- info: 'Rv64mc.Heap.FrameH.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FrameH.trans

/-- info: 'Rv64mc.Heap.FrameH.keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FrameH.keeps

/-- info: 'Rv64mc.Heap.countingSortT_sortLoop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countingSortT_sortLoop


end Rv64mc.Heap
