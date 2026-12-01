/-
  Rv64mcFaithful.ProofF.Alloc.Hyps

  The allocator's contracts that pilot P0 does not prove (deliverable 2), as named `Prop`s: the pilot's theorems take
  them as explicit hypotheses and phase F2 proves them. Each is the exact step of the model (`Heap/Llff.lean`) on the
  ghost allocator `h` that memory names (`AllocAt.unique`), as `heap-framework.md` 5.5 asks: the run returns with the
  model's result in memory, or stops with `ABORT` (`a0 = 2`) exactly where the model fails.

  * `DeallocSpecT`: `HoleList::deallocate` (166 instructions), at the `HoleList` level like `AffSpecT`. There is no
    `__rust_dealloc`: a drop site calls it directly and updates `used` itself, from the aligned size it returns
    (`dealloc_allocAt` is the model step such a site needs).
  * `RustAllocSpecT`: `__rust_alloc` (24): `allocate_first_fit`, `used` raised by the aligned size, `halt(ABORT)` on
    `Err`.
  * `FinishGrowSpecT`: `RawVecInner::finish_grow` (97): the capacity check, then a fresh allocation or the default
    `realloc` (allocate, `memcpy`, `deallocate`, each allocator call with its `used` update inlined).
  * `GrowSpecT`, and its instances `GrowOneSpecT` (every `RawVec<T>::grow_one`: 31 instructions, identical but for
    `T`'s alignment and size) and `DoReserveSpecT` (`do_reserve_and_handle::<Global>`, 38): the new capacity, then
    `finish_grow`, then the header, or `handle_error`, which here is only ever `capacity_overflow` (`finish_grow`
    halts itself where the allocator fails).

  The exact contracts state the memory half of the result (`AllocMem`); the model half (`GhostOk` of the new live
  set, the provenance clause of review R2-1, the drift) follows on the model, and the summaries below prove it.

  ## Main definitions

  * `AllocMem`, `Copied`, `growStep`, `GrowOvf`, `oldBlocks`, `growLive`, `HdrOk`
  * `DeallocSpecT`, `RustAllocSpecT`, `FinishGrowSpecT`, `GrowSpecT`, `GrowOneSpecT`, `DoReserveSpecT`
  * the summaries' shapes: `RustAllocContractTH` (a `ContractTH`), `FinishGrowSummaryT`, `GrowSummaryT` (stated
    before `ContractTH`'s `Pre` could read `own`; `Heap/Calls.lean` restates each as a `ContractTH`)

  ## Main results

  * `HoldsTH.of_forall`: a contract quantified over a ghost gives one whose precondition names it
  * `dealloc_allocAt`: a drop site's free of an owned block, on the model; `deallocPre_of_allocAt`: the
    precondition of `deallocate` at such a free
  * `growStep_post`, `growStep_some`: a grow's model step as a `PostRel`, and its success under `Room`
  * `RustAllocSpecT.contractTH`, `FinishGrowSpecT.summary`, `GrowSpecT.summary`: the exact contracts imply the
    summaries
-/

import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs

namespace Rv64mc.ProofF.Alloc.Hyps

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.AllocateFirstFit (HolesOk)

/-! ## Shared definitions -/

/-- **The ghost allocator's memory half**: `AllocAt` without `GhostOk`, what the machine code establishes. -/
def AllocMem (ae : AllocEnv) (m : MachineState) (h : LHeap) : Prop :=
  memNat m (ae.heap + ae.firstSizeOff) = 0 ∧ memNat m (ae.heap + ae.pendingOff) % 256 = 0 ∧
    memNat m (ae.heap + ae.bottomOff) = ae.bottom ∧ memNat m (ae.heap + ae.topOff) = ae.top ∧
    memNat m (ae.heap + ae.usedOff) = h.used ∧
    HolesAt (memNat m) ae.sizeOff ae.nextOff (ae.heap + ae.firstNextOff) h.list.holes

theorem allocAt_iff {ae : AllocEnv} {m : MachineState} {h : LHeap} {live : List Hole} :
    AllocAt ae m h live ↔ GhostOk ae h live ∧ AllocMem ae m h := Iff.rfl

/-- `n` bytes at `dst` in `m'` are those at `src` in `m`. -/
def Copied (m m' : MachineState) (src dst n : Nat) : Prop :=
  ∀ k, k < n → m'.getByte (BitVec.ofNat 64 (dst + k)) = m.getByte (BitVec.ofNat 64 (src + k))

/-- **A grow's step on the model**: from a buffer of `cap` elements of `sz` bytes at `ptr` to `newCap` elements at
alignment `align`; a fresh allocation where there is no buffer (`cap = 0`), else the default `realloc`. -/
def growStep (h : LHeap) (cap ptr newCap align sz : Nat) : Option (Nat × LHeap) :=
  if cap = 0 then galloc h (sz * newCap) align else grealloc h ptr (sz * cap) align (sz * newCap)

/-- **The capacity overflow** (`layout_array`'s `Err`): the new size, in `Nat`, beyond `isize::MAX - (align - 1)`. -/
def GrowOvf (newCap align sz : Nat) : Prop := 2 ^ 63 - align < sz * newCap

instance (newCap align sz : Nat) : Decidable (GrowOvf newCap align sz) := inferInstanceAs (Decidable (_ < _))

/-- The buffer a grow frees: none where `cap = 0`, else the block `cap * sz` bytes allocated. -/
def oldBlocks (cap ptr sz : Nat) : List Hole := if cap = 0 then [] else [⟨ptr, alignSize (sz * cap)⟩]

/-- The blocks in use after a grow to the block at `p`. -/
def growLive (live : List Hole) (cap ptr sz p newCap : Nat) : List Hole :=
  if cap = 0 then ⟨p, alignSize (sz * newCap)⟩ :: live
  else (⟨p, alignSize (sz * newCap)⟩ :: live).erase ⟨ptr, alignSize (sz * cap)⟩

/-! ## A ghost in the precondition -/

/-- **A contract for every ghost `x` gives one whose precondition names some `x`**, with that `x`'s postcondition,
write set and stop weakened to ones that do not mention it. The windows are available to the weakening. -/
theorem HoldsTH.of_forall {X : Type} {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat}
    {Pre : X → (Reg → Word) → MachineState → Prop}
    {Post Stop : X → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W : X → (Reg → Word) → MachineState → Word → Prop}
    {Pre' : (Reg → Word) → MachineState → Prop}
    {Post' Stop' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W' : (Reg → Word) → MachineState → Word → Prop}
    (h : ∀ x, HoldsTH env p f need (Pre x) (Post x) (W x) (Stop x))
    (hc : ∀ top regs m, WindowsH env top m → Pre' regs m → ∃ x, Pre x regs m ∧
      (∀ r' m', Post x regs m r' m' → Post' regs m r' m') ∧ (∀ a, W x regs m a → W' regs m a) ∧
      (∀ r' m', Stop x regs m r' m' → Stop' regs m r' m')) :
    HoldsTH env p f need Pre' Post' W' Stop' := by
  intro Q ret top rest regs m ⟨⟨he, hs, hst, hP, hal⟩, hw⟩ hstop hk
  obtain ⟨x, hx, hpo, hW, hS⟩ := hc top regs m hw hP
  exact h x Q ret top rest regs m ⟨⟨he, hs, hst, hx, hal⟩, hw⟩
    (fun fr st r' m' hs' ha => hstop fr st r' m' (hS r' m' hs') ha)
    fun r' m' ⟨⟨ha, hf, hs', hq⟩, hc'⟩ => hk r' m' ⟨⟨ha, hf.mono hW, hs', hpo r' m' hq⟩, hc'⟩

/-- **A write set owning more is larger.** -/
theorem HeapW.mono_own {env : EnvH} {live own own' : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {m : MachineState} (ho : ∀ b ∈ own, b ∈ own') {a : Word}
    (h : HeapW env live own Out regs m a) : HeapW env live own' Out regs m a := by
  rcases h with h | h | h | ⟨h₁, h₂, hp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hb, fun h => hbo (ho b h), hm⟩⟩))

/-! ## `HoleList::deallocate` -/

/-- The block `HoleList::deallocate` frees: `a1`, at the size `align_layout` rounds `a3` to. -/
def freed (regs : Reg → Word) : Hole := ⟨(regs .x11).toNat, alignSize (regs .x13).toNat⟩

/-- **`deallocate`'s precondition** over the ghost hole list `l`.

The arguments (`HoleList::deallocate(&mut self, ptr, layout) -> Layout`): `a0` `self` (the `HoleList`: `first.next`
at `self + 8`, `bottom` at `self + 16`, `top` at `self + 24`, the offsets the code reads), `a1` the block, `a2` the
layout's alignment, `a3` its size. The code rounds the size (`align_layout`, whose `unwrap` panics on an invalid
layout, excluded here by `align ∣ 8` and the block inside the heap), writes the block's header, walks the list and
merges.

The hole list is in memory and in `Canon`'s shape as `HolesOk` states it; `bottom` and `top` are the image's heap's,
as `GhostOk` says; the freed block is 8-aligned, inside the heap, and apart from every hole (so the header the code
writes into it disturbs no hole). -/
def DeallocPre (env : EnvH) (l : HoleList) (regs : Reg → Word) (m : MachineState) : Prop :=
  HolesAt (memNat m) 0 8 ((regs .x10).toNat + 8) l.holes ∧
    memNat m ((regs .x10).toNat + 16) = l.bottom ∧ memNat m ((regs .x10).toNat + 24) = l.top ∧
    l.bottom = env.alloc.bottom ∧ l.top = env.alloc.top ∧ HolesOk l.bottom l.top l.holes ∧
    env.alloc.heap ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 32 ≤ env.alloc.heap + env.alloc.statSize ∧
    (regs .x10).toNat % 8 = 0 ∧
    (regs .x11).toNat % 8 = 0 ∧ l.bottom ≤ (regs .x11).toNat ∧ (freed regs).stop ≤ l.top ∧
    (∀ g ∈ l.holes, Disj g (freed regs)) ∧ (regs .x12).toNat ∣ 8

/-- **`deallocate`'s postcondition**: `HoleList.deallocate`'s holes in memory, and the aligned layout returned
(`a0` its alignment, `a1` its size, which the drop sites subtract from `used`). It returns only where the model
succeeds. -/
def DeallocPost (l : HoleList) (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  match l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) with
  | some l' =>
    HolesAt (memNat m') 0 8 ((regs .x10).toNat + 8) l'.holes ∧ r' .x10 = regs .x12 ∧
      (r' .x11).toNat = alignSize (regs .x13).toNat
  | none => False

/-- **`deallocate`'s write set**: its stack, `first.next`, the bytes of the holes before and after, the freed
block's. -/
def DeallocW (env : EnvH) (l : HoleList) (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ∨ a = regs .x10 + 8 ∨
    (∃ g ∈ l.holes, g.Mem a.toNat) ∨ (freed regs).Mem a.toNat ∨
    ∃ l', l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) = some l' ∧ ∃ g ∈ l'.holes, g.Mem a.toNat

/-- **`deallocate`'s stop**: an `assert!` of the walk fails (`panic`, `panic_fmt`, `expect`, each ending in the
panic handler's `halt(ABORT)`), exactly where the model returns `none`. -/
def DeallocStop (l : HoleList) (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  r' .x10 = 2 ∧ l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) = none

/-- **The total contract of `HoleList::deallocate`** as first stated, with `need` bytes of stack (its 80 and its panic
path's). It is false (`DeallocateCex.deallocSpecT_false`): a block at `bottom + 8` makes the code and the model
diverge. Use `DeallocateDefs.DeallocSpecTC`, which excludes that pointer. -/
def DeallocSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l, HoldsTH env p i need (DeallocPre env l) (DeallocPost l) (DeallocW env l) (DeallocStop l)

/-- **A drop site's free, on the model** (`ghost_dealloc_raw`): freeing an owned block at its layout's size `s₀`
never fails, and the hole list it gives, with `used` lowered by the aligned size, is the ghost allocator of the live
set without the block, a `PostRel` at `D = 0`. -/
theorem dealloc_allocAt {ae : AllocEnv} {m' : MachineState} {h : LHeap} {live own : List Hole} {τ s₀ : Nat}
    {b : Hole} (hg : GhostOk ae h live) (hb : b ∈ own) (hown : ∀ c ∈ own, c ∈ live) (hs : alignSize s₀ = b.size) :
    ∃ l', h.list.deallocate b.addr (alignSize s₀) = some l' ∧
      (AllocMem ae m' ⟨l', h.used - alignSize s₀⟩ → AllocAt ae m' ⟨l', h.used - alignSize s₀⟩ (live.erase b)) ∧
      PostRel live own τ 0 (live.erase b) := by
  obtain ⟨h', hd, hg', hr⟩ := ghost_dealloc_raw (τ := τ) hg hb hown hs
  unfold LHeap.dealloc at hd
  obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.1 hd
  exact ⟨l', hl, fun hm => ⟨hg', hm⟩, hr⟩

/-- **`DeallocPre` at a free of a block in use**, on the image's allocator (`self` the static's `HoleList`, at
`ALLOCATOR + 8`): what every drop site and `finish_grow` pass. -/
theorem deallocPre_of_allocAt {env : EnvH} {m : MachineState} {h : LHeap} {live : List Hole} {b : Hole}
    {regs : Reg → Word} (hae : env.alloc = AllocEnv.image) (hat : AllocAt env.alloc m h live) (hb : b ∈ live)
    (hself : (regs .x10).toNat = env.alloc.heap + 8) (hptr : (regs .x11).toNat = b.addr)
    (hs : alignSize (regs .x13).toNat = b.size) (hal : (regs .x12).toNat ∣ 8) : DeallocPre env h.list regs m := by
  obtain ⟨⟨hbot, htop, hc, -⟩, -, -, hmb, hmt, -, hh⟩ := hat
  unfold DeallocPre
  rw [hae] at hself hbot htop hmb hmt hh ⊢
  simp only [AllocEnv.image] at hself hbot htop hmb hmt hh ⊢
  have hf : freed regs = b := by unfold freed; rw [hptr, hs]
  have hk := hc.block b hb
  rw [hf, hself, ← hbot, ← htop]
  refine ⟨hh, by rw [hbot]; exact hmb, by rw [htop]; exact hmt, rfl, rfl,
    ⟨fun g hg => ?_, (List.pairwise_append.1 hc.disj).1⟩, by omega, by omega, by omega,
    ?_, hptr ▸ hk.2.2.2.1, hk.2.2.2.2, fun g hg => hc.hole_live hg hb, hal⟩
  · have := hc.hole g hg
    exact ⟨Nat.mod_eq_zero_of_dvd this.2.1, this.1, Nat.mod_eq_zero_of_dvd this.2.2.1, this.2.2.2⟩
  · rw [hptr]; exact Nat.mod_eq_zero_of_dvd hk.2.1

/-! ## `__rust_alloc` -/

/-- **`__rust_alloc`'s precondition** over the ghost `(h, live)`. The arguments (`__rust_alloc(size, align)`): `a0`
the size, `a1` the alignment. The code calls `allocate_first_fit(sp + 8, &ALLOCATOR.holes, align, size)`, halts
with `ABORT` on `Err`, else adds the aligned size (the result's third word) to `used` and returns the pointer. The
alignment divides 8 and the layout is valid, as `allocate_first_fit`'s `AffPre` asks. -/
def RustAllocPre (env : EnvH) (h : LHeap) (live : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  AllocAt env.alloc m h live ∧ (regs .x11).toNat ∣ 8 ∧ (regs .x10).toNat + (regs .x11).toNat ≤ 2 ^ 63

/-- **`__rust_alloc`'s postcondition**: `galloc`'s pointer in `a0` and its allocator in memory. -/
def RustAllocPost (env : EnvH) (h : LHeap) (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  match galloc h (regs .x10).toNat (regs .x11).toNat with
  | some (p, h') => (r' .x10).toNat = p ∧ AllocMem env.alloc m' h'
  | none => False

/-- **`__rust_alloc`'s stop**: `ABORT` exactly where `galloc` fails. -/
def RustAllocStop (h : LHeap) (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  r' .x10 = 2 ∧ galloc h (regs .x10).toNat (regs .x11).toNat = none

/-- **The total contract of `__rust_alloc`**, writing its stack, the allocator's static and the free heap (every
block of `live` kept). It holds only on the image's allocator (the code loads `ALLOCATOR`'s address), hence the
premise `env.alloc = AllocEnv.image` (review R1-6), as `MainDecodeSpecT` has. -/
def RustAllocSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  env.alloc = AllocEnv.image → ∀ h live, HoldsTH env p i need (RustAllocPre env h live) (RustAllocPost env h)
    (HeapW env live [] fun _ _ _ => False) (RustAllocStop h)

/-- **`__rust_alloc`'s summary** (`ContractTH`): peak and drift the aligned size; the returned block is the new
one in use, and was not in use before (R2-1). -/
def RustAllocContractTH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need
    (fun _ _ _ regs _ => (regs .x11).toNat ∣ 8 ∧ (regs .x10).toNat + (regs .x11).toNat ≤ 2 ^ 63)
    (fun live _ _ regs _ r' _ live' =>
      live' = ⟨(r' .x10).toNat, alignSize (regs .x10).toNat⟩ :: live ∧
        (⟨(r' .x10).toNat, alignSize (regs .x10).toNat⟩ : Hole) ∉ live)
    (fun _ _ _ => False) (fun regs _ => alignSize (regs .x10).toNat) (fun regs _ => alignSize (regs .x10).toNat)

/-- An allocation under `Room` succeeds (`Canon.alloc_ok`). -/
theorem galloc_some {ae : AllocEnv} {h : LHeap} {live : List Hole} {τ size align : Nat} (hg : GhostOk ae h live)
    (hτ : h.list.hi ≤ τ) (hal : align ∣ 8) (hroom : Room ae τ (alignSize size)) :
    ∃ r, galloc h size align = some r := by
  obtain ⟨r, hr⟩ := hg.2.2.1.alloc_ok hal (size := size) (by have := hg.2.1; unfold Room at hroom; omega)
  exact ⟨_, by unfold galloc LHeap.alloc; rw [hr]; rfl⟩

/-- **The exact contract gives the summary.** -/
theorem RustAllocSpecT.contractTH {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : RustAllocSpecT env p i need) (hae : env.alloc = AllocEnv.image) :
    RustAllocContractTH env p i need := by
  intro live own τ
  refine HoldsTH.of_forall (h hae · live) fun _ regs m _ ⟨⟨hal, hsz⟩, g, hat, _, hτ'⟩ => ?_
  refine ⟨g, ⟨hat, hal, hsz⟩, fun r' m' hpo => ?_, fun a ha => HeapW.mono_own (by simp) ha, fun r' m' hs => ?_⟩
  · unfold RustAllocPost at hpo
    rcases ha : galloc g (regs .x10).toNat (regs .x11).toNat with _ | ⟨q, g'⟩
    · simp [ha] at hpo
    · rw [ha] at hpo
      obtain ⟨hq, hm⟩ := hpo
      obtain ⟨hg', hr, hf⟩ := ghost_alloc_fresh (own := own) hat.1 hτ' hal ha
      subst hq
      exact ⟨g', _, ⟨hg', hm⟩, hr, rfl, hf⟩
  · refine ⟨hs.1, fun hroom => ?_⟩
    obtain ⟨r, hr⟩ := galloc_some hat.1 hτ' hal hroom
    rw [hs.2] at hr; cases hr

/-! ## `finish_grow` -/

/-- `finish_grow`'s arguments, beside the ghost allocator: `FinishGrowPre`'s. -/
def FinishGrowArgs (live : List Hole) (regs : Reg → Word) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x14).toNat ∣ 8 ∧ 0 < (regs .x15).toNat ∧ 0 < (regs .x13).toNat ∧ (regs .x11).toNat ≤ (regs .x13).toNat ∧
    ∀ b ∈ oldBlocks (regs .x11).toNat (regs .x12).toNat (regs .x15).toNat, b ∈ live


/-- **`finish_grow`'s precondition** over the ghost `(h, live)`.

The arguments (`RawVecInner::finish_grow(&self, cap, elem_layout)`, its `self` passed as its two words): `a0` the
result's address (24 bytes on the caller's stack: tag at 0, then `Ok`'s pointer and length, or `Err`'s
`TryReserveError`, whose word at 8 is `0` for `CapacityOverflow`), `a1` the old capacity, `a2` the old pointer, `a3`
the new capacity, `a4` the alignment, `a5` the element size. The code computes the new size `a5 * a3`; on overflow
(`GrowOvf`) it returns `Err(CapacityOverflow)` (tag `1`, word at 8 `0`, nothing else written). Else, with `a1 = 0`,
it allocates (inlined `__rust_alloc`); with `a1 ≠ 0`, the default `realloc`: allocate, copy the old `a5 * a1` bytes,
`deallocate` the old block, `used` updated after each. An allocation that fails halts with `ABORT`; a `deallocate`
that fails panics. The result is `Ok` (tag `0`, the pointer, the new size).

The new size is nonzero (every caller asks at least 4 elements of a nonzero size, so the zero-size dangling path is
not stated); the new capacity is not below the old (the copy fits); the old block, where there is one, is in use. -/
def FinishGrowPre (env : EnvH) (h : LHeap) (live : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  AllocAt env.alloc m h live ∧ FinishGrowArgs live regs

/-- `finish_grow`'s model step on its arguments. -/
def fgStep (h : LHeap) (regs : Reg → Word) : Option (Nat × LHeap) :=
  growStep h (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat

/-- **`finish_grow`'s postcondition**: on overflow `Err(CapacityOverflow)` and the allocator as it was; else `Ok`
with `growStep`'s block and allocator, the old bytes copied. It returns only where the model succeeds. -/
def FinishGrowPost (env : EnvH) (h : LHeap) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  if GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat then
    memNat m' (regs .x10).toNat = 1 ∧ memNat m' ((regs .x10).toNat + 8) = 0 ∧ AllocMem env.alloc m' h
  else
    match fgStep h regs with
    | some (q, h') =>
      memNat m' (regs .x10).toNat = 0 ∧ memNat m' ((regs .x10).toNat + 8) = q ∧
        memNat m' ((regs .x10).toNat + 16) = (regs .x15).toNat * (regs .x13).toNat ∧ AllocMem env.alloc m' h' ∧
        Copied m m' (regs .x12).toNat q ((regs .x15).toNat * (regs .x11).toNat)
    | none => False

/-- **`finish_grow`'s write set**: its stack, its result, the allocator's static, the free heap and the old block. -/
def FinishGrowW (env : EnvH) (live : List Hole) (regs : Reg → Word) (m : MachineState) : Word → Prop :=
  HeapW env live (oldBlocks (regs .x11).toNat (regs .x12).toNat (regs .x15).toNat)
    (fun regs _ a => a = regs .x10 ∨ a = regs .x10 + 8 ∨ a = regs .x10 + 16) regs m

/-- **`finish_grow`'s stop**: `ABORT` exactly where the model step fails, past the overflow check. -/
def FinishGrowStop (h : LHeap) (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  r' .x10 = 2 ∧ ¬ GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat ∧ fgStep h regs = none

/-- **The total contract of `finish_grow`**, on the image's allocator (review R1-6). -/
def FinishGrowSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  env.alloc = AllocEnv.image → ∀ h live, HoldsTH env p i need (FinishGrowPre env h live) (FinishGrowPost env h)
    (FinishGrowW env live) (FinishGrowStop h)

/-! ## `grow_one` and `do_reserve_and_handle` -/

/-- The header's capacity, at `a0` (`RawVecInner`: `cap` at 0, `ptr` at 8, the offsets the code uses). -/
def hdrCap (regs : Reg → Word) (m : MachineState) : Nat := memNat m (regs .x10).toNat

/-- The header's pointer. -/
def hdrPtr (regs : Reg → Word) (m : MachineState) : Nat := memNat m ((regs .x10).toNat + 8)

/-- **Where a vector's header may lie**: 8-aligned, on the caller's stack (at or above `sp`) or inside a block in
use other than the buffer the grow frees. `Bytecode::new` grows a header on its stack (`RawVec<FoldRound>`) and one
inside a `FoldRound` in its buffer (`RawVec<u16>`). -/
def HdrOk (live old : List Hole) (sp : Word) (a : Nat) : Prop :=
  a % 8 = 0 ∧ ((sp.toNat ≤ a ∧ a + 16 ≤ 0xc0000000) ∨ ∃ b ∈ live, b ∉ old ∧ b.addr ≤ a ∧ a + 16 ≤ b.stop)

/-- **A grow's arguments**, for elements of `sz` bytes at alignment `al`: the header where `HdrOk` says, and its
buffer, where it has one, in use. -/
def GrowArgs (al sz : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  al ∣ 8 ∧ 0 < sz ∧ HdrOk live (oldBlocks (hdrCap regs m) (hdrPtr regs m) sz) (regs .x2) (regs .x10).toNat ∧
    ∀ b ∈ oldBlocks (hdrCap regs m) (hdrPtr regs m) sz, b ∈ live

/-- **A grow's postcondition** to `nc` elements: no overflow, and `growStep`'s block in the header with the new
capacity, its allocator in memory, the old bytes copied. It returns only where the model succeeds. -/
def GrowPost (env : EnvH) (al sz nc : Nat) (h : LHeap) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ¬ GrowOvf nc al sz ∧
    match growStep h (hdrCap regs m) (hdrPtr regs m) nc al sz with
    | some (q, h') =>
      memNat m' (regs .x10).toNat = nc ∧ memNat m' ((regs .x10).toNat + 8) = q ∧ AllocMem env.alloc m' h' ∧
        Copied m m' (hdrPtr regs m) q (sz * hdrCap regs m)
    | none => False

/-- **A grow's write set**: its stack, the header, the allocator's static, the free heap and the old buffer. -/
def GrowW (env : EnvH) (sz : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) : Word → Prop :=
  HeapW env live (oldBlocks (hdrCap regs m) (hdrPtr regs m) sz) (fun regs _ a => a = regs .x10 ∨ a = regs .x10 + 8)
    regs m

/-- **A grow's stop**: `ABORT` from `capacity_overflow` (through `handle_error`) on overflow, or from the allocator
where the model step fails: the disjunction `heap-framework.md` 4.4 asks. -/
def GrowStop (al sz nc : Nat) (h : LHeap) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  r' .x10 = 2 ∧ (GrowOvf nc al sz ∨ growStep h (hdrCap regs m) (hdrPtr regs m) nc al sz = none)

/-- **The total contract of a grow** of the header at `a0`, for alignment `al`, element size `sz regs` and new
capacity `nc regs m`, both computed in `Nat`, on the image's allocator (review R1-6: `finish_grow` loads
`ALLOCATOR`'s address). -/
def GrowSpecT (env : EnvH) (al : Nat) (sz : (Reg → Word) → Nat) (nc : (Reg → Word) → MachineState → Nat)
    (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  env.alloc = AllocEnv.image → ∀ h live,
    HoldsTH env p i need (fun regs m => AllocAt env.alloc m h live ∧ GrowArgs al (sz regs) live regs m)
    (fun regs m => GrowPost env al (sz regs) (nc regs m) h regs m)
    (fun regs m => GrowW env (sz regs) live regs m) (fun regs m => GrowStop al (sz regs) (nc regs m) h regs m)

/-- **`RawVec<T>::grow_one`**, `T` of `sz` bytes at alignment `al`. The image has eight templates, each named in the
ELF by every `T` the linker folded into it (`nm -C out/genF.elf`), with `(al, sz)` the constants the code loads:
`u16` (2, 2); `K`, `usize`, `u64` (8, 8); `E` (8, 16); `Vec<Form>` (8, 24); `FoldRound`, `(K, Vec<u16>)` (8, 32);
`(Vec<usize>, E)` (8, 40); `ColumnClaim`, `(Vec<E>, Vec<E>)` (8, 48); `GluedClaim`, `(StackWeight, E)` (8, 80). All
have `2 ≤ sz ≤ 1024`, so `MIN_NON_ZERO_CAP` is 4. The argument: `a0` the header. The code (with `grow_amortized`
inlined): the new capacity `max (2 cap) 4`, then `finish_grow(sp, cap, ptr, new, al, sz)`; on `Ok` it stores the
new capacity and pointer, on `Err` it calls `handle_error`, which on `CapacityOverflow` (the only `Err` `finish_grow`
returns here) calls `capacity_overflow`, a `panic` ending in `halt(ABORT)`. -/
def GrowOneSpecT (env : EnvH) (al sz : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  GrowSpecT env al (fun _ => sz) (fun regs m => max (2 * hdrCap regs m) 4) p i need

/-- **`do_reserve_and_handle::<Global>`** (`reserve(len, additional)`'s slow path, alignment 8). The arguments:
`a0` the header, `a1` `len`, `a2` `additional`, `a3` the element size (every call site passes a constant, 16 in
`Bytecode::new`). The code: `len + additional`, `capacity_overflow` where it wraps; the new capacity
`max (max (2 cap) (len + additional)) 4` (the minimum constant-folded to 4); then as `grow_one`. With the new
capacity in `Nat` the wrap is an overflow (`GrowOvf`), so the stop is `GrowStop`'s. -/
def DoReserveSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  GrowSpecT env 8 (fun regs => (regs .x13).toNat)
    (fun regs m => max (max (2 * hdrCap regs m) ((regs .x11).toNat + (regs .x12).toNat)) 4) p i need

/-! ## A grow's summary -/

/-- **A grow's model step as a call**: it keeps `GhostOk` with the new block in use (in place of the old one), is
a `PostRel` at the new block's aligned size, and the new block was not in use (R2-1). -/
theorem growStep_post {ae : AllocEnv} {h h' : LHeap} {live own : List Hole} {τ cap ptr newCap al sz q : Nat}
    (hg : GhostOk ae h live) (hτ : h.list.hi ≤ τ) (hal : al ∣ 8) (hown : ∀ b ∈ own, b ∈ live)
    (hold : ∀ b ∈ oldBlocks cap ptr sz, b ∈ own) (hs : growStep h cap ptr newCap al sz = some (q, h')) :
    GhostOk ae h' (growLive live cap ptr sz q newCap) ∧
      PostRel live own τ (alignSize (sz * newCap)) (growLive live cap ptr sz q newCap) ∧
      (⟨q, alignSize (sz * newCap)⟩ : Hole) ∉ live := by
  unfold growStep at hs
  unfold growLive
  by_cases hc : cap = 0
  · simp only [hc, ↓reduceIte] at hs ⊢
    exact ghost_alloc_fresh hg hτ hal hs
  · simp only [hc, ↓reduceIte] at hs ⊢
    exact ghost_realloc (b := ⟨ptr, alignSize (sz * cap)⟩) hg hτ hal (hold _ (by simp [oldBlocks, hc])) hown rfl hs

/-- **A grow under `Room` succeeds**: the allocation by `Canon.alloc_ok`, the free of the owned old block by
`ghost_dealloc_raw`. -/
theorem growStep_some {ae : AllocEnv} {h : LHeap} {live own : List Hole} {τ cap ptr newCap al sz : Nat}
    (hg : GhostOk ae h live) (hτ : h.list.hi ≤ τ) (hal : al ∣ 8) (hown : ∀ b ∈ own, b ∈ live)
    (hold : ∀ b ∈ oldBlocks cap ptr sz, b ∈ own) (hroom : Room ae τ (alignSize (sz * newCap))) :
    ∃ r, growStep h cap ptr newCap al sz = some r := by
  obtain ⟨⟨q, h₁⟩, ha⟩ := galloc_some hg hτ hal hroom
  unfold growStep
  by_cases hc : cap = 0
  · simp only [hc, ↓reduceIte]; exact ⟨_, ha⟩
  · simp only [hc, ↓reduceIte]
    have hb : (⟨ptr, alignSize (sz * cap)⟩ : Hole) ∈ own := hold _ (by simp [oldBlocks, hc])
    obtain ⟨hg₁, -⟩ := ghost_alloc (own := own) hg hτ hal ha
    obtain ⟨h₂, hd, -⟩ := ghost_dealloc_raw (τ := τ) (b := ⟨ptr, alignSize (sz * cap)⟩)
      (own := [⟨ptr, alignSize (sz * cap)⟩]) hg₁ (by simp)
      (fun c hc' => by rw [List.mem_singleton.1 hc']; exact List.mem_cons_of_mem _ (hown _ hb)) rfl
    refine ⟨(q, h₂), ?_⟩
    unfold grealloc gdealloc
    simp only [ha, hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- **A grow's summary**: from the ghost allocator in memory, the old buffer owned and the top at most `τ`, the grow
returns with some allocator in memory whose live set is the old one with the new buffer for the old, a `PostRel` at
the new buffer's aligned size, the header naming the new buffer and capacity, the old bytes copied; or it stops with
`HeapStop` at peak `alignSize (sz * nc)`. `Heap/Calls.lean`'s `GrowSummaryT.contractTH` restates it as a
`ContractTH`. -/
def GrowSummaryT (env : EnvH) (al : Nat) (sz : (Reg → Word) → Nat) (nc : (Reg → Word) → MachineState → Nat)
    (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live own τ, HoldsTH env p i need
    (fun regs m => GrowArgs al (sz regs) live regs m ∧ HeapPre env.alloc live own τ m ∧
      ∀ b ∈ oldBlocks (hdrCap regs m) (hdrPtr regs m) (sz regs), b ∈ own)
    (fun regs m _ m' =>
      HeapPost env.alloc live own τ (alignSize (sz regs * nc regs m))
        (fun live' => live' = growLive live (hdrCap regs m) (hdrPtr regs m) (sz regs)
            (memNat m' ((regs .x10).toNat + 8)) (nc regs m) ∧
          (⟨memNat m' ((regs .x10).toNat + 8), alignSize (sz regs * nc regs m)⟩ : Hole) ∉ live) m' ∧
      memNat m' (regs .x10).toNat = nc regs m ∧
      Copied m m' (hdrPtr regs m) (memNat m' ((regs .x10).toNat + 8)) (sz regs * hdrCap regs m))
    (HeapW env live own fun regs _ a => a = regs .x10 ∨ a = regs .x10 + 8)
    (fun regs m r' m' => HeapStop env.alloc τ (alignSize (sz regs * nc regs m)) regs m r' m')

/-- An overflowing size leaves no `Room` in a heap below `2^63 - 8`. -/
theorem not_room_of_ovf {ae : AllocEnv} {τ nc al sz : Nat} (htop : ae.top ≤ 0x78000000) (hal : al ∣ 8)
    (ho : GrowOvf nc al sz) : ¬ Room ae τ (alignSize (sz * nc)) := by
  have := Nat.le_of_dvd (by omega) hal
  have : sz * nc ≤ alignSize (sz * nc) := by
    unfold alignSize alignUp; have := le_max_left (sz * nc) minSize; omega
  unfold Room; unfold GrowOvf at ho; omega

/-- **The exact contract of a grow gives its summary.** -/
theorem GrowSpecT.summary {env : EnvH} {al : Nat} {sz : (Reg → Word) → Nat}
    {nc : (Reg → Word) → MachineState → Nat} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : GrowSpecT env al sz nc p i need) (hae : env.alloc = AllocEnv.image) :
    GrowSummaryT env al sz nc p i need := by
  intro live own τ
  refine HoldsTH.of_forall (h hae · live) fun top regs m hw ⟨hargs, ⟨g, hat, hown, hτ⟩, hold⟩ => ?_
  refine ⟨g, ⟨hat, hargs⟩, fun r' m' hpo => ?_, fun a ha => HeapW.mono_own hold ha, fun r' m' hs => ?_⟩
  · obtain ⟨-, hpo⟩ := hpo
    rcases hgs : growStep g (hdrCap regs m) (hdrPtr regs m) (nc regs m) al (sz regs) with _ | ⟨q, g'⟩
    · simp [hgs] at hpo
    · rw [hgs] at hpo
      obtain ⟨hcap, hq, hm, hcp⟩ := hpo
      obtain ⟨hg', hr, hf⟩ := growStep_post hat.1 hτ hargs.1 hown hold hgs
      rw [hq]
      exact ⟨⟨g', _, ⟨hg', hm⟩, hr, rfl, hf⟩, hcap, hcp⟩
  · refine ⟨hs.1, fun hroom => ?_⟩
    rcases hs.2 with ho | hn
    · exact not_room_of_ovf hw.heapEnd_le hargs.1 ho hroom
    · obtain ⟨r, hr⟩ := growStep_some hat.1 hτ hargs.1 hown hold hroom
      rw [hn] at hr; cases hr

/-! ## `finish_grow`'s summary -/

/-- **`finish_grow`'s summary**: from the ghost allocator in memory, the old block owned and the top at most `τ`,
on overflow `Err(CapacityOverflow)` with the blocks in use unchanged, else `Ok` with the new block for the old one
as `growStep_post` says and the old bytes copied; or `HeapStop` at peak `alignSize (a5 * a3)`. -/
def FinishGrowSummaryT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live own τ, HoldsTH env p i need
    (fun regs m => FinishGrowArgs live regs ∧ HeapPre env.alloc live own τ m ∧
      ∀ b ∈ oldBlocks (regs .x11).toNat (regs .x12).toNat (regs .x15).toNat, b ∈ own)
    (fun regs m _ m' =>
      if GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat then
        memNat m' (regs .x10).toNat = 1 ∧ memNat m' ((regs .x10).toNat + 8) = 0 ∧
          HeapPost env.alloc live own τ 0 (fun live' => live' = live) m'
      else
        memNat m' (regs .x10).toNat = 0 ∧
          memNat m' ((regs .x10).toNat + 16) = (regs .x15).toNat * (regs .x13).toNat ∧
          HeapPost env.alloc live own τ (alignSize ((regs .x15).toNat * (regs .x13).toNat))
            (fun live' => live' = growLive live (regs .x11).toNat (regs .x12).toNat (regs .x15).toNat
                (memNat m' ((regs .x10).toNat + 8)) (regs .x13).toNat ∧
              (⟨memNat m' ((regs .x10).toNat + 8), alignSize ((regs .x15).toNat * (regs .x13).toNat)⟩ : Hole) ∉
                live) m' ∧
          Copied m m' (regs .x12).toNat (memNat m' ((regs .x10).toNat + 8)) ((regs .x15).toNat * (regs .x11).toNat))
    (HeapW env live own fun regs _ a => a = regs .x10 ∨ a = regs .x10 + 8 ∨ a = regs .x10 + 16)
    (fun regs m r' m' => HeapStop env.alloc τ (alignSize ((regs .x15).toNat * (regs .x13).toNat)) regs m r' m')

/-- **The exact contract of `finish_grow` gives its summary.** -/
theorem FinishGrowSpecT.summary {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : FinishGrowSpecT env p i need) (hae : env.alloc = AllocEnv.image) :
    FinishGrowSummaryT env p i need := by
  intro live own τ
  refine HoldsTH.of_forall (h hae · live) fun _ regs m _ ⟨hargs, ⟨g, hat, hown, hτ⟩, hold⟩ => ?_
  have hal := hargs.2.2.2.1
  refine ⟨g, ⟨hat, hargs⟩, fun r' m' hpo => ?_, fun a ha => HeapW.mono_own hold ha, fun r' m' hs => ?_⟩
  · unfold FinishGrowPost at hpo
    split_ifs at hpo ⊢ with ho
    · exact ⟨hpo.1, hpo.2.1, g, live, ⟨hat.1, hpo.2.2⟩, PostRel.refl live own τ 0, rfl⟩
    · unfold fgStep at hpo
      rcases hgs : growStep g (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat (regs .x14).toNat
          (regs .x15).toNat with _ | ⟨q, g'⟩
      · simp [hgs] at hpo
      · rw [hgs] at hpo
        obtain ⟨ht, hq, hn, hm, hcp⟩ := hpo
        obtain ⟨hg', hr, hf⟩ := growStep_post hat.1 hτ hal hown hold hgs
        rw [hq]
        exact ⟨ht, hn, ⟨g', _, ⟨hg', hm⟩, hr, rfl, hf⟩, hcp⟩
  · refine ⟨hs.1, fun hroom => ?_⟩
    obtain ⟨r, hr⟩ := growStep_some hat.1 hτ hal hown hold hroom
    have hn : fgStep g regs = none := hs.2.2
    unfold fgStep at hn
    rw [hn] at hr; cases hr

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.HoldsTH.of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HoldsTH.of_forall

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.dealloc_allocAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dealloc_allocAt

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.deallocPre_of_allocAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms deallocPre_of_allocAt

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT.contractTH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RustAllocSpecT.contractTH

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.growStep_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms growStep_post

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.growStep_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms growStep_some

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.GrowSpecT.summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GrowSpecT.summary

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.FinishGrowSpecT.summary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FinishGrowSpecT.summary

end Rv64mc.ProofF.Alloc.Hyps
