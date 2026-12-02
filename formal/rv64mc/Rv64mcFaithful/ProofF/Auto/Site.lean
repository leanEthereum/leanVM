/-
  Rv64mcFaithful.ProofF.Auto.Site

  **Allocator call sites in a few lines** (batch A0). The allocator's exact contracts (`Alloc/Hyps.lean`) state their
  posts as a `match` on the model's step over the callee's register file, and their write sets over the callee's
  ghost, so that every call site redoes the same reading: the `match` split on the model's result, `GhostOk` of the
  new allocator, freshness, the block inside the heap, the top's bound, the write set put into the caller's
  (`ord_run`'s `rust_post`, `iv_pre`'s `ra_post2`, `drop_run`'s `dealloc_site` and `deallocPreC_of_allocAt` with a
  register file written out by hand). This module does that reading once per callee:

  * **Site contracts** (`RustAllocSpecT.site`, `AffSpecT.site`, `DeallocSpecTC.site`, `GrowSpecT.site`): each
    callee's contract restated, by `HoldsTH.of_forall_frame`, as a `HoldsTH` whose precondition is the caller's
    allocator in memory, sealed (`AllocAtS`), and the arguments as numbers; whose postcondition is the model's step
    already read (`AllocNew`, `AffNew` or `AffErr`, `AllocAtS` after the caller's `used -= size`, `GrowNew`); whose
    write set is `StepW` (the call's stack, the allocator's static, the heap outside the blocks in use; for the inlined
    allocation also the result's slot; for a grow the contract's own); and whose stop is the model's `none`. A caller
    passes the site contract to the executor (`rv_symTH … using [hra.site hae hτ]`): the run continues with the post
    as one hypothesis, and the next allocator call's precondition is closed from it.
  * **`AllocAtS`**: `AllocAt` as a structure, which the executor does not unfold. It closes a precondition from the
    hypothesis of the same memory, or carries it through stores outside the static and the heap (`AllocAtS.keep`,
    the executor's `transportGoal`, given `allocFacts` destructured in the context). Where the code stores to the
    stack between the return and its `used` store, the post's memory is not the executor's: `AllocAtS.under` and
    `AllocNew.under` put the stack store under the `used` store.
  * **The bundles**: `AllocNew` (a successful allocation: the model's equation, `AllocAt` with the block in use,
    fresh, inside the heap, aligned, the top's bound; its `PostRel`, `HeapPost`, and a store into the block kept by
    the allocator and inside the caller's write set: `keepA`, `stepW`), `AffNew`/`AffErr` (the inlined allocation's
    two branches, chosen by the code's test of the slot: `AffNew.of_ne`, `AffErr.of_eq`), `GrowNew` (a grow's new
    buffer for the old), `free_postRel` (the live set after a free).
  * **`AllocAt` through stores and frames** (`allocAt_setMem`, …, `allocAt_frame`, from `KeepA`: a word outside the
    static and every hole).

  ## Main definitions

  * `KeepA`, `AllocAtS`, `AllocNew`, `AffNew`, `AffErr`, `GrowNew`

  ## Main results

  * `keepA_out`, `keepA_live`, `allocAt_setMem`, `allocAt_setByte`, `allocAt_setHalfword`, `allocAt_setWord32`,
    `allocAt_frame`
  * `allocNew_of`, `AllocNew.postRel`, `AllocNew.heapPost`, `AllocNew.inHeap`, `AllocNew.keepA`, `AllocNew.stepW`
  * `AffNew.of_ne`, `AffErr.of_eq`
  * `AllocAtS.keep`, `AllocAtS.under`, `AllocNew.under`, `allocFacts`, `galloc_hi`, `free_postRel`, `free_hi`,
    `growStep_hi`, `deallocW_stepW`
  * `RustAllocSpecT.site`, `AffSpecT.site`, `DeallocSpecTC.site`, `GrowSpecT.site`
-/

import Rv64mcFaithful.ProofF.Heap.Calls
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Auto

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate (DeallocPreC DeallocSpecTC deallocPreC_of_allocAt)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW)

/-! ## `AllocAt` through stores -/

/-- **A word whose store keeps the allocator**: outside the allocator's static and every hole of `g`. -/
def KeepA (env : EnvH) (g : LHeap) (a : Word) : Prop :=
  ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧ ∀ h ∈ g.list.holes, ¬ h.Mem a.toNat

/-- A word outside the allocator's static and outside the heap (the stack, the input) keeps the allocator. -/
theorem keepA_out {env : EnvH} {g : LHeap} {lv : List Hole} {a : Word} (hg : GhostOk env.alloc g lv)
    (h : (a.toNat < env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat) ∧
      (a.toNat < env.alloc.bottom ∨ env.alloc.top ≤ a.toNat)) : KeepA env g a :=
  ⟨by omega, fun _ hh hm => by have := hole_free hg hh hm; omega⟩

/-- A word inside a block in use, outside the allocator's static, keeps the allocator. -/
theorem keepA_live {env : EnvH} {g : LHeap} {lv : List Hole} {a : Word} {b : Hole} (hg : GhostOk env.alloc g lv)
    (hs : a.toNat < env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat) (hb : b ∈ lv)
    (hm : b.Mem a.toNat) : KeepA env g a :=
  ⟨by omega, fun _ hh hm' => (hole_free hg hh hm').2.2 b hb hm⟩

theorem allocAt_frame {env : EnvH} {W : Word → Prop} {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt env.alloc M g lv) (hf : FrameW W M M') (hW : ∀ a, W a → KeepA env g a) :
    AllocAt env.alloc M' g lv :=
  allocAt_keep' hA hf fun a ha => hW a ha

theorem allocAt_setMem {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} {a v : Word}
    (hA : AllocAt env.alloc M g lv) (hk : KeepA env g a) : AllocAt env.alloc (M.setMem a v) g lv :=
  allocAt_frame hA ((FrameW.refl (· = a) M).setMem rfl) fun _ h => h ▸ hk

theorem allocAt_setByte {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} {a : Word} {c : BitVec 8}
    (hA : AllocAt env.alloc M g lv) (hk : KeepA env g (alignToDword a)) : AllocAt env.alloc (M.setByte a c) g lv :=
  allocAt_frame hA ((FrameW.refl (· = alignToDword a) M).setByte rfl) fun _ h => h ▸ hk

theorem allocAt_setHalfword {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} {a : Word}
    {c : BitVec 16} (hA : AllocAt env.alloc M g lv) (hk : KeepA env g (alignToDword a)) :
    AllocAt env.alloc (M.setHalfword a c) g lv :=
  allocAt_frame hA ((FrameW.refl (· = alignToDword a) M).setHalfword rfl) fun _ h => h ▸ hk

theorem allocAt_setWord32 {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} {a : Word}
    {c : BitVec 32} (hA : AllocAt env.alloc M g lv) (hk : KeepA env g (alignToDword a)) :
    AllocAt env.alloc (M.setWord32 a c) g lv :=
  allocAt_frame hA ((FrameW.refl (· = alignToDword a) M).setWord32 rfl) fun _ h => h ▸ hk

/-- **The allocator in memory, sealed**: `AllocAt` as a structure, which the executor does not unfold, so that a site
contract's precondition is one goal, closed by the hypothesis or carried through the stores since it
(`AllocAtS.keep`, which `rv_symT`'s `transportGoal` uses). -/
structure AllocAtS (env : EnvH) (m : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  intro ::
  get : AllocAt env.alloc m g lv

/-- **The sealed allocator carried to a later memory** that keeps the allocator's static and the heap. -/
theorem AllocAtS.keep {env : EnvH} {M M' : MachineState} {g : LHeap} {lv : List Hole} (h : AllocAtS env M g lv)
    (h1 : ∀ b : Word, env.alloc.heap ≤ b.toNat → b.toNat < env.alloc.heap + env.alloc.statSize →
      M'.getMem b = M.getMem b)
    (h2 : ∀ b : Word, env.alloc.bottom ≤ b.toNat → b.toNat < env.alloc.top → M'.getMem b = M.getMem b) :
    AllocAtS env M' g lv :=
  ⟨allocAt_keep (W := fun a => ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top)) h.get
    (fun a ha => by
      by_cases hs : env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize
      · exact h1 a hs.1 hs.2
      · have hh : env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top := by
          by_contra hh; exact ha ⟨hs, hh⟩
        exact h2 a hh.1 hh.2)
    fun _ ha => ha⟩

/-- **A store before the caller's `used` store, put under it**: a site contract's post names the memory with the
`used` store first after the call; where the code stores to the stack (outside the static and the heap) between
the return and the `used` store, this gives the executor's memory. -/
theorem AllocAtS.under {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} {A v s w : Word}
    (h : AllocAtS env (M.setMem A v) g lv)
    (h1 : s.toNat < env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ s.toNat)
    (h2 : s.toNat < env.alloc.bottom ∨ env.alloc.top ≤ s.toNat) :
    AllocAtS env ((M.setMem s w).setMem A v) g lv := by
  refine h.keep (fun b hb1 hb2 => ?_) (fun b hb1 hb2 => ?_) <;>
  · by_cases e : b = A
    · subst e; rw [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne e, MachineState.getMem_setMem_ne e,
        MachineState.getMem_setMem_ne (by rintro rfl; omega)]

/-- **The allocator's static and heap as numbers**, for the executor's `omega` when it carries `AllocAtS` through the
stores since it (`AllocAtS.keep`): its `omega` reads the context's facts, and these are fields of `EnvH` and
`WindowsH`, not hypotheses. -/
theorem allocFacts (env : EnvH) {sp : Word} {M : MachineState} (hw : WindowsH env sp M) :
    env.alloc.heap + env.alloc.statSize ≤ env.stackLimit.toNat ∧
      (env.alloc.heap + env.alloc.statSize ≤ env.alloc.bottom ∨ env.alloc.top ≤ env.alloc.heap) ∧
      env.alloc.top ≤ env.stackLimit.toNat ∧ sp.toNat ≤ 0xc0000000 :=
  ⟨env.stat_le_stack, env.alloc_ok.2.2.1, by have := env.layout; omega, hw.top_le⟩

/-! ## A successful allocation -/

/-- **An allocation of `s` bytes at alignment `al` that returned `q`**, from the allocator `g` with `lv` in use and
its top at most `τ`: the model's step, the new allocator `g'` in memory with the block in use, the block fresh,
inside the heap and 8-aligned, the new top at most `τ` plus the block's size. -/
structure AllocNew (env : EnvH) (g : LHeap) (lv : List Hole) (τ s al q : Nat) (g' : LHeap) (m : MachineState) :
    Prop where
  eq : galloc g s al = some (q, g')
  mem : AllocAt env.alloc m g' (⟨q, alignSize s⟩ :: lv)
  fresh : (⟨q, alignSize s⟩ : Hole) ∉ lv
  lo : env.alloc.bottom ≤ q
  hi : q + alignSize s ≤ env.alloc.top
  al8 : q % 8 = 0
  top : g'.list.hi ≤ τ + alignSize s

/-- **An allocation's new top**: at most `τ` plus the block's aligned size. -/
theorem galloc_hi {ae : AllocEnv} {g g' : LHeap} {lv : List Hole} {τ s al q : Nat} (hA : GhostOk ae g lv)
    (hτ : g.list.hi ≤ τ) (hal : al ∣ 8) (hg : galloc g s al = some (q, g')) : g'.list.hi ≤ τ + alignSize s := by
  unfold galloc LHeap.alloc at hg
  obtain ⟨⟨q', t, l'⟩, hl, he⟩ := Option.map_eq_some_iff.1 hg
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hhi := hA.2.2.1.alloc_hi hal hl
  obtain ⟨rfl, -⟩ := hA.2.2.1.alloc_spec hal hl
  simp only; omega

/-- **`AllocNew` from the model's step and the memory half**, what every allocator's post gives. -/
theorem allocNew_of {env : EnvH} {g g' : LHeap} {lv : List Hole} {τ s al q : Nat} {m : MachineState}
    (hA : GhostOk env.alloc g lv) (hτ : g.list.hi ≤ τ) (hal : al ∣ 8) (hg : galloc g s al = some (q, g'))
    (hm : AllocMem env.alloc m g') : AllocNew env g lv τ s al q g' m := by
  obtain ⟨hg', -, hf⟩ := ghost_alloc_fresh (own := []) (τ := τ) hA hτ hal hg
  have hb := hg'.2.2.1.block _ (List.mem_cons_self ..)
  rw [hg'.1, hg'.2.1] at hb
  exact ⟨hg, ⟨hg', hm⟩, hf, hb.2.2.2.1, hb.2.2.2.2, Nat.mod_eq_zero_of_dvd hb.2.1, galloc_hi hA hτ hal hg⟩

namespace AllocNew

variable {env : EnvH} {g g' : LHeap} {lv : List Hole} {τ s al q : Nat} {m : MachineState}

/-- The live set after the allocation, a `PostRel` at the block's size for any `own`. -/
theorem postRel (h : AllocNew env g lv τ s al q g' m) (own : List Hole) :
    PostRel lv own τ (alignSize s) (⟨q, alignSize s⟩ :: lv) := by
  refine ⟨fun b hb _ => List.mem_cons_of_mem _ hb, fun b hb hbl => ?_⟩
  rcases List.mem_cons.1 hb with rfl | hb
  · have := h.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    have := h.top
    omega
  · exact absurd hb hbl

/-- **The allocation as a call's heap post**, with `spec` of the new live set. -/
theorem heapPost (h : AllocNew env g lv τ s al q g' m) (own : List Hole) {spec : List Hole → Prop}
    (hs : spec (⟨q, alignSize s⟩ :: lv)) : HeapPost env.alloc lv own τ (alignSize s) spec m :=
  ⟨g', _, h.mem, h.postRel own, hs⟩

/-- The block inside the heap, as `InHeap`-style bounds on its first `n ≤ alignSize s` bytes. -/
theorem inHeap (h : AllocNew env g lv τ s al q g' m) {n : Nat} (hn : n ≤ alignSize s) :
    env.alloc.bottom ≤ q ∧ q + n ≤ env.alloc.top ∧ q % 8 = 0 :=
  ⟨h.lo, by have := h.hi; omega, h.al8⟩

/-- The allocator kept by a later frame missing the static and the holes. -/
theorem keep {W : Word → Prop} {m' : MachineState} (h : AllocNew env g lv τ s al q g' m) (hf : FrameW W m m')
    (hW : ∀ a, W a → KeepA env g' a) : AllocNew env g lv τ s al q g' m' :=
  { h with mem := allocAt_frame h.mem hf hW }

/-- **A word of the new block keeps the new allocator** (a store into it, as a `memset` or a fill writes). -/
theorem keepA (h : AllocNew env g lv τ s al q g' m) {a : Word} (ha : (⟨q, alignSize s⟩ : Hole).Mem a.toNat) :
    KeepA env g' a := by
  have hs := env.alloc_ok.2.2.1
  have hlo := h.lo
  have hhi := h.hi
  simp only [Hole.Mem, Hole.stop] at ha
  exact keepA_live h.mem.1 (by omega) (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **A word of the new block is in `StepW` of the blocks in use before**: the block is fresh and apart from them. -/
theorem stepW (h : AllocNew env g lv τ s al q g' m) {sp a : Word} (ha : (⟨q, alignSize s⟩ : Hole).Mem a.toNat) :
    StepW env lv sp a := by
  have hc := h.mem.1.2.2.1
  have hlo := h.lo
  have hhi := h.hi
  refine StepW.free (by simp only [Hole.Mem, Hole.stop] at ha; omega) (by simp only [Hole.Mem, Hole.stop] at ha; omega)
    fun c hcl hcx => h.fresh ?_
  have := hc.eq_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hcl))
    (List.mem_append_right _ (List.mem_cons_self ..)) hcx ha
  exact this ▸ hcl

/-- **`AllocAtS.under` for `AllocNew`**: a stack store between the return and the `used` store. -/
theorem under {M : MachineState} {A v s' w : Word} (h : AllocNew env g lv τ s al q g' (M.setMem A v))
    (h1 : s'.toNat < env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ s'.toNat)
    (h2 : s'.toNat < env.alloc.bottom ∨ env.alloc.top ≤ s'.toNat) :
    AllocNew env g lv τ s al q g' ((M.setMem s' w).setMem A v) :=
  { h with mem := (AllocAtS.under ⟨h.mem⟩ h1 h2).get }

end AllocNew

/-! ## A free that returned -/

/-- **The live set after a free** of an owned block: a `PostRel` at drift `0`. -/
theorem free_postRel {lv own : List Hole} {b : Hole} {τ : Nat} (hb : b ∈ own) : PostRel lv own τ 0 (lv.erase b) :=
  ⟨fun c hc hco => (List.mem_erase_of_ne (by rintro rfl; exact hco hb)).2 hc,
    fun _ hc hcl => absurd (List.mem_of_mem_erase hc) hcl⟩

/-- **A free's new top** is at most the old one (`Canon.dealloc_hi`), for the `l'` a free site names. -/
theorem free_hi {ae : AllocEnv} {g : LHeap} {lv : List Hole} {b : Hole} {l' : HoleList} (hg : GhostOk ae g lv)
    (hb : b ∈ lv) (hd : g.list.deallocate b.addr b.size = some l') : l'.hi ≤ g.list.hi :=
  hg.2.2.1.dealloc_hi hb hd

/-- **`deallocate`'s write set within `StepW`** of the live set without the freed block: its stack, `first.next`
(in the static), the holes before and after the free (outside every block still in use), the freed block. -/
theorem deallocW_stepW {env : EnvH} (hO : Offs env.alloc) {M : MachineState} {g : LHeap} {lv : List Hole} {b : Hole}
    {regs : Reg → Word} (hA : AllocAt env.alloc M g lv) (hb : b ∈ lv)
    (hself : (regs .x10).toNat = env.alloc.heap + 8) (hptr : (regs .x11).toNat = b.addr)
    (hsz : alignSize (regs .x13).toNat = b.size) (x : Word) (hw : DeallocW env g.list regs M x) :
    StepW env (lv.erase b) (regs .x2) x := by
  have hk := hA.1.2.2.1.block b hb
  have hbs : alignSize b.size = b.size := alignSize_eq hk.2.2.1 hk.1
  have h8 := (env.alloc_fields.2.2.1 env.alloc.firstNextOff (by simp)).2
  have hfn := hO.2.2.2.1
  unfold DeallocW at hw
  rcases hw with h | h | ⟨g0, hg0, hgm⟩ | hm | ⟨l'', hl'', g0, hg0, hgm⟩
  · exact StepW.stack h.1 h.2
  · subst h
    have e : (regs .x10 + 8).toNat = (regs .x10).toNat + 8 := by
      rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; have := env.stat_le_stack
      have := env.stackLimit.isLt; omega
    exact StepW.static (by omega) (by rw [e, hself]; omega)
  · have := hole_free hA.1 hg0 hgm
    exact StepW.free this.1 this.2.1 fun c hc => this.2.2 c (List.mem_of_mem_erase hc)
  · have hf' : freed regs = b := by unfold freed; rw [hptr, hsz]
    rw [hf'] at hm
    have hnd := canon_nodup hA.1.2.2.1
    have e1 := hA.1.1
    have e2 := hA.1.2.1
    simp only [Hole.Mem, Hole.stop] at hm hk
    refine StepW.free (by omega) (by omega) fun c hcm hcx => ?_
    obtain ⟨hne, hcl⟩ := (hnd.mem_erase_iff).1 hcm
    exact hne (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hcl) (List.mem_append_right _ hb) hcx
      (by simp only [Hole.Mem, Hole.stop]; omega))
  · obtain ⟨g₁, hd₁, hg₁, -⟩ := ghost_dealloc (τ := 0) (own := [b]) hA.1 (List.mem_singleton_self b)
      (fun c hc => (List.mem_singleton.1 hc) ▸ hb)
    unfold LHeap.dealloc at hd₁
    rw [hbs] at hd₁
    obtain ⟨l₁, hl₁, rfl⟩ := Option.map_eq_some_iff.1 hd₁
    rw [hptr, hsz, hl₁] at hl''
    cases hl''
    have := hole_free hg₁ hg0 hgm
    exact StepW.free this.1 this.2.1 this.2.2

/-! ## An inlined allocation that returned -/

/-- **`allocate_first_fit` returned `Ok`** for `s` bytes at alignment `al`, its result in the slot at `slot`: the
model's step, the pointer, a nonzero alignment word and the aligned size in the slot, and `AllocNew` once the
caller has added the slot's size word to `used` at `A`. Words are named by their value (`w.toNat = slot + 8`), as
the code addresses them. -/
structure AffNew (env : EnvH) (g : LHeap) (lv : List Hole) (τ s al q : Nat) (g' : LHeap) (slot : Nat) (A : Word)
    (m : MachineState) : Prop where
  eq : galloc g s al = some (q, g')
  ptr : ∀ w : Word, w.toNat = slot → (m.getMem w).toNat = q
  ok : ∀ w : Word, w.toNat = slot + 8 → m.getMem w ≠ 0
  size : ∀ w : Word, w.toNat = slot + 16 → (m.getMem w).toNat = alignSize s
  done : ∀ w : Word, w.toNat = slot + 16 → AllocNew env g lv τ s al q g' (m.setMem A (m.getMem A + m.getMem w))

/-- **`allocate_first_fit` returned `Err`**: the model's `none`, the slot's alignment word `0`. It drops the hole list
`AffPost` keeps in memory: every `Err` path of the image halts (`handle_alloc_error`), so no caller continues with
the allocator. -/
def AffErr (g : LHeap) (s al slot : Nat) (m : MachineState) : Prop :=
  galloc g s al = none ∧ ∀ w : Word, w.toNat = slot + 8 → m.getMem w = 0

/-- **The `Ok` branch**, where the code found the slot's alignment word nonzero. -/
theorem AffNew.of_ne {env : EnvH} {g : LHeap} {lv : List Hole} {τ s al slot : Nat} {A : Word} {m : MachineState}
    (h : (∃ q g', AffNew env g lv τ s al q g' slot A m) ∨ AffErr g s al slot m) {w : Word}
    (hw : w.toNat = slot + 8) (hne : ¬ m.getMem w = 0) : ∃ q g', AffNew env g lv τ s al q g' slot A m :=
  h.resolve_right fun he => hne (he.2 w hw)

/-- **The `Err` branch**, where the code found the slot's alignment word `0`: the model's `none`. -/
theorem AffErr.of_eq {env : EnvH} {g : LHeap} {lv : List Hole} {τ s al slot : Nat} {A : Word} {m : MachineState}
    (h : (∃ q g', AffNew env g lv τ s al q g' slot A m) ∨ AffErr g s al slot m) {w : Word}
    (hw : w.toNat = slot + 8) (he : m.getMem w = 0) : galloc g s al = none := by
  rcases h with ⟨_, _, hn⟩ | he'
  · exact absurd he (hn.ok w hw)
  · exact he'.1

/-! ## A grow that returned -/

/-- **A grow of a buffer of `cap` elements of `sz` bytes at `ptr` to `nc` elements at `q`**: the model's step, the
allocator `g'` in memory with the new buffer for the old in the live set, the new buffer fresh, the live set a
`PostRel` at its size owning the old buffer, no overflow. -/
structure GrowNew (env : EnvH) (g : LHeap) (lv : List Hole) (τ cap ptr nc al sz q : Nat) (g' : LHeap)
    (m : MachineState) : Prop where
  eq : growStep g cap ptr nc al sz = some (q, g')
  mem : AllocAt env.alloc m g' (growLive lv cap ptr sz q nc)
  fresh : (⟨q, alignSize (sz * nc)⟩ : Hole) ∉ lv
  rel : PostRel lv (oldBlocks cap ptr sz) τ (alignSize (sz * nc)) (growLive lv cap ptr sz q nc)
  noOvf : ¬ GrowOvf nc al sz
  live : (⟨q, alignSize (sz * nc)⟩ : Hole) ∈ growLive lv cap ptr sz q nc
  lo : env.alloc.bottom ≤ q
  hi : q + alignSize (sz * nc) ≤ env.alloc.top
  al8 : q % 8 = 0
  top : g'.list.hi ≤ τ + alignSize (sz * nc)

/-- **A grow's new top**: the allocation's (`galloc_hi`), then a free, which does not raise it. -/
theorem growStep_hi {ae : AllocEnv} {g g' : LHeap} {lv : List Hole} {τ cap ptr nc al sz q : Nat}
    (hg : GhostOk ae g lv) (hτ : g.list.hi ≤ τ) (hal : al ∣ 8) (hold : ∀ b ∈ oldBlocks cap ptr sz, b ∈ lv)
    (hs : growStep g cap ptr nc al sz = some (q, g')) : g'.list.hi ≤ τ + alignSize (sz * nc) := by
  unfold growStep at hs
  by_cases hc : cap = 0
  · simp only [hc, ↓reduceIte] at hs; exact galloc_hi hg hτ hal hs
  simp only [hc, ↓reduceIte, grealloc, Option.bind_eq_bind] at hs
  rcases ha : galloc g (sz * nc) al with _ | ⟨p, h₁⟩
  · rw [ha] at hs; cases hs
  rw [ha] at hs
  simp only [Option.bind_some, gdealloc, LHeap.dealloc] at hs
  rcases hd : h₁.list.deallocate ptr (alignSize (sz * cap)) with _ | l
  · rw [hd] at hs; cases hs
  rw [hd] at hs
  simp only [Option.map_some, Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨-, rfl⟩ := hs
  have h1 := galloc_hi hg hτ hal ha
  obtain ⟨hg₁, -, -⟩ := ghost_alloc_fresh (own := []) (τ := τ) hg hτ hal ha
  exact (hg₁.2.2.1.dealloc_hi (b := ⟨ptr, alignSize (sz * cap)⟩)
    (List.mem_cons_of_mem _ (hold _ (by simp [oldBlocks, hc]))) hd).trans h1

/-! ## Site contracts -/

section Sites

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat}

/-- **`__rust_alloc` at a call site**, from the caller's allocator `g` with `lv` in use and its top at most `τ`: the
post is `AllocNew` of the returned pointer, the write set `StepW` of `lv`, the stop the model's `none`. -/
theorem _root_.Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT.site (h : RustAllocSpecT env p f need)
    (hae : env.alloc = AllocEnv.image) {g : LHeap} {lv : List Hole} {τ : Nat} (hτ : g.list.hi ≤ τ) :
    HoldsTH env p f need
      (fun regs m => AllocAtS env m g lv ∧ 8 % (regs .x11).toNat = 0 ∧
        (regs .x10).toNat + (regs .x11).toNat ≤ 2 ^ 63)
      (fun regs _ r' m' => ∃ g', AllocNew env g lv τ (regs .x10).toNat (regs .x11).toNat (r' .x10).toNat g' m')
      (fun regs _ => StepW env lv (regs .x2)) (RustAllocStop g) :=
  HoldsTH.of_forall (X := Unit) (fun _ => h hae g lv) fun _ regs _ _ ⟨⟨hA⟩, h8, hs⟩ =>
    ⟨(), ⟨hA, Nat.dvd_of_mod_eq_zero h8, hs⟩, fun r' m' hpo => by
      unfold RustAllocPost at hpo
      rcases hga : galloc g (regs .x10).toNat (regs .x11).toNat with _ | ⟨q, g'⟩
      · rw [hga] at hpo; exact hpo.elim
      · rw [hga] at hpo
        obtain ⟨hq, hm⟩ := hpo
        exact ⟨g', allocNew_of hA.1 hτ (Nat.dvd_of_mod_eq_zero h8) (hq ▸ hga) hm⟩,
      fun _ h => h, fun _ _ h => h⟩

/-- **`deallocate` at an inlined free** of the block `b` in use, `self` the allocator's `HoleList`, the model's step
`l'` named in advance, `A` the address the caller's `used -= size` stores to: the post is the size returned (`a1`),
`a0` the alignment, and the allocator without `b` in the memory after that store, sealed (`AllocAtS`), so that the
executor closes the next allocator call's precondition with it; the write set `StepW` of the blocks still in use
(`rest`); the call never stops. -/
theorem _root_.Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC.site (h : DeallocSpecTC env p f need)
    (hae : env.alloc = AllocEnv.image) {g : LHeap} {lv rest : List Hole} {b : Hole} {l' : HoleList} (hb : b ∈ lv)
    (hr : lv.erase b = rest) (hd : g.list.deallocate b.addr b.size = some l') {A : Word}
    (hAd : A.toNat = env.alloc.heap) :
    HoldsTH env p f need
      (fun regs m => AllocAtS env m g lv ∧ (regs .x10).toNat = env.alloc.heap + 8 ∧
        (regs .x11).toNat = b.addr ∧ alignSize (regs .x13).toNat = b.size ∧ 8 % (regs .x12).toNat = 0)
      (fun regs _ r' m' => (r' .x11).toNat = b.size ∧ r' .x10 = regs .x12 ∧
        AllocAtS env (m'.setMem A (m'.getMem A - r' .x11)) ⟨l', g.used - b.size⟩ rest)
      (fun regs _ => StepW env rest (regs .x2)) (fun _ _ _ _ => False) := by
  subst hr
  refine HoldsTH.of_forall_frame (X := Unit) (fun _ => h g.list) fun _ regs M _ ⟨⟨hA⟩, h10, h11, h13, h12⟩ =>
    ⟨(), deallocPreC_of_allocAt hae hA hb h10 h11 h13 (Nat.dvd_of_mod_eq_zero h12), fun r' m1 hf hpo => ?_,
      fun r' m' hs => deallocStop_false hA hb h11 h13 hs⟩
  obtain ⟨l₂, hd₂, hx11, hx10, hA₂, -⟩ :=
    dealloc_site (offs_of_image hae) (v := m1.getMem A - r' .x11) hA hb h10 h11 h13 hf hpo hAd rfl
  rw [hd] at hd₂
  cases hd₂
  exact ⟨⟨hx11, hx10, ⟨hA₂⟩⟩, hf.mono (deallocW_stepW (offs_of_image hae) hA hb h10 h11 h13)⟩

/-- **A grow at a call site** (`grow_one`, `do_reserve_and_handle`), from the caller's allocator `g` with `lv` in use
and its top at most `τ`: the precondition is `GrowArgs` with the alignment as `8 % al = 0`; the post is `GrowNew` of
the header's old capacity and pointer, the header's new capacity and pointer, the old bytes copied; the write set
and the stop are the contract's. -/
theorem _root_.Rv64mc.ProofF.Alloc.Hyps.GrowSpecT.site {al : Nat} {sz : (Reg → Word) → Nat}
    {nc : (Reg → Word) → MachineState → Nat} (h : GrowSpecT env al sz nc p f need) (hae : env.alloc = AllocEnv.image)
    {g : LHeap} {lv : List Hole} {τ : Nat} (hτ : g.list.hi ≤ τ) :
    HoldsTH env p f need
      (fun regs m => AllocAtS env m g lv ∧ 8 % al = 0 ∧ 0 < sz regs ∧
        HdrOk lv (oldBlocks (hdrCap regs m) (hdrPtr regs m) (sz regs)) (regs .x2) (regs .x10).toNat ∧
        ∀ b ∈ oldBlocks (hdrCap regs m) (hdrPtr regs m) (sz regs), b ∈ lv)
      (fun regs m _ m' => ∃ q g', GrowNew env g lv τ (hdrCap regs m) (hdrPtr regs m) (nc regs m) al (sz regs) q g' m' ∧
        memNat m' (regs .x10).toNat = nc regs m ∧ memNat m' ((regs .x10).toNat + 8) = q ∧
        Copied m m' (hdrPtr regs m) q (sz regs * hdrCap regs m))
      (fun regs m => GrowW env (sz regs) lv regs m) (fun regs m => GrowStop al (sz regs) (nc regs m) g regs m) :=
  HoldsTH.of_forall (X := Unit) (fun _ => h hae g lv) fun _ regs m _ ⟨⟨hA⟩, h8, hsz, hhdr, hold⟩ =>
    ⟨(), ⟨hA, Nat.dvd_of_mod_eq_zero h8, hsz, hhdr, hold⟩, fun r' m' ⟨hov, hpo⟩ => by
      rcases hgs : growStep g (hdrCap regs m) (hdrPtr regs m) (nc regs m) al (sz regs) with _ | ⟨q, g'⟩
      · rw [hgs] at hpo; exact hpo.elim
      · rw [hgs] at hpo
        obtain ⟨h1, h2, hm, hc⟩ := hpo
        have hal := Nat.dvd_of_mod_eq_zero h8
        obtain ⟨hg', hr, hf⟩ := growStep_post hA.1 hτ hal hold (fun _ hb => hb) hgs
        have hlive : (⟨q, alignSize (sz regs * nc regs m)⟩ : Hole) ∈
            growLive lv (hdrCap regs m) (hdrPtr regs m) (sz regs) q (nc regs m) := by
          unfold growLive
          split
          · exact List.mem_cons_self ..
          · next hc0 =>
            refine (List.mem_erase_of_ne fun e => hf ?_).2 (List.mem_cons_self ..)
            rw [e]; exact hold _ (by simp [oldBlocks, hc0])
        have hb := hg'.2.2.1.block _ hlive
        rw [hg'.1, hg'.2.1] at hb
        exact ⟨q, g', ⟨hgs, ⟨hg', hm⟩, hf, hr, hov, hlive, hb.2.2.2.1, hb.2.2.2.2, Nat.mod_eq_zero_of_dvd hb.2.1,
          growStep_hi hA.1 hτ hal hold hgs⟩, h1, h2, hc⟩,
      fun _ h => h, fun _ _ h => h⟩

/-- **`allocate_first_fit` at an inlined allocation** (`GlobalAlloc::alloc` inlined: `self` the allocator's
`HoleList`, the result in a slot on the caller's stack at `a0`, `a2` the alignment, `a3` the size), from the caller's
allocator `g` with `lv` in use and its top at most `τ`, `A` the address of `used`: the post is `AffNew` or `AffErr`;
the write set `StepW` of `lv` and the slot's three words. -/
theorem _root_.Rv64mc.ProofF.Alloc.AllocateFirstFit.AffSpecT.site (h : AffSpecT env p f)
    (hae : env.alloc = AllocEnv.image) {g : LHeap} {lv : List Hole} {τ : Nat} (hτ : g.list.hi ≤ τ) {A : Word}
    (hAd : A.toNat = env.alloc.heap) :
    HoldsTH env p f 0
      (fun regs m => AllocAtS env m g lv ∧ (regs .x11).toNat = env.alloc.heap + 8 ∧
        env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧ (regs .x10).toNat % 8 = 0 ∧
        8 % (regs .x12).toNat = 0 ∧ (regs .x13).toNat + (regs .x12).toNat ≤ 2 ^ 63)
      (fun regs _ _ m' => (∃ q g', AffNew env g lv τ (regs .x13).toNat (regs .x12).toNat q g' (regs .x10).toNat A m') ∨
        AffErr g (regs .x13).toNat (regs .x12).toNat (regs .x10).toNat m')
      (fun regs _ a => StepW env lv (regs .x2) a ∨ a = regs .x10 ∨ a = regs .x10 + 8 ∨ a = regs .x10 + 16)
      (fun _ _ _ _ => False) := by
  have hO := offs_of_image hae
  obtain ⟨hOs, hOn, hOfs, hOfn, hOb, hOt, hOp, hOu⟩ := hO
  refine HoldsTH.of_forall_frame (X := Unit) (fun _ => h g.list.holes) fun _ regs M _ ⟨⟨hA⟩, h11, h10, h10', h10a,
    h12, h13⟩ => ⟨(), ?_, fun r' m1 hf hpo => ?_, fun _ _ h => h⟩
  · have hHO := holesOk_of_canon hA.1.2.2.1
    rw [hA.1.1, hA.1.2.1] at hHO
    have hH := hA.2.2.2.2.2.2
    rw [hOs, hOn, hOfn] at hH
    have := (env.alloc_fields.2.2.1 env.alloc.firstNextOff (by simp)).2
    have := env.alloc_fields.1
    exact ⟨by rw [h11]; exact hH, hHO, by omega, by omega, by omega, h10, h10', h10a,
      Nat.dvd_of_mod_eq_zero h12, h13⟩
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hf8 := (env.alloc_fields.2.2.1 env.alloc.firstNextOff (by simp)).2
  have hal := Nat.dvd_of_mod_eq_zero h12
  have hx10 := (regs .x10).isLt
  refine ⟨?_, hf.mono fun a hw => ?_⟩
  · rcases hff : firstFit g.list.holes (alignSize (regs .x13).toNat) (regs .x12).toNat with _ | ⟨q, hs'⟩
    · refine .inr ⟨?_, fun w hw => ?_⟩
      · unfold galloc LHeap.alloc HoleList.allocate; rw [hff]; rfl
      · unfold AffPost at hpo; rw [hff] at hpo
        exact BitVec.eq_of_toNat_eq (by rw [← memNat_word hw, hpo.1]; rfl)
    have hpo' := hpo
    unfold AffPost at hpo'; rw [hff] at hpo'
    have hok : ∀ w : Word, w.toNat = (regs .x10).toNat + 8 → m1.getMem w ≠ 0 := fun w hw he => by
      have := hpo'.2.1
      rw [memNat_word hw, he] at this
      have := Nat.pos_of_dvd_of_pos hal (by decide)
      simp at *; omega
    have e8 : (regs .x10 + 8).toNat = (regs .x10).toNat + 8 := by
      rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
    have hsite := fun (w : Word) (hw : w.toNat = (regs .x10).toNat + 16) =>
      alloc_site (offs_of_image hae) (sp := BitVec.ofNat 64 ((regs .x10).toNat + 24)) (s8 := regs .x10 + 8)
        (s := w) (a := A) (v := m1.getMem A + m1.getMem w) hA hτ h11 h10 (by rw [BitVec.toNat_ofNat]; omega) hal hf
        hpo e8 (hok _ e8) hAd hw rfl
    have hw16 : (regs .x10 + 16).toNat = (regs .x10).toNat + 16 := by
      rw [BitVec.toNat_add, show (16 : Word).toNat = 16 from rfl]; omega
    obtain ⟨q', g', hga, hq, -⟩ := hsite _ hw16
    refine .inl ⟨q', g', hga, fun w hw => ?_, hok, fun w hw => ?_, fun w hw => ?_⟩
    · rw [← hq, BitVec.eq_of_toNat_eq hw]
    · rw [← memNat_word hw]; exact hpo'.2.2.1
    · obtain ⟨q'', g'', hga', hq', hA', hfr, hhi, ⟨hb, ht, h8⟩, -⟩ := hsite w hw
      rw [hga] at hga'
      cases hga'
      exact ⟨hga, hA', hfr, hb, ht, h8, hhi⟩
  · unfold AffW at hw
    rcases hw with h | h | h | h | ⟨g0, hg0, hgm⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · subst h
      have e : (regs .x11 + 8).toNat = (regs .x11).toNat + 8 := by
        rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
      exact .inl (StepW.static (by omega) (by rw [e, h11]; omega))
    · have := hole_free hA.1 hg0 hgm
      exact .inl (StepW.free this.1 this.2.1 this.2.2)

end Sites

/-! ## The sealed allocator carried by the executor -/

set_option rv_sym.heap true in
/-- Two stack stores: `AllocAtS` carried by the executor's closer, given `allocFacts`. -/
example {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} {sp v w : Word} (hw : WindowsH env sp M)
    (hs : env.stackLimit.toNat + 64 ≤ sp.toNat) (hA : AllocAtS env M g lv) :
    AllocAtS env ((M.setMem (sp + 16#64) v).setMem (sp + 8#64) w) g lv := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  rv_closeTH

/-- A stack store between the return and the `used` store (17% of the image's inlined allocations): `under`. -/
example {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} {sp A v w : Word} (hw : WindowsH env sp M)
    (hs : env.stackLimit.toNat + 64 ≤ sp.toNat) (hA : AllocAtS env (M.setMem A v) g lv) :
    AllocAtS env ((M.setMem (sp + 32#64) w).setMem A v) g lv := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have e : (sp + 32#64).toNat = sp.toNat + 32 := by rw [BitVec.toNat_add]; simp; omega
  exact hA.under (by omega) (by omega)

end Rv64mc.ProofF.Auto

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Auto.keepA_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.keepA_out

/-- info: 'Rv64mc.ProofF.Auto.keepA_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.keepA_live

/-- info: 'Rv64mc.ProofF.Auto.allocAt_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.allocAt_frame

/-- info: 'Rv64mc.ProofF.Auto.allocAt_setMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.allocAt_setMem

/-- info: 'Rv64mc.ProofF.Auto.allocAt_setByte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.allocAt_setByte

/-- info: 'Rv64mc.ProofF.Auto.allocAt_setHalfword' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.allocAt_setHalfword

/-- info: 'Rv64mc.ProofF.Auto.allocAt_setWord32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.allocAt_setWord32

/-- info: 'Rv64mc.ProofF.Auto.AllocAtS.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AllocAtS.keep

/-- info: 'Rv64mc.ProofF.Auto.allocFacts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.allocFacts

/-- info: 'Rv64mc.ProofF.Auto.allocNew_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.allocNew_of

/-- info: 'Rv64mc.ProofF.Auto.AllocNew.postRel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AllocNew.postRel

/-- info: 'Rv64mc.ProofF.Auto.AllocNew.heapPost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AllocNew.heapPost

/-- info: 'Rv64mc.ProofF.Auto.AllocNew.inHeap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AllocNew.inHeap

/-- info: 'Rv64mc.ProofF.Auto.AllocNew.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AllocNew.keep

/-- info: 'Rv64mc.ProofF.Auto.AllocNew.keepA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AllocNew.keepA

/-- info: 'Rv64mc.ProofF.Auto.AllocNew.stepW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AllocNew.stepW

/-- info: 'Rv64mc.ProofF.Auto.free_postRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.free_postRel

/-- info: 'Rv64mc.ProofF.Auto.deallocW_stepW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.deallocW_stepW

/-- info: 'Rv64mc.ProofF.Auto.AffNew.of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AffNew.of_ne

/-- info: 'Rv64mc.ProofF.Auto.AffErr.of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AffErr.of_eq

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT.site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT.site

/-- info: 'Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC.site' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC.site

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.GrowSpecT.site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Alloc.Hyps.GrowSpecT.site

/-- info: 'Rv64mc.ProofF.Alloc.AllocateFirstFit.AffSpecT.site' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rv64mc.ProofF.Alloc.AllocateFirstFit.AffSpecT.site

/-- info: 'Rv64mc.ProofF.Auto.galloc_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.galloc_hi

/-- info: 'Rv64mc.ProofF.Auto.AllocAtS.under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AllocAtS.under

/-- info: 'Rv64mc.ProofF.Auto.AllocNew.under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.AllocNew.under

/-- info: 'Rv64mc.ProofF.Auto.free_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.free_hi

/-- info: 'Rv64mc.ProofF.Auto.growStep_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.growStep_hi
