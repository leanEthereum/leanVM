/-
  Rv64mcFaithful.ProofF.Main.P5Free

  **`main`'s frees** (labels 414 to 576): the call `deallocate(ALLOCATOR + 8, ptr, align, size)` of a block in use,
  through `DeallocSpecTC`, at any alignment dividing 8 (`main` frees with alignment 8, 1 for the siblings and 2 for the
  positions), then the inlined `used -= a1` (`Shared.free_step`). `Ok.free` gives what the next cut needs: the
  allocator in memory without the block, the words changed in `MW` (below `sp`, the allocator's static, the heap
  outside the blocks still in use), the static data and the code kept.

  ## Main results

  * `free_contractA`: `deallocate` at a free of a block in use never stops, any alignment dividing 8
  * `Ok.free`: one free of `main`
-/

import Rv64mcFaithful.ProofF.Main.PCommon
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared (allocA free_step)
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

/-- **A free's precondition** at alignment `al`: the allocator in memory with `b` in use, `a0 = ALLOCATOR + 8`,
`a1` the block's address, `a2 = al`, `a3` its size up to alignment. -/
@[irreducible] def FreePreA (env : EnvH) (h : LHeap) (lv : List Hole) (b : Hole) (al : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  AllocAt env.alloc m h lv ∧ b ∈ lv ∧ regs .x10 = 0xa0002010#64 ∧ (regs .x11).toNat = b.addr ∧
    regs .x12 = al ∧ alignSize (regs .x13).toNat = b.size

theorem freePreA_intro {env : EnvH} {h : LHeap} {lv : List Hole} {b : Hole} {al : Word} {regs : Reg → Word}
    {m : MachineState} (hat : AllocAt env.alloc m h lv) (hb : b ∈ lv) (h10 : regs .x10 = 0xa0002010#64)
    (h11 : (regs .x11).toNat = b.addr) (h12 : regs .x12 = al) (h13 : alignSize (regs .x13).toNat = b.size) :
    FreePreA env h lv b al regs m := by
  unfold FreePreA; exact ⟨hat, hb, h10, h11, h12, h13⟩

/-- **`deallocate` at a free of a block in use never stops**, at an alignment dividing 8 (`Shared.free_contract` at
alignment 8). -/
theorem free_contractA {env : EnvH} {p : Lprog (Op Reg) Reg} {f needD : Nat} (hae : env.alloc = AllocEnv.image)
    (hD : DeallocSpecTC env p f needD) (h : LHeap) (lv : List Hole) (b : Hole) (al : Word) (hal : al.toNat ∣ 8) :
    HoldsTH env p f needD (FreePreA env h lv b al) (DeallocPost h.list) (DeallocW env h.list) := by
  refine HoldsTH.of_forall (X := Unit) (fun _ => hD h.list) fun _ regs m _ hP => ?_
  unfold FreePreA at hP
  obtain ⟨hat, hb, h10, h11, h12, h13⟩ := hP
  refine ⟨(), deallocPreC_of_allocAt hae hat hb (by rw [h10, hae]; rfl) h11 h13 (by rw [h12]; exact hal),
    fun _ _ h => h, fun _ h => h, fun r' m' hs => ?_⟩
  obtain ⟨_, hd, -⟩ := ghost_dealloc_raw (τ := 0) (own := [b]) (s₀ := (regs .x13).toNat) hat.1
    (List.mem_singleton_self b) (fun c hc => (List.mem_singleton.1 hc) ▸ hb) h13
  unfold LHeap.dealloc at hd
  have hn := hs.2
  rw [h11] at hn
  rw [hn] at hd
  simp at hd

variable {V : Ent} {L : Link} {need : Nat}

/-- **One free of `main`** (`Shared.free_step`): after `deallocate` of `b ∈ lv` called with `sp` and the `used`
update, the allocator in memory without `b`, every word changed below `sp`, in the allocator's static, or in the
heap outside the blocks still in use, the static data and the code kept. -/
theorem Ok.free (hO : Ok V L need) {M m1 : MachineState} {h : LHeap} {lv : List Hole} {b : Hole}
    {regsC r1 : Reg → Word} (hC2 : regsC .x2 = V.sp) (hat : AllocAt V.env.alloc M h lv) (hb : b ∈ lv)
    (h10 : regsC .x10 = 0xa0002010#64) (h11 : (regsC .x11).toNat = b.addr)
    (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW V.env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : V.env.Static m1) (hc1 : m1.code = M.code) :
    (∃ h', AllocAt V.env.alloc (m1.setMem allocA (m1.getMem allocA - r1 .x11)) h' (lv.erase b)) ∧
      (∀ a, (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a ≠ M.getMem a →
        (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
        (V.env.alloc.heap ≤ a.toNat ∧ a.toNat < V.env.alloc.heap + V.env.alloc.statSize) ∨
        (V.env.alloc.bottom ≤ a.toNat ∧ a.toNat < V.env.alloc.top ∧ ∀ c ∈ lv.erase b, ¬ c.Mem a.toNat)) ∧
      FrameW (MW V) M (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      V.env.Static (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).code = M.code := by
  have hae := hO.fx.hae
  obtain ⟨hA, hw⟩ := free_step hae hat hb h10 h11 h13 hf hpost
  rw [hC2] at hw
  have hfrn := hO.frn
  have hsl' := V.env.stat_le_stack
  have hok := V.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rw [hae] at hsl' hok
  simp only [AllocEnv.image] at hsl' hok
  refine ⟨hA, hw, fun a ha => by_contra fun hne => ha ?_, V.env.static_setMem hS1 ?_,
    by rw [MachineState.code_setMem, hc1]⟩
  · unfold MW
    rcases hw a hne with h | h | h
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h.1, h.2.1⟩)
  · have : allocA.toNat = 2684362760 := rfl
    rw [this]; omega

/-- **What a free keeps**: from `Ok.free`'s changed words, every word at or above `sp` and every word of a block still
in use (within the heap). -/
theorem Ok.kept (hO : Ok V L need) {M M' : MachineState} {lv : List Hole}
    (hchg : ∀ a, M'.getMem a ≠ M.getMem a →
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
      (V.env.alloc.heap ≤ a.toNat ∧ a.toNat < V.env.alloc.heap + V.env.alloc.statSize) ∨
      (V.env.alloc.bottom ≤ a.toNat ∧ a.toNat < V.env.alloc.top ∧ ∀ c ∈ lv, ¬ c.Mem a.toNat))
    (a : Word) (ha : V.sp.toNat ≤ a.toNat ∨ ∃ c ∈ lv, c.Mem a.toNat ∧ c.stop ≤ V.env.alloc.top) :
    M'.getMem a = M.getMem a := by
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  by_contra hne
  rcases ha with ha | ⟨c, hc, hm, hs⟩ <;> rcases hchg a hne with h | h | h
  · omega
  · omega
  · omega
  · unfold Hole.Mem at hm; omega
  · unfold Hole.Mem at hm; omega
  · exact h.2.2 c hc hm

/-- info: 'Rv64mc.ProofF.Main.Ok.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.kept

/-- info: 'Rv64mc.ProofF.Main.free_contractA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_contractA

/-- info: 'Rv64mc.ProofF.Main.Ok.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.free

end Rv64mc.ProofF.Main
