/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Free

  **A free site of a block in use, for any caller**: the drop's `free_step` (the call `deallocate(ALLOCATOR + 8,
  ptr, 8, size)` and the inlined `used -= a1`) and `hs_next` (the heap's state `HS` without the freed block), from
  `DropGlueVecVecForm/Free.lean` and `State.lean`, composed for a caller whose frame is not the drop's: the heap's
  state without the block, the memory kept outside the contract's write set (`Wr`) and at and above the call's `sp`,
  the static data and the code map.

  ## Main results

  * `free_site`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.State

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Drop.VecVecForm (HS Wr hs_next free_step allocA)

/-- **A free site**: from the heap's state with `b` next to free (given by its parts, the ghost `h` and `lv` those of
the call's `FreePre`) and `deallocate`'s post, after the `used` update the heap's state without `b`, every word
outside the write set or at and above the call's `sp` kept, the static data and the code map kept. -/
theorem free_site {env : EnvH} {live own : List Hole} {m0 : MachineState} (hae : env.alloc = AllocEnv.image)
    {M m1 : MachineState} {h : LHeap} {lv : List Hole} {b : Hole} {rem fin : List Hole} {regsC r1 : Reg → Word}
    {sp top : Word} (hC2 : regsC .x2 = sp) (hsl : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat ≤ top.toNat)
    (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup) (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own)
    (hd : lv.diff (b :: rem) = fin) (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (h10 : regsC .x10 = 0xa0002010#64) (h11 : (regsC .x11).toNat = b.addr)
    (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    HS env live own m0 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin ∧
      FrameW (Wr env top live own) M (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      (∀ a : Word, sp ≤ a → (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = M.getMem a) ∧
      env.Static (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).code = M.code := by
  have hb : b ∈ lv := (hin b (by simp)).1
  obtain ⟨hA, hw⟩ := free_step hae hat hb h10 h11 h13 hf hpost
  rw [hC2] at hw
  obtain ⟨hHS, hWr⟩ := hs_next hsp hat hn hin hd hlo hkp hA hw
  have hsl' := env.stat_le_stack
  have hlay := env.layout
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  rw [hae] at hsl' hok hlay
  simp only [AllocEnv.image] at hsl' hok hlay
  refine ⟨hHS, hWr, fun a ha => ?_, env.static_setMem hS1 ?_, by rw [MachineState.code_setMem, hc1]⟩
  · rw [BitVec.le_def] at ha
    by_contra hne
    have := hw a hne
    rw [hae] at this
    simp only [AllocEnv.image] at this
    rcases this with h | h | h <;> omega
  · have : allocA.toNat = 2684362760 := rfl
    rw [this]; omega

end Rv64mc.ProofF.Shared

/-- info: 'Rv64mc.ProofF.Shared.free_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.free_site
