/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.State

  The states of the drop of `Vec<Vec<Form>>` between its parts, and the lemmas each part closes with.

  **The heap** (`HS`): the allocator in memory with some blocks `lv` in use; the blocks still to free `rem` distinct,
  in use and owned; `lv.diff rem = fin`, the blocks in use once they are freed; every block in use the call does not
  own still in use; and every word of a block in use as at the entry `m0` (the drop reads its elements from blocks
  it has not freed yet). `hs_next` is one free: `rem`'s head off both lists.

  **The frame** (`Wr`): the write set of the contract (`HeapW` at the entry), fixed at the entry's `top`.

  ## Main definitions

  * `Wr`, `HS`

  ## Main results

  * `hs_next`, `hs_read`, `hs_post`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Free

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate

/-- The contract's write set, from the entry's stack top `top`. -/
def Wr (env : EnvH) (top : Word) (live own : List Hole) : Word → Prop :=
  MayWriteH env.stackLimit env.alloc live own top fun _ => False

/-- **The heap's state**: the allocator in memory with `lv` in use, `rem` still to free, `fin` in use at the end,
the unowned blocks in use, the words of the blocks in use as at `m0`. -/
def HS (env : EnvH) (live own : List Hole) (m0 M : MachineState) (rem fin : List Hole) : Prop :=
  ∃ h lv, AllocAt env.alloc M h lv ∧ rem.Nodup ∧ (∀ b ∈ rem, b ∈ lv ∧ b ∈ own) ∧ lv.diff rem = fin ∧
    (∀ c ∈ live, c ∉ own → c ∈ lv) ∧ ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a

variable {env : EnvH} {live own : List Hole} {m0 : MachineState}

/-- **One free**: from `free_step`'s two facts for the head `b` of `rem`, the heap's state without it, and every
word changed in the contract's write set (below `sp ≤ top`). -/
theorem hs_next {M M' : MachineState} {h : LHeap} {lv : List Hole} {b : Hole} {rem fin : List Hole}
    {sp top : Word} (hsp : sp.toNat ≤ top.toNat) (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup)
    (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own) (hd : lv.diff (b :: rem) = fin) (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hk : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (hA : ∃ h', AllocAt env.alloc M' h' (lv.erase b))
    (hw : ∀ a, M'.getMem a ≠ M.getMem a →
      (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
      (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
      (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ c ∈ lv.erase b, ¬ c.Mem a.toNat)) :
    HS env live own m0 M' rem fin ∧ ∀ a, ¬ Wr env top live own a → M'.getMem a = M.getMem a := by
  have hbo := (hin b (by simp)).2
  have hnd := canon_nodup hat.1.2.2.1
  have hlay := env.layout
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hcb : ∀ c ∈ lv, c ∈ lv.erase b ∨ c = b := fun c hc => by
    by_cases e : c = b
    · exact .inr e
    · exact .inl ((List.mem_erase_of_ne e).2 hc)
  refine ⟨⟨_, _, hA.choose_spec, (List.nodup_cons.1 hn).2, fun c hc => ?_, ?_, fun c hc hco => ?_,
    fun c hc a ha => ?_⟩, fun a ha => ?_⟩
  · have hcb' : c ≠ b := fun e => (List.nodup_cons.1 hn).1 (e ▸ hc)
    obtain ⟨h1, h2⟩ := hin c (List.mem_cons_of_mem _ hc)
    exact ⟨(List.mem_erase_of_ne hcb').2 h1, h2⟩
  · rw [← hd, List.diff_cons]
  · exact (List.mem_erase_of_ne fun e => hco (by rw [e]; exact hbo)).2 (hlo c hc hco)
  · have hcl := List.mem_of_mem_erase hc
    rw [← hk c hcl a ha]
    by_contra hne
    have hb := hat.1.2.2.1.block c hcl
    have e1 := hat.1.1
    have e2 := hat.1.2.1
    simp only [Hole.Mem, Hole.stop] at ha hb
    rcases hw a hne with h | h | ⟨-, -, h⟩
    · omega
    · omega
    · exact h c hc (by simp only [Hole.Mem, Hole.stop]; omega)
  · by_contra hne
    refine ha ?_
    rcases hw a hne with h | h | ⟨h1, h2, h3⟩
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ⟨h1, h2, fun ⟨c, hc, hco, hm⟩ => h3 c ?_ hm⟩))
      exact (List.mem_erase_of_ne fun e => hco (by rw [e]; exact hbo)).2 (hlo c hc hco)

/-- **A word of a block in use reads as at the entry.** -/
theorem hs_read {M : MachineState} {rem fin : List Hole} (hH : HS env live own m0 M rem fin) {c : Hole}
    (hc : c ∈ rem) {a : Word} (ha : c.Mem a.toNat) : M.getMem a = m0.getMem a := by
  obtain ⟨_, lv, -, -, hin, -, -, hk⟩ := hH
  exact hk c (hin c hc).1 a ha

/-- **The heap's state with nothing left to free is the contract's post** at drift `0`. -/
theorem hs_post {M : MachineState} {B : List Hole} {τ : Nat} (hlive : live.Nodup)
    (hH : HS env live own m0 M [] (live.diff B)) :
    HeapPost env.alloc live own τ 0 (DropPost live B) M := by
  obtain ⟨h, lv, hat, -, -, hd, hlo, -⟩ := hH
  rw [List.diff_nil] at hd
  subst hd
  refine ⟨h, _, hat, ⟨fun c hc hco => hlo c hc hco, fun c hc hcl => absurd ?_ hcl⟩, rfl, fun b hb hb' => ?_⟩
  · exact ((hlive.mem_sdiff_iff).1 hc).1
  · exact ((hlive.mem_sdiff_iff).1 hb').2 hb

/-- **A free of a block in use**, `deallocate`'s precondition at a drop site: the ghost allocator in memory, the
block `b` in use, `self` the static's `HoleList`, `b`'s address, alignment 8, a size whose `alignSize` is `b`'s.
Irreducible, so that the executor leaves it whole at a call. -/
@[irreducible] def FreePre (env : EnvH) (h : LHeap) (lv : List Hole) (b : Hole) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  AllocAt env.alloc m h lv ∧ b ∈ lv ∧ regs .x10 = 0xa0002010#64 ∧ (regs .x11).toNat = b.addr ∧
    regs .x12 = 8#64 ∧ alignSize (regs .x13).toNat = b.size

theorem freePre_intro {h : LHeap} {lv : List Hole} {b : Hole} {regs : Reg → Word} {m : MachineState}
    (hat : AllocAt env.alloc m h lv) (hb : b ∈ lv) (h10 : regs .x10 = 0xa0002010#64)
    (h11 : (regs .x11).toNat = b.addr) (h12 : regs .x12 = 8#64) (h13 : alignSize (regs .x13).toNat = b.size) :
    FreePre env h lv b regs m := by
  unfold FreePre; exact ⟨hat, hb, h10, h11, h12, h13⟩

/-- **`deallocate` at a free of a block in use never stops** (`ghost_dealloc_raw`): `DeallocSpecTC` with
`FreePre`. -/
theorem free_contract {p : Lprog (Op Reg) Reg} {f needD : Nat} (hae : env.alloc = AllocEnv.image)
    (hD : DeallocSpecTC env p f needD) (h : LHeap) (lv : List Hole) (b : Hole) :
    HoldsTH env p f needD (FreePre env h lv b) (DeallocPost h.list) (DeallocW env h.list) := by
  refine HoldsTH.of_forall (X := Unit) (fun _ => hD h.list) fun _ regs m _ hP => ?_
  unfold FreePre at hP
  obtain ⟨hat, hb, h10, h11, h12, h13⟩ := hP
  refine ⟨(), deallocPreC_of_allocAt hae hat hb (by rw [h10, hae]; rfl) h11 h13 (by rw [h12]; decide),
    fun _ _ h => h, fun _ h => h, fun r' m' hs => ?_⟩
  obtain ⟨_, hd, -⟩ := ghost_dealloc_raw (τ := 0) (own := [b]) (s₀ := (regs .x13).toNat) hat.1
    (List.mem_singleton_self b) (fun c hc => (List.mem_singleton.1 hc) ▸ hb) h13
  unfold LHeap.dealloc at hd
  have hn := hs.2
  rw [h11] at hn
  rw [hn] at hd
  simp at hd

/-- info: 'Rv64mc.ProofF.Drop.VecVecForm.hs_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hs_next

/-- info: 'Rv64mc.ProofF.Drop.VecVecForm.hs_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hs_post

/-- info: 'Rv64mc.ProofF.Drop.VecVecForm.free_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_contract

end Rv64mc.ProofF.Drop.VecVecForm
