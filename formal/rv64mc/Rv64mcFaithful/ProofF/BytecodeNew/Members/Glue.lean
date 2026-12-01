/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.Glue

  What composing the region's runs (`Members.Block`) needs: the model's trace one step further from a machine step
  (`tr_alloc`, `tr_none`, `tr_free`), and each run's write set inside the region's (`WrN` and `SlotOk`): a step's
  `StepW`, the result slots, the slots `0x50` and `0x58`, a block in use.

  ## Main results

  * `tr_alloc`, `tr_none`, `tr_free`, `wr_step`, `wr_slots`, `wr_slot`, `wr_blk`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunTail

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap

/-- **An allocation on the machine is the trace's next `.alloc`.** -/
theorem tr_alloc {A : List Op} {l0 : HoleList} {l : HoleList} {e : Nat → Option Hole} {pk u : Nat} {k s al p : Nat}
    {g' : LHeap} (h : run A l0 (fun _ => none) = some (l, e, pk)) (hg : galloc ⟨l, u⟩ s al = some (p, g')) :
    ∃ pk', run (A ++ [.alloc k s al]) l0 (fun _ => none) =
      some (g'.list, Function.update e k (some ⟨p, alignSize s⟩), pk') :=
  run_app h (run_alloc1 (galloc_list hg).1)

/-- **A failed allocation stops the trace.** -/
theorem tr_none {A : List Op} {l0 : HoleList} {l : HoleList} {e : Nat → Option Hole} {pk u : Nat} {k s al : Nat}
    (h : run A l0 (fun _ => none) = some (l, e, pk)) (hg : galloc ⟨l, u⟩ s al = none) :
    run (A ++ [.alloc k s al]) l0 (fun _ => none) = none :=
  run_app_none h (by simp [run, galloc_none hg])

/-- **A free on the machine is the trace's next `.free`.** -/
theorem tr_free {A : List Op} {l0 : HoleList} {l l' : HoleList} {e : Nat → Option Hole} {pk k : Nat} {b : Hole}
    (h : run A l0 (fun _ => none) = some (l, e, pk)) (hk : e k = some b)
    (hd : l.deallocate b.addr b.size = some l') :
    ∃ pk', run (A ++ [.free k]) l0 (fun _ => none) = some (l', Function.update e k none, pk') :=
  run_app h (run_free1 (by rw [freeK_some hk]; exact hd))

variable {env : EnvH} {sp : Word} {E lv : List Hole} {a : Word}

/-- A step's write set. -/
theorem wr_step (hE : ∀ b ∈ E, b ∈ lv) (hst : env.stackLimit.toNat ≤ sp.toNat) (h : StepW env lv sp a) :
    WrN env sp E a ∧ SlotOk sp a := stepW_sub h le_rfl hE hst

/-- The result slots or a step's write set. -/
theorem wr_slots (hE : ∀ b ∈ E, b ∈ lv) (hst : env.stackLimit.toNat ≤ sp.toNat)
    (h : (sp.toNat + 0xb0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) ∨ StepW env lv sp a) :
    WrN env sp E a ∧ SlotOk sp a := by
  rcases h with h | h
  · exact ⟨.inl ⟨by omega, h.2⟩, .inr (.inl (by omega))⟩
  · exact wr_step hE hst h

/-- A slot (`0x20`, `0x50` or `0x58`) or a step's write set. -/
theorem wr_slot {o : Nat} (ho : o = 0x20 ∨ o = 0x50 ∨ o = 0x58) (hE : ∀ b ∈ E, b ∈ lv)
    (hst : env.stackLimit.toNat ≤ sp.toNat) (h : a.toNat = sp.toNat + o ∨ StepW env lv sp a) :
    WrN env sp E a ∧ SlotOk sp a := by
  rcases h with h | h
  · refine ⟨.inl ⟨by omega, by omega⟩, ?_⟩
    rcases ho with rfl | rfl | rfl
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  · exact wr_step hE hst h

/-- A block in use besides `E`. -/
theorem wr_blk {M : MachineState} {g : LHeap} {X : Hole} (hA : AllocAt env.alloc M g lv) (hX : X ∈ lv)
    (hXE : X ∉ E) (hE : ∀ b ∈ E, b ∈ lv) (hst : env.stackLimit.toNat ≤ sp.toNat) (h : X.Mem a.toNat) :
    WrN env sp E a ∧ SlotOk sp a :=
  let ⟨h1, h2, _⟩ := in_blk (sp := sp) hA hX hXE hE hst h
  ⟨h1, h2⟩

/-- **Every block in use kept** by a frame writing the stack from `sp` or inside `StepW` of the blocks in use. -/
theorem frame_live {M M' : MachineState} {g : LHeap} {W : Word → Prop} (hA : AllocAt env.alloc M g lv)
    (hf : FrameW W M M') (hW : ∀ a, W a → sp.toNat ≤ a.toNat ∨ StepW env lv sp a)
    (hst : env.stackLimit.toNat ≤ sp.toNat) :
    ∀ Y ∈ lv, ∀ y : Word, Y.Mem y.toNat → M'.getMem y = M.getMem y := fun Y hY y hy => hf y fun hw => by
  have hb := hA.1.2.2.1.block Y hY
  rw [hA.1.1, hA.1.2.1] at hb
  have hla := env.layout
  have hs := env.stat_le_stack
  rcases hW y hw with h | h
  · simp only [Hole.Mem, Hole.stop] at hy hb; omega
  · exact stepW_live hA hY hy h hY

/-- **Every block in use kept**, from the ghost allocator alone (any memory), by a frame writing the stack from `sp`
or inside `StepW` of blocks `lv'` containing them. -/
theorem frame_liveG {M M' : MachineState} {g : LHeap} {W : Word → Prop} {lv' : List Hole}
    (hg : GhostOk env.alloc g lv) (hf : FrameW W M M') (hW : ∀ a, W a → sp.toNat ≤ a.toNat ∨ StepW env lv' sp a)
    (hst : env.stackLimit.toNat ≤ sp.toNat) :
    ∀ Y ∈ lv, Y ∈ lv' → ∀ y : Word, Y.Mem y.toNat → M'.getMem y = M.getMem y := fun Y hY hY' y hy => hf y fun hw => by
  have hb := hg.2.2.1.block Y hY
  rw [hg.1, hg.2.1] at hb
  have hla := env.layout
  have hs := env.stat_le_stack
  have ho := env.alloc_ok.2.2.1
  simp only [Hole.Mem, Hole.stop] at hy hb
  rcases hW y hw with h | h
  · omega
  · rcases h with h | h | h | ⟨h1, h2, hp⟩
    · omega
    · exact h
    · omega
    · exact hp ⟨Y, hY', by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A frame slot kept** by a frame that never writes it. -/
theorem slot_k {W : Word → Prop} {Ma Mb : MachineState} (hf : FrameW W Ma Mb) {o : Nat}
    (hsp : sp.toNat + o < 2 ^ 64) (hW : ∀ a, W a → a.toNat ≠ sp.toNat + o) :
    Mb.getMem (sp + BitVec.ofNat 64 o) = Ma.getMem (sp + BitVec.ofNat 64 o) :=
  hf _ fun hw => hW _ hw (toNat_add_ofNat hsp)

/-- A step's writes lie below its stack top. -/
theorem stepW_lt (h : StepW env lv sp a) (hst : env.stackLimit.toNat ≤ sp.toNat) : a.toNat < sp.toNat := by
  have hla := env.layout
  have hs := env.stat_le_stack
  rcases h with h | h | h | ⟨h1, h2, -⟩
  · omega
  · exact h.elim
  · omega
  · omega

/-- A heap byte lies below the stack. -/
theorem heap_lt (hst : env.stackLimit.toNat ≤ sp.toNat) (h : a.toNat < env.alloc.top) : a.toNat < sp.toNat := by
  have hla := env.layout
  omega

/-- **A frame slot below the result slots kept** by a frame writing below `sp` or from the result slots on. -/
theorem lo_keep {W : Word → Prop} {Ma Mb : MachineState} (hf : FrameW W Ma Mb)
    (hW : ∀ a, W a → a.toNat < sp.toNat ∨ sp.toNat + 0xb0 ≤ a.toNat) {o : Nat} (ho : o < 0xb0)
    (hsp : sp.toNat + 0xb0 < 2 ^ 64) : Mb.getMem (sp + BitVec.ofNat 64 o) = Ma.getMem (sp + BitVec.ofNat 64 o) :=
  hf _ fun hw => by
    have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
    rcases hW _ hw with h | h <;> rw [e] at h <;> omega

end Rv64mc.ProofF.BytecodeNew.Members
