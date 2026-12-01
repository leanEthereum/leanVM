/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.Defs

  What every cut of `block_members`' second half (labels 577 to 801 of `Bytecode::new`) carries besides its own
  registers and blocks: the fixed registers (`sp`, the allocator's static and `HoleList`, `starts`' size 2056 of the
  first sort), the function's fixed slots (`Fr`), the outer loop's slots kept to the block's exit (`0x40`, `0x30`,
  `0x38`), the input words, and the memory kept since the region's entry outside `WrN` (`Cm`). The region writes the
  frame only at the slots `0x50` and `0x58` and the result slots from `0xb0` (`SlotOk`), so a step whose write set is
  inside `WrN` and `SlotOk` keeps `Cm` (`Cm.keep`). A stop is accepted only where the block's model trace
  `blockMembersT` fails (`Stp`).

  ## Main definitions

  * `Stp`, `SlotOk`, `Cm`

  ## Main results

  * `slot_keep`, `Cm.keep`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mcFaithful.ProofF.BytecodeNew.Members.Model
import Rv64mcFaithful.ProofF.BytecodeNew.Head
import Rv64mc.TacticH.SymTH
import Rv64mc.Proof.Bytecode.BytecodeNewW.Base

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap

/-- **The region's stop**: `a0 = 2` only where block `b`'s model trace from the block's entry list fails. -/
def Stp (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (b : List Word) (h₀ : LHeap) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 → blockMembersT b h₀.list = none → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
    Q ⟨fr :: st, r', m'⟩

/-- A write that keeps the fixed slots `0x08` to `0x78` but `0x20`, `0x50` and `0x58`. -/
def SlotOk (sp a : Word) : Prop :=
  a.toNat < sp.toNat + 8 ∨ sp.toNat + 0x80 ≤ a.toNat ∨ a.toNat = sp.toNat + 0x20 ∨ a.toNat = sp.toNat + 0x50 ∨
    a.toNat = sp.toNat + 0x58

/-- A fixed slot kept by a frame inside `SlotOk`. -/
theorem slot_keep {W : Word → Prop} {M M' : MachineState} {sp : Word} (hf : FrameW W M M')
    (hW : ∀ a, W a → SlotOk sp a) (hsp : sp.toNat + 0x80 < 2 ^ 64) {o : Nat} (h8 : 8 ≤ o) (h80 : o < 0x80)
    (h20 : o ≠ 0x20) (h50 : o ≠ 0x50) (h58 : o ≠ 0x58) :
    M'.getMem (sp + BitVec.ofNat 64 o) = M.getMem (sp + BitVec.ofNat 64 o) :=
  hf _ fun hw => by
    have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
    rcases hW _ hw with h | h | h | h | h <;> rw [e] at h <;> omega

/-- **What every cut of the region carries**: the fixed registers and slots, the input, the frame since `M0`. -/
structure Cm (env : EnvH) (sp res base bp : Word) (ws : List Word) (bi : Nat) (E : List Hole) (M0 : MachineState)
    (R : Reg → Word) (M : MachineState) : Prop where
  r2 : R .x2 = sp
  r9 : R .x9 = BitVec.ofNat 64 env.alloc.heap
  r8 : R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64
  r19 : R .x19 = 2056#64
  fr : Fr sp res ws bp M
  s40 : M.getMem (sp + 0x40#64) = BitVec.ofNat 64 bi
  s30 : M.getMem (sp + 0x30#64) = baseAt base bi + BitVec.ofNat 64 (8 * (blk ws bi).length)
  s38 : M.getMem (sp + 0x38#64) = BitVec.ofNat 64 (ws.length - 16384 * bi - (blk ws bi).length)
  inp : InputAt env sp E M base ws
  frm : FrameW (WrN env sp E) M0 M
  st : env.Static M
  code : M.code = M0.code

/-- **`Cm` kept** by a step writing inside `WrN` and `SlotOk`, the fixed registers kept. -/
theorem Cm.keep {env : EnvH} {sp res base bp : Word} {ws : List Word} {bi : Nat} {E : List Hole}
    {M0 M M' : MachineState} {R R' : Reg → Word} {W : Word → Prop} (h : Cm env sp res base bp ws bi E M0 R M)
    (hf : FrameW W M M') (hW : ∀ a, W a → WrN env sp E a ∧ SlotOk sp a) (hal : sp.toNat % 16 = 0)
    (htop : sp.toNat + 0xc8 ≤ 0xc0000000) (r2 : R' .x2 = sp) (r9 : R' .x9 = BitVec.ofNat 64 env.alloc.heap)
    (r8 : R' .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64) (r19 : R' .x19 = 2056#64) (hst : env.Static M')
    (hc : M'.code = M.code) : Cm env sp res base bp ws bi E M0 R' M' := by
  have hs : ∀ o, 8 ≤ o → o < 0x80 → o ≠ 0x20 → o ≠ 0x50 → o ≠ 0x58 →
      M'.getMem (sp + BitVec.ofNat 64 o) = M.getMem (sp + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 h4 h5 => slot_keep hf (fun a ha => (hW a ha).2) (by omega) h1 h2 h3 h4 h5
  refine ⟨r2, r9, r8, r19, h.fr.keep (by omega) (by omega) fun o ho => ?_, (hs 0x40 (by omega) (by omega)
    (by omega) (by omega) (by omega)).trans h.s40, (hs 0x30 (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans h.s30, (hs 0x38 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h.s38,
    h.inp.keep (fun _ hb => hb) (hf.mono fun a ha => (hW a ha).1),
    h.frm.trans hf fun a ha => (hW a ha).1, hst, hc.trans h.code⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hs _ (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Two blocks in use, distinct, are apart. -/
theorem live_disj : ∀ {lv : List Hole}, lv.Pairwise Disj → ∀ {X c : Hole}, X ∈ lv → c ∈ lv → c ≠ X → Disj X c
  | [], _, _, _, hX, _, _ => absurd hX List.not_mem_nil
  | y :: t, h, X, c, hX, hc, hne => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 hX with eX | hX <;> rcases List.mem_cons.1 hc with ec | hc
    · exact absurd (ec.trans eX.symm) hne
    · rw [eX]; exact h1 c hc
    · rw [ec]; exact (h1 X hX).symm
    · exact live_disj h2 hX hc hne

/-- **A byte of a block `X` in use besides `E`**: inside the region's write set, apart from the allocator's
static, from every hole and from every other block in use. -/
theorem in_blk {env : EnvH} {M : MachineState} {g : LHeap} {lv E : List Hole} {sp : Word} {X : Hole} {a : Word}
    (hA : AllocAt env.alloc M g lv) (hX : X ∈ lv) (hXE : X ∉ E) (hE : ∀ b ∈ E, b ∈ lv)
    (hst : env.stackLimit.toNat ≤ sp.toNat) (ha : X.Mem a.toNat) :
    WrN env sp E a ∧ SlotOk sp a ∧ ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (∀ c ∈ g.list.holes, ¬ c.Mem a.toNat) ∧ ∀ c ∈ lv, c ≠ X → ¬ c.Mem a.toNat := by
  obtain ⟨⟨hbot, htp, hcan, -⟩, -⟩ := hA
  have hb := hcan.block X hX
  rw [hbot, htp] at hb
  have hl := env.layout
  have hs := env.stat_le_stack
  have ho := env.alloc_ok.2.2.1
  have hd := hcan.disj
  have hlv := (List.pairwise_append.1 hd).2.1
  have hx : env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top := by
    simp only [Hole.Mem, Hole.stop] at ha hb; omega
  have hoth : ∀ c ∈ lv, c ≠ X → ¬ c.Mem a.toNat := fun c hc hne => (live_disj hlv hX hc hne).not_mem ha
  refine ⟨.inr (.inr ⟨hx.1, hx.2, fun c hc => hoth c (hE c hc) fun e => hXE (e ▸ hc)⟩), .inl (by omega),
    fun h => by omega, fun c hc hm => ?_, hoth⟩
  exact ((List.pairwise_append.1 hd).2.2 c hc X hX).not_mem hm ha

/-- **A block has at most `2^14` words.** -/
theorem blk_length_le (ws : List Word) (i : Nat) : (blk ws i).length ≤ 16384 := by
  unfold blk
  by_cases h : i < (Model.chunksW 16384 ws).length
  · rw [List.getD_eq_getElem _ _ h, Rv64mc.Proof.Bytecode.BytecodeNewW.chunksW_getElem ws h,
      Rv64mc.Proof.Bytecode.BytecodeNewW.chunk_length]
    omega
  · rw [List.getD_eq_default _ _ (by omega)]; simp

/-- **A step's write set misses the stack from its top**. -/
theorem stepW_not {env : EnvH} {lv : List Hole} {sp' a : Word} (h : StepW env lv sp' a)
    (hsp : sp'.toNat ≤ a.toNat) (hst : env.stackLimit.toNat ≤ a.toNat) : False := by
  have hl := env.layout
  have hs := env.stat_le_stack
  rcases h with h | h | h | ⟨h1, h2, -⟩
  · omega
  · exact h
  · omega
  · omega

/-- **A step's write set misses every block it keeps.** -/
theorem stepW_live {env : EnvH} {M : MachineState} {g : LHeap} {lv lv' : List Hole} {sp' y : Word} {X : Hole}
    (hA : AllocAt env.alloc M g lv) (hX : X ∈ lv) (hy : X.Mem y.toNat) (h : StepW env lv' sp' y) (hl : X ∈ lv') :
    False := by
  obtain ⟨⟨hbot, htp, hcan, -⟩, -⟩ := hA
  have hb := hcan.block X hX
  rw [hbot, htp] at hb
  have hla := env.layout
  have hs := env.stat_le_stack
  have ho := env.alloc_ok.2.2.1
  simp only [Hole.Mem, Hole.stop] at hy hb
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · omega
  · exact h
  · omega
  · exact hp ⟨X, hl, by simp, hy⟩

/-- **A step's write set inside the region's**: the step's stack at most `sp`, every block of `E` still in use. -/
theorem stepW_sub {env : EnvH} {lv E : List Hole} {sp sp' a : Word} (h : StepW env lv sp' a)
    (hsp : sp'.toNat ≤ sp.toNat) (hE : ∀ b ∈ E, b ∈ lv) (hst : env.stackLimit.toNat ≤ sp.toNat) :
    WrN env sp E a ∧ SlotOk sp a := by
  have hl := env.layout
  have hs := env.stat_le_stack
  rcases StepW.mono h hE hsp with h | h | h | ⟨h1, h2, hp⟩
  · exact ⟨.inl ⟨h.1, by omega⟩, .inl (by omega)⟩
  · exact h.elim
  · exact ⟨.inr (.inl h), .inl (by omega)⟩
  · exact ⟨.inr (.inr ⟨h1, h2, fun b hb hm => hp ⟨b, hb, by simp, hm⟩⟩), .inl (by omega)⟩

/-- **A store loop's frame inside block `X` in use** (`n ≤ X.size` bytes from its start, `X` not one of `E`): the
allocator kept, the writes inside the region's write set, every other block in use kept. -/
theorem blk_frame {env : EnvH} {M M' : MachineState} {g : LHeap} {lv E : List Hole} {sp : Word} {X : Hole} {n : Nat}
    (hA : AllocAt env.alloc M g lv) (hX : X ∈ lv) (hXE : X ∉ E) (hE : ∀ b ∈ E, b ∈ lv)
    (hst : env.stackLimit.toNat ≤ sp.toNat) (hn : n ≤ X.size) (hf : FrameW (blkW X.addr n) M M') :
    AllocAt env.alloc M' g lv ∧ (∀ a, blkW X.addr n a → WrN env sp E a ∧ SlotOk sp a) ∧
      ∀ Y ∈ lv, Y ≠ X → ∀ y : Word, Y.Mem y.toNat → M'.getMem y = M.getMem y := by
  have hm : ∀ a, blkW X.addr n a → X.Mem a.toNat := fun a ha => by
    unfold blkW at ha; simp only [Hole.Mem, Hole.stop]; omega
  refine ⟨allocAt_keep' hA hf fun a ha => ?_, fun a ha => ?_, fun Y hY hne y hy => hf y fun hw => ?_⟩
  · obtain ⟨-, -, h1, h2, -⟩ := in_blk (sp := sp) hA hX hXE hE hst (hm a ha)
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := in_blk (sp := sp) hA hX hXE hE hst (hm a ha)
    exact ⟨h1, h2⟩
  · obtain ⟨-, -, -, -, h5⟩ := in_blk (sp := sp) hA hX hXE hE hst (hm y hw)
    exact h5 Y hY hne hy

/-- **A call's or an inlined step's frame over `StepW`** from the blocks `lv` in use: every block of `lv` kept, every
stack word from `sp` kept. -/
theorem step_frame {env : EnvH} {M M' : MachineState} {g : LHeap} {lv : List Hole} {sp : Word}
    (hA : AllocAt env.alloc M g lv) (hf : FrameW (StepW env lv sp) M M') (hst : env.stackLimit.toNat ≤ sp.toNat) :
    (∀ Y ∈ lv, ∀ y : Word, Y.Mem y.toNat → M'.getMem y = M.getMem y) ∧
      ∀ y : Word, sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y :=
  ⟨fun Y hY y hy => hf y fun hw => stepW_live hA hY hy hw hY,
    fun y hy => hf y fun hw => stepW_not hw hy (by omega)⟩

/-- **The members kept**: their buffer `⟨q, sz⟩` (at least `32 |ms|` bytes) and their positions' blocks in use and
kept. -/
theorem res_keep {env : EnvH} {M M' : MachineState} {g : LHeap} {lv : List Hole} {q : Word}
    {ms : List (Word × List (BitVec 16))} {pbs : List Hole} {sz : Nat} (hR : ResultAt M q ms pbs)
    (hA : AllocAt env.alloc M g lv) (hsub : ∀ b ∈ (⟨q.toNat, sz⟩ :: pbs : List Hole), b ∈ lv)
    (hsz : 32 * ms.length ≤ sz)
    (hk : ∀ Y ∈ (⟨q.toNat, sz⟩ :: pbs : List Hole), ∀ y : Word, Y.Mem y.toNat → M'.getMem y = M.getMem y) :
    ResultAt M' q ms pbs := by
  obtain ⟨⟨hbot, htp, hcan, -⟩, -⟩ := hA
  have hle : env.alloc.top < 2 ^ 64 := by have := env.layout; have := env.staticLo.isLt; omega
  refine hR.keep (fun b hb => ?_) fun y hy => ?_
  · have h := hcan.block b (hsub b (List.mem_cons_of_mem _ hb))
    rw [hbot, htp] at h
    simp only [Hole.stop] at h
    exact ⟨Nat.mod_eq_zero_of_dvd h.2.1, by omega⟩
  · rcases hy with hy | ⟨b, hb, hy⟩
    · exact hk _ (List.mem_cons_self ..) y ⟨hy.1, by simp only [Hole.stop]; omega⟩
    · exact hk b (List.mem_cons_of_mem _ hb) y hy

/-- No member. -/
theorem res_nil {M : MachineState} {q : Word} : ResultAt M q [] [] :=
  ⟨rfl, by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact q.isLt, fun _ h => absurd h (by simp)⟩

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.Cm.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.Cm.keep
