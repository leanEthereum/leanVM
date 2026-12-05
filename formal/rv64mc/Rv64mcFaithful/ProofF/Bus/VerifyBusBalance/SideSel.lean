/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSel

  **Part B32 of `verify_bus_balance`, what its runs carry** (wave B2), labels 2797 to 2869: from `SInv k`, side `k`'s
  record read, the framework's selectors (`SelectorsC`), the tables' selectors, the shifted fingerprints
  (`ShiftedC`), and `dot`. Each run ends after a call; its state is `SInv`'s at the part's entry (`Gs.h`, at `mC`)
  and a memory agreeing with it off the frame words the part writes (`Wr32`), with the new vectors.

  ## Main definitions

  * `Wr32`, `FSb`: the frame words the part writes
  * `Gs`: what every state of the part keeps
  * `Q0`: the state at label 2826, before the framework's selectors
  * `P1`: the state at label 2830, after them

  ## Main results

  * `gs_init`: `Gs` at the entry
  * `Vx.blk_e`, `Vx.blk_top`, `Vx.blk_fs`: frame addresses
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelBase
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinCall

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Shared.Contracts (eqAboveP)

/-- The scattered frame words part B32 writes. -/
def wr32L : List Nat :=
  [0xc8, 0xd0, 0xd8, 0xe0, 0xe8, 0xf8, 0x100, 0x108, 0x110, 0x118, 0x120, 0x138, 0x148, 0x158, 0x160, 0x168, 0x170,
    0x178]

/-- **The frame words part B32 writes**: `wr32L`, and everything from `beta`'s copy at `0x4c8` on. -/
def Wr32 (c : Nat) : Prop := c ∈ wr32L ∨ 0x4c8 ≤ c

instance : DecidablePred Wr32 := fun c => by unfold Wr32; infer_instance

/-- **The frame words of `wr`** below the saves, as addresses. -/
def FSb (R0 : Reg → Word) (wr : Nat → Prop) (x : Word) : Prop :=
  ∃ c, wr c ∧ c < 0x568 ∧ x.toNat = (spOf R0).toNat + c

/-- Side `k`'s record. -/
abbrev recA (R0 : Reg → Word) (k : Nat) : Word := spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)

/-- Side `k`'s layout. -/
abbrev layA (R0 : Reg → Word) (k : Nat) : Word := spOf R0 + BitVec.ofNat 64 (0x218 + 56 * k)

/-- Side `k`'s tables' placements. -/
abbrev tabOf (l : Model.LayoutRust) (V : Bcv) (fp0 fp1 : List E) (k : Nat) : List Model.PlacementRust :=
  (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.1.tables

/-- Side `k`'s framework placements. -/
abbrev fwOf (l : Model.LayoutRust) (V : Bcv) (fp0 fp1 : List E) (k : Nat) : List Model.PlacementRust :=
  (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.1.framework

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **What every state of part B32 keeps**: `SInv` at the entry (`liveC`, `regsC`, `mC`), the frame, the memory
agreeing with `mC` off `Wr32` and on `SInv`'s blocks, the heap owning `own` besides `SInv`'s with `D` more spent,
the transcript, the side, the allocator's static. -/
structure Gs (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (own : List Hole) (D : Nat) : Prop where
  h : SInv env l t bs live0 R0 m0 τ0 liveC regsC mC bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts
  fr : Fr env live0 R0 m0 regs m
  agr : Agr R0 liveC Wr32 mC m
  heap : HeapAt env live0 τ0 live m (sideOwn bL wb bp bm bk bb bfs bfm bt R0 mC ++ own) (spentTo l bc (17 + k) + D)
  tr : TranscriptAtH env m (R0 .x12) tb bs
  x24 : regs .x24 = BitVec.ofNat 64 k
  alloc : regs .x26 = allocW env ∧ regs .x27 = allocW env + 8#64

/-- **`Q0`, label 2826**: record `k`'s words copied to the frame, the framework's iterator at `sp + 0x520`, record
`k`'s fingerprints' pointer and length, the weights' pointer, the blocks' length and the layout's address in
registers. -/
structure Q0 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) : Prop where
  g : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts liveC regsC mC [] 0
  words : m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k) ∧
    m.getMem (spOf R0 + 0x120#64) = mC.getMem (recA R0 k + 56#64) ∧
    m.getMem (spOf R0 + 0x4c8#64) = mC.getMem (recA R0 k + 64#64) ∧
    m.getMem (spOf R0 + 0x4d0#64) = mC.getMem (recA R0 k + 72#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = mC.getMem (recA R0 k) ∧
    m.getMem (spOf R0 + 0x168#64) = mC.getMem (recA R0 k + 24#64)
  iter : m.getMem (spOf R0 + 0x520#64) = mC.getMem (layA R0 k + 8#64) ∧
    m.getMem (spOf R0 + 0x528#64) = mC.getMem (layA R0 k + 8#64) + mC.getMem (layA R0 k + 16#64) <<< 4 ∧
    m.getMem (spOf R0 + 0x530#64) = spOf R0 + 0x2d8#64
  rg : regs .x18 = layA R0 k ∧ regs .x8 = mC.getMem (recA R0 k + 48#64) ∧
    regs .x9 = mC.getMem (recA R0 k + 32#64) ∧ regs .x21 = mC.getMem (recA R0 k + 8#64) ∧
    regs .x19 = mC.getMem (recA R0 k + 16#64) ∧ regs .x20 = spOf R0 + 0x2d8#64

/-- **`P1`, label 2830**: the framework's selectors `fsel` at `sp + 0x4d8` (owning `fb`, capacity `|framework|`),
record `k`'s words copied to the frame, its fingerprints' pointer and length, the weights' pointer, the blocks'
length and the layout's address in registers. -/
structure P1 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (fb : List Hole) (fsel : List E) : Prop where
  g : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts liveC regsC mC fb
    (allocP (16 * (fwOf l V fp0 fp1 k).length))
  fsel : (fwOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some fsel ∧
    EVecAtH m (spOf R0 + 0x4d8#64) (fsel.map Model.limbs) fb ∧
    m.getMem (spOf R0 + 0x4d8#64) = BitVec.ofNat 64 (fwOf l V fp0 fp1 k).length
  words : m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k) ∧
    m.getMem (spOf R0 + 0x120#64) = mC.getMem (recA R0 k + 56#64) ∧
    m.getMem (spOf R0 + 0x4c8#64) = mC.getMem (recA R0 k + 64#64) ∧
    m.getMem (spOf R0 + 0x4d0#64) = mC.getMem (recA R0 k + 72#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = mC.getMem (recA R0 k) ∧
    m.getMem (spOf R0 + 0x168#64) = mC.getMem (recA R0 k + 24#64)
  rg : regs .x18 = layA R0 k ∧ regs .x8 = mC.getMem (recA R0 k + 48#64) ∧
    regs .x9 = mC.getMem (recA R0 k + 32#64) ∧ regs .x21 = mC.getMem (recA R0 k + 8#64) ∧
    regs .x19 = mC.getMem (recA R0 k + 16#64) ∧ regs .x20 = spOf R0 + 0x2d8#64

/-- **`Q1`, label 2837**: `P1`, the tables' iterator at `sp + 0x520`. -/
structure Q1 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (fb : List Hole) (fsel : List E) : Prop where
  g : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts liveC regsC mC fb
    (allocP (16 * (fwOf l V fp0 fp1 k).length))
  fsel : (fwOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some fsel ∧
    EVecAtH m (spOf R0 + 0x4d8#64) (fsel.map Model.limbs) fb ∧
    m.getMem (spOf R0 + 0x4d8#64) = BitVec.ofNat 64 (fwOf l V fp0 fp1 k).length
  words : m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k) ∧
    m.getMem (spOf R0 + 0x120#64) = mC.getMem (recA R0 k + 56#64) ∧
    m.getMem (spOf R0 + 0x4c8#64) = mC.getMem (recA R0 k + 64#64) ∧
    m.getMem (spOf R0 + 0x4d0#64) = mC.getMem (recA R0 k + 72#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = mC.getMem (recA R0 k) ∧
    m.getMem (spOf R0 + 0x168#64) = mC.getMem (recA R0 k + 24#64)
  iter : m.getMem (spOf R0 + 0x520#64) = mC.getMem (layA R0 k + 32#64) ∧
    m.getMem (spOf R0 + 0x528#64) = mC.getMem (layA R0 k + 32#64) + mC.getMem (layA R0 k + 40#64) <<< 4 ∧
    m.getMem (spOf R0 + 0x530#64) = spOf R0 + 0x2d8#64
  rg : regs .x8 = mC.getMem (recA R0 k + 48#64) ∧ regs .x9 = mC.getMem (recA R0 k + 32#64) ∧
    regs .x21 = mC.getMem (recA R0 k + 8#64) ∧ regs .x19 = mC.getMem (recA R0 k + 16#64)

/-- **`P2`, label 2841**: `P1`, and the tables' selectors `tsel` at `sp + 0x4f0` (owning `tb'`, capacity
`|tables|`). -/
structure P2 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (fb : List Hole) (fsel : List E) (tb' : List Hole)
    (tsel : List E) : Prop where
  g : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts liveC regsC mC
    (fb ++ tb') (allocP (16 * (fwOf l V fp0 fp1 k).length) + allocP (16 * (tabOf l V fp0 fp1 k).length))
  fsel : (fwOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some fsel ∧
    EVecAtH m (spOf R0 + 0x4d8#64) (fsel.map Model.limbs) fb ∧
    m.getMem (spOf R0 + 0x4d8#64) = BitVec.ofNat 64 (fwOf l V fp0 fp1 k).length
  tsel : (tabOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some tsel ∧
    EVecAtH m (spOf R0 + 0x4f0#64) (tsel.map Model.limbs) tb' ∧
    m.getMem (spOf R0 + 0x4f0#64) = BitVec.ofNat 64 (tabOf l V fp0 fp1 k).length
  words : m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k) ∧
    m.getMem (spOf R0 + 0x120#64) = mC.getMem (recA R0 k + 56#64) ∧
    m.getMem (spOf R0 + 0x4c8#64) = mC.getMem (recA R0 k + 64#64) ∧
    m.getMem (spOf R0 + 0x4d0#64) = mC.getMem (recA R0 k + 72#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = mC.getMem (recA R0 k) ∧
    m.getMem (spOf R0 + 0x168#64) = mC.getMem (recA R0 k + 24#64)
  rg : regs .x8 = mC.getMem (recA R0 k + 48#64) ∧ regs .x9 = mC.getMem (recA R0 k + 32#64) ∧
    regs .x21 = mC.getMem (recA R0 k + 8#64) ∧ regs .x19 = mC.getMem (recA R0 k + 16#64)

variable {env l t bs live0 R0 m0 τ0 live regs m}
variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bc : Model.BytecodeRust} {bl bbs : List Hole}

/-- **`Gs` at the entry**: `SInv` itself, nothing more owned or spent. -/
theorem gs_init {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E}
    (h : SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts) :
    Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts live regs m [] 0 :=
  ⟨h, h.fr, Agr.refl, by simpa using h.heap, h.transcript, h.side, h.sd.alloc⟩

/-- A frame word from `sp` as one from `top`. -/
theorem Vx.blk_e (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) (c : Nat) :
    spOf R0 + BitVec.ofNat 64 c = top + BitVec.ofNat 64 (2 ^ 64 - 0x5d0 + c) := by
  rw [V.sp_eq, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- **A word from `top` within the frame** as one from `sp`. -/
theorem Vx.blk_top (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {n : Nat}
    (h1 : 2 ^ 64 - 0x5d0 ≤ n) (h2 : n < 2 ^ 64) :
    top + BitVec.ofNat 64 n = spOf R0 + BitVec.ofNat 64 (n - (2 ^ 64 - 0x5d0)) := by
  rw [Vx.blk_e V, show 2 ^ 64 - 0x5d0 + (n - (2 ^ 64 - 0x5d0)) = n by omega]

/-- A frame word of `Wr32`. -/
theorem Vx.blk_fs (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {c : Nat} (hc : Wr32 c)
    (hc' : c < 0x568) : FSb R0 Wr32 (spOf R0 + BitVec.ofNat 64 c) :=
  ⟨c, hc, hc', V.frame_toNat (by omega)⟩

/-- A word stored at `a + c1` is not read back at `a + c2 ≠ a + c1`. -/
theorem blk_gs_ne {M : MachineState} {a c1 c2 v : Word} (h : c1 ≠ c2) :
    (M.setMem (a + c1) v).getMem (a + c2) = M.getMem (a + c2) :=
  MachineState.getMem_setMem_ne fun e => h (by simpa using e.symm)

/-- **A run's writes as an agreement**: a step's words below the function's `sp` (over `lv`, among the blocks in use
`lvA`) and the frame words of `wr` miss every other frame word and every block of `lv`. -/
theorem Vx.blk_agr (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {lv lvA : List Hole}
    {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g lvA) (hsub : ∀ b ∈ lv, b ∈ lvA)
    {sp' : Word} (hsp : sp'.toNat ≤ (spOf R0).toNat) {wr : Nat → Prop}
    (hf : FrameW (fun x => StepW env lv sp' x ∨ FSb R0 wr x) M M') : Agr R0 lv wr M M' := by
  have hs := V.sp_toNat
  have ht := V.win.top_le
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine ⟨fun c hc hw => hf _ fun hx => ?_, fun b hb y h1 h2 => hf _ fun hx => ?_⟩
  · have e := frame_ofNat hs ht hc
    rcases hx with hx | ⟨c', hw', -, he⟩
    · exact notStep_frame (by omega) hsp (by omega) hx
    · rw [e] at he
      exact hw ((show c = c' by omega) ▸ hw')
  · obtain ⟨c1, c2, -⟩ := allocAt_block hA (hsub b hb)
    simp only [Hole.stop] at h2
    rcases hx with (⟨h3, -⟩ | h3 | ⟨h3, h4⟩ | ⟨-, -, hp⟩) | ⟨c', -, -, he⟩
    · omega
    · exact h3
    · omega
    · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega

/-- **`HeapAt` across writes above the stack limit.** -/
theorem blk_heapFr {own : List Hole} {s : Nat} {M M' : MachineState} {W : Word → Prop}
    (h : HeapAt env live0 τ0 live M own s) (hf : FrameW W M M')
    (hW : ∀ x, W x → env.stackLimit.toNat ≤ x.toNat) :
    HeapAt env live0 τ0 live M' own s := by
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.budget
  have hA' : AllocAt env.alloc M' g live :=
    allocAt_frameW (sp := env.stackLimit) hA hf fun x hx => notStep_frame (Nat.le_refl _) (Nat.le_refl _) (hW x hx)
  exact ⟨h.perm, ⟨τ, g, hA', ho, hhi⟩, ⟨τ, ⟨g, hA', ho, hhi⟩, hτ⟩⟩

/-- **`Gs`'s blocks in use**: `SInv`'s, the entry's and the part's own. -/
theorem Gs.sub {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {own : List Hole} {D : Nat}
    (hG : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      own D) :
    (∀ b ∈ liveC, b ∈ live) ∧ (∀ b ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 mC, b ∈ liveC) ∧
      (∀ b ∈ own, b ∈ live) ∧ ∀ b ∈ live0, b ∈ live := by
  have p1 := hG.h.heap.perm
  have p2 := hG.heap.perm
  refine ⟨fun b hb => p2.symm.subset ?_, fun b hb => p1.symm.subset (List.mem_append_left _ hb),
    fun b hb => p2.symm.subset (List.mem_append_left _ (List.mem_append_right _ hb)),
    fun b hb => p2.symm.subset (List.mem_append_right _ hb)⟩
  rcases List.mem_append.1 (p1.subset hb) with h' | h'
  · exact List.mem_append_left _ (List.mem_append_left _ h')
  · exact List.mem_append_right _ h'

/-- **`Gs` across a run** whose writes are a step's over `lv` (among the blocks in use `lvA`, holding `SInv`'s and
the entry's) and frame words of `wr ⊆ Wr32`, at the new heap `hH`. -/
theorem Vx.gs_run (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {own : List Hole} {D : Nat}
    (hG : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      own D)
    {lv : List Hole} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g lv) (hC : ∀ b ∈ liveC, b ∈ lv)
    (h0 : ∀ b ∈ live0, b ∈ lv) {wr : Nat → Prop} (hwr : ∀ c, wr c → Wr32 c)
    {M' : MachineState} (hf : FrameW (fun x => StepW env lv (spOf R0) x ∨ FSb R0 wr x) m M')
    {live' : List Hole} {regs' : Reg → Word} {own' : List Hole} {D' : Nat}
    (hH : HeapAt env live0 τ0 live' M' (sideOwn bL wb bp bm bk bb bfs bfm bt R0 mC ++ own')
      (spentTo l bc (17 + k) + D'))
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) :
    Gs env l t bs live0 R0 m0 τ0 live' regs' M' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      own' D' := by
  have hs := V.sp_toNat
  have hW : ∀ x, (StepW env lv (spOf R0) x ∨ FSb R0 wr x) → StepW env lv (spOf R0) x ∨
      ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := fun x hx => by
    rcases hx with hx | ⟨c, -, hc, he⟩
    · exact .inl hx
    · exact .inr ⟨by omega, by omega⟩
  have ag := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) hf
  refine ⟨hG.h, V.fr_keep hG.fr hf (fun x hx => (hW x hx).imp_right .inl) h0 (Nat.le_refl _) r2,
    (hG.agr.trans (ag.mono (fun _ h => h) hC) (fun b hb => hb)).mono (fun c hc => hc.elim id (hwr c))
      (fun b hb => hb), hH, V.tr_keep hG.tr hG.fr.proof hA hf hW h0 (Nat.le_refl _), r24.trans hG.x24,
    ⟨r26.trans hG.alloc.1, r27.trans hG.alloc.2⟩⟩

/-- **`Gs` across frame stores** of `Wr32`. -/
theorem Vx.gs_store (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {own : List Hole} {D : Nat}
    (hG : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      own D)
    {M' : MachineState} (hf : FrameW (FSb R0 Wr32) m M') {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) :
    Gs env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      own D := by
  have hs := V.sp_toNat
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hG.heap.budget
  have sb := hG.sub
  refine Vx.gs_run V hG hA sb.1 sb.2.2.2 (fun _ h => h) (hf.mono fun x hx => .inr hx)
    (blk_heapFr hG.heap hf fun x hx => by obtain ⟨c, -, hc, he⟩ := hx; omega) r2 r24 r26 r27

/-- **A frame word outside `Wr32`** kept by `Gs`'s agreement. -/
theorem Gs.word {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {own : List Hole} {D : Nat}
    (hG : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      own D) {c : Nat} (hc : c < 0x5d0) (hw : ¬ Wr32 c) :
    m.getMem (spOf R0 + BitVec.ofNat 64 c) = mC.getMem (spOf R0 + BitVec.ofNat 64 c) := hG.agr.word hc hw

/-- **The layouts kept** by `Gs`. -/
theorem Vx.gs_layouts (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {own : List Hole} {D : Nat}
    (hG : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      own D) : LayoutsAt l (spOf R0) m bL := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have sb := hG.sub
  refine hG.h.layouts.keep (by omega) fun x hx => ?_
  rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
  · obtain ⟨c, hc⟩ : ∃ c, c = x.toNat - (spOf R0).toNat := ⟨_, rfl⟩
    have e : x = spOf R0 + BitVec.ofNat 64 c := by
      apply BitVec.eq_of_toNat_eq
      rw [V.frame_toNat (by omega)]; omega
    have hw : ¬ Wr32 c := by
      simp only [Wr32, wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega
    rw [e]
    exact hG.agr.word (by omega) hw
  · exact hG.agr.2 b (sb.2.1 b (by simp [sideOwn, bpOwn, clOwn, hb])) x h1 (by simpa [Hole.stop] using h2)

/-- **Every placement of side `k` within the point**: the push depth bounds every stacked size
(`VerifyBusBalancePre`), and the point has the push depth's coordinates. -/
theorem Vx.sel_vars (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {B : Bcv}
    {tb : Model.TState} (hc : (chkdRun l bc).run t = some (B, tb)) (w : List E) (b : E) (fp0 fp1 : List E)
    (k : Nat) :
    ∀ pl ∈ (sideArgs l w b fp0 fp1 k).2.1.framework ++ (sideArgs l w b fp0 fp1 k).2.1.tables,
      pl.variableCount ≤ B.mid.pt.length := by
  intro pl hpl
  rw [sideArgs_layout] at hpl
  have hv := busLayout_vars _ _ pl hpl
  have hlm : l.logMemory ≤ busDepth l := V.pre.2.2.2.2.2.2.1
  have hlb : l.logBytecode ≤ busDepth l := V.pre.2.2.2.2.2.2.2.1
  have hbl : ∀ b ∈ l.push ++ l.pull ++ l.count, b.logRows ≤ busDepth l := V.pre.2.2.2.2.2.2.2.2.1
  rw [(chkd_lens hc).2.2.1]
  simp only [List.mem_append, List.mem_map] at hv
  rcases hv with hv | ⟨b', hb', hb⟩
  · split_ifs at hv
    · simp only [fwRows, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv <;> omega
    · simp at hv
  · rw [← hb]
    refine hbl b' ?_
    rcases k with _ | _ | k
    · exact List.mem_append_left _ (List.mem_append_left _ hb')
    · exact List.mem_append_left _ (List.mem_append_right _ hb')
    · exact List.mem_append_right _ hb'

/-- **Side `k`'s framework** has three placements on the push and pull sides, none on the count side. -/
theorem fwOf_len (l : Model.LayoutRust) (V : Bcv) (fp0 fp1 : List E) (k : Nat) :
    (fwOf l V fp0 fp1 k).length = if k < 2 then 3 else 0 := by
  rw [fwOf, sideArgs_layout, Model.busLayoutRust_framework_length]
  split_ifs <;> rfl

/-- **Side `k`'s first selectors fit** below `sideP`'s first term, within `vbbP`. -/
theorem sel_peak1 (l : Model.LayoutRust) (bc : Model.BytecodeRust) {k : Nat} (hk : k < 3) :
    spentTo l bc (17 + k) + (if 16 * (if k < 2 then 3 else 0) = 0 then 0 else
      allocP (16 * (if k < 2 then 3 else 0)) + eqAboveP (busDepth l)) ≤ vbbP l bc := by
  have h1 := spentTo_side l bc hk
  have h2 := spentTo_le l bc (k := 18 + k) (by omega)
  unfold sideP at h1
  simp only [GenF.Layouts.E.byteSize] at h1
  split_ifs at h1 ⊢ <;> omega

/-- **A frame word is in the stack window.** -/
theorem Vx.blk_win (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {c : Nat}
    (hc : c + 8 ≤ 0x5d0) : inWindow (spOf R0 + BitVec.ofNat 64 c) 8 = true := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  have ha := V.win.alloc_ge
  have hst := env.stat_le_stack
  rw [inWindow_iff, V.frame_toNat (by omega)]
  right; constructor <;> omega

/-- **A frame word is 8-aligned.** -/
theorem Vx.blk_al (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {c : Nat}
    (hc : c < 0x5d0) (h8 : c % 8 = 0) : (spOf R0 + BitVec.ofNat 64 c).toNat % 8 = 0 := by
  have hs := V.sp_toNat
  have h16 := V.al
  rw [V.frame_toNat hc]; omega

/-- **Side `k`'s tables' selectors fit** below `sideP`'s second term, above its framework's, within `vbbP`. -/
theorem sel_peak2 (l : Model.LayoutRust) (bc : Model.BytecodeRust) {k : Nat} (hk : k < 3) :
    spentTo l bc (17 + k) + allocP (16 * (if k < 2 then 3 else 0)) +
      (if 16 * (sideBlocks l k).length = 0 then 0 else
        allocP (16 * (sideBlocks l k).length) + eqAboveP (busDepth l)) ≤ vbbP l bc := by
  have h1 := spentTo_side l bc hk
  have h2 := spentTo_le l bc (k := 18 + k) (by omega)
  have hP : ∀ (nf : Nat) (bl : List BusBlock) (d : Nat) (fc : List (List Form) × List (List Nat)) (side : Nat),
      allocP (16 * nf) + (if 16 * bl.length = 0 then 0 else allocP (16 * bl.length) + eqAboveP d) ≤
        sideP side nf d fc bl := by
    intro nf bl d fc side
    unfold sideP
    simp only [GenF.Layouts.E.byteSize]
    rcases bl with _ | ⟨b, bl⟩
    · rw [ite_eq_left rfl, ite_eq_left (by simp)]; omega
    · rw [ite_eq_right (List.cons_ne_nil _ _), ite_eq_right (by simp)]; omega
  have := hP (if k < 2 then 3 else 0) (sideBlocks l k) (busDepth l) (fcAt l k) k
  omega

/-- A frame word of `wr`, below the saves. -/
theorem Vx.blk_fsw (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {wr : Nat → Prop} {c : Nat}
    (hc : wr c) (hc' : c < 0x568) : FSb R0 wr (spOf R0 + BitVec.ofNat 64 c) :=
  ⟨c, hc, hc', V.frame_toNat (by omega)⟩

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.gs_run' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.gs_run

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.sel_peak2' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sel_peak2

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
