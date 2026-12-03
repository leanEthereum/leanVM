/-
  Rv64mcFaithful.ProofF.Multilinear.StackPoint.Cut

  **The states of `Placement::stack_point(&self, point, stack_log)`** (the template
  `GenF.Verifier.Multilinear.Placement.StackPoint`, 95 instructions; a label `k` at template pc `2 k`). The frame is
  112 bytes: `ra`, `s0` to `s8` saved at `top - 8` down to `top - 80` (`pro`); `allocate_first_fit`'s result, then
  the two slices `concat` reads, at `sp = top - 112`. The placement is `pl` (`variables` in `s3`, `index` in `s5`),
  `d = stack_log - variables` in `s2` and `s4`; the selector point `selectorPointRust (index >> variables) d` goes
  into the block `P` of `alignSize (16 d)` bytes (`sel`, its first `k` limbs, `EqAbove/Cut.lean`), which the empty
  case does not allocate (its pointer is the dangling `8`).

  The cut map, with the registers and slots `liveness.py` reports live there
  (`campaign/faithful/contract-fuzz/run_liveness_stack_point.log`):

  * label 27 (the allocation, `entryT`'s hypotheses): `sp`, `s1` (the allocator), `a0`, `a2`, `a3` (`sret`, the
    point), `a4` (`16 d`), `s2` (`d`), `s3` (`variables`), `s5` (`index`), `s9` to `s11`; dead on purpose: `a5` to
    `a7` (the size check's temporaries, overwritten before their next use; `liveness.py` counts `a0` to `a7` used at
    the call), the frame's lowest slots (written by `allocate_first_fit` before they are read).
  * label 55 (`I55`, the selector loop, `k` coordinates written): the above but `a4` (the next high limb's address),
    `a1` (`index >> variables`), `a5` (`k`), `s0` (the block), `s4` (`d`).
  * label 63 (`I63b`, `I63z`): `s0` (the selector's pointer), `s4`, `s2`, `a0`, `a2`, `a3`; dead on purpose: `a4` to
    `a7` (overwritten by `concat`'s arguments or clobbered by the call).
  * label 71 (`I71`, after `concat`): `s0`, `s1`, `s4`, `sp`, `s9` to `s11`; dead on purpose: `a4` to `a7` (the
    free's call counted as using `a0` to `a7`), `a0`, `a1` (written before the free's call; on the `d = 0` path read
    only by the return as its value registers, which the `sret` contract does not state).
  * label 81 (no cut: `tailB` and `tailZ` run through it): `sp`, `s9` to `s11`, and `a0`, `a1` as at label 71.
  * the saved slots `sp + 32` to `sp + 104` are `St`'s `pro` at every label. `s3` and `s5`, stated by `St` at every
    label, are live only up to label 27: stated beyond it on purpose (one frame predicate for every label).

  The log is the pass's plain mode: its `--cuts` mode reads a cut's registers as `r .xN` and its slots as
  `getMem (X.at_ 0xOFF)`, which this file writes `R .xN` and `M.getMem (top + c)`, so the map above is checked by hand.

  ## Main definitions

  * `Fx`, `pro`, `Sv`, `St`, `LocW`, `I55`, `I63b`, `I63z`, `I71`

  ## Main results

  * `pro_saved`, `St.stk`, `St.keep`, `stackPointP_ge`, `not_room`, `offFree_mono`, `kept_slot`, `apart_blk`,
    `post_keep`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqAbove.Cut
import Rv64mcFaithful.ProofF.Shared.Contracts.StackPoint
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mc.GenF.Tmpl.Verifier.Multilinear.Placement.StackPoint

namespace Rv64mc.ProofF.Multilinear.StackPoint

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.Model (Limbs)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared.Contracts (stackPointP StackPointPre ESliceH)
open Rv64mc.ProofF.Multilinear.EqAbove (sel)
open Rv64mc.GenF.Verifier.Multilinear.Placement.StackPoint (Link tmpl)

/-- The fixed facts: the template, its links, the callees' contracts, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needE : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hae : env.alloc = AllocEnv.image
  hF : AffSpecT env p L.allocateFirstFit.idx
  hC : ConcatSliceEC env p L.concat.idx needE
  hD : DeallocSpecTC env p L.deallocate.idx needE
  hO : AbortsH env p L.capacityOverflow.idx needE
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 112 + needE ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- The memory after the prologue: `ra` and `s0` to `s8`. -/
def pro (m : MachineState) (top : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((m.setMem (top + 0xfffffffffffffff8#64) (regs .x1)).setMem (top + 0xfffffffffffffff0#64)
    (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
    (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
    (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64)
    (regs .x22)).setMem (top + 0xffffffffffffffb8#64) (regs .x23)).setMem (top + 0xffffffffffffffb0#64) (regs .x24))

/-- **The saved registers**, read from a memory that agrees with the prologue's on the frame's top `80` bytes. -/
theorem pro_saved {M m0 : MachineState} {top : Word} {regs : Reg → Word} (ht : 80 ≤ top.toNat)
    (hK : ∀ a, top + 0xffffffffffffffb0#64 ≤ a → a.toNat < top.toNat →
      M.getMem a = (pro m0 top regs).getMem a) :
    M.getMem (top + 0xfffffffffffffff8#64) = regs .x1 ∧ M.getMem (top + 0xfffffffffffffff0#64) = regs .x8 ∧
      M.getMem (top + 0xffffffffffffffe8#64) = regs .x9 ∧ M.getMem (top + 0xffffffffffffffe0#64) = regs .x18 ∧
      M.getMem (top + 0xffffffffffffffd8#64) = regs .x19 ∧ M.getMem (top + 0xffffffffffffffd0#64) = regs .x20 ∧
      M.getMem (top + 0xffffffffffffffc8#64) = regs .x21 ∧ M.getMem (top + 0xffffffffffffffc0#64) = regs .x22 ∧
      M.getMem (top + 0xffffffffffffffb8#64) = regs .x23 ∧ M.getMem (top + 0xffffffffffffffb0#64) = regs .x24 := by
  have hle : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 80 → top + 0xffffffffffffffb0#64 ≤ top + c :=
    fun c k hc hk => by rw [BitVec.le_def, toNat_neg (k := 80) rfl ht, toNat_neg hc (by omega)]; omega
  have hlt : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 80 → (top + c).toNat < top.toNat :=
    fun c k hc h0 hk => by rw [toNat_neg hc (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK _ (hle _ 8 rfl (by omega)) (hlt _ 8 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 16 rfl (by omega)) (hlt _ 16 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 24 rfl (by omega)) (hlt _ 24 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 32 rfl (by omega)) (hlt _ 32 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 40 rfl (by omega)) (hlt _ 40 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 48 rfl (by omega)) (hlt _ 48 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 56 rfl (by omega)) (hlt _ 56 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 64 rfl (by omega)) (hlt _ 64 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 72 rfl (by omega)) (hlt _ 72 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 80 rfl (by omega)) (hlt _ 80 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [MachineState.getMem_setMem_eq]

/-- **The frame's top `80` bytes kept by a frame** whose write set misses them. -/
theorem keep_frame {W : Word → Prop} {M M2 m0 : MachineState} {top : Word} {regs : Reg → Word}
    (hK : ∀ a, top + 0xffffffffffffffb0#64 ≤ a → a.toNat < top.toNat → M.getMem a = (pro m0 top regs).getMem a)
    (hF : FrameW W M M2) (ht : 80 ≤ top.toNat)
    (hW : ∀ a, W a → a.toNat < top.toNat - 80 ∨ top.toNat ≤ a.toNat) :
    ∀ a, top + 0xffffffffffffffb0#64 ≤ a → a.toNat < top.toNat → M2.getMem a = (pro m0 top regs).getMem a :=
  fun a ha hb => by
    rw [hF a fun h => ?_, hK a ha hb]
    rw [BitVec.le_def, toNat_neg (k := 80) rfl ht] at ha
    have := hW a h
    omega

/-! ## Arithmetic -/

/-- **`stack_point`'s peak is at least the selector's block.** -/
theorem stackPointP_ge (n d : Nat) : allocP (16 * d) ≤ stackPointP n d := by
  unfold stackPointP; simp only [GenF.Layouts.E.byteSize]; omega

/-- **The selector's block's charge**, `alignSize (16 d)`, for `d > 0`. -/
theorem allocP_pos {d : Nat} (h : 0 < d) : allocP (16 * d) = alignSize (16 * d) := by
  unfold allocP; split_ifs <;> omega

/-- **The selector's block is `16 d` bytes**, a multiple of `8` at least `minSize`. -/
theorem align16 {d : Nat} (h : 0 < d) : alignSize (16 * d) = 16 * d :=
  alignSize_eq (Dvd.intro (2 * d) (by omega)) (by unfold minSize; omega)

/-- **No `Room` for `2^59` selector coordinates or more**, at a heap ending below `2^31`. -/
theorem not_room {ae : AllocEnv} {τ n d : Nat} (ht : ae.top ≤ 0x78000000) (h : 2 ^ 59 ≤ d) :
    ¬ Room ae τ (stackPointP n d) := by
  have h1 := stackPointP_ge n d
  have h2 := le_alignSize (16 * d)
  unfold Room
  rw [allocP_pos (by omega)] at h1
  omega

/-- **`OffFree` for a live set that grows.** -/
theorem offFree_mono {env : EnvH} {live lv : List Hole} {a : Word} {n : Nat} (h : OffFree env live a n)
    (hl : ∀ b ∈ live, b ∈ lv) : OffFree env lv a n := by
  rcases h with h | h | ⟨b, hb, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨b, hl b hb, h1, h2⟩)

/-- **A word the caller keeps, apart from the slot**, is outside the contract's write set with the slot. -/
theorem kept_slot {env : EnvH} {live : List Hole} {regs : Reg → Word} {m0 : MachineState} {a : Word} {n : Nat}
    (h : KeptH env live [] (regs .x2) a n)
    (hs : (regs .x10).toNat + 24 ≤ a.toNat ∨ a.toNat + n ≤ (regs .x10).toNat) :
    ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n →
      ¬ HeapW env live [] (SlotOut GenF.Layouts.Vec.byteSize) regs m0 x := fun x h1 h2 hw => by
  rcases hw with hw | hw | hw
  · exact h x h1 h2 (.inl hw)
  · unfold SlotOut at hw; simp only [GenF.Layouts.Vec.byteSize] at hw; omega
  · exact h x h1 h2 (.inr (.inr hw))

/-- **The write set without the slot within the one with it.** -/
theorem heapW_slot {env : EnvH} {live : List Hole} {regs : Reg → Word} {m0 : MachineState} {a : Word}
    (h : HeapW env live [] (fun _ _ _ => False) regs m0 a) :
    HeapW env live [] (SlotOut GenF.Layouts.Vec.byteSize) regs m0 a := by
  rcases h with h | h | h
  · exact .inl h
  · exact h.elim
  · exact .inr (.inr h)

/-- **The new block is apart from a range inside a block in use at the call.** -/
theorem apart_blk {env : EnvH} {live : List Hole} {τ P A : Nat} {M : MachineState} (hB : Bk env live P A)
    (hH : Hp env live τ P A M) {b : Hole} (hb : b ∈ live) {a n k : Nat} (hn : 0 < n) (h1 : b.addr ≤ a)
    (h2 : a + n ≤ b.addr + b.size) (hk : k ≤ A) (hk0 : 0 < k) : P + k ≤ a ∨ a + n ≤ P := by
  by_contra hc
  have hx := blk_not_prot hB hH (x := max P a) (by omega) (by omega)
  exact hx ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The placement at `a1` and the point's slice**, kept by the caller and apart from the slot, kept in a memory
framed by the contract's write set with the slot. -/
theorem post_keep {env : EnvH} {live : List Hole} {τ : Nat} {regs : Reg → Word} {m0 M : MachineState}
    {pl : Model.PlacementRust} {pt : List E} {stackLog : Nat}
    (hpre : StackPointPre env pl pt stackLog live [] τ regs m0)
    (hF : FrameW (HeapW env live [] (SlotOut GenF.Layouts.Vec.byteSize) regs m0) m0 M) :
    PlacementAtH M (regs .x11) pl ∧ ESliceH env (regs .x2) (regs .x12) (regs .x13) pt M := by
  obtain ⟨-, -, hpl, ha8, hrd, hkp, hsl, hkpt, -, -, -, -, hapl, hapt⟩ := hpre
  obtain ⟨-, -, hwt⟩ := EqAbove.readOk16 hrd ha8
  have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
  simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.Placement.byteSize] at hapl
  have hk := kept_slot (m0 := m0) hkp (by simp only [GenF.Layouts.Placement.byteSize]; omega)
  refine ⟨EqAbove.placement_frame hpl hF (hk _ (by simp) (by simp [GenF.Layouts.Placement.byteSize])) (hk _ ?_ ?_),
    ?_⟩
  · show (regs .x11).toNat ≤ (regs .x11 + 8#64).toNat
    omega
  · show (regs .x11 + 8#64).toNat < _
    simp only [GenF.Layouts.Placement.byteSize]
    omega
  · refine EqAbove.eslice_frame hsl hF (fun a h1 h2 => ?_) le_rfl
    rcases hapt with h | h
    · subst h; simp at h2; omega
    · exact kept_slot hkpt (by simp only [GenF.Layouts.Vec.byteSize] at h; omega) a h1 (by simpa using h2)

/-! ## The states -/

/-- **The callee-saved registers the code never writes**, `s9` to `s11`, as at the entry. -/
def Sv (regs R : Reg → Word) : Prop := R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- **Every state after the prologue**: `sp`, `variables` in `s3`, `index` in `s5`, the allocator's static in `s1`,
`s9` to `s11` as at the entry; the saved words, the frame since the entry (with the write set `O` beyond the stack
and the heap: nothing before `concat`, the slot after), the static data, the code. -/
def St (env : EnvH) (L : Link) (top : Word) (live : List Hole) (O : (Reg → Word) → MachineState → Word → Prop)
    (pl : Model.PlacementRust) (regs : Reg → Word) (m0 : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff90#64 ∧ R .x19 = BitVec.ofNat 64 pl.variableCount ∧ R .x21 = pl.index ∧
    R .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ∧ Sv regs R ∧
    (∀ a, top + 0xffffffffffffffb0#64 ≤ a → a.toNat < top.toNat → M.getMem a = (pro m0 top regs).getMem a) ∧
    FrameW (HeapW env live [] O regs m0) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- **`St` kept by writes to the stack below the saved words.** -/
theorem St.stk {env : EnvH} {L : Link} {top : Word} {live : List Hole}
    {O : (Reg → Word) → MachineState → Word → Prop}
    {pl : Model.PlacementRust} {regs : Reg → Word} {m0 : MachineState} {R R' : Reg → Word} {M M' : MachineState}
    {W : Word → Prop} (hS : St env L top live O pl regs m0 R M) (hr2 : regs .x2 = top) (ht : 80 ≤ top.toNat)
    (hF : FrameW W M M') (hW : ∀ a, W a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 80)
    (hc : M'.code = M.code) (hs : env.Static M') (h2 : R' .x2 = top + 0xffffffffffffff90#64)
    (h19 : R' .x19 = BitVec.ofNat 64 pl.variableCount) (h21 : R' .x21 = pl.index)
    (h9 : R' .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (hsv : Sv regs R') : St env L top live O pl regs m0 R' M' := by
  obtain ⟨-, -, -, -, -, hkeep, hF0, -, hc0⟩ := hS
  refine ⟨h2, h19, h21, h9, hsv, keep_frame hkeep hF ht fun a h => .inl (hW a h).2, ?_, hs, hc.trans hc0⟩
  exact FrameW.trans hF0 hF fun a hx => HeapW.stack (hW a hx).1 (by rw [hr2]; have := hW a hx; omega)

/-- **What the loop body writes**: the callees' stacks below the saved words, and the block. -/
def LocW (env : EnvH) (top : Word) (P A : Nat) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 80) ∨ (P ≤ a.toNat ∧ a.toNat < P + A)

/-- **`St` and the block kept by writes in `LocW`.** -/
theorem St.keep {env : EnvH} {L : Link} {top : Word} {live : List Hole} {τ : Nat} {pl : Model.PlacementRust}
    {regs : Reg → Word} {m0 : MachineState} {P A : Nat} {R R' : Reg → Word} {M M' : MachineState}
    {W : Word → Prop} (hS : St env L top live (fun _ _ _ => False) pl regs m0 R M) (hB : Bk env live P A)
    (hH : Hp env live τ P A M) (hroom : env.stackLimit.toNat + 112 ≤ top.toNat) (hr2 : regs .x2 = top)
    (hF : FrameW W M M') (hWL : ∀ a, W a → LocW env top P A a) (hc : M'.code = M.code) (hs : env.Static M')
    (h2 : R' .x2 = top + 0xffffffffffffff90#64) (h19 : R' .x19 = BitVec.ofNat 64 pl.variableCount)
    (h21 : R' .x21 = pl.index) (h9 : R' .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (hsv : Sv regs R') :
    St env L top live (fun _ _ _ => False) pl regs m0 R' M' ∧ Hp env live τ P A M' := by
  obtain ⟨-, -, -, -, -, hkeep, hF0, -, hc0⟩ := hS
  obtain ⟨g, hA, hhi⟩ := hH
  obtain ⟨hB0, hB1, -, -⟩ := id hB
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hok := env.alloc_ok.2.2.1
  refine ⟨⟨h2, h19, h21, h9, hsv, fun a ha hb => ?_, ?_, hs, hc.trans hc0⟩, g, ?_, hhi⟩
  · rw [hF a fun hx => ?_]
    · exact hkeep a ha hb
    · rw [BitVec.le_def, BitVec.toNat_add] at ha
      have : (0xffffffffffffffb0#64 : Word).toNat = 2 ^ 64 - 80 := rfl
      rcases hWL a hx with h | h <;> omega
  · refine FrameW.trans hF0 hF fun a hx => ?_
    rcases hWL a hx with h | h
    · exact HeapW.stack (by omega) (by rw [hr2]; omega)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, blk_not_prot hB ⟨g, hA, hhi⟩ h.1 h.2⟩))
  · refine allocAt_keep' hA hF fun a hx => ?_
    rcases hWL a hx with h | h
    · exact ⟨by omega, fun h' hh hm => by have := hole_free hA.1 hh hm; omega⟩
    · exact ⟨by omega, blk_not_hole hA h.1 h.2⟩

/-- **Label 55, the selector loop's head**, `k` coordinates written (`k < d`): the block in `s0`, `d` in `s2` and
`s4`, `sret` and the point in `a0`, `a2`, `a3`, `index >> variables` in `a1`, `k` in `a5`, the next coordinate's high
limb's address in `a4`; the block with the selector point's first `k` coordinates. -/
def I55 (env : EnvH) (L : Link) (top : Word) (live : List Hole) (τ : Nat) (pl : Model.PlacementRust) (stackLog : Nat)
    (regs : Reg → Word) (m0 : MachineState) (P k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  k < stackLog - pl.variableCount ∧ stackLog - pl.variableCount < 2 ^ 59 ∧
    Bk env live P (alignSize (16 * (stackLog - pl.variableCount))) ∧
    Hp env live τ P (alignSize (16 * (stackLog - pl.variableCount))) M ∧
    St env L top live (fun _ _ _ => False) pl regs m0 R M ∧ R .x8 = BitVec.ofNat 64 P ∧
    R .x18 = BitVec.ofNat 64 (stackLog - pl.variableCount) ∧
    R .x20 = BitVec.ofNat 64 (stackLog - pl.variableCount) ∧
    R .x10 = regs .x10 ∧ R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧
    R .x11 = pl.index >>> (pl.variableCount % 64) ∧
    R .x15 = BitVec.ofNat 64 k ∧ R .x14 = BitVec.ofNat 64 (P + 16 * k + 8) ∧
    BufAt M P (sel (pl.index >>> (pl.variableCount % 64)) k)

/-- **Label 63 with the block**: the whole selector point in it. -/
def I63b (env : EnvH) (L : Link) (top : Word) (live : List Hole) (τ : Nat) (pl : Model.PlacementRust)
    (stackLog : Nat) (regs : Reg → Word) (m0 : MachineState) (P : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  0 < stackLog - pl.variableCount ∧ stackLog - pl.variableCount < 2 ^ 59 ∧
    Bk env live P (alignSize (16 * (stackLog - pl.variableCount))) ∧
    Hp env live τ P (alignSize (16 * (stackLog - pl.variableCount))) M ∧
    St env L top live (fun _ _ _ => False) pl regs m0 R M ∧ R .x8 = BitVec.ofNat 64 P ∧
    R .x18 = BitVec.ofNat 64 (stackLog - pl.variableCount) ∧
    R .x20 = BitVec.ofNat 64 (stackLog - pl.variableCount) ∧
    R .x10 = regs .x10 ∧ R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧
    BufAt M P (sel (pl.index >>> (pl.variableCount % 64)) (stackLog - pl.variableCount))

/-- **Label 63 without a block** (`d = 0`): the dangling pointer `8` in `s0`; the ghost allocator as at the entry. -/
def I63z (env : EnvH) (L : Link) (top : Word) (live : List Hole) (τ : Nat) (pl : Model.PlacementRust)
    (stackLog : Nat) (regs : Reg → Word) (m0 : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  stackLog - pl.variableCount = 0 ∧ (∃ g, AllocAt env.alloc M g live ∧ g.list.hi ≤ τ) ∧
    St env L top live (fun _ _ _ => False) pl regs m0 R M ∧ R .x8 = 8#64 ∧ R .x18 = 0#64 ∧ R .x20 = 0#64 ∧
    R .x10 = regs .x10 ∧ R .x12 = regs .x12 ∧ R .x13 = regs .x13

/-- **Label 71, after `concat`**, entered with the blocks `lv1` in use and the top at most `τ1`: the selector's
pointer `q` in `s0`, `d` in `s4`; the allocator with `lv2` in use, `concat`'s new blocks `bufs` and `lv1`, and the
result `Model.PlacementRust.stackPoint` at `sret`. -/
def I71 (env : EnvH) (L : Link) (top : Word) (live : List Hole) (pl : Model.PlacementRust) (pt : List E)
    (stackLog : Nat) (regs : Reg → Word) (m0 : MachineState) (lv1 : List Hole) (τ1 : Nat) (q : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  St env L top live (SlotOut GenF.Layouts.Vec.byteSize) pl regs m0 R M ∧ R .x8 = q ∧
    R .x20 = BitVec.ofNat 64 (stackLog - pl.variableCount) ∧
    ∃ g lv2 bufs, AllocAt env.alloc M g lv2 ∧ lv2.Perm (bufs ++ lv1) ∧
      (∀ b ∈ bufs, b ∉ lv1 ∧ b.stop ≤ τ1 + allocP (16 * (pt.length + (stackLog - pl.variableCount)))) ∧
      EVecAtH M (regs .x10) ((pl.stackPoint pt stackLog).map Model.limbs) bufs

end Rv64mc.ProofF.Multilinear.StackPoint
