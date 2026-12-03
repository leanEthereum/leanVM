/-
  Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Cut

  **The states of `stack_offsets(sizes)`** (the template `GenF.Verifier.Multilinear.StackOffsets`, 137 instructions;
  a label `k` at template pc `2 k`). The frame is 80 bytes: `ra`, `s0` to `s5` saved at `top - 8` down to `top - 56`
  (`pro`), `allocate_first_fit`'s result at `sp` (pointer, alignment word, size). The sizes are `ws` (`Ar`: at `a1`,
  kept by the call, their count in `a2`); the offsets' buffer is the block `P` of `alignSize (8 n)` bytes.

  The cut points: label 126 (`I126`, the maximum's loop, `j` sizes read), label 39 (`I39`, the passes over the sizes
  above `k` done), label 52 (`I52`, inside the pass over `s`), label 58 (`I58`, every pass done), label 108 (`I108`,
  the result's words in registers, the offsets in their buffer, which the empty case does not allocate). The Model's
  states are `StackOffsetsW`'s `stF`, `stIn` (imported).

  ## Main definitions

  * `Fx`, `Ar`, `pro`, `Bk`, `Hp`, `St`, `LocW`, `I126`, `I39`, `I52`, `I47`, `I58`, `I108`

  ## Main results

  * `Ar.of_pre`, `St.sz`, `St.keep`, `blk_not_prot`, `blk_not_hole`, `WordsAt.frame`, `step_skip`, `step_hit`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.BytecodeNew.Defs
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.StackWords
import Rv64mc.Proof.Multilinear.StackOffsetsW.Vals
import Rv64mc.GenF.Tmpl.Verifier.Multilinear.StackOffsets
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.BytecodeNew (MemsetH)
open Rv64mc.ProofF.Shared.Contracts (stackOffsetsP StackOffsetsPre)
open Rv64mc.Proof.Multilinear.StackOffsetsW (stF stIn init big)
open Rv64mc.GenF.Verifier.Multilinear.StackOffsets (Link tmpl)

/-- The fixed facts: the template, its links, the callees' contracts, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needM : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hae : env.alloc = AllocEnv.image
  hF : AffSpecT env p L.allocateFirstFit.idx
  hM : MemsetH env p L.memset.idx needM
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 80 + needM ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- **The sizes `ws`** at `a1`, their count in `a2`, kept by the call (`KeptH`), their bytes below `2^32`. -/
structure Ar (env : EnvH) (live : List Hole) (regs : Reg → Word) (m0 : MachineState) (ws : List Word) : Prop where
  len : regs .x12 = BitVec.ofNat 64 ws.length
  sz : ∀ k (h : k < ws.length), m0.getMem (regs .x11 + BitVec.ofNat 64 (8 * k)) = ws[k]
  lt : (regs .x11).toNat + 8 * ws.length < 2 ^ 64
  small : 8 * ws.length < 2 ^ 32
  kept : KeptH env live [] (regs .x2) (regs .x11) (8 * ws.length)
  win : ∀ k, k < ws.length → inWindow (regs .x11 + BitVec.ofNat 64 (8 * k)) 8 = true ∧
    (regs .x11 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0

/-- The sizes as words. -/
abbrev wsOf (ns : List Nat) : List Word := ns.map (BitVec.ofNat 64)

theorem ns_wsOf {ns : List Nat} (h : ∀ k (h : k < ns.length), ns[k] < 2 ^ 64) :
    Proof.Multilinear.StackOffsetsW.ns (wsOf ns) = ns := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (h k (by simpa using h1))

/-- **`Ar` from the contract's precondition.** -/
theorem Ar.of_pre {env : EnvH} {ns : List Nat} {live own : List Hole} {τ : Nat} {regs : Reg → Word}
    {m0 : MachineState} (h : StackOffsetsPre env ns live own τ regs m0) : Ar env live regs m0 (wsOf ns) := by
  obtain ⟨rfl, -, ⟨hl, hlt, hel, hw⟩, hK, -⟩ := h
  have hu : usizeBytes = 8 := rfl
  simp only [hu] at hlt hel hw hK
  refine ⟨by simpa using hl, fun k hk => ?_, by simpa using hlt, ?_, by simpa using hK, fun k hk => ?_⟩
  · simp only [List.length_map] at hk
    simp only [List.getElem_map]
    exact (hel k hk).2
  · simp only [List.length_map]
    rcases hw with h0 | ⟨-, hwin, -⟩
    · simp [h0]
    · rcases inWindow_iff.1 hwin with h | h <;> omega
  · simp only [List.length_map] at hk hlt
    rcases hw with h0 | ⟨hal, hwin, -⟩
    · simp [h0] at hk
    · have e := toNat_add_ofNat (a := regs .x11) (k := 8 * k) (by omega)
      rw [e, inWindow_iff]
      refine ⟨?_, by omega⟩
      rcases inWindow_iff.1 hwin with h | h <;> omega

theorem Ar.x12 {env : EnvH} {live : List Hole} {regs : Reg → Word} {m0 : MachineState} {ws : List Word}
    (h : Ar env live regs m0 ws) : (regs .x12).toNat = ws.length := by
  rw [h.len, BitVec.toNat_ofNat]; have := h.small; omega

/-- The memory after the prologue: `ra` and `s0` to `s5`. -/
def pro (m : MachineState) (top : Word) (regs : Reg → Word) : MachineState :=
  ((((((m.setMem (top + 0xfffffffffffffff8#64) (regs .x1)).setMem (top + 0xfffffffffffffff0#64)
    (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
    (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
    (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)

/-! ## The block and the states -/

/-- **The block's place**: in the heap, 8-aligned, not in use at the call. -/
def Bk (env : EnvH) (live : List Hole) (P A : Nat) : Prop :=
  env.alloc.bottom ≤ P ∧ P + A ≤ env.alloc.top ∧ P % 8 = 0 ∧ (⟨P, A⟩ : Hole) ∉ live

/-- **The ghost allocator with the block in use**, the top at most `τ + A`. -/
def Hp (env : EnvH) (live : List Hole) (τ P A : Nat) (M : MachineState) : Prop :=
  ∃ g, AllocAt env.alloc M g (⟨P, A⟩ :: live) ∧ g.list.hi ≤ τ + A

/-- **The block is in no block in use at the call.** -/
theorem blk_not_prot {env : EnvH} {live : List Hole} {τ P A : Nat} {M : MachineState} (hB : Bk env live P A)
    (hH : Hp env live τ P A M) {x : Nat} (hx : P ≤ x) (hx' : x < P + A) : ¬ Prot live [] x := by
  obtain ⟨g, hA, -⟩ := hH
  rintro ⟨b, hb, -, hbm⟩
  have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
    (List.mem_append_right _ (List.mem_cons_self ..)) hbm (by simp only [Hole.Mem, Hole.stop]; omega)
  exact hB.2.2.2 (this ▸ hb)

/-- **The block is in no hole.** -/
theorem blk_not_hole {env : EnvH} {live : List Hole} {P A : Nat} {M : MachineState} {g : LHeap}
    (hA : AllocAt env.alloc M g (⟨P, A⟩ :: live)) {x : Nat} (hx : P ≤ x) (hx' : x < P + A) :
    ∀ h ∈ g.list.holes, ¬ h.Mem x := fun h hh hm =>
  (hole_free hA.1 hh hm).2.2 _ (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **The callee-saved registers the code never writes**, `s6` to `s11`, as at the entry. -/
def Sv (regs R : Reg → Word) : Prop :=
  R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27

/-- **Every state after the allocation**: `sp`, `n` in `s0`, the slot in `s1`, the sizes' pointer in `s3`, `8 n` in
`s4`, the block in `s2`; the saved words, the frame since the entry, the static data, the code, and the ghost
allocator with the block `(P, alignSize (8 n))` in use. -/
def St (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState) (P : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffffb0#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧ R .x19 = regs .x11 ∧
    R .x20 = BitVec.ofNat 64 (8 * (regs .x12).toNat) ∧ R .x18 = BitVec.ofNat 64 P ∧ Sv regs R ∧
    (∀ a, top + 0xffffffffffffffc8#64 ≤ a → M.getMem a = (pro m0 top regs).getMem a) ∧
    FrameW (HeapW env live [] (fun _ _ _ => False) regs m0) m0 M ∧ env.Static M ∧ M.code = m0.code ∧
    Hp env live τ P (alignSize (8 * (regs .x12).toNat)) M

/-- **What the code writes after the allocation**: the callees' stacks below `sp`, and the block. -/
def LocW (env : EnvH) (top : Word) (P A : Nat) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 80) ∨ (P ≤ a.toNat ∧ a.toNat < P + A)

/-- **The sizes read through the frame.** -/
theorem St.sz {env : EnvH} {top : Word} {live : List Hole} {τ : Nat} {regs : Reg → Word} {m0 : MachineState}
    {P : Nat} {R : Reg → Word} {M : MachineState} {ws : List Word} (hS : St env top live τ regs m0 P R M)
    (hA : Ar env live regs m0 ws) {j : Nat} (hj : j < ws.length) :
    M.getMem (regs .x11 + BitVec.ofNat 64 (8 * j)) = ws[j] := by
  rw [hS.2.2.2.2.2.2.2.2.1 _ fun hx => hA.kept _ (by rw [toNat_add_ofNat (by have := hA.lt; omega)]; omega)
    (by rw [toNat_add_ofNat (by have := hA.lt; omega)]; omega) hx]
  exact hA.sz j hj

/-- **`St` kept by writes in `LocW`.** -/
theorem St.keep {env : EnvH} {top : Word} {live : List Hole} {τ : Nat} {regs : Reg → Word} {m0 : MachineState}
    {P : Nat} {R R' : Reg → Word} {M M' : MachineState} {W : Word → Prop}
    (hS : St env top live τ regs m0 P R M) (hB : Bk env live P (alignSize (8 * (regs .x12).toNat)))
    (hroom : env.stackLimit.toNat + 80 ≤ top.toNat) (hr2 : regs .x2 = top) (hF : FrameW W M M')
    (hWL : ∀ a, W a → LocW env top P (alignSize (8 * (regs .x12).toNat)) a) (hc : M'.code = M.code)
    (hs : env.Static M') (h2 : R' .x2 = top + 0xffffffffffffffb0#64) (h8 : R' .x8 = regs .x12)
    (h9 : R' .x9 = regs .x10) (h19 : R' .x19 = regs .x11) (h20 : R' .x20 = BitVec.ofNat 64 (8 * (regs .x12).toNat))
    (h18 : R' .x18 = BitVec.ofNat 64 P) (hsv : Sv regs R') : St env top live τ regs m0 P R' M' := by
  obtain ⟨-, -, -, -, -, -, -, hkeep, hF0, -, hc0, g, hA, hhi⟩ := hS
  obtain ⟨hB0, hB1, -, -⟩ := id hB
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hok := env.alloc_ok.2.2.1
  refine ⟨h2, h8, h9, h19, h20, h18, hsv, fun a ha => ?_, ?_, hs, hc.trans hc0, g, ?_, hhi⟩
  · rw [hF a fun hx => ?_]
    · exact hkeep a ha
    · rw [BitVec.le_def, BitVec.toNat_add] at ha
      have : (0xffffffffffffffc8#64 : Word).toNat = 2 ^ 64 - 56 := rfl
      rcases hWL a hx with h | h <;> omega
  · refine FrameW.trans hF0 hF fun a hx => ?_
    rcases hWL a hx with h | h
    · exact HeapW.stack (by omega) (by rw [hr2]; omega)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, blk_not_prot hB ⟨g, hA, hhi⟩ h.1 h.2⟩))
  · refine allocAt_keep' hA hF fun a hx => ?_
    rcases hWL a hx with h | h
    · exact ⟨by omega, fun h' hh hm => by have := hole_free hA.1 hh hm; omega⟩
    · exact ⟨by omega, blk_not_hole hA h.1 h.2⟩

/-- **Words kept by writes outside them.** -/
theorem WordsAt.frame {M M' : MachineState} {P : Word} {l : List Word} {W : Word → Prop} (h : WordsAt M P l)
    (hf : FrameW W M M') (hW : ∀ a : Word, W a → a.toNat < P.toNat ∨ P.toNat + 8 * l.length ≤ a.toNat) :
    WordsAt M' P l := by
  refine ⟨h.1, fun k hk => ?_⟩
  have h1 := h.1
  rw [hf _ fun hx => by have := hW _ hx; rw [toNat_add_ofNat (by omega)] at this; omega]
  exact h.2 k hk

theorem foldl_max_lt {B : Nat} : ∀ (l : List Nat) (a : Nat), a < B → (∀ x ∈ l, x < B) → l.foldl max a < B
  | [], _, ha, _ => ha
  | x :: xs, _, ha, hl => foldl_max_lt xs _ (Nat.max_lt.2 ⟨ha, hl x (List.mem_cons_self ..)⟩)
      fun y hy => hl y (List.mem_cons_of_mem _ hy)

/-- The largest size is below `2^64`. -/
theorem big_lt (ws : List Word) : big ws < 2 ^ 64 :=
  foldl_max_lt _ _ (by decide) fun x hx => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; exact w.isLt

/-- `s - 1` as the code computes it, for `0 < s`. -/
theorem ofNat_sub_one {s : Nat} (h : 0 < s) (hs : s < 2 ^ 64) :
    BitVec.ofNat 64 s + 0xffffffffffffffff#64 = BitVec.ofNat 64 (s - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `n - 8` as the code computes it, for `8 ≤ n`. -/
theorem ofNat_sub8 {n : Nat} (h0 : 8 ≤ n) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (n - 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem stackOffsetsP_pos {n : Nat} (h : 0 < n) : stackOffsetsP n = alignSize (8 * n) := by
  simp only [stackOffsetsP, show ¬ n = 0 by omega, ↓reduceIte]

theorem ofNat_of_toNat {w : Word} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 64 n := by
  subst h; simp

/-- One step of a pass where the size differs. -/
theorem step_skip (ws : List Word) {s j : Nat} (hj : j < ws.length) (h : ws[j].toNat ≠ s) (st : List Word × Word) :
    Model.stackStep (Proof.Multilinear.StackOffsetsW.ns ws) s st j = st := by
  unfold Model.stackStep
  rw [ite_eq_right (by simpa [List.getD_eq_getElem?_getD, hj] using h)]

/-- One step of a pass where the size is `s`: the offset placed, the cursor moved. -/
theorem step_hit (ws : List Word) {s j : Nat} (hj : j < ws.length) (h : ws[j].toNat = s) (st : List Word × Word) :
    Model.stackStep (Proof.Multilinear.StackOffsetsW.ns ws) s st j = (st.1.set j st.2, st.2 + 1#64 <<< (s % 64)) := by
  unfold Model.stackStep
  rw [ite_eq_left (by simpa [List.getD_eq_getElem?_getD, hj] using h)]

/-! ## The cut points -/

/-- **Label 126, the maximum's loop**, `j` sizes read (`1 ≤ j < n`): the next size's address in `a0`, the end in
`a3`, the running maximum in `a2`, `1` in `a1`; the offsets' buffer zero. -/
def I126 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState)
    (ws : List Word) (P j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  1 ≤ j ∧ j < ws.length ∧ Bk env live P (alignSize (8 * ws.length)) ∧ St env top live τ regs m0 P R M ∧
    R .x10 = regs .x11 + BitVec.ofNat 64 (8 * j) ∧ R .x13 = regs .x11 + BitVec.ofNat 64 (8 * ws.length) ∧
    R .x11 = 1#64 ∧ (R .x12).toNat = ((Proof.Multilinear.StackOffsetsW.ns ws).take j).foldl max 0 ∧
    WordsAt M (BitVec.ofNat 64 P) (init ws).1

/-- **Label 39, the outer loop's head**: the passes over the sizes above `k` done (`k ≤` the largest), `k` in `a2`,
`1` in `a1`, the offsets and the cursor `stF (k + 1)`. -/
def I39 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState)
    (ws : List Word) (P k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  0 < ws.length ∧ Bk env live P (alignSize (8 * ws.length)) ∧ St env top live τ regs m0 P R M ∧
    R .x12 = BitVec.ofNat 64 k ∧ R .x11 = 1#64 ∧ k ≤ big ws ∧ WordsAt M (BitVec.ofNat 64 P) (stF ws (k + 1)).1 ∧
    R .x13 = (stF ws (k + 1)).2

/-- **Label 52, the inner loop's head** in the pass over `s`, `k + 1` sizes left: the index `j` in `a0`, the size's
address in `t0`, the bytes left in `a6`, the offset's address in `a7`, `s` in `a4`, the cursor's increment in `a5`,
`s - 1` in `a2`, `1` in `a1`; the offsets and the cursor `stIn s j`. -/
def I52 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState)
    (ws : List Word) (P s k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  Bk env live P (alignSize (8 * ws.length)) ∧ St env top live τ regs m0 P R M ∧ s ≤ big ws ∧
    R .x14 = BitVec.ofNat 64 s ∧ R .x15 = 1#64 <<< (s % 64) ∧ R .x12 = BitVec.ofNat 64 s + 0xffffffffffffffff#64 ∧
    R .x11 = 1#64 ∧
    ∃ j, j + k + 1 = ws.length ∧ R .x10 = BitVec.ofNat 64 j ∧ R .x5 = regs .x11 + BitVec.ofNat 64 (8 * j) ∧
      R .x16 = BitVec.ofNat 64 (8 * (ws.length - j)) ∧ R .x17 = BitVec.ofNat 64 (P + 8 * j) ∧
      WordsAt M (BitVec.ofNat 64 P) (stIn ws s j).1 ∧ R .x13 = (stIn ws s j).2

/-- **Label 47, the inner loop's step**: `I52`'s registers at index `j`, the offsets and the cursor already
`stIn s (j + 1)`. -/
def I47 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState)
    (ws : List Word) (P s k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  Bk env live P (alignSize (8 * ws.length)) ∧ St env top live τ regs m0 P R M ∧ s ≤ big ws ∧
    R .x14 = BitVec.ofNat 64 s ∧ R .x15 = 1#64 <<< (s % 64) ∧ R .x12 = BitVec.ofNat 64 s + 0xffffffffffffffff#64 ∧
    R .x11 = 1#64 ∧
    ∃ j, j + k + 1 = ws.length ∧ R .x10 = BitVec.ofNat 64 j ∧ R .x5 = regs .x11 + BitVec.ofNat 64 (8 * j) ∧
      R .x16 = BitVec.ofNat 64 (8 * (ws.length - j)) ∧ R .x17 = BitVec.ofNat 64 (P + 8 * j) ∧
      WordsAt M (BitVec.ofNat 64 P) (stIn ws s (j + 1)).1 ∧ R .x13 = (stIn ws s (j + 1)).2

/-- **Label 58, every pass done**: the offsets and the cursor `stF 0`. -/
def I58 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState)
    (ws : List Word) (P : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  0 < ws.length ∧ Bk env live P (alignSize (8 * ws.length)) ∧ St env top live τ regs m0 P R M ∧
    WordsAt M (BitVec.ofNat 64 P) (stF ws 0).1 ∧ R .x13 = (stF ws 0).2

/-- **Label 108, the result's words in registers**: `n` in `s0` (capacity and length), the buffer's pointer in `s2`
owning `bufs` (`BufH`; none when `n = 0`) and holding the offsets `stF 0`, the `log2` of the cursor in `a0`, the slot
in `s1`; the saved words, the frame since the entry, the static data, the code; the ghost allocator with `bufs` in
use, each new at the call, in the heap and ending at most `τ + stackOffsetsP n`. -/
def I108 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState)
    (ws : List Word) (bufs : List Hole) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffffb0#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧
    R .x10 = BitVec.ofNat 64 (Model.log2CeilRust (stF ws 0).2) ∧ Sv regs R ∧
    (∀ a, top + 0xffffffffffffffc8#64 ≤ a → M.getMem a = (pro m0 top regs).getMem a) ∧
    FrameW (HeapW env live [] (fun _ _ _ => False) regs m0) m0 M ∧ env.Static M ∧ M.code = m0.code ∧
    BufH (R .x18) (8 * ws.length) bufs ∧ WordsAt M (R .x18) (stF ws 0).1 ∧
    (∃ g, AllocAt env.alloc M g (bufs ++ live) ∧ g.list.hi ≤ τ + stackOffsetsP ws.length) ∧
    ∀ b ∈ bufs, b ∉ live ∧ b.stop ≤ τ + stackOffsetsP ws.length ∧ env.alloc.bottom ≤ b.addr ∧
      b.stop ≤ env.alloc.top

end Rv64mc.ProofF.Multilinear.StackOffsets
