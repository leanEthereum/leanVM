/-
  Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Defs

  **What `Flushes::memory_cols`' parts share** (`Rv64mc.GenF.Verifier.Layout.Flushes.MemoryCols`, 173 labels): the
  run's fixed facts (`Fx`), the frame's saved registers (`Saved`), the prologue (`memP`), the heap's state between
  the calls before `memory` (`HC`), and the two limbs `memColsValues` names.

  `memory_cols(self, address, count, columns)` (frame 272 bytes) builds `col(columns[0], 0)` in the slot `sp + 192`,
  moves it to `sp + 48`, builds the second limb in the slot (`col(columns[1], 0)`, or `constant(ZERO)` in a one-term
  buffer of 40 bytes, the inlined `allocate_first_fit`, halting on `Err`), lays the two limbs out at `sp`, calls
  `memory(self, address, count, &limbs)` and drops the two limbs.

  ## Main definitions

  * `spOf`, `Saved`, `Fx`, `memP`, `HC`

  ## Main results

  * `Fx.live_bound`, `Fx.not_stepW_live`, `Fx.keep_live`, `Fx.keep_hdr`, `saved_keep`, `memP_ok`, `vals_two`, `vals_one`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Exit
import Rv64mc.GenF.Tmpl.Verifier.Layout.Flushes.MemoryCols

namespace Rv64mc.ProofF.Layout.Flushes.MemoryCols

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.MemoryCols (Link tmpl)

/-- The frame's `sp`, `top - 272`. -/
abbrev spOf (top : Word) : Word := top + 18446744073709551344#64

/-- **The saved registers** in the frame: `ra` at `top - 8`, then `s0`, `s1`, `s2` to `s5` below it. -/
def Saved (top ret : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = R0 .x8 ∧
    M.getMem (top + 18446744073709551592#64) = R0 .x9 ∧ M.getMem (top + 18446744073709551584#64) = R0 .x18 ∧
    M.getMem (top + 18446744073709551576#64) = R0 .x19 ∧ M.getMem (top + 18446744073709551568#64) = R0 .x20 ∧
    M.getMem (top + 18446744073709551560#64) = R0 .x21

/-- **The run's fixed facts**: the template, the image's allocator, the callees' contracts, the stack, the entry's
registers `R0` and memory `m0`, the precondition, the ghost allocator at entry. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needC needM needD : Nat) (top : Word)
    (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ : Nat) (f : Flushes) (address : Form)
    (cols : List Word) (ebs abs : List Hole) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  haff : AffSpecT env p L.allocateFirstFit.idx
  hcol : ColC env p L.col.idx needC
  hmem : MemoryC env p L.memory.idx needM
  hdea : DeallocSpecTC env p L.deallocate.idx needD
  hhalt : HaltH env p L.halt.idx
  stkC : env.stackLimit.toNat + 272 + needC ≤ top.toNat
  stkM : env.stackLimit.toNat + 272 + needM ≤ top.toNat
  stkD : env.stackLimit.toNat + 272 + needD ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0
  hsp : R0 .x2 = top
  pre : MemoryColsPre env f address cols ebs abs live own τ R0 m0
  hheap : ∃ h, AllocAt env.alloc m0 h live ∧ (∀ b ∈ own, b ∈ live) ∧ h.list.hi ≤ τ

section Fx

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needM needD : Nat} {top : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {cols : List Word} {ebs abs : List Hole}

/-- The entry's blocks in use, inside the heap and ending below `τ`. -/
theorem Fx.live_bound (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {b : Hole} (hb : b ∈ live) :
    env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ b.stop ≤ τ ∧ 0 < b.size := by
  obtain ⟨h, hA, -, hτ⟩ := F.hheap
  have hk := hA.1.2.2.1.block b hb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have := hA.1.2.2.1.stop_le_hi hb
  have : 0 < minSize := by decide
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **A word inside a block in use at entry is not written** by a step. -/
theorem Fx.not_stepW_live (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {a : Word} {b : Hole} (hb : b ∈ live) (hm : b.Mem a.toNat) : ¬ StepW env live top a := by
  obtain ⟨f1, f2, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  obtain ⟨b1, b2, -, -⟩ := F.live_bound hb
  simp only [Hole.Mem, Hole.stop] at hm b2
  rintro (h' | h' | h' | ⟨-, -, hp⟩)
  · omega
  · exact h'
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

theorem Fx.keep_live (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {M : MachineState} (hf : FrameW (StepW env live top) m0 M) {a : Word} {b : Hole} (hb : b ∈ live)
    (hm : b.Mem a.toNat) : M.getMem a = m0.getMem a :=
  hf a (F.not_stepW_live hb hm)

/-- **A header where `HdrH` says is kept** by a step's frame: on the caller's stack or inside a block in use. -/
theorem Fx.keep_hdr (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {M : MachineState} (hf : FrameW (StepW env live top) m0 M) {a n : Nat}
    (hH : HdrH live own top a n) {y : Word} (h1 : a ≤ y.toNat) (h2 : y.toNat < a + n) :
    M.getMem y = m0.getMem y := by
  rcases hH.2 with ⟨h3, -⟩ | ⟨b, hb, -, h3, h4⟩
  · obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
    have := F.stkC
    refine hf y ?_
    rintro (h' | h' | h' | h')
    · omega
    · exact h'
    · omega
    · omega
  · exact F.keep_live hf hb (by simp only [Hole.Mem, Hole.stop] at h4 ⊢; omega)

end Fx

/-- **The memory after the prologue**: `ra`, `s0`, `s1`, `s2` to `s5` stored below `top`. -/
abbrev memP (m : MachineState) (top ret : Word) (R0 : Reg → Word) : MachineState :=
  ((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (R0 .x8)).setMem
    (top + 18446744073709551592#64) (R0 .x9)).setMem (top + 18446744073709551584#64) (R0 .x18)).setMem
    (top + 18446744073709551576#64) (R0 .x19)).setMem (top + 18446744073709551568#64) (R0 .x20)).setMem
    (top + 18446744073709551560#64) (R0 .x21)

variable {env : EnvH} {top ret : Word} {R0 : Reg → Word} {m0 : MachineState}

/-- **`Saved` kept** by a memory that agrees on the frame's top 56 bytes. -/
theorem saved_keep {M M' : MachineState} (hst : 56 ≤ top.toNat) (hsv : Saved top ret R0 M)
    (hk : ∀ a : Word, top.toNat - 56 ≤ a.toNat → a.toNat < top.toNat → M'.getMem a = M.getMem a) :
    Saved top ret R0 M' := by
  have k : ∀ c : Word, 18446744073709551560 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      M'.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := toNat_neg (by omega) (by omega)
    exact hk _ (by rw [e]; omega) (by rw [e]; omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hsv
  exact ⟨by rw [k _ (by decide) (by decide), s1], by rw [k _ (by decide) (by decide), s2],
    by rw [k _ (by decide) (by decide), s3], by rw [k _ (by decide) (by decide), s4],
    by rw [k _ (by decide) (by decide), s5], by rw [k _ (by decide) (by decide), s6],
    by rw [k _ (by decide) (by decide), s7]⟩

set_option hygiene false in
/-- Two of the frame's top words apart (with `hs` in scope). -/
local macro "nevP" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; rw [hs _ (by decide) (by decide), hs _ (by decide) (by decide)]
  simp only [BitVec.toNat_ofNat]; omega))

/-- **The prologue's memory**: written only in the frame, the saved registers in place. -/
theorem memP_ok (hstk : env.stackLimit.toNat + 272 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (memP m0 top ret R0) ∧
      Saved top ret R0 (memP m0 top ret R0) := by
  have hs : ∀ c : Word, 18446744073709551560 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := fun c h1 h2 => toNat_neg (by omega) (by omega)
  have w : ∀ c : Word, 18446744073709551560 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      env.stackLimit.toNat ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun c h1 h2 => by
    rw [hs c h1 h2]; omega
  refine ⟨((((((((FrameW.refl _ _).setMem (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem
    (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem
    (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))), ?_⟩
  unfold Saved memP
  simp (disch := nevP) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, and_self]

/-- **The heap and the frame between the calls before `memory`**: the blocks in use `lv` the new blocks `nb`
beside the entry's, each new one ending below `τ + D`, the top at most `τ + D`; the memory written only where a step
may write, the saved registers, the static data and the code kept. -/
structure HC (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (nb : List Hole) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  mem : AllocAt env.alloc M g lv
  perm : lv.Perm (nb ++ live)
  new : ∀ b ∈ nb, b ∉ live ∧ b.stop ≤ τ + D
  hi : g.list.hi ≤ τ + D
  frame : FrameW (StepW env live top) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code

/-! ## The two limbs -/

theorem vals_two {cols : List Word} (h : 2 ≤ cols.length) :
    memColsValues (cols.map BitVec.toNat) =
      [Model.colRust (cols[0]'(by omega)).toNat 0, Model.colRust (cols[1]'(by omega)).toNat 0] := by
  match cols, h with
  | c0 :: c1 :: _, _ => rfl

theorem vals_one {cols : List Word} (h : cols.length = 1) :
    memColsValues (cols.map BitVec.toNat) = [Model.colRust (cols[0]'(by omega)).toNat 0, Model.constantRust 0] := by
  match cols, h with
  | [c0], _ => rfl

end Rv64mc.ProofF.Layout.Flushes.MemoryCols
