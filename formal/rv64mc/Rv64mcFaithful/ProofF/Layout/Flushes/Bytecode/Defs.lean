/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Defs

  **What `Flushes::bytecode`'s parts share** (`Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode`, 392 labels): the
  run's fixed facts (`Fx`), the frame's saved registers (`Saved`), the prologue (`memP`), the heap's state between
  the calls (`HC`), the peak (`PF`) and the stop (`Stop`).

  `bytecode(self, count, opcode, operands)` (frame 208 bytes, `pc = 0` folded) builds `vec![constant(gpow(opcode))]`
  (a buffer of one `Form` and the constant's one-term buffer, two inlined `allocate_first_fit`s around `E::pow`),
  concatenates it with `operands` into a new `Vec<Form>` (its buffer, then two `spec_extend`s; the capacity test's
  `capacity_overflow` is unreachable), drops the head vector and `operands`, builds the prefix
  `[constant(SEP_BYTECODE), col(0, 0)]` and the counter `col(count, 1)` in its frame, calls `counted`, and drops the
  prefix and the concatenation.

  ## Main definitions

  * `spOf`, `Saved`, `Fx`, `memP`, `HC`, `PF`, `Stop`, `At`

  ## Main results

  * `Fx.live_bound`, `Fx.not_stepW_live`, `Fx.keep_live`, `Fx.keep_hdr`, `saved_keep`, `memP_ok`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Exit
import Rv64mcFaithful.ProofF.Layout.Callees
import Rv64mc.GenF.Tmpl.Verifier.Layout.Flushes.Bytecode

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

/-- The frame's `sp`, `top - 208`. -/
abbrev spOf (top : Word) : Word := top + 18446744073709551408#64

/-- **The saved registers** in the frame: `ra` at `top - 8`, then `s0`, `s1`, `s2` to `s11` below it. -/
def Saved (top ret : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = R0 .x8 ∧
    M.getMem (top + 18446744073709551592#64) = R0 .x9 ∧ M.getMem (top + 18446744073709551584#64) = R0 .x18 ∧
    M.getMem (top + 18446744073709551576#64) = R0 .x19 ∧ M.getMem (top + 18446744073709551568#64) = R0 .x20 ∧
    M.getMem (top + 18446744073709551560#64) = R0 .x21 ∧ M.getMem (top + 18446744073709551552#64) = R0 .x22 ∧
    M.getMem (top + 18446744073709551544#64) = R0 .x23 ∧ M.getMem (top + 18446744073709551536#64) = R0 .x24 ∧
    M.getMem (top + 18446744073709551528#64) = R0 .x25 ∧ M.getMem (top + 18446744073709551520#64) = R0 .x26 ∧
    M.getMem (top + 18446744073709551512#64) = R0 .x27

/-- **The run's fixed facts**: the template, the image's allocator and the capacity bound's constant, the callees'
contracts, the stack, the entry's registers `R0` and memory `m0`, the precondition, the ghost allocator at entry. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needP needS needC needK needD : Nat)
    (top : Word) (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ : Nat) (f : Flushes)
    (operands : List Form) (ebs obs : List Hole) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hd : (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo, 0x0555555555555555#64) ∈ env.data
  haff : AffSpecT env p L.allocateFirstFit.idx
  hpow : EPowC env p L.pow.idx needP
  hse : SpecExtendFormC env p L.specExtend.idx needS
  hcol : ColC env p L.col.idx needC
  hcnt : CountedC env p L.counted.idx needK
  hdea : DeallocSpecTC env p L.deallocate.idx needD
  hhalt : HaltH env p L.halt.idx
  stkP : env.stackLimit.toNat + 208 + needP ≤ top.toNat
  stkS : env.stackLimit.toNat + 208 + needS ≤ top.toNat
  stkC : env.stackLimit.toNat + 208 + needC ≤ top.toNat
  stkK : env.stackLimit.toNat + 208 + needK ≤ top.toNat
  stkD : env.stackLimit.toNat + 208 + needD ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0
  hsp : R0 .x2 = top
  pre : BytecodePre f operands ebs obs live own τ R0 m0
  hheap : ∃ h, AllocAt env.alloc m0 h live ∧ (∀ b ∈ own, b ∈ live) ∧ h.list.hi ≤ τ

section Fx

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole}

/-- The entry's blocks in use, inside the heap and ending below `τ`. -/
theorem Fx.live_bound (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {b : Hole} (hb : b ∈ live) :
    env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ b.stop ≤ τ ∧ 0 < b.size := by
  obtain ⟨h, hA, -, hτ⟩ := F.hheap
  have hk := hA.1.2.2.1.block b hb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have := hA.1.2.2.1.stop_le_hi hb
  have : 0 < minSize := by decide
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **A word inside a block of `base ⊆ live` is not written** by a step that protects `base`. -/
theorem Fx.not_stepW_live (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {base : List Hole} {a : Word} {b : Hole} (hbl : b ∈ live) (hb : b ∈ base) (hm : b.Mem a.toNat) :
    ¬ StepW env base top a := by
  obtain ⟨f1, f2, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  obtain ⟨b1, b2, -, -⟩ := F.live_bound hbl
  simp only [Hole.Mem, Hole.stop] at hm b2
  rintro (h' | h' | h' | ⟨-, -, hp⟩)
  · omega
  · exact h'
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A word above the entry `sp` is not written** by a step. -/
theorem Fx.not_stepW_above (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {base : List Hole} {a : Word} (h : top.toNat ≤ a.toNat) : ¬ StepW env base top a := by
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have := F.stkC
  rintro (h' | h' | h' | h')
  · omega
  · exact h'
  · omega
  · omega

/-- **A header where `HdrH` says is kept** by a step's frame protecting `base`, which holds its block. -/
theorem Fx.keep_hdr (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {base : List Hole} {M : MachineState} (hf : FrameW (StepW env base top) m0 M) {a n : Nat}
    (hH : HdrH live own top a n) (hbase : ∀ b ∈ live, b ∉ own → b ∈ base) {y : Word} (h1 : a ≤ y.toNat)
    (h2 : y.toNat < a + n) : M.getMem y = m0.getMem y := by
  rcases hH.2 with ⟨h3, -⟩ | ⟨b, hb, hbo, h3, h4⟩
  · exact hf y (F.not_stepW_above (by omega))
  · exact hf y (F.not_stepW_live hb (hbase b hb hbo) (by simp only [Hole.Mem, Hole.stop] at h4 ⊢; omega))

/-- **`operands` holds fewer than `2^28` `Form`s**: its buffer is a block of the heap. -/
theorem Fx.len_lt (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs) :
    operands.length < 2 ^ 28 := by
  obtain ⟨hown, -, -, -, hFo⟩ := F.pre
  obtain ⟨cap, ptr, buf, eb, -, -, -, hle, -, -, hbuf, -, -, rfl⟩ := hFo
  obtain ⟨f1, -, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have := F.stkC
  rcases hbuf with ⟨h0, -⟩ | ⟨h0, b, rfl, -, hsz⟩
  · simp only [GenF.Layouts.Form.byteSize] at h0; omega
  · have hb : b ∈ live := F.hheap.choose_spec.2.1 b (by rw [hown]; simp)
    obtain ⟨b1, b2, -, -⟩ := F.live_bound hb
    have := le_alignSize (GenF.Layouts.Form.byteSize * cap)
    simp only [Hole.stop, GenF.Layouts.Form.byteSize] at b2 hsz this
    omega

end Fx

/-- **A word of a new block is in a step's write set protecting `base`**: the block is in use, outside `base`, and
apart from every other block in use. -/
theorem stepW_new {env : EnvH} {M : MachineState} {g : LHeap} {lv base : List Hole} {c : Hole} {sp a : Word}
    (hA : AllocAt env.alloc M g lv) (hc : c ∈ lv) (hcb : c ∉ base) (hbase : ∀ b ∈ base, b ∈ lv)
    (ha : c.Mem a.toNat) : StepW env base sp a := by
  have hk := hA.1.2.2.1.block c hc
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  simp only [Hole.Mem, Hole.stop] at ha hk
  refine StepW.free (by omega) (by omega) fun b hb hm => hcb ?_
  have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ (hbase b hb)) (List.mem_append_right _ hc) hm
    (by simp only [Hole.Mem, Hole.stop]; omega)
  exact this ▸ hb

/-- **The memory after the prologue**: `ra`, `s0`, `s1`, `s2` to `s11` stored below `top`. -/
abbrev memP (m : MachineState) (top ret : Word) (R0 : Reg → Word) : MachineState :=
  ((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (R0 .x8)).setMem
    (top + 18446744073709551592#64) (R0 .x9)).setMem (top + 18446744073709551584#64) (R0 .x18)).setMem
    (top + 18446744073709551576#64) (R0 .x19)).setMem (top + 18446744073709551568#64) (R0 .x20)).setMem
    (top + 18446744073709551560#64) (R0 .x21)).setMem (top + 18446744073709551552#64) (R0 .x22)).setMem
    (top + 18446744073709551544#64) (R0 .x23)).setMem (top + 18446744073709551536#64) (R0 .x24)).setMem
    (top + 18446744073709551528#64) (R0 .x25)).setMem (top + 18446744073709551520#64) (R0 .x26)).setMem
    (top + 18446744073709551512#64) (R0 .x27)

variable {env : EnvH} {top ret : Word} {R0 : Reg → Word} {m0 : MachineState}

/-- **`Saved` kept** by a memory that agrees on the frame's top 104 bytes. -/
theorem saved_keep {M M' : MachineState} (hst : 104 ≤ top.toNat) (hsv : Saved top ret R0 M)
    (hk : ∀ a : Word, top.toNat - 104 ≤ a.toNat → a.toNat < top.toNat → M'.getMem a = M.getMem a) :
    Saved top ret R0 M' := by
  have k : ∀ c : Word, 18446744073709551512 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      M'.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := toNat_neg (by omega) (by omega)
    exact hk _ (by rw [e]; omega) (by rw [e]; omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  exact ⟨by rw [k _ (by decide) (by decide), s1], by rw [k _ (by decide) (by decide), s2],
    by rw [k _ (by decide) (by decide), s3], by rw [k _ (by decide) (by decide), s4],
    by rw [k _ (by decide) (by decide), s5], by rw [k _ (by decide) (by decide), s6],
    by rw [k _ (by decide) (by decide), s7], by rw [k _ (by decide) (by decide), s8],
    by rw [k _ (by decide) (by decide), s9], by rw [k _ (by decide) (by decide), s10],
    by rw [k _ (by decide) (by decide), s11], by rw [k _ (by decide) (by decide), s12],
    by rw [k _ (by decide) (by decide), s13]⟩

set_option hygiene false in
/-- Two of the frame's top words apart (with `hs` in scope). -/
local macro "nevP" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; rw [hs _ (by decide) (by decide), hs _ (by decide) (by decide)]
  simp only [BitVec.toNat_ofNat]; omega))

/-- **The prologue's memory**: written only in the frame, the saved registers in place. -/
theorem memP_ok (hstk : env.stackLimit.toNat + 208 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (memP m0 top ret R0) ∧
      Saved top ret R0 (memP m0 top ret R0) := by
  have hs : ∀ c : Word, 18446744073709551512 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := fun c h1 h2 => toNat_neg (by omega) (by omega)
  have w : ∀ c : Word, 18446744073709551512 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      env.stackLimit.toNat ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun c h1 h2 => by
    rw [hs c h1 h2]; omega
  refine ⟨((((((((((((((FrameW.refl _ _).setMem (w _ (by decide) (by decide))).setMem
    (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem
    (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem
    (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem
    (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))), ?_⟩
  unfold Saved memP
  simp (disch := nevP) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, and_self]

/-- **The heap and the frame between the calls**: the blocks in use `lv` the new blocks `nb` beside `base` (the
entry's, less the blocks already freed), each new one ending below `τ + D`, the top at most `τ + D`; the memory
written only where a step protecting `base` may write, the saved registers, the static data and the code kept. -/
structure HC (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (base : List Hole) (τ D : Nat)
    (nb : List Hole) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  mem : AllocAt env.alloc M g lv
  perm : lv.Perm (nb ++ base)
  new : ∀ b ∈ nb, b ∉ base ∧ b.stop ≤ τ + D
  hi : g.list.hi ≤ τ + D
  frame : FrameW (StepW env base top) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code

/-- `bytecode`'s peak, at the entry's registers. -/
abbrev PF (f : Flushes) (operands : List Form) (R0 : Reg → Word) : Nat :=
  bytecodeP f.push.length f.pull.length (R0 .x11).toNat (R0 .x12).toNat operands

/-- **`bytecode`'s stop**: the allocator's, at its peak. -/
abbrev Stop (env : EnvH) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (τ : Nat) (f : Flushes)
    (operands : List Form) (R0 : Reg → Word) (m0 : MachineState) : Prop :=
  ∀ fr st r' m', HeapStop env.alloc τ (PF f operands R0) R0 m0 r' m' →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- The state at `pc` of `bytecode`, with registers `r` and memory `M`. -/
abbrev At (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

end Rv64mc.ProofF.Layout.Flushes.Bytecode
