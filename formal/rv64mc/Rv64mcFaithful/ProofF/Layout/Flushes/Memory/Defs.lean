/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Defs

  **What `Flushes::memory`'s parts share** (`Rv64mc.GenF.Verifier.Layout.Flushes.Memory`, 129 instructions): the
  run's fixed facts (`Fx`), the frame's saved registers (`Saved`), and what the run keeps of the entry's memory
  before the `counted` call (`Fx.keep_above`, `Fx.keep_live`).

  `memory(self, address, count, values)` allocates `constant(GEN)`'s one-term buffer (40 bytes, the inlined
  `allocate_first_fit`, halting on `Err`), builds the prefix `[constant(GEN), address]` in its frame (the term, the
  constant's header, `address`' header copied), calls `col(count, 1)` into the frame and `counted(self, &prefix,
  counter, count, values)`, then drops the prefix: the constant's monomial (empty) and buffer, `address`' monomials
  and terms' buffer.

  ## Main definitions

  * `spOf`, `Saved`, `Fx`

  ## Main results

  * `Fx.live_bound`, `Fx.not_stepW_above`, `Fx.not_stepW_live`, `Fx.keep_above`, `Fx.keep_live`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Defs
import Rv64mcFaithful.ProofF.Layout.Concat.Defs
import Rv64mc.GenF.Tmpl.Verifier.Layout.Flushes.Memory

namespace Rv64mc.ProofF.Layout.Flushes.Memory

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.Memory (Link tmpl)

/-- The frame's `sp`, `top - 144`. -/
abbrev spOf (top : Word) : Word := top + 18446744073709551472#64

/-- **The saved registers** in the frame: `ra` at `top - 8`, then `s0`, `s1`, `s2` to `s7` below it. -/
def Saved (top ret : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = R0 .x8 ∧
    M.getMem (top + 18446744073709551592#64) = R0 .x9 ∧ M.getMem (top + 18446744073709551584#64) = R0 .x18 ∧
    M.getMem (top + 18446744073709551576#64) = R0 .x19 ∧ M.getMem (top + 18446744073709551568#64) = R0 .x20 ∧
    M.getMem (top + 18446744073709551560#64) = R0 .x21 ∧ M.getMem (top + 18446744073709551552#64) = R0 .x22 ∧
    M.getMem (top + 18446744073709551544#64) = R0 .x23

/-- **The run's fixed facts**: the template, the image's allocator, the callees' contracts, the stack, the entry's
registers `R0` and memory `m0`, the precondition, the ghost allocator at entry. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needC needK needD : Nat) (top : Word)
    (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ : Nat) (f : Flushes) (address : Form)
    (values : List Form) (ebs abs vbs : List Hole) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  haff : AffSpecT env p L.allocateFirstFit.idx
  hcol : ColC env p L.col.idx needC
  hcnt : CountedC env p L.counted.idx needK
  hdea : DeallocSpecTC env p L.deallocate.idx needD
  hhalt : HaltH env p L.halt.idx
  stkC : env.stackLimit.toNat + 144 + needC ≤ top.toNat
  stkK : env.stackLimit.toNat + 144 + needK ≤ top.toNat
  stkD : env.stackLimit.toNat + 144 + needD ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0
  hsp : R0 .x2 = top
  pre : MemoryPre f address values ebs abs vbs live own τ R0 m0
  hheap : ∃ h, AllocAt env.alloc m0 h live ∧ (∀ b ∈ own, b ∈ live) ∧ h.list.hi ≤ τ

section Fx

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needK needD : Nat} {top : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {values : List Form} {ebs abs vbs : List Hole}

/-- The entry's blocks in use, inside the heap and ending below `τ`. -/
theorem Fx.live_bound (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {b : Hole} (hb : b ∈ live) :
    env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ b.stop ≤ τ ∧ 0 < b.size := by
  obtain ⟨h, hA, -, hτ⟩ := F.hheap
  have hk := hA.1.2.2.1.block b hb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have := hA.1.2.2.1.stop_le_hi hb
  have : 0 < minSize := by decide
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **The caller's stack at and above the entry `sp` is not written** by a step. -/
theorem Fx.not_stepW_above (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {a : Word} (h : top.toNat ≤ a.toNat) : ¬ StepW env live top a := by
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have := F.stkC
  rintro (h' | h' | h' | h')
  · omega
  · exact h'
  · omega
  · omega

/-- **A word inside a block in use at entry is not written** by a step. -/
theorem Fx.not_stepW_live (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {a : Word} {b : Hole} (hb : b ∈ live) (hm : b.Mem a.toNat) : ¬ StepW env live top a := by
  obtain ⟨f1, f2, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  obtain ⟨b1, b2, -, -⟩ := F.live_bound hb
  simp only [Hole.Mem, Hole.stop] at hm b2
  rintro (h' | h' | h' | ⟨-, -, hp⟩)
  · omega
  · exact h'
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

theorem Fx.keep_above (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {M : MachineState} (hf : FrameW (StepW env live top) m0 M) {a : Word} (h : top.toNat ≤ a.toNat) :
    M.getMem a = m0.getMem a :=
  hf a (F.not_stepW_above h)

theorem Fx.keep_live (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {M : MachineState} (hf : FrameW (StepW env live top) m0 M) {a : Word} {b : Hole} (hb : b ∈ live)
    (hm : b.Mem a.toNat) : M.getMem a = m0.getMem a :=
  hf a (F.not_stepW_live hb hm)

/-- **A header where `HdrH` says is kept** by a step's frame: on the caller's stack or inside a block in use. -/
theorem Fx.keep_hdr (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {M : MachineState} (hf : FrameW (StepW env live top) m0 M) {a n : Nat}
    (hH : HdrH live own top a n) {y : Word} (h1 : a ≤ y.toNat) (h2 : y.toNat < a + n) :
    M.getMem y = m0.getMem y := by
  rcases hH.2 with ⟨h3, -⟩ | ⟨b, hb, -, h3, h4⟩
  · exact F.keep_above hf (by omega)
  · exact F.keep_live hf hb (by simp only [Hole.Mem, Hole.stop] at h4 ⊢; omega)

end Fx

/-! ## A one-term constant

`Tables/T14.lean`'s `termAtH_const` and `formAtH_of_termBuf`, restated here for the `Flushes` methods (they belong in
a shared module). -/

/-- **`constant(c)`'s one term** at `q`: the empty monomial (capacity `0`, any pointer, length `0`) and `c`'s limbs. -/
theorem cstTerm {M : MachineState} {q w : Word} {c : LeanVM.Parameters.E} (h0 : M.getMem q = 0#64)
    (h8 : M.getMem (q + 8#64) = w) (h16 : M.getMem (q + 16#64) = 0#64) (h24 : M.getMem (q + 24#64) = (Model.limbs c).1)
    (h32 : M.getMem (q + 32#64) = (Model.limbs c).2) : TermAtH M q ([], c) [] := by
  refine ⟨⟨0, w, [], [], ?_, ?_, ?_, le_rfl, by decide, by simpa using w.isLt, .inl ⟨rfl, rfl⟩, rfl,
    fun k h => absurd h (by simp), rfl⟩, ?_, ?_⟩
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap] using h0
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.ptr] using h8
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.len] using h16
  · simpa [GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0] using h24
  · simpa [GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c1, BitVec.add_assoc] using h32

/-- **`constant(c)` with its header `(1, q, 1)` at `a`** over its one term at `q`, owning the term's buffer. -/
theorem cstForm {M : MachineState} {a q : Word} {c : LeanVM.Parameters.E} (ht : TermAtH M q ([], c) [])
    (hp : q.toNat + 40 < 2 ^ 64) (h0 : M.getMem a = 1#64) (h8 : M.getMem (a + 8#64) = q)
    (h16 : M.getMem (a + 16#64) = 1#64) : FormAtH M a (Model.constantRust c) [⟨q.toNat, 40⟩] := by
  refine ⟨1, q, [⟨q.toNat, 40⟩], [[]], ?_, ?_, ?_, by simp [Model.constantRust], by decide, by simpa using hp,
    .inr ⟨by decide, _, rfl, rfl, show 40 = alignSize 40 by decide⟩, by simp [Model.constantRust], fun k hk _ => ?_,
    by simp⟩
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap] using h0
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.ptr] using h8
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.len, Model.constantRust] using h16
  · simp only [Model.constantRust, List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    simpa [Model.constantRust] using ht

/-- **The state at the `col` call** (label 51): the constant's buffer `⟨q, 40⟩` allocated and its term stored, the
prefix `[constant(GEN), address]` in the frame (`address`' header copied to `sp + 24`), the call's arguments
`(sp + 48, count, 1)`, the run's registers, the memory written only where a step may write. -/
structure S1 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (address : Form) (abs : List Hole) (q : Nat) (ra : Word) (R : Reg → Word) (M : MachineState) (g : LHeap) :
    Prop where
  r1 : R .x1 = ra
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r9 : R .x9 = BitVec.ofNat 64 q
  r10 : R .x10 = spOf top + 48#64
  r11 : R .x11 = R0 .x12
  r12 : R .x12 = 1#64
  r18 : R .x18 = R0 .x13
  r19 : R .x19 = R0 .x12
  r20 : R .x20 = R0 .x10
  r22 : R .x22 = 0xa0002008#64
  r24 : R .x24 = R0 .x24
  r25 : R .x25 = R0 .x25
  r26 : R .x26 = R0 .x26
  r27 : R .x27 = R0 .x27
  mem : AllocAt env.alloc M g (⟨q, 40⟩ :: live)
  hi : g.list.hi ≤ τ + 40
  fresh : (⟨q, 40⟩ : Hole) ∉ live
  qlo : env.alloc.bottom ≤ q
  qhi : q + 40 ≤ env.alloc.top
  q8 : q % 8 = 0
  frame : FrameW (StepW env live top) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code
  cst : FormAtH M (spOf top) (Model.constantRust gen) [⟨q, 40⟩]
  cap0 : M.getMem (BitVec.ofNat 64 q) = 0#64
  addr : FormAtH M (spOf top + 24#64) address abs

end Rv64mc.ProofF.Layout.Flushes.Memory
