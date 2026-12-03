/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Defs

  The states of `Vec<Form>::spec_extend` (`Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.
  SpecExtend`, 146 instructions) between its parts, over the corrected precondition `SpecExtendPre'` (the entry's
  `SpecExtendPre` and the old elements' blocks in use, not owned, apart from the header; see `SpecExtendFormC'`).

  **The code.** The prologue saves thirteen registers (frame 176 bytes, `sp = top - 176`) and stores `self`
  (`sp + 8`), the count `n` (`sp + 24`, `(end - begin) / 24` by the multiplicative inverse of 3) and `begin`
  (`sp + 32`); where `cap - len < n` it calls `do_reserve_and_handle(self, len, n, 24)`. The outer loop (label 50,
  `s9` the index `k`, `s3` the length `len + k`, `s11` the allocator's static, the buffer `Pd` at `sp + 16`) clones
  source `Form` `k`: an empty one is `(0, 8, 0)`; else its terms' buffer of `40 len` bytes is allocated (the slot at
  `sp + 48`, `q` kept at `sp + 40`) and the inner loop (label 92) clones each term, allocating and copying its
  monomial (`8 |m|` bytes, none when empty) and copying its coefficient. The `Form` `(len, q, len)` is written at
  `Pd + 24 (len0 + k)`. The exit (label 127) stores the new length in `self` and returns.

  **The write set of a form's clone** (`Wf top lv`): the callee stacks and the scratch slots of the frame, the
  allocator's static, and the heap outside every block of `lv`, the blocks in use when the form's clone starts.
  Every value already built (the vector's elements, the source slice) lies in those blocks or above the frame.

  ## Main definitions

  * `SpecExtendPre'`, `SpecExtendFormC'`
  * `spOf`, `Saved`, `Wf`, `Fx`, `spent`, `Ou`, `In`
-/

import Rv64mcFaithful.ProofF.Layout.CloneLemmas
import Rv64mcFaithful.ProofF.Heap.Calls
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Tmpl.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.BytecodeNew.Cut

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.BytecodeNew (MemcpyGH)
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

/-- **The corrected precondition** (proposed to the lead): `SpecExtendPre` and the old elements' blocks `ebs` in
use, not owned, apart from the header. Without it the frozen `SpecExtendPre` admits elements whose blocks lie in free
holes, which the clones' allocations may then overwrite. -/
def SpecExtendPre' (fs src : List Form) (ebs : List Hole) (live own : List Hole) (τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SpecExtendPre fs src ebs live own τ regs m ∧ ∀ b ∈ ebs, b ∈ live ∧ b ∉ own ∧
    ((regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ b.addr ∨ b.stop ≤ (regs .x10).toNat)

/-- **`SpecExtendFormC` over the corrected precondition.** -/
def SpecExtendFormC' (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (fs src : List Form) (ebs : List Hole), ContractTH env p i need (SpecExtendPre' fs src ebs)
    (SpecExtendPost fs src ebs) FormOut
    (fun regs m => specExtendP fs src (memNat m (regs .x10).toNat))
    (fun regs m => specExtendP fs src (memNat m (regs .x10).toNat))

/-- The frame's stack pointer, `top - 176`. -/
abbrev spOf (top : Word) : Word := top + 18446744073709551440#64

/-- **The saved registers** in the frame: `ra` at `top - 8`, `s0` to `s11` below it. -/
def Saved (top ret : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = R0 .x8 ∧
    M.getMem (top + 18446744073709551592#64) = R0 .x9 ∧ M.getMem (top + 18446744073709551584#64) = R0 .x18 ∧
    M.getMem (top + 18446744073709551576#64) = R0 .x19 ∧ M.getMem (top + 18446744073709551568#64) = R0 .x20 ∧
    M.getMem (top + 18446744073709551560#64) = R0 .x21 ∧ M.getMem (top + 18446744073709551552#64) = R0 .x22 ∧
    M.getMem (top + 18446744073709551544#64) = R0 .x23 ∧ M.getMem (top + 18446744073709551536#64) = R0 .x24 ∧
    M.getMem (top + 18446744073709551528#64) = R0 .x25 ∧ M.getMem (top + 18446744073709551520#64) = R0 .x26 ∧
    M.getMem (top + 18446744073709551512#64) = R0 .x27

/-- **A form's clone's write set**: the callee stacks below `sp`, the scratch slots `[sp + 40, sp + 72)`, the
allocator's static, and the heap outside the blocks `lv`. -/
def Wf (env : EnvH) (top : Word) (lv : List Hole) (y : Word) : Prop :=
  (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat + 176 < top.toNat + 0) ∨
    (top.toNat ≤ y.toNat + 136 ∧ y.toNat + 104 < top.toNat) ∨
    (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∨
    (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top ∧ ∀ b ∈ lv, ¬ b.Mem y.toNat)

/-- **The run's fixed facts**: the template, the image's allocator, the callees' contracts, the stack, the entry's
registers `R0` and memory `m0`, and the corrected precondition unpacked: the vector `fs` at `self` owning its buffer
`own` and the elements' blocks `ebsL`, the source slice `src` from `begin`, owning `sbs`. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needM needR : Nat) (top : Word)
    (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ : Nat) (fs src : List Form)
    (ebsL : List (List Hole)) (sbs : List Hole) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  haff : AffSpecT env p L.allocateFirstFit.idx
  hcpy : MemcpyGH env p L.memcpy.idx needM
  hres : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR
  hhalt : HaltH env p L.halt.idx
  stk : env.stackLimit.toNat + 176 + max needM needR ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0
  hsp : R0 .x2 = top
  hdr : HdrH live own top (R0 .x10).toNat 24
  hown : own = oldBlocks (memNat m0 (R0 .x10).toNat) (memNat m0 ((R0 .x10).toNat + 8)) 24
  hfs : FormsAtH m0 (R0 .x10) fs (own ++ ebsL.flatten)
  hend : (R0 .x12).toNat = (R0 .x11).toNat + 24 * src.length
  hsrc : SrcH live own top (R0 .x11).toNat (24 * src.length)
  happ : src = [] ∨ (R0 .x10).toNat + 24 ≤ (R0 .x11).toNat ∨ (R0 .x12).toNat ≤ (R0 .x10).toNat
  hsl : FormSliceAtH m0 (R0 .x11) src sbs
  hsbs : ∀ b ∈ sbs, b ∈ live ∧ b ∉ own ∧ ((R0 .x10).toNat + 24 ≤ b.addr ∨ b.stop ≤ (R0 .x10).toNat)
  hebs : ∀ b ∈ ebsL.flatten, b ∈ live ∧ b ∉ own ∧ ((R0 .x10).toNat + 24 ≤ b.addr ∨ b.stop ≤ (R0 .x10).toNat)
  hheap : ∃ h, AllocAt env.alloc m0 h live ∧ (∀ b ∈ own, b ∈ live) ∧ h.list.hi ≤ τ

/-- **What the run has allocated** before source form `k`: the reserve, then the clones of the forms before. -/
def spent (res : Nat) (src : List Form) (k : Nat) : Nat := res + ((src.take k).map cloneCost).sum

/-- **The outer loop's state** with `k` source forms cloned (label 50, and the exit with `k = n`): the frame's
words, the header's capacity `Cp` and buffer `Pd` (its block `bufB`), the elements `fs ++ src.take k` from `Pd`
with the old blocks and the clones' `C`, the allocator in memory with the blocks `C`, `bufB` and the entry's not
owned, at most `res` and the clones above `τ`, the memory outside the contract's write set kept, and the capacity
`specExtendCap`'s. -/
def OuMem (env : EnvH) (top ret : Word) (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ res : Nat)
    (fs src : List Form) (ebsL : List (List Hole)) (sbs : List Hole) (k : Nat) (Cp : Nat) (Pd : Word)
    (bufB : List Hole) (C : List (List Hole)) (g : LHeap) (lv : List Hole) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551448#64) = R0 .x10 ∧ M.getMem (top + 18446744073709551456#64) = Pd ∧
    M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 src.length ∧
    M.getMem (top + 18446744073709551472#64) = R0 .x11 ∧ Saved top ret R0 M ∧
    M.getMem (R0 .x10) = BitVec.ofNat 64 Cp ∧ M.getMem (R0 .x10 + 8#64) = Pd ∧
    M.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length ∧
    fs.length + src.length ≤ Cp ∧ Cp < 2 ^ 64 ∧ Pd.toNat + 24 * Cp < 2 ^ 64 ∧ BufH Pd (24 * Cp) bufB ∧
    k ≤ src.length ∧ C.length = k ∧ ArrH 24 FormAtH M Pd (fs ++ src.take k) (ebsL ++ C) ∧
    FormSliceAtH M (R0 .x11) src sbs ∧
    AllocAt env.alloc M g lv ∧ lv.Perm (C.flatten ++ bufB ++ live.diff own) ∧ g.list.hi ≤ τ + spent res src k ∧
    (∀ b ∈ C.flatten ++ bufB, (b ∉ live ∨ b ∈ own) ∧ (b ∉ live → b.stop ≤ τ + spent res src k)) ∧
    (∀ b ∈ C.flatten ++ bufB, (R0 .x10).toNat + 24 ≤ b.addr ∨ b.stop ≤ (R0 .x10).toNat) ∧
    FrameW (HeapW env live own FormOut R0 m0) m0 M ∧ env.Static M ∧ M.code = m0.code ∧
    Cp = specExtendCap (memNat m0 (R0 .x10).toNat) fs.length src.length

/-- **The outer loop's state** with `k` source forms cloned (label 50, and the exit with `k = n`): the frame's
words, the header's capacity `Cp` and buffer `Pd` (its block `bufB`), the elements `fs ++ src.take k` from `Pd`
with the old blocks and the clones' `C`, the allocator in memory with the blocks `C`, `bufB` and the entry's not
owned, at most `res` and the clones above `τ`, and the memory outside the contract's write set kept. -/
def Ou (env : EnvH) (top ret : Word) (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ res : Nat)
    (fs src : List Form) (ebsL : List (List Hole)) (sbs : List Hole) (k : Nat) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ (Cp : Nat) (Pd : Word) (bufB : List Hole) (C : List (List Hole)) (g : LHeap) (lv : List Hole),
    R .x2 = top + 18446744073709551440#64 ∧ R .x19 = BitVec.ofNat 64 (fs.length + k) ∧ R .x27 = 0xa0002008#64 ∧
    OuMem env top ret m0 R0 live own τ res fs src ebsL sbs k Cp Pd bufB C g lv M

/-- **The outer loop's memory but the two slots the start writes** (`self` at `sp + 8`, `Pd` at `sp + 16`): `OuMem`
from its third conjunct. -/
def OuT (env : EnvH) (top ret : Word) (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ res : Nat)
    (fs src : List Form) (ebsL : List (List Hole)) (sbs : List Hole) (k : Nat) (Cp : Nat) (Pd : Word)
    (bufB : List Hole) (C : List (List Hole)) (g : LHeap) (lv : List Hole) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 src.length ∧
    M.getMem (top + 18446744073709551472#64) = R0 .x11 ∧ Saved top ret R0 M ∧
    M.getMem (R0 .x10) = BitVec.ofNat 64 Cp ∧ M.getMem (R0 .x10 + 8#64) = Pd ∧
    M.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length ∧
    fs.length + src.length ≤ Cp ∧ Cp < 2 ^ 64 ∧ Pd.toNat + 24 * Cp < 2 ^ 64 ∧ BufH Pd (24 * Cp) bufB ∧
    k ≤ src.length ∧ C.length = k ∧ ArrH 24 FormAtH M Pd (fs ++ src.take k) (ebsL ++ C) ∧
    FormSliceAtH M (R0 .x11) src sbs ∧
    AllocAt env.alloc M g lv ∧ lv.Perm (C.flatten ++ bufB ++ live.diff own) ∧ g.list.hi ≤ τ + spent res src k ∧
    (∀ b ∈ C.flatten ++ bufB, (b ∉ live ∨ b ∈ own) ∧ (b ∉ live → b.stop ≤ τ + spent res src k)) ∧
    (∀ b ∈ C.flatten ++ bufB, (R0 .x10).toNat + 24 ≤ b.addr ∨ b.stop ≤ (R0 .x10).toNat) ∧
    FrameW (HeapW env live own FormOut R0 m0) m0 M ∧ env.Static M ∧ M.code = m0.code ∧
    Cp = specExtendCap (memNat m0 (R0 .x10).toNat) fs.length src.length

/-- **The exit's state** (pc 254, `k` forms cloned): `Ou` without `s11` and the buffer's slot, which an empty source
never writes. -/
def OuE (env : EnvH) (top ret : Word) (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ res : Nat)
    (fs src : List Form) (ebsL : List (List Hole)) (sbs : List Hole) (k : Nat) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ (Cp : Nat) (Pd : Word) (bufB : List Hole) (C : List (List Hole)) (g : LHeap) (lv : List Hole),
    R .x2 = top + 18446744073709551440#64 ∧ R .x19 = BitVec.ofNat 64 (fs.length + k) ∧
    M.getMem (top + 18446744073709551448#64) = R0 .x10 ∧
    OuT env top ret m0 R0 live own τ res fs src ebsL sbs k Cp Pd bufB C g lv M

theorem Ou.toE {env : EnvH} {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole}
    {τ res : Nat} {fs src : List Form} {ebsL : List (List Hole)} {sbs : List Hole} {k : Nat} {R : Reg → Word}
    {M : MachineState} (h : Ou env top ret m0 R0 live own τ res fs src ebsL sbs k R M) :
    OuE env top ret m0 R0 live own τ res fs src ebsL sbs k R M := by
  obtain ⟨Cp, Pd, bufB, C, g, lv, h2, h19, -, s8, -, hT⟩ := h
  exact ⟨Cp, Pd, bufB, C, g, lv, h2, h19, s8, hT⟩

/-- The monomials' buffers of a list of terms. -/
def mcost (ts : List (List Nat × LeanVM.Parameters.E)) : Nat := (ts.map fun t => bufCost 8 t.1.length).sum

/-- **New blocks of a form's clone**: outside the blocks `lv` in use at the form's start, not in use at entry
unless owned, apart from the header, ending at most at `τ + s`. -/
def NewB (live own lv : List Hole) (self : Word) (τ s : Nat) (B : List Hole) : Prop :=
  ∀ b ∈ B, b ∉ lv ∧ (b ∉ live ∨ b ∈ own) ∧ (b ∉ live → b.stop ≤ τ + s) ∧
    (self.toNat + 24 ≤ b.addr ∨ b.stop ≤ self.toNat)

/-- **A form's clone in progress** (label 92 with `j` terms cloned, `j < len`): the outer state at the form's start
in `Mk` (blocks `lv`), the memory since kept outside `Wf top lv`, the allocator with the clone's blocks (`qB`, the
terms' buffer at `q`, and the monomials' `T`) added, and the terms `f.terms.take j` cloned at `q`. The registers:
`s4` the length `len`, `s5` the bytes left `40 (len - j)`, `s0` the terms left, `s2` the source term, `s1` the
destination term's monomial length word (`q + 40 j + 16`). -/
def Cl (env : EnvH) (top ret : Word) (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ res : Nat)
    (fs src : List Form) (ebsL : List (List Hole)) (sbs : List Hole) (k j : Nat) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ (Cp : Nat) (Pd : Word) (bufB : List Hole) (C : List (List Hole)) (g : LHeap) (lv : List Hole) (Mk : MachineState)
    (f : Form) (fp q : Word) (qB : List Hole) (T : List (List Hole)) (g' : LHeap) (lv' : List Hole),
    OuMem env top ret m0 R0 live own τ res fs src ebsL sbs k Cp Pd bufB C g lv Mk ∧ src[k]? = some f ∧
    FrameW (Wf env top lv) Mk M ∧ env.Static M ∧ M.code = m0.code ∧
    Mk.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 8#64) = fp ∧
    R .x2 = top + 18446744073709551440#64 ∧ R .x19 = BitVec.ofNat 64 (fs.length + k) ∧
    R .x25 = BitVec.ofNat 64 k ∧ R .x27 = 0xa0002008#64 ∧ R .x20 = BitVec.ofNat 64 f.terms.length ∧
    R .x21 = BitVec.ofNat 64 (40 * (f.terms.length - j)) ∧ R .x8 = BitVec.ofNat 64 (f.terms.length - j) ∧
    R .x18 = fp + BitVec.ofNat 64 (40 * j) ∧ R .x9 = q + BitVec.ofNat 64 (40 * j + 16) ∧
    M.getMem (top + 18446744073709551480#64) = q ∧ j < f.terms.length ∧
    BufH q (40 * f.terms.length) qB ∧ q.toNat + 40 * f.terms.length < 2 ^ 64 ∧ 0 < f.terms.length ∧
    T.length = j ∧ ArrH 40 TermAtH M q (f.terms.take j) T ∧
    AllocAt env.alloc M g' lv' ∧ lv'.Perm (qB ++ T.flatten ++ lv) ∧
    g'.list.hi ≤ τ + (spent res src k + bufCost 40 f.terms.length + mcost (f.terms.take j)) ∧
    NewB live own lv (R0 .x10) τ (spent res src (k + 1)) (qB ++ T.flatten)

/-- **A form cloned** (label 38): as `Cl` with every term cloned, `a2` the terms' buffer (`8`, dangling, for an
empty form). -/
def Sf (env : EnvH) (top ret : Word) (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ res : Nat)
    (fs src : List Form) (ebsL : List (List Hole)) (sbs : List Hole) (k : Nat) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ (Cp : Nat) (Pd : Word) (bufB : List Hole) (C : List (List Hole)) (g : LHeap) (lv : List Hole) (Mk : MachineState)
    (f : Form) (q : Word) (qB : List Hole) (T : List (List Hole)) (g' : LHeap) (lv' : List Hole),
    OuMem env top ret m0 R0 live own τ res fs src ebsL sbs k Cp Pd bufB C g lv Mk ∧ src[k]? = some f ∧
    FrameW (Wf env top lv) Mk M ∧ env.Static M ∧ M.code = m0.code ∧
    R .x2 = top + 18446744073709551440#64 ∧ R .x19 = BitVec.ofNat 64 (fs.length + k) ∧
    R .x25 = BitVec.ofNat 64 k ∧ R .x27 = 0xa0002008#64 ∧ R .x20 = BitVec.ofNat 64 f.terms.length ∧
    R .x12 = q ∧ BufH q (40 * f.terms.length) qB ∧ q.toNat + 40 * f.terms.length < 2 ^ 64 ∧
    T.length = f.terms.length ∧ ArrH 40 TermAtH M q f.terms T ∧
    AllocAt env.alloc M g' lv' ∧ lv'.Perm (qB ++ T.flatten ++ lv) ∧ g'.list.hi ≤ τ + spent res src (k + 1) ∧
    NewB live own lv (R0 .x10) τ (spent res src (k + 1)) (qB ++ T.flatten)

end Rv64mc.ProofF.Layout.SpecExtend
