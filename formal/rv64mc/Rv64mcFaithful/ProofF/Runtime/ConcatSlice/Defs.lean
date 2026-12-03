/-
  Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Defs

  **What `[&[E]]::concat`'s parts share** (`Rv64mc.GenF.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat`, 97
  instructions, wave T3): `ConcatSliceEC`'s precondition (`CPre`), the run's fixed facts (`Fx`), and its state at the
  copy loop's head (`Stg`): the vector in the frame's slots `top - 88` to `top - 72` with capacity the total, its
  buffer `q` holding the first `k` slices' limbs, the buffer's block new since the entry and ending below
  `τ + allocP (16 S)`, the frame's saved registers, and the memory changed only where the entry's blocks in use are not
  (`StepW` of the entry's live set at the entry's `sp`).

  ## Main definitions

  * `CPre`, `Fx`, `Stg`, `preLen`, `lenSum`

  ## Main results

  * `flatten_take_succ`, `preLen_succ`, `preLen_le`: the slices' lengths as the loops add them
  * `Fx.arr_kept`, `Fx.arr_win`, `Fx.len_at`, `Fx.ptr_at`, `Fx.slice_kept`: what the run keeps of the entry
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Layout.Concat.Entry
import Rv64mcFaithful.ProofF.Layout.Concat.Exit
import Rv64mc.GenF.Tmpl.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat

namespace Rv64mc.ProofF.Runtime.ConcatSlice

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.ProofF.Layout.Concat (Saved vOf)
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (Link tmpl)

/-- **`ConcatSliceEC`'s precondition** after `own = []`. -/
def CPre (env : EnvH) (ss : List (List E)) (live : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  ss ≠ [] ∧ (regs .x11).toNat % 8 = 0 ∧ regs .x12 = BitVec.ofNat 64 ss.length ∧
    ReadOk env (regs .x2) (regs .x11) (sliceB * ss.length) ∧ OffFree env live (regs .x11) (sliceB * ss.length) ∧
    (∀ k (h : k < ss.length), SliceEAt env (regs .x2) m (regs .x11 + BitVec.ofNat 64 (sliceB * k)) ss[k] ∧
      (ss[k] = [] ∨
        Shared.Apart (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k))) (eB * ss[k].length) (regs .x10) vecB ∧
          OffFree env live (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k))) (eB * ss[k].length))) ∧
    SretOk env live regs ∧ Shared.Apart (regs .x10) vecB (regs .x11) (sliceB * ss.length) ∧
    eB * ss.flatten.length ≤ 2 ^ 63 - 1

/-- The first `k` slices' total length. -/
abbrev preLen (ss : List (List E)) (k : Nat) : Nat := (ss.take k).flatten.length

/-- The first `k` lengths in the array at `a`, as the code reads them. -/
def lenSum (m : MachineState) (a : Word) (k : Nat) : Nat :=
  ((List.range k).map fun j => (m.getMem (a + BitVec.ofNat 64 (sliceB * j + sliceLen))).toNat).sum

theorem lenSum_succ (m : MachineState) (a : Word) (k : Nat) :
    lenSum m a (k + 1) = lenSum m a k + (m.getMem (a + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat := by
  simp [lenSum, List.range_succ]

theorem flatten_take_succ {ss : List (List E)} {k : Nat} (hk : k < ss.length) :
    (ss.take (k + 1)).flatten = (ss.take k).flatten ++ ss[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatten_append, List.flatten_singleton]

theorem preLen_succ {ss : List (List E)} {k : Nat} (hk : k < ss.length) :
    preLen ss (k + 1) = preLen ss k + ss[k].length := by
  simp only [preLen, flatten_take_succ hk, List.length_append]

theorem preLen_le (ss : List (List E)) (k : Nat) : preLen ss k ≤ ss.flatten.length := by
  have := congrArg (fun l => (List.flatten l).length) (List.take_append_drop k ss)
  simp only [List.flatten_append, List.length_append] at this
  simp only [preLen]; omega

theorem preLen_all (ss : List (List E)) : preLen ss ss.length = ss.flatten.length := by
  simp [preLen]

/-- **The run's fixed facts**: the template, the image's allocator, the callees' contracts, the stack, the entry's
registers `R0` and memory `m0`, the precondition, the ghost allocator at entry. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needC : Nat) (top : Word)
    (m0 : MachineState) (R0 : Reg → Word) (live : List Hole) (τ : Nat) (ss : List (List E)) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  haff : AffSpecT env p L.allocateFirstFit.idx
  hcpy : MemcpyGH env p L.memcpy.idx needC
  hhalt : HaltH env p L.halt.idx
  stk : env.stackLimit.toNat + 96 + needC ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0
  hsp : R0 .x2 = top
  pre : CPre env ss live R0 m0
  hheap : ∃ h, AllocAt env.alloc m0 h live ∧ h.list.hi ≤ τ

/-- **The state at the copy loop's head after `k` slices**: the vector's header in the frame's slots (capacity the
total `S`, the buffer `q`, the length the first `k` slices'), the buffer's block `B` new since the entry and ending
below `τ + allocP (16 S)`, its first words the first `k` slices' limbs, the allocator in memory with `B` and the
entry's blocks in use, the memory written only where `StepW` of the entry says, the saved registers, the static data,
the code. -/
structure Stg (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (ss : List (List E)) (k : Nat) (q : Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  cap : M.getMem (vOf top) = BitVec.ofNat 64 ss.flatten.length
  ptr : M.getMem (top + 18446744073709551536#64) = q
  len : M.getMem (top + 18446744073709551544#64) = BitVec.ofNat 64 (preLen ss k)
  buf : ∃ B, BufH q (eB * ss.flatten.length) B ∧ lv.Perm (B ++ live) ∧
    ∀ b ∈ B, b ∉ live ∧ b.stop ≤ τ + allocP (eB * ss.flatten.length)
  qlt : q.toNat + eB * ss.flatten.length < 2 ^ 64
  q8 : ss.flatten.length = 0 ∨ q.toNat % 8 = 0
  els : EListAtH M q ((ss.take k).flatten.map Model.limbs)
  mem : AllocAt env.alloc M g lv
  hi : g.list.hi ≤ τ + allocP (eB * ss.flatten.length)
  frame : FrameW (StepW env live top) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code

section Fx

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List E)}

/-- The entry's blocks in use, inside the heap and ending below `τ`. -/
theorem Fx.live_bound (F : Fx env p i L needC top m0 R0 live τ ss) {b : Hole} (hb : b ∈ live) :
    env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ b.stop ≤ τ ∧ 0 < b.size := by
  obtain ⟨h, hA, hτ⟩ := F.hheap
  have hk := hA.1.2.2.1.block b hb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have := hA.1.2.2.1.stop_le_hi hb
  have : 0 < minSize := by decide
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **The caller's stack at and above the entry `sp` is not written.** -/
theorem Fx.not_stepW_above (F : Fx env p i L needC top m0 R0 live τ ss) {a : Word} (h : top.toNat ≤ a.toNat) :
    ¬ StepW env live top a := by
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have := F.stk
  rintro (h' | h' | h' | h')
  · omega
  · exact h'
  · omega
  · omega

/-- **A word inside a block in use at entry is not written.** -/
theorem Fx.not_stepW_live (F : Fx env p i L needC top m0 R0 live τ ss) {a : Word} {b : Hole} (hb : b ∈ live)
    (hm : b.Mem a.toNat) : ¬ StepW env live top a := by
  obtain ⟨f1, f2, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  obtain ⟨b1, b2, -, -⟩ := F.live_bound hb
  simp only [Hole.Mem, Hole.stop] at hm b2
  rintro (h' | h' | h' | ⟨-, -, hp⟩)
  · omega
  · exact h'
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **An input range is not written**: readable (below the stack limit or at and above `sp`) and `OffFree`. -/
theorem Fx.not_stepW_in (F : Fx env p i L needC top m0 R0 live τ ss) {a y : Word} {n : Nat}
    (hs : a.toNat + n ≤ env.stackLimit.toNat ∨ top.toNat ≤ a.toNat) (ho : OffFree env live a n)
    (h1 : a.toNat ≤ y.toNat) (h2 : y.toNat < a.toNat + n) : ¬ StepW env live top y := by
  obtain ⟨f1, f2, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have := F.stk
  rcases ho with ho | ⟨ho1, ho2⟩ | ⟨b, hb, hb1, hb2⟩
  · omega
  · rintro (h' | h' | h' | ⟨h', h'', -⟩)
    · omega
    · exact h'
    · omega
    · omega
  · exact F.not_stepW_live hb (by simp only [Hole.Mem, Hole.stop]; omega)

theorem Fx.len_pos (F : Fx env p i L needC top m0 R0 live τ ss) : 0 < ss.length := by
  obtain ⟨h, -⟩ := F.pre
  exact List.length_pos_iff.2 h

/-- **The slice array's bytes**: readable and `OffFree`, below `2^32`. -/
theorem Fx.arr_facts (F : Fx env p i L needC top m0 R0 live τ ss) :
    inWindow (R0 .x11) (16 * ss.length) = true ∧
      ((R0 .x11).toNat + 16 * ss.length ≤ env.stackLimit.toNat ∨ top.toNat ≤ (R0 .x11).toNat) ∧
      OffFree env live (R0 .x11) (16 * ss.length) := by
  obtain ⟨-, h8, -, hr, ho, -⟩ := F.pre
  have hn := F.len_pos
  have e1 : (R0 .x11).toNat / 8 * 8 = (R0 .x11).toNat := by omega
  have e2 : ((R0 .x11).toNat + 16 * ss.length + 7) / 8 * 8 = (R0 .x11).toNat + 16 * ss.length := by omega
  rcases hr with hr | ⟨hw, hr⟩
  · simp only [sliceB, GenF.Layouts.SliceE.byteSize] at hr; omega
  simp only [sliceB, GenF.Layouts.SliceE.byteSize] at hw hr ho
  rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel_left] at hw
  rw [e1, e2, F.hsp] at hr
  exact ⟨hw, hr, ho⟩

theorem Fx.arr_lt (F : Fx env p i L needC top m0 R0 live τ ss) :
    (R0 .x11).toNat + 16 * ss.length ≤ 0xc0000000 := by
  have := inWindow_iff.1 F.arr_facts.1
  omega

/-- **The slice array is kept** by a memory written only where `StepW` says. -/
theorem Fx.arr_kept (F : Fx env p i L needC top m0 R0 live τ ss) {M : MachineState}
    (hf : FrameW (StepW env live top) m0 M) {c : Nat} (hc : c + 8 ≤ 16 * ss.length) :
    M.getMem (R0 .x11 + BitVec.ofNat 64 c) = m0.getMem (R0 .x11 + BitVec.ofNat 64 c) := by
  obtain ⟨-, hs, ho⟩ := F.arr_facts
  have hl := F.arr_lt
  have e : (R0 .x11 + BitVec.ofNat 64 c).toNat = (R0 .x11).toNat + c := toNat_add_ofNat (by omega)
  exact hf _ (F.not_stepW_in hs ho (by omega) (by omega))

/-- **A word of the slice array is in a window.** -/
theorem Fx.arr_win (F : Fx env p i L needC top m0 R0 live τ ss) {c : Nat} (hc : c + 8 ≤ 16 * ss.length) :
    inWindow (R0 .x11 + BitVec.ofNat 64 c) 8 = true := by
  have hw := inWindow_iff.1 F.arr_facts.1
  have hl := F.arr_lt
  have e : (R0 .x11 + BitVec.ofNat 64 c).toNat = (R0 .x11).toNat + c := toNat_add_ofNat (by omega)
  exact inWindow_iff.2 (by rw [e]; omega)

/-- The `k`-th slice's predicate at entry. -/
theorem Fx.slice (F : Fx env p i L needC top m0 R0 live τ ss) {k : Nat} (hk : k < ss.length) :
    ESliceH env top (m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)))
      (m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k + 8))) ss[k] m0 := by
  obtain ⟨-, -, -, -, -, hall, -⟩ := F.pre
  have h := (hall k hk).1
  unfold SliceEAt at h
  rw [F.hsp, addK_addK, addK_addK] at h
  simpa [sliceB, sliceLen] using h

/-- **The `k`-th slice's length** at entry. -/
theorem Fx.len_at (F : Fx env p i L needC top m0 R0 live τ ss) {k : Nat} (hk : k < ss.length) :
    m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k + 8)) = BitVec.ofNat 64 ss[k].length :=
  (F.slice hk).1

/-- **A nonempty slice's elements are readable and `OffFree`.** -/
theorem Fx.slice_facts (F : Fx env p i L needC top m0 R0 live τ ss) {k : Nat} (hk : k < ss.length)
    (hne : ss[k] ≠ []) :
    (m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k))).toNat % 8 = 0 ∧
      inWindow (m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k))) (16 * ss[k].length) = true ∧
      ((m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k))).toNat + 16 * ss[k].length ≤ env.stackLimit.toNat ∨
        top.toNat ≤ (m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k))).toNat) ∧
      OffFree env live (m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k))) (16 * ss[k].length) := by
  obtain ⟨-, -, -, -, -, hall, -⟩ := F.pre
  obtain ⟨-, -, h3⟩ := F.slice hk
  rcases h3 with h3 | ⟨h8, hw, hs⟩
  · exact absurd h3 hne
  rcases (hall k hk).2 with h | ⟨-, ho⟩
  · exact absurd h hne
  simp only [sliceB, GenF.Layouts.SliceE.byteSize, eB, GenF.Layouts.E.byteSize] at ho hw hs
  exact ⟨h8, hw, hs, ho⟩

/-- **The `k`-th slice is kept**: its limbs read through a memory written only where `StepW` says. -/
theorem Fx.slice_kept (F : Fx env p i L needC top m0 R0 live τ ss) {M : MachineState}
    (hf : FrameW (StepW env live top) m0 M) {k : Nat} (hk : k < ss.length) :
    EListAtH M (m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k))) (ss[k].map Model.limbs) := by
  obtain ⟨-, ⟨hlt, hel⟩, -⟩ := F.slice hk
  refine ⟨hlt, fun t ht => ?_⟩
  have hne : ss[k] ≠ [] := fun h => by simp only [h, List.map_nil, List.length_nil] at ht; omega
  obtain ⟨-, hw, hs, ho⟩ := F.slice_facts hk hne
  have hwl := inWindow_iff.1 hw
  simp only [List.length_map] at ht hlt
  generalize m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) = a at *
  obtain ⟨e0, e1⟩ := hel t (by simpa using ht)
  unfold EAtH at e0 e1 ⊢
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at e0 e1 ⊢
  have ea : (a + BitVec.ofNat 64 (16 * t)).toNat = a.toNat + 16 * t := toNat_add_ofNat (by omega)
  have eb : (a + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8).toNat = a.toNat + 16 * t + 8 := by
    rw [toNat_add_ofNat (by omega), ea]
  have ec : (a + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 0).toNat = a.toNat + 16 * t := by
    rw [BitVec.add_zero, ea]
  refine ⟨?_, ?_⟩
  · rw [hf _ (F.not_stepW_in hs ho (by omega) (by omega))]; exact e0
  · rw [hf _ (F.not_stepW_in hs ho (by omega) (by omega))]; exact e1

/-- **The total in bytes is at most `isize::MAX`.** -/
theorem Fx.total_le (F : Fx env p i L needC top m0 R0 live τ ss) : 16 * ss.flatten.length ≤ 2 ^ 63 - 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := F.pre
  simpa [eB, GenF.Layouts.E.byteSize] using h

/-- **The code's sum of the first `k` lengths** is the first `k` slices' total. -/
theorem Fx.lenSum_eq (F : Fx env p i L needC top m0 R0 live τ ss) :
    ∀ k, k ≤ ss.length → lenSum m0 (R0 .x11) k = preLen ss k
  | 0, _ => by simp [lenSum, preLen]
  | k + 1, hk => by
    rw [lenSum_succ, F.lenSum_eq k (by omega), preLen_succ (by omega)]
    have h := F.len_at (k := k) (by omega)
    simp only [sliceB, sliceLen, GenF.Layouts.SliceE.byteSize, GenF.Layouts.SliceE.len] at h ⊢
    have hb := preLen_le ss (k + 1)
    rw [preLen_succ (by omega)] at hb
    have := F.total_le
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end Fx

end Rv64mc.ProofF.Runtime.ConcatSlice
