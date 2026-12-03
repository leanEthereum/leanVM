/-
  Rv64mcFaithful.ProofF.Layout.Concat.Defs

  **What `[&[Form]]::concat`'s parts share** (`Rv64mc.GenF.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat`, 87
  instructions): the run's fixed facts (`Fx`), and its state between `spec_extend` calls (`Stg`): the vector in the
  frame's slot `top - 88` holds the first `k` slices' `Form`s at capacity the total, its blocks new since the entry and
  ending below `τ` plus what has been allocated (`spentC`), the frame's saved registers, and the memory changed only
  where the entry's blocks in use are not (`StepW` of the entry's live set at the entry's `sp`).

  ## Main definitions

  * `vOf`, `Saved`, `spentC`, `Fx`, `Stg`

  ## Main results

  * `spent_succ`, `spent_le`, `len_pre`, `spentC_three`, `spentC_zero`: the costs as the calls add them
  * `append_diff_self`, `hi_le_new`, `forms_own`: lists, the allocator's top, a vector's owned buffer
  * `Fx.not_stepW_above`, `Fx.not_stepW_live`, `Fx.arr_kept`, `Fx.slice_kept`: what the run keeps of the entry
-/

import Rv64mcFaithful.ProofF.Layout.CloneLemmas
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.GenF.Tmpl.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat

namespace Rv64mc.ProofF.Layout.Concat

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat (Link tmpl)

/-- The vector's slot, `sp + 8` of the frame, `top - 88`. -/
abbrev vOf (top : Word) : Word := top + 18446744073709551528#64

/-- **The saved registers** in the frame: `ra` at `top - 8`, `s0`, `s1`, `s2` to `s6` below it. -/
def Saved (top ret : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = R0 .x8 ∧
    M.getMem (top + 18446744073709551592#64) = R0 .x9 ∧ M.getMem (top + 18446744073709551584#64) = R0 .x18 ∧
    M.getMem (top + 18446744073709551576#64) = R0 .x19 ∧ M.getMem (top + 18446744073709551568#64) = R0 .x20 ∧
    M.getMem (top + 18446744073709551560#64) = R0 .x21 ∧ M.getMem (top + 18446744073709551552#64) = R0 .x22

/-- **What the run has allocated** after `k` calls: the result's buffer, then the clones of the first `k` slices. -/
def spentC (ss : List (List Form)) (k : Nat) : Nat :=
  bufCost 24 ss.flatten.length + (((ss.take k).flatten).map cloneCost).sum

/-- **The run's fixed facts**: the template, the image's allocator and constant, the callees' contracts, the stack,
the entry's registers `R0` and memory `m0`, the precondition, the ghost allocator at entry. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needS : Nat) (top : Word)
    (m0 : MachineState) (R0 : Reg → Word) (live : List Hole) (τ : Nat) (ss : List (List Form)) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hd : (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo, 0x0555555555555555#64) ∈ env.data
  haff : AffSpecT env p L.allocateFirstFit.idx
  hse : SpecExtendFormC env p L.specExtend.idx needS
  hhalt : HaltH env p L.halt.idx
  stk : env.stackLimit.toNat + 96 + needS ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0
  hsp : R0 .x2 = top
  pre : ConcatPre ss live [] τ R0 m0
  hheap : ∃ h, AllocAt env.alloc m0 h live ∧ h.list.hi ≤ τ

/-- **The state after `k` calls**: the vector's capacity the total, its `Form`s the first `k` slices', owning blocks
`B` that are not the entry's and end below `τ + spentC ss k`, the allocator in memory with `B` and the entry's blocks
in use, the memory written only where `StepW` of the entry says, the saved registers, the static data, the code. -/
structure Stg (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (ss : List (List Form)) (k : Nat) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  cap : M.getMem (vOf top) = BitVec.ofNat 64 ss.flatten.length
  vec : ∃ B, FormsAtH M (vOf top) (ss.take k).flatten B ∧ lv.Perm (B ++ live) ∧
    ∀ b ∈ B, b ∉ live ∧ b.stop ≤ τ + spentC ss k
  mem : AllocAt env.alloc M g lv
  hi : g.list.hi ≤ τ + spentC ss k
  frame : FrameW (StepW env live top) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code

/-! ## Costs -/

theorem flatten_take_succ {ss : List (List Form)} {k : Nat} (hk : k < ss.length) :
    (ss.take (k + 1)).flatten = (ss.take k).flatten ++ ss[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatten_append, List.flatten_singleton]

/-- **A call's clones add up**: the `k`-th slice's clones after the first `k` slices'. -/
theorem spent_succ {ss : List (List Form)} {k : Nat} (hk : k < ss.length) :
    spentC ss k + (ss[k].map cloneCost).sum = spentC ss (k + 1) := by
  unfold spentC
  rw [flatten_take_succ hk, List.map_append, List.sum_append]
  omega

theorem flatten_take_drop (ss : List (List Form)) (k : Nat) :
    (ss.take k).flatten ++ (ss.drop k).flatten = ss.flatten := by
  rw [← List.flatten_append, List.take_append_drop]

/-- **The first `k + 1` slices fit the total.** -/
theorem len_pre {ss : List (List Form)} {k : Nat} (hk : k < ss.length) :
    (ss.take k).flatten.length + ss[k].length ≤ ss.flatten.length := by
  have := congrArg List.length (flatten_take_drop ss (k + 1))
  rw [List.length_append, flatten_take_succ hk, List.length_append] at this
  omega

/-- **What is spent after `k` calls is at most the whole.** -/
theorem spent_le (ss : List (List Form)) (k : Nat) : spentC ss k ≤ concatP ss := by
  unfold spentC concatP
  have := congrArg (fun l => (l.map cloneCost).sum) (flatten_take_drop ss k)
  simp only [List.map_append, List.sum_append] at this
  show _ ≤ bufCost 24 _ + _
  omega

theorem spentC_three {ss : List (List Form)} (h : ss.length = 3) : spentC ss 3 = concatP ss := by
  unfold spentC concatP
  rw [List.take_of_length_le (by omega)]

theorem spentC_zero (ss : List (List Form)) : spentC ss 0 = bufCost 24 ss.flatten.length := by
  simp [spentC]

/-! ## Lists and the allocator -/

theorem append_diff_self (o X : List Hole) : (o ++ X).diff o = X := by
  induction o with
  | nil => rfl
  | cons a o ih => rw [List.cons_append, List.diff_cons, List.erase_cons_head, ih]

/-- **The top after a call is at most `τ + D`** where every block it added ends there. -/
theorem hi_le_new {ae : AllocEnv} {m0 M : MachineState} {h0 g : LHeap} {live lv : List Hole} {τ D : Nat}
    (hok : ae.bottom ≤ ae.top) (hA0 : AllocAt ae m0 h0 live) (hτ : h0.list.hi ≤ τ) (hA : AllocAt ae M g lv)
    (hr : ∀ b ∈ lv, b ∉ live → b.stop ≤ τ + D) (hl : ∀ b ∈ lv, b ∈ live → b.stop ≤ τ) : g.list.hi ≤ τ + D := by
  have hb0 := GhostOk.bottom_le_hi hA0.1 hok
  have e1 := hA0.1.1
  have e2 := hA.1.1
  have e3 := hA.1.2.1
  by_cases ht : τ + D ≤ ae.top
  · refine hA.1.2.2.1.hi_le (by omega) (by omega) fun b hb => ?_
    by_cases hbl : b ∈ live
    · have := hl b hb hbl; omega
    · exact hr b hb hbl
  · have := hA.1.2.2.1.hi_le_top; omega

/-- **A vector of `Form`s owns its buffer first**: `oldBlocks` of its header, then its elements' blocks. -/
theorem forms_own {M : MachineState} {V : Word} {xs : List Form} {B : List Hole} (h : FormsAtH M V xs B) :
    ∃ ebs, B = oldBlocks (memNat M V.toNat) (memNat M (V.toNat + 8)) 24 ++ ebs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, -, hlt, -, hbuf, -, -, rfl⟩ := h
  refine ⟨ebs.flatten, ?_⟩
  have e0 : BitVec.ofNat 64 V.toNat = V + BitVec.ofNat 64 GenF.Layouts.Vec.cap := by
    rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero]; simp
  have e8 : BitVec.ofNat 64 (V.toNat + 8) = V + BitVec.ofNat 64 GenF.Layouts.Vec.ptr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [GenF.Layouts.Vec.ptr]
  have hC : memNat M V.toNat = cap := by
    unfold memNat; rw [e0, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hP : memNat M (V.toNat + 8) = ptr.toNat := by unfold memNat; rw [e8, hp]
  rw [hC, hP, ← BufH.eq_oldBlocks (by decide) hbuf]

/-- A word read as a number, and back. -/
theorem getMem_of_memNat {M : MachineState} {a : Word} {n : Nat} (h : memNat M a.toNat = n) :
    M.getMem a = BitVec.ofNat 64 n := by
  unfold memNat at h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem memNat_of_getMem {M : MachineState} {a : Word} {n : Nat} (h : M.getMem a = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) : memNat M a.toNat = n := by
  unfold memNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem upd_ne {R : Reg → Word} {v : Word} {r : Reg} (h : r ≠ .x1) : updReg R .x1 v r = R r := by
  simp [updReg_apply, h]

/-- The calling convention's registers through a call, the link register set before it. -/
theorem abiRegs_upd {sp v : Word} {R r' : Reg → Word} (h : AbiRegs sp (updReg R .x1 v) r') : AbiRegs sp R r' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  simp only [upd_ne (show Reg.x8 ≠ .x1 by decide), upd_ne (show Reg.x9 ≠ .x1 by decide),
    upd_ne (show Reg.x18 ≠ .x1 by decide), upd_ne (show Reg.x19 ≠ .x1 by decide),
    upd_ne (show Reg.x20 ≠ .x1 by decide), upd_ne (show Reg.x21 ≠ .x1 by decide),
    upd_ne (show Reg.x22 ≠ .x1 by decide), upd_ne (show Reg.x23 ≠ .x1 by decide),
    upd_ne (show Reg.x24 ≠ .x1 by decide), upd_ne (show Reg.x25 ≠ .x1 by decide),
    upd_ne (show Reg.x26 ≠ .x1 by decide), upd_ne (show Reg.x27 ≠ .x1 by decide)] at *
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩

/-- **A `Form` is kept** by its 24 bytes and its blocks (`VecAtH.move`'s element hypothesis). -/
theorem formEl_keep (M M' : MachineState) (a : Word) (x : Form) (eb : List Hole) (he : FormAtH M a x eb)
    (hp : a.toNat + 24 < 2 ^ 64)
    (hk : ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + 24 → M'.getMem y = M.getMem y)
    (hb : ∀ y, InBlocks eb y → M'.getMem y = M.getMem y) : FormAtH M' a x eb := by
  have e : ∀ o, o < 24 → (a + BitVec.ofNat 64 o).toNat = a.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  refine formAtH_congr he (fun o ho => hk _ ?_ ?_) hb
  · rcases ho with rfl | rfl | rfl <;> rw [e _ (by omega)] <;> omega
  · rcases ho with rfl | rfl | rfl <;> rw [e _ (by omega)] <;> omega

/-- **The code's `24 n`**, as two shifts. -/
theorem shl24 {x : Word} {n : Nat} (hn : n ≤ 2 ^ 27) (h : x.toNat + 24 * n < 2 ^ 64) :
    (x + (BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3)).toNat = x.toNat + 24 * n := by
  have e : (BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3).toNat = 24 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_add, e]
  omega

section Fx

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS : Nat} {top : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List Form)}

/-- The entry's blocks in use, inside the heap and ending below `τ`. -/
theorem Fx.live_bound (F : Fx env p i L needS top m0 R0 live τ ss) {b : Hole} (hb : b ∈ live) :
    env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ b.stop ≤ τ ∧ 0 < b.size := by
  obtain ⟨h, hA, hτ⟩ := F.hheap
  have hk := hA.1.2.2.1.block b hb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have := hA.1.2.2.1.stop_le_hi hb
  have : 0 < minSize := by decide
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **The caller's stack at and above the entry `sp` is not written.** -/
theorem Fx.not_stepW_above (F : Fx env p i L needS top m0 R0 live τ ss) {a : Word} (h : top.toNat ≤ a.toNat) :
    ¬ StepW env live top a := by
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have := F.stk
  rintro (h' | h' | h' | h')
  · omega
  · exact h'
  · omega
  · omega

/-- **A word inside a block in use at entry is not written.** -/
theorem Fx.not_stepW_live (F : Fx env p i L needS top m0 R0 live τ ss) {a : Word} {b : Hole} (hb : b ∈ live)
    (hm : b.Mem a.toNat) : ¬ StepW env live top a := by
  obtain ⟨f1, f2, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  obtain ⟨b1, b2, -, -⟩ := F.live_bound hb
  simp only [Hole.Mem, Hole.stop] at hm b2
  rintro (h' | h' | h' | ⟨-, -, hp⟩)
  · omega
  · exact h'
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The slice array is kept**: it lies above the entry `sp` or inside a block in use at entry. -/
theorem Fx.arr_kept (F : Fx env p i L needS top m0 R0 live τ ss) {M : MachineState}
    (hf : FrameW (StepW env live top) m0 M) {c : Nat} (hc : c + 8 ≤ 48) :
    M.getMem (R0 .x11 + BitVec.ofNat 64 c) = m0.getMem (R0 .x11 + BitVec.ofNat 64 c) := by
  obtain ⟨-, -, -, ⟨-, hd⟩, -⟩ := F.pre
  have htp := F.win.top_le
  have hhe := F.win.heapEnd_le
  rw [F.hsp] at hd
  simp only [GenF.Layouts.SliceE.byteSize, Nat.reduceMul] at hd
  apply hf
  rcases hd with ⟨h1, h2⟩ | ⟨b, hbl, -, h1, h2⟩
  · have e : (R0 .x11 + BitVec.ofNat 64 c).toNat = (R0 .x11).toNat + c := toNat_add_ofNat (by omega)
    exact F.not_stepW_above (by rw [e]; omega)
  · have := F.live_bound hbl
    have e : (R0 .x11 + BitVec.ofNat 64 c).toNat = (R0 .x11).toNat + c := toNat_add_ofNat (by omega)
    exact F.not_stepW_live hbl (by simp only [Hole.Mem, Hole.stop] at h2 ⊢; rw [e]; omega)

/-- **The `k`-th source slice is kept**: its `Form`s lie above the entry `sp` or inside a block in use at entry, and
own only blocks in use at entry. -/
theorem Fx.slice_kept (F : Fx env p i L needS top m0 R0 live τ ss) {M : MachineState}
    (hf : FrameW (StepW env live top) m0 M) {k : Nat} (hk : k < ss.length) :
    ∃ sbs, FormSliceAtH M
        (m0.getMem (R0 .x11 + BitVec.ofNat 64 (GenF.Layouts.SliceE.byteSize * k + GenF.Layouts.SliceE.ptr)))
        ss[k] sbs ∧ ∀ b ∈ sbs, b ∈ live := by
  obtain ⟨-, -, -, -, hall⟩ := F.pre
  obtain ⟨-, hsrc, sbs, hsl, hsbs⟩ := hall k hk
  refine ⟨sbs, ?_, hsbs⟩
  obtain ⟨ebs, hov, harr, rfl⟩ := formSliceAtH_arr hsl
  have htp := F.win.top_le
  rw [F.hsp] at hsrc
  simp only [GenF.Layouts.Form.byteSize] at hsrc
  have harr' := harr.keepF (M' := M) hov fun y hy => hf y (by
    rcases hy with ⟨h1, h2⟩ | ⟨b, hb, hm⟩
    · rcases hsrc with h0 | ⟨-, ⟨h3, -⟩ | ⟨b, hbl, -, h3, h4⟩⟩
      · omega
      · exact F.not_stepW_above (by omega)
      · exact F.not_stepW_live hbl (by simp only [Hole.Mem, Hole.stop] at h4 ⊢; omega)
    · exact F.not_stepW_live (hsbs b hb) hm)
  exact ⟨ebs, hov, harr'.1, harr'.2, rfl⟩

/-- **A slice holds at most `2^27` `Form`s**: it lies in a window. -/
theorem Fx.len_lt (F : Fx env p i L needS top m0 R0 live τ ss) {k : Nat} (hk : k < ss.length) :
    ss[k].length ≤ 2 ^ 27 := by
  obtain ⟨-, -, -, -, hall⟩ := F.pre
  obtain ⟨-, hsrc, -⟩ := hall k hk
  have hhe := F.win.heapEnd_le
  simp only [GenF.Layouts.Form.byteSize] at hsrc
  rcases hsrc with h0 | ⟨-, ⟨-, h2⟩ | ⟨b, hbl, -, -, h2⟩⟩
  · omega
  · omega
  · have := F.live_bound hbl; omega

/-- **The total is below `2^29`.** -/
theorem Fx.total_lt (F : Fx env p i L needS top m0 R0 live τ ss) : ss.flatten.length < 2 ^ 29 := by
  obtain ⟨-, h3, -⟩ := F.pre
  have l0 := F.len_lt (k := 0) (by omega)
  have l1 := F.len_lt (k := 1) (by omega)
  have l2 := F.len_lt (k := 2) (by omega)
  obtain ⟨s0, s1, s2, rfl⟩ := List.length_eq_three.1 h3
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at l0 l1 l2
  omega

/-- **A word of the slice array is in a window.** -/
theorem Fx.arr_win (F : Fx env p i L needS top m0 R0 live τ ss) {c : Nat} (hc : c + 8 ≤ 48) :
    inWindow (R0 .x11 + BitVec.ofNat 64 c) 8 = true := by
  obtain ⟨-, -, -, ⟨-, hd⟩, -⟩ := F.pre
  have htp := F.win.top_le
  have hhe := F.win.heapEnd_le
  rw [F.hsp] at hd
  simp only [GenF.Layouts.SliceE.byteSize, Nat.reduceMul] at hd
  rcases hd with ⟨h1, h2⟩ | ⟨b, hbl, -, h1, h2⟩
  · have e : (R0 .x11 + BitVec.ofNat 64 c).toNat = (R0 .x11).toNat + c := toNat_add_ofNat (by omega)
    exact F.win.stackObj (by rw [e]; have := F.win.stackLimit_ge; have := F.stk; omega) (by rw [e]; omega)
  · have := F.live_bound hbl
    have e : (R0 .x11 + BitVec.ofNat 64 c).toNat = (R0 .x11).toNat + c := toNat_add_ofNat (by omega)
    exact F.win.heap (by rw [e]; omega) (by rw [e]; omega)

/-- **The `k`-th slice's end fits a word.** -/
theorem Fx.slice_end (F : Fx env p i L needS top m0 R0 live τ ss) {k : Nat} (hk : k < ss.length) :
    (m0.getMem (R0 .x11 + BitVec.ofNat 64 (GenF.Layouts.SliceE.byteSize * k + GenF.Layouts.SliceE.ptr))).toNat +
      24 * ss[k].length < 2 ^ 64 := by
  obtain ⟨-, -, -, -, hall⟩ := F.pre
  obtain ⟨-, -, sbs, hsl, -⟩ := hall k hk
  exact hsl.choose_spec.1

end Fx

end Rv64mc.ProofF.Layout.Concat
