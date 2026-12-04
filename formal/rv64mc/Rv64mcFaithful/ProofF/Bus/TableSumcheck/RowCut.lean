/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowCut

  **`table_sumcheck`'s rows loop, its cut** (`campaign/faithful/maps/table_sumcheck.md`, "Cut predicates and
  invariants", `RW k`): the loop's fixed data `Rf`, the loop's own writes `Yw` (its stack below the saves' slots it
  owns, the result scratch at the frame's `0x198`, the header's length, the rows' buffer past the rows written, the
  heap outside the blocks in use), the rows written (`RowsOk`) and the cut `RW` at label 1101.

  ## Main definitions

  * `Rf`, `Yw`, `RowsOk`, `rcost`, `rtau`, `RW`

  ## Main results

  * `Yw.mono`, `RowAtH.keep`, `RowsOk.keep`, `EVecAtH.move`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowAlloc
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowCp
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowNs
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowPush
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelR

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier

/-- **The rows loop's fixed data**: the heights' and the tables' pointers, the rows' buffer `rb` at `rp`, the point
`pt` at `P`, the widths' table `TW`, the transcript `trp` owning `bs`, the allocator's word `A`; the zip `Z` of
`m` tables and heights, `T` tables, the point's length `n`; the transcript `t₁` after `sumcheck`; the blocks in use
the point's block `bP`, `lv0`, the top `τ0` and the memory `M0` at the loop's entry. -/
structure Rf where
  H : Word
  Tb : Word
  rp : Word
  P : Word
  TW : Word
  trp : Word
  A : Word
  Z : List (Model.TableRust × Nat)
  T : Nat
  n : Nat
  pt : List E
  t₁ : Model.TState
  bs : List Hole
  rb : Hole
  bP : Hole
  lv0 : List Hole
  τ0 : Nat
  M0 : MachineState

/-- **What the loop writes** besides the transcript, with `lv` in use and `k` rows written: the heap outside `lv`,
the allocator's static and the stack below `sp` (`StepW`), the result scratch (the frame's `0x198` to `0x1b0`), the
header's length (`0x1d0`), and the rows' buffer past the first `k` rows. -/
def Yw (env : EnvH) (top : Word) (c : Rf) (lv : List Hole) (k : Nat) (y : Word) : Prop :=
  StepW env lv (top + 18446744073709551040#64) y ∨ (top.toNat - 168 ≤ y.toNat ∧ y.toNat < top.toNat - 144) ∨
    y.toNat = top.toNat - 112 ∨ (c.rb.addr + 48 * k ≤ y.toNat ∧ y.toNat < c.rb.addr + c.rb.size)

/-- A step's write set shrinks as blocks come into use. -/
theorem stepW_lv {env : EnvH} {lv lv' : List Hole} {sp y : Word} (h : StepW env lv' sp y)
    (hl : ∀ b ∈ lv, b ∈ lv') : StepW env lv sp y := by
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hl b hb, hbo, hm⟩⟩))

/-- **`Yw` shrinks** as blocks come into use and rows are written. -/
theorem Yw.mono {env : EnvH} {top : Word} {c : Rf} {lv lv' : List Hole} {k k' : Nat} {y : Word}
    (h : Yw env top c lv' k' y) (hl : ∀ b ∈ lv, b ∈ lv') (hk : k ≤ k') : Yw env top c lv k y := by
  rcases h with h | h | h | ⟨h1, h2⟩
  · exact .inl (stepW_lv h hl)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨by omega, h2⟩))

/-- **A new block is written by the loop**: in the heap and apart from every block of `lv`, so outside them. -/
theorem StepW.of_new {env : EnvH} {lv : List Hole} {sp y : Word} {b : Hole}
    (hb1 : env.alloc.bottom ≤ b.addr) (hb2 : b.addr + b.size ≤ env.alloc.top) (hd : ∀ b' ∈ lv, Disj b b')
    (hy : b.Mem y.toNat) : StepW env lv sp y := by
  simp only [Hole.Mem, Hole.stop] at hy
  refine .inr (.inr (.inr ⟨by omega, by omega, fun ⟨b', hb', _, hm⟩ => ?_⟩))
  simp only [Hole.Mem, Hole.stop] at hm
  rcases hd b' hb' with h | h <;> simp only [Hole.stop] at h <;> omega

/-- The rows' cost: the prefix's allocation and `next_scalars`' (`tableSumcheckP`'s summand). -/
def rcost (x : Model.TableRust × Nat) : Nat := allocP (GenF.Layouts.E.byteSize * x.2) + collectP x.1.width

/-- The top after `k` rows. -/
def rtau (c : Rf) (k : Nat) : Nat := c.τ0 + ((c.Z.take k).map rcost).sum

theorem rtau_succ (c : Rf) {k : Nat} (hk : k < c.Z.length) : rtau c (k + 1) = rtau c k + rcost c.Z[k] := by
  unfold rtau
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
  simp [Nat.add_assoc]

/-- **The first rows written**: row `j` at `rp + 48 j` owning `ebs[j]`, with the two capacities the
postcondition names. -/
def RowsOk (M : MachineState) (rp : Word) (rows : List (List E × List E)) (ebs : List (List Hole)) : Prop :=
  ebs.length = rows.length ∧ ∀ j (h : j < rows.length) (h' : j < ebs.length),
    RowAtH M (rp + BitVec.ofNat 64 (48 * j)) rows[j] ebs[j] ∧
      M.getMem (rp + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f0 +
        BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 rows[j].1.length ∧
      M.getMem (rp + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f1 +
        BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap rows[j].2.length)

/-- **A row kept under a frame** missing its 48 bytes and its blocks. -/
theorem RowAtH.keep {M M' : MachineState} {a : Word} {r : List E × List E} {bs : List Hole} {W : Word → Prop}
    (h : RowAtH M a r bs) (hf : FrameW W M M')
    (hh : ∀ o, o < 48 → ¬ W (a + BitVec.ofNat 64 o))
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) : RowAtH M' a r bs := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  have e : ∀ o o', o + o' < 48 → a + BitVec.ofNat 64 o + BitVec.ofNat 64 o' = a + BitVec.ofNat 64 (o + o') :=
    fun o o' _ => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨b1, b2, h1.keep hf ?_ fun b hb => hbs b (List.mem_append_left _ hb),
    h2.keep hf ?_ fun b hb => hbs b (List.mem_append_right _ hb), rfl⟩
  · simp only [GenF.Layouts.VecEVecE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [e _ _ (by omega)]; exact hh _ (by omega))
  · simp only [GenF.Layouts.VecEVecE.f1, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [e _ _ (by omega)]; exact hh _ (by omega))

/-- **The rows written, kept under a frame** missing their `48 k` bytes and their blocks. -/
theorem RowsOk.keep {M M' : MachineState} {rp : Word} {rows : List (List E × List E)} {ebs : List (List Hole)}
    {W : Word → Prop} (h : RowsOk M rp rows ebs) (hf : FrameW W M M') (hrp : rp.toNat + 48 * rows.length < 2 ^ 64)
    (hh : ∀ x : Word, rp.toNat ≤ x.toNat → x.toNat < rp.toNat + 48 * rows.length → ¬ W x)
    (hbs : ∀ b ∈ ebs.flatten, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) :
    RowsOk M' rp rows ebs := by
  refine ⟨h.1, fun j hj hj' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 j hj hj'
  have hj48 : 48 * j + 48 ≤ 48 * rows.length := by omega
  have e : ∀ o, o < 48 → (rp + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o).toNat = rp.toNat + 48 * j + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ o, o < 48 → ¬ W (rp + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) := fun o ho =>
    hh _ (by rw [e o ho]; omega) (by rw [e o ho]; omega)
  have e0 : rp + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f0 +
      BitVec.ofNat 64 GenF.Layouts.Vec.cap = rp + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 0 := by
    simp [GenF.Layouts.VecEVecE.f0, GenF.Layouts.Vec.cap]
  have e1 : rp + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f1 +
      BitVec.ofNat 64 GenF.Layouts.Vec.cap = rp + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24 := by
    simp [GenF.Layouts.VecEVecE.f1, GenF.Layouts.Vec.cap]
  refine ⟨h1.keep hf hw fun b hb => hbs b (List.mem_flatten.2 ⟨_, List.getElem_mem hj', hb⟩), ?_, ?_⟩
  · rw [e0] at h2 ⊢; exact (hf _ (hw 0 (by omega))).trans h2
  · rw [e1] at h3 ⊢; exact (hf _ (hw 24 (by omega))).trans h3

/-- **A `Vec<E>` moved**: its header's three words copied to `a'`, its buffer's bytes kept. -/
theorem EVecAtH.move {M M' : MachineState} {a a' : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M a es bs)
    (hc : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (hl : M'.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → M'.getMem x = M.getMem x) :
    EVecAtH M' a' es bs := by
  obtain ⟨cap, ptr, buf, ebs, h1, h2, h3, hle, hlt, hw, hb, hlen, he, rfl⟩ := h
  refine ⟨cap, ptr, buf, ebs, hc.trans h1, hp.trans h2, hl.trans h3, hle, hlt, hw, hb, hlen,
    fun k hk hk' => ⟨?_, (he k hk hk').2⟩, rfl⟩
  simp only [GenF.Layouts.E.byteSize] at hw hb he ⊢
  have hkc : 16 * k + 16 ≤ 16 * cap := by omega
  have hpk : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := toNat_add_ofNat (by omega)
  obtain ⟨⟨e0, e1⟩, -⟩ := he k hk hk'
  rcases hb with ⟨h0, -⟩ | ⟨-, bl, rfl, ha, hs⟩
  · omega
  · have := le_alignSize (16 * cap)
    have hx : ∀ o, o < 16 → (ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o).toNat = ptr.toNat + 16 * k + o :=
      fun o ho => by rw [toNat_add_ofNat (by omega), hpk]
    refine ⟨(hbs bl (by simp) _ ?_ ?_).trans e0, (hbs bl (by simp) _ ?_ ?_).trans e1⟩ <;>
      simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, hx 0 (by omega), hx 8 (by omega)] <;> omega

end Rv64mc.ProofF.Bus.TableSumcheck
