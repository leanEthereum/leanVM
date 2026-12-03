/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.BufAt

  **A new block and the elements pushed into it** (wave F3, moved from `Field/Powers/Cut.lean` and
  `Multilinear/StackOffsets/Cut.lean`): the block `(P, A)` returned by an inlined allocation, the ghost allocator with
  it in use, and `E`s stored one after the other from `P`.

  ## Main definitions

  * `BufAt`, `Bk`, `Hp`

  ## Main results

  * `BufAt.push`, `BufAt.frame`: one element pushed; the elements kept by writes outside them
  * `blk_not_prot`, `blk_not_hole`: the block is in no block in use at the call and in no hole
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.Model.Field

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.Model (Limbs)

/-- **The elements `l` from `P`**, `E`'s layout. -/
def BufAt (M : MachineState) (P : Nat) (l : List Limbs) : Prop :=
  ∀ j (h : j < l.length), EAtH M (BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j)) l[j]

/-- **One element pushed**: `e`'s limbs stored at `P + 16 k`, `k = l.length`. -/
theorem BufAt.push {M : MachineState} {P : Nat} {l : List Limbs} (h : BufAt M P l) {w : Word} {e : Limbs}
    (hP : P + 16 * l.length + 16 < 2 ^ 64) (hw : w.toNat = P + 16 * l.length) :
    BufAt ((M.setMem w e.1).setMem (w + 8#64) e.2) P (l ++ [e]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  have ej : ∀ c : Nat, c ≤ 8 → (BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) +
      BitVec.ofNat 64 c).toNat = P + 16 * j + c := fun c hc => by
    simp only [GenF.Layouts.E.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw8 : (w + 8#64).toNat = P + 16 * l.length + 8 := by rw [BitVec.toNat_add, hw]; simp; omega
  unfold EAtH
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1]
  by_cases hjl : j < l.length
  · rw [List.getElem_append_left hjl]
    have h0 := ej 0 (by omega)
    have h1 := ej 8 (by omega)
    rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega)]
    exact h j hjl
  · have hj' : j = l.length := by omega
    subst hj'
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have h0 : BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * l.length) + BitVec.ofNat 64 0 = w :=
      BitVec.eq_of_toNat_eq (by rw [ej 0 (by omega), hw]; rfl)
    have h1 : BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * l.length) + BitVec.ofNat 64 8 =
        w + 8#64 := BitVec.eq_of_toNat_eq (by rw [ej 8 (by omega), hw8])
    rw [h0, h1, MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩

/-- **The elements kept by writes outside `[P, P + 16 l.length)`.** -/
theorem BufAt.frame {M M' : MachineState} {P : Nat} {l : List Limbs} {W : Word → Prop} (h : BufAt M P l)
    (hP : P + 16 * l.length < 2 ^ 64) (hf : FrameW W M M')
    (hW : ∀ a : Word, W a → a.toNat < P ∨ P + 16 * l.length ≤ a.toNat) : BufAt M' P l := by
  intro j hj
  have ej : ∀ c : Nat, c ≤ 8 → (BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) +
      BitVec.ofNat 64 c).toNat = P + 16 * j + c := fun c hc => by
    simp only [GenF.Layouts.E.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨h0, h1⟩ := h j hj
  refine ⟨?_, ?_⟩
  · rw [hf _ fun hx => by have := hW _ hx; rw [ej 0 (by omega)] at this; omega]; exact h0
  · rw [hf _ fun hx => by have := hW _ hx; rw [ej 8 (by omega)] at this; omega]; exact h1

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

/-- Erasing a block from the middle of a list. -/
theorem erase_mid {bF R : List Hole} {b : Hole} : ((bF ++ b :: R).erase b).Perm (bF ++ R) := by
  have := (List.perm_middle (a := b) (l₁ := bF) (l₂ := R)).erase b
  rwa [List.erase_cons_head] at this

/-- **A plain vector's blocks are its buffer's.** -/
theorem pvec_buf {α : Type} {sz : Nat} {E : MachineState → Word → α → Prop} {M : MachineState} {a : Word}
    {xs : List α} {bs : List Hole} (h : PVecAtH sz E M a xs bs) :
    ∃ (cap : Nat) (ptr : Word), M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr ∧ cap < 2 ^ 64 ∧ ptr.toNat + sz * cap < 2 ^ 64 ∧
      BufH ptr (sz * cap) bs := by
  obtain ⟨cap, ptr, buf, ebs, h0, h8, -, -, hlt, hw, hb, hlen, he, rfl⟩ := h
  have : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    exact (he k (by omega) hk).2
  rw [this, List.append_nil]
  exact ⟨cap, ptr, h0, h8, hlt, hw, hb⟩

/-- A list of lists dropped from `j`: its `j`-th then the rest. -/
theorem drop_split {ebs : List (List Hole)} {j : Nat} (hj : j < ebs.length) :
    (ebs.drop j).flatten = ebs[j] ++ (ebs.drop (j + 1)).flatten := by
  rw [List.drop_eq_getElem_cons hj, List.flatten_cons]

/-- **A nonempty buffer is one block.** -/
theorem buf_blk {ptr : Word} {sz cap : Nat} {buf : List Hole} (h : BufH ptr (sz * cap) buf) (hs : 0 < sz)
    (hc : cap ≠ 0) : buf = [⟨ptr.toNat, alignSize (sz * cap)⟩] := by
  rcases h with ⟨h0, -⟩ | ⟨-, ⟨ba, bs⟩, rfl, hba, hbs⟩
  · exact absurd h0 (Nat.mul_ne_zero (by omega) hc)
  · simp only at hba hbs; subst hba hbs; rfl

end Rv64mc.ProofF.Shared
