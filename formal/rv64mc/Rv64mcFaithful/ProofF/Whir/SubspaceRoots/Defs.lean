/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Defs

  **`subspace_roots`' cut predicates** (`Rv64mc.GenF.Verifier.Whir.SubspaceRoots`, contract `SubspaceRootsC`). The
  frame is `0x1d0` bytes below the entry `sp` (`top`): the thirteen saves at its top (`pro`, as `Subspace::at`'s),
  the vectors' headers and the loop's spills below them. `n` is `log_n`; the roots' vector has capacity `rcap` and
  `len` words at `rp`, the layer `n` words of capacity at `lp`.

  * `outC`: the frame's words that hold across the outer loop: the allocator's addresses, the layer's capacity
    word, the result's slot, the layer's pointers, `n`, the masks the inlined `clmul` and square load, and the
    roots' header `(rcap, rp, len)`.
  * `itC`: over `outC`, the words of pass `i`: the counts (`8 (n - i)`, `8 (i + 1)`, `n - i`, `i + 1`), the layer's
    end, and the last root's four masked parts and its reversal's.
  * `RootsH`: the heap at a cut: the roots' block and the layer's in use besides `live`, fresh, the top at most
    `τ + alignSize (8 n) + 16 rcap`, the capacity at most `max 4 (2 (len - 1))`.
  * `OuterI i`, `InnerI i j`, `TailI i`: the outer loop's head (index 314) at pass `i`, the inner loop's head
    (index 448) with `j` words rewritten, the tail (index 964) after the rewrite.

  ## Main definitions

  * `spR`, `stores`, `outC`, `itC`, `RootsH`, `RootsW`, `LayerW`, `OuterI`, `InnerI`, `TailI`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Model
import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Bits
import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Mk
import Rv64mc.GenF.Tmpl.Verifier.Whir.SubspaceRoots

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Whir.SubspaceAt (pro)
open Rv64mc.Proof.Whir.SubspaceAtW (step)

/-- The frame's stack pointer, `0x1d0` below the entry's. -/
abbrev spR (top : Word) : Word := top + 0xfffffffffffffe30#64

/-- **Stores at `top`-relative offsets**, in order. -/
def stores (X : MachineState) (top : Word) : List (Word × Word) → MachineState
  | [] => X
  | (c, v) :: l => stores (X.setMem (top + c) v) top l

/-- **The frame's words across the outer loop**, over `X`: the saves, then from `sp + 8` the allocator's `HoleList`
and static (`A`), the layer's capacity word `lc`, the result's slot, the layer's pointers `lp + 8` and `lp`, `n`, the
masks, and the roots' header. -/
def outList (regs : Reg → Word) (A lc lp nw rc rp len : Word) : List (Word × Word) :=
  [(0xfffffffffffffff8#64, regs .x1), (0xfffffffffffffff0#64, regs .x8), (0xffffffffffffffe8#64, regs .x9),
    (0xffffffffffffffe0#64, regs .x18), (0xffffffffffffffd8#64, regs .x19), (0xffffffffffffffd0#64, regs .x20),
    (0xffffffffffffffc8#64, regs .x21), (0xffffffffffffffc0#64, regs .x22), (0xffffffffffffffb8#64, regs .x23),
    (0xffffffffffffffb0#64, regs .x24), (0xffffffffffffffa8#64, regs .x25), (0xffffffffffffffa0#64, regs .x26),
    (0xffffffffffffff98#64, regs .x27), (0xfffffffffffffe38#64, A + 8#64), (0xfffffffffffffe40#64, A),
        (0xfffffffffffffe48#64, lc),
    (0xfffffffffffffe50#64, regs .x10), (0xfffffffffffffe58#64, lp + 8#64), (0xfffffffffffffe60#64, lp),
    (0xfffffffffffffe68#64, nw), (0xfffffffffffffea0#64, 0x0000ffff0000ffff#64),
    (0xfffffffffffffea8#64, 0xff000000#64), (0xfffffffffffffef8#64, 0x5555555555555555#64),
    (0xffffffffffffff00#64, 0x3333333333333333#64), (0xffffffffffffff08#64, 0xff00#64),
    (0xffffffffffffff40#64, 0x2222222222222222#64), (0xffffffffffffff48#64, 0x4444444444444444#64),
    (0xffffffffffffff50#64, 0x8888888888888888#64), (0xffffffffffffff58#64, 0x1111111111111111#64),
    (0xffffffffffffff60#64, 0x0f0f0f0f0f0f0f0f#64), (0xffffffffffffff68#64, rc), (0xffffffffffffff70#64, rp),
    (0xffffffffffffff78#64, len)]

/-- **The frame's words the exit reads**: the saves, the allocator's `HoleList` and static, the layer's capacity
word, the result's slot, the roots' header. -/
def exitList (regs : Reg → Word) (A lc rc rp len : Word) : List (Word × Word) :=
  [(0xfffffffffffffff8#64, regs .x1), (0xfffffffffffffff0#64, regs .x8), (0xffffffffffffffe8#64, regs .x9),
    (0xffffffffffffffe0#64, regs .x18), (0xffffffffffffffd8#64, regs .x19), (0xffffffffffffffd0#64, regs .x20),
    (0xffffffffffffffc8#64, regs .x21), (0xffffffffffffffc0#64, regs .x22), (0xffffffffffffffb8#64, regs .x23),
    (0xffffffffffffffb0#64, regs .x24), (0xffffffffffffffa8#64, regs .x25), (0xffffffffffffffa0#64, regs .x26),
    (0xffffffffffffff98#64, regs .x27), (0xfffffffffffffe38#64, A + 8#64), (0xfffffffffffffe40#64, A),
    (0xfffffffffffffe48#64, lc), (0xfffffffffffffe50#64, regs .x10), (0xffffffffffffff68#64, rc),
    (0xffffffffffffff70#64, rp), (0xffffffffffffff78#64, len)]

/-- The frame's words across the outer loop over `X`. -/
def outC (X : MachineState) (top : Word) (regs : Reg → Word) (A lc lp nw rc rp len : Word) : MachineState :=
  stores X top (outList regs A lc lp nw rc rp len)

/-- **The words of pass `i`** over `Y`: `8 (n - i)` (twice), `8 (i + 1)`, `n - i`, `i + 1` (twice), the layer's end
`le`, and the last root `rt`'s four masked parts and its reversal's. -/
def itcList (n i : Nat) (le rt : Word) : List (Word × Word) :=
  [(0xfffffffffffffe98#64, BitVec.ofNat 64 (i + 1)), (0xfffffffffffffe78#64, BitVec.ofNat 64 (8 * (i + 1))),
    (0xfffffffffffffe80#64, BitVec.ofNat 64 (8 * (n - i))), (0xfffffffffffffef0#64, le),
    (0xfffffffffffffe90#64, BitVec.ofNat 64 (i + 1)), (0xfffffffffffffe88#64, BitVec.ofNat 64 (n - i)),
    (0xfffffffffffffe70#64, BitVec.ofNat 64 (8 * (n - i))),
    (0xfffffffffffffee8#64, rt &&& 0x1111111111111111#64), (0xfffffffffffffee0#64, rt &&& 0x2222222222222222#64),
    (0xfffffffffffffed8#64, rt &&& 0x4444444444444444#64), (0xfffffffffffffed0#64, rt &&& 0x8888888888888888#64),
    (0xfffffffffffffec8#64, rt.reverse &&& 0x1111111111111111#64),
    (0xfffffffffffffec0#64, rt.reverse &&& 0x2222222222222222#64),
    (0xfffffffffffffeb8#64, rt.reverse &&& 0x4444444444444444#64),
    (0xfffffffffffffeb0#64, rt.reverse &&& 0x8888888888888888#64)]

/-- The words of pass `i` over `Y`. -/
def itC (Y : MachineState) (top : Word) (n i : Nat) (le rt : Word) : MachineState := stores Y top (itcList n i le rt)

/-- **The inner loop's spills** at `sp + 0x108`, `0xe0`, `0xf8`, `0x100`, `0xf0`, `0xe8`, in the code's order. -/
def tmpL (w0 w1 w2 w3 w4 w5 : Word) : List (Word × Word) :=
  [(0xffffffffffffff38#64, w0), (0xffffffffffffff10#64, w1), (0xffffffffffffff28#64, w2),
    (0xffffffffffffff30#64, w3), (0xffffffffffffff20#64, w4), (0xffffffffffffff18#64, w5)]

/-- **The heap at a cut**: the roots' block (`rcap` words at `rp`) and the layer's (`n` words at `lp`) in use besides
`live`, fresh, inside the heap; the top at most `τ + alignSize (8 n) + 16 rcap`. -/
def RootsH (env : EnvH) (live : List Hole) (τ n rcap : Nat) (rp lp : Word) (g : LHeap) (M : MachineState) : Prop :=
  AllocAt env.alloc M g (⟨rp.toNat, alignSize (8 * rcap)⟩ :: ⟨lp.toNat, alignSize (8 * n)⟩ :: live) ∧
    (⟨rp.toNat, alignSize (8 * rcap)⟩ : Hole) ∉ live ∧ (⟨lp.toNat, alignSize (8 * n)⟩ : Hole) ∉ live ∧
    g.list.hi ≤ τ + alignSize (8 * n) + 16 * rcap

/-- **The roots' words**: `rs` from `rp`. -/
def RootsW (M : MachineState) (rp : Word) (rs : List K) : Prop :=
  ∀ j (h : j < rs.length), M.getMem (rp + BitVec.ofNat 64 (8 * j)) = rs[j].toBitVec

/-- **The layer's words**: `ly` from `lp`. -/
def LayerW (M : MachineState) (lp : Word) (ly : List K) : Prop :=
  ∀ j (h : j < ly.length), M.getMem (lp + BitVec.ofNat 64 (8 * j)) = ly[j].toBitVec

/-- **What every cut of the loops shares**: the frame since the entry inside `HeapW`, the static data, the code
map; the roots' and the layer's words; the capacity's bounds; the heap. -/
def Common (env : EnvH) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m : MachineState) (n rcap : Nat)
    (rp lp : Word) (rs ly : List K) (g : LHeap) (M : MachineState) : Prop :=
  FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    RootsW M rp rs ∧ LayerW M lp ly ∧ ly.length ≤ n ∧ rs.length ≤ rcap ∧ rcap ≤ max 4 (2 * (rs.length - 1)) ∧
    RootsH env live τ n rcap rp lp g M ∧ 0 < n ∧ n < 2 ^ 28 ∧ rp.toNat % 8 = 0 ∧ lp.toNat % 8 = 0

/-- **The outer loop's head at pass `i < n`** (index 314). -/
def OuterI (env : EnvH) (L : GenF.Verifier.Whir.SubspaceRoots.Link) (live : List Hole) (τ : Nat)
    (regs : Reg → Word) (m : MachineState) (i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let n := (regs .x11).toNat
  ∃ (rcap : Nat) (rp lp : Word) (g : LHeap) (X : MachineState), i < n ∧
    Common env live τ regs m n rcap rp lp (st n i).1 (st n i).2 g M ∧
    R .x2 = spR (regs .x2) ∧ R .x5 = BitVec.ofNat 64 (n - i) ∧ R .x9 = regs .x11 ∧
    R .x12 = BitVec.ofNat 64 (8 * (n - i)) ∧ R .x15 = BitVec.ofNat 64 i ∧ R .x25 = BitVec.ofNat 64 (i + 1) ∧
    R .x30 = rp ∧ R .x7 = lp ∧ R .x6 = 0xff00#64 ∧ R .x20 = 0x0f0f0f0f0f0f0f0f#64 ∧
    R .x24 = 0x3333333333333333#64 ∧ R .x21 = 0xff0000#64 ∧ R .x18 = 0x1111111111111111#64 ∧
    R .x27 = 0x2222222222222222#64 ∧ R .x26 = 0x4444444444444444#64 ∧ R .x8 = 0x8888888888888888#64 ∧
    R .x19 = 0x5555555555555555#64 ∧
    ∀ a, spR (regs .x2) ≤ a → M.getMem a = (outC X (regs .x2) regs (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (BitVec.ofNat 64 n) lp (regs .x11) (BitVec.ofNat 64 rcap) rp (BitVec.ofNat 64 (i + 1))).getMem a

/-- **The last root** of pass `i`. -/
abbrev rootOf (n i : Nat) : K := (st n i).1.getLastD 0

/-- **The layer of pass `i` with its first `j` words rewritten** by the last root. -/
abbrev midLayer (n i j : Nat) : List K :=
  ((st n i).2.take j).map (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf n i)) ++ (st n i).2.drop j

/-- **The inner loop's head at pass `i`, word `j`** (index 448). -/
def InnerI (env : EnvH) (L : GenF.Verifier.Whir.SubspaceRoots.Link) (live : List Hole) (τ : Nat)
    (regs : Reg → Word) (m : MachineState) (i j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let n := (regs .x11).toNat
  ∃ (rcap : Nat) (rp lp : Word) (g : LHeap) (X : MachineState) (w0 w1 w2 w3 w4 w5 : Word), i < n ∧ j < n - i ∧
    Common env live τ regs m n rcap rp lp (st n i).1 (midLayer n i j) g M ∧
    R .x2 = spR (regs .x2) ∧ R .x7 = lp + BitVec.ofNat 64 (8 * j) ∧ R .x6 = 0xff00#64 ∧
    R .x20 = 0x0f0f0f0f0f0f0f0f#64 ∧ R .x21 = 0xff0000#64 ∧ R .x18 = 0x1111111111111111#64 ∧
    R .x27 = 0x2222222222222222#64 ∧ R .x26 = 0x4444444444444444#64 ∧ R .x8 = 0x8888888888888888#64 ∧
    ∀ a, spR (regs .x2) ≤ a → M.getMem a = (stores (itC (outC X (regs .x2) regs
      (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (BitVec.ofNat 64 n) lp (regs .x11) (BitVec.ofNat 64 rcap) rp
      (BitVec.ofNat 64 (i + 1))) (regs .x2) n i (lp + BitVec.ofNat 64 (8 * (n - i))) (rootOf n i).toBitVec)
      (regs .x2) (tmpL w0 w1 w2 w3 w4 w5)).getMem a

/-- **The tail of pass `i`** (index 964): the layer rewritten in full. -/
def TailI (env : EnvH) (L : GenF.Verifier.Whir.SubspaceRoots.Link) (live : List Hole) (τ : Nat)
    (regs : Reg → Word) (m : MachineState) (i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let n := (regs .x11).toNat
  ∃ (rcap : Nat) (rp lp : Word) (g : LHeap) (X : MachineState) (w0 w1 w2 w3 w4 w5 : Word), i < n ∧
    Common env live τ regs m n rcap rp lp (st n i).1 ((st n i).2.map (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf n
        i))) g M ∧
    R .x2 = spR (regs .x2) ∧ R .x21 = 0xff0000#64 ∧ R .x18 = 0x1111111111111111#64 ∧
    R .x27 = 0x2222222222222222#64 ∧ R .x26 = 0x4444444444444444#64 ∧ R .x8 = 0x8888888888888888#64 ∧
    ∀ a, spR (regs .x2) ≤ a → M.getMem a = (stores (itC (outC X (regs .x2) regs
      (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (BitVec.ofNat 64 n) lp (regs .x11) (BitVec.ofNat 64 rcap) rp
      (BitVec.ofNat 64 (i + 1))) (regs .x2) n i (lp + BitVec.ofNat 64 (8 * (n - i))) (rootOf n i).toBitVec)
      (regs .x2) (tmpL w0 w1 w2 w3 w4 w5)).getMem a

/-- **The roots' header** at `sp + 0x138`: the capacity and the pointer. -/
def hdrL (rcap : Nat) (rp : Word) : List (Word × Word) :=
  [(0xffffffffffffff68#64, BitVec.ofNat 64 rcap), (0xffffffffffffff70#64, rp)]

/-- **The push of pass `i`** (index 280): the layer's first word moved out (`memmove`) and the roots' buffer grown
where full; the moved word, the next root, in `s1`; the header at `sp + 0x138` over the tail's frame. -/
def PushI (env : EnvH) (L : GenF.Verifier.Whir.SubspaceRoots.Link) (live : List Hole) (τ : Nat)
    (regs : Reg → Word) (m : MachineState) (i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let n := (regs .x11).toNat
  ∃ (rcap : Nat) (rp lp : Word) (g : LHeap) (X : MachineState) (rc0 rp0 w0 w1 w2 w3 w4 w5 : Word), i < n ∧
    FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    RootsW M rp (st n i).1 ∧ LayerW M lp (st n (i + 1)).2 ∧ i + 1 < rcap ∧ rcap ≤ max 4 (2 * (i + 1)) ∧
    RootsH env live τ n rcap rp lp g M ∧ n < 2 ^ 28 ∧ rp.toNat % 8 = 0 ∧ lp.toNat % 8 = 0 ∧
    R .x2 = spR (regs .x2) ∧ R .x9 = (rootOf n (i + 1)).toBitVec ∧ R .x25 = BitVec.ofNat 64 (i + 1) ∧
    R .x22 = 0x3333333333333333#64 ∧ R .x23 = lp ∧ R .x19 = 0x5555555555555555#64 ∧ R .x21 = 0xff0000#64 ∧
    R .x18 = 0x1111111111111111#64 ∧ R .x27 = 0x2222222222222222#64 ∧ R .x26 = 0x4444444444444444#64 ∧
    R .x8 = 0x8888888888888888#64 ∧
    ∀ a, spR (regs .x2) ≤ a → M.getMem a = (stores (stores (itC (outC X (regs .x2) regs
      (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (BitVec.ofNat 64 n) lp (regs .x11) rc0 rp0 (BitVec.ofNat 64 (i + 1)))
      (regs .x2) n i (lp + BitVec.ofNat 64 (8 * (n - i))) (rootOf n i).toBitVec) (regs .x2) (tmpL w0 w1 w2 w3 w4 w5))
      (regs .x2) (hdrL rcap rp)).getMem a

/-- **The exit** (index 998): the roots after `n` passes in a buffer of `rcap` words at `rp`; the layer's block
(none where `n = 0`, its capacity word `lc` then `0`) still in use; the words the exit reads over `X`. -/
def ExitI (env : EnvH) (L : GenF.Verifier.Whir.SubspaceRoots.Link) (live : List Hole) (τ : Nat)
    (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  let n := (regs .x11).toNat
  ∃ (rcap lc : Nat) (rp lp : Word) (lbs : List Hole) (g : LHeap) (X : MachineState),
    ((0 < n ∧ lc = n ∧ lbs = [⟨lp.toNat, alignSize (8 * n)⟩]) ∨ (n = 0 ∧ lc = 0 ∧ lbs = [])) ∧
    FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    RootsW M rp (st n n).1 ∧ n + 1 ≤ rcap ∧ rcap ≤ max 4 (2 * n) ∧
    AllocAt env.alloc M g (⟨rp.toNat, alignSize (8 * rcap)⟩ :: lbs ++ live) ∧
    (⟨rp.toNat, alignSize (8 * rcap)⟩ : Hole) ∉ live ∧ (∀ b ∈ lbs, b ∉ live) ∧
    g.list.hi ≤ τ + alignSize (8 * lc) + 16 * rcap ∧ n < 2 ^ 28 ∧ rp.toNat % 8 = 0 ∧
    R .x2 = spR (regs .x2) ∧ R .x7 = lp ∧
    ∀ a, spR (regs .x2) ≤ a → M.getMem a = (stores X (regs .x2) (exitList regs (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (BitVec.ofNat 64 lc) (BitVec.ofNat 64 rcap) rp (BitVec.ofNat 64 (n + 1)))).getMem a

/-- **Stores agree where their bases agree.** -/
theorem stores_congr {M Y : MachineState} {sp top : Word} (h : ∀ a, sp ≤ a → M.getMem a = Y.getMem a) :
    ∀ (l : List (Word × Word)) a, sp ≤ a → (stores M top l).getMem a = (stores Y top l).getMem a
  | [], a, ha => h a ha
  | (c, v) :: l, a, ha => stores_congr (M := M.setMem (top + c) v) (Y := Y.setMem (top + c) v) (fun b hb => by
      by_cases hx : b = top + c
      · subst hx; simp
      · rw [MachineState.getMem_setMem_ne hx, MachineState.getMem_setMem_ne hx, h b hb]) l a ha

/-- **The rewritten layer's words**: rewritten below `j`, as before from `j`. -/
theorem midLayer_get (n i j t : Nat) (h : t < (st n i).2.length) :
    (midLayer n i j)[t]'(by simp [midLayer]; omega) =
      if t < j then Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf n i) (st n i).2[t] else (st n i).2[t] := by
  unfold midLayer
  by_cases ht : t < j
  · rw [ite_eq_left ht, List.getElem_append_left (by simp; omega)]
    simp
  · rw [ite_eq_right ht, List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_take, List.getElem_drop]
    congr 1
    omega

theorem midLayer_length (n i j : Nat) : (midLayer n i j).length = (st n i).2.length := by
  simp [midLayer]; omega

/-- **A word of a block in use lies below the stack.** -/
theorem heap_word {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} {q : Word} {s j : Nat}
    (hA : AllocAt env.alloc M g lv) (hb : (⟨q.toNat, s⟩ : Hole) ∈ lv) (hj : 8 * j + 8 ≤ s) :
    (q + BitVec.ofNat 64 (8 * j)).toNat = q.toNat + 8 * j ∧ q.toNat + 8 * j + 8 ≤ env.alloc.top := by
  have hh := Rv64mc.ProofF.Whir.SubspaceAt.live_in_heap hA hb
  simp only [Hole.stop] at hh
  have := env.layout
  have := env.staticLo.isLt
  exact ⟨toNat_add_ofNat (by omega), by omega⟩

/-- **`Common` across writes to the stack**: the heap's words, the allocator and the frame since the entry kept. -/
theorem common_stack {env : EnvH} {live : List Hole} {τ : Nat} {regs : Reg → Word} {m M M' : MachineState}
    {n rcap : Nat} {rp lp : Word} {rs ly : List K} {g : LHeap}
    (h : Common env live τ regs m n rcap rp lp rs ly g M)
    (hf : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) M M')
    (hc : M'.code = M.code) : Common env live τ regs m n rcap rp lp rs ly g M' := by
  obtain ⟨hF, hS, hcode, hRW, hLW, h0, h1, h2, ⟨hA, h3, h4, h5⟩, h6, h7, h8, h9⟩ := h
  have hl := env.layout
  have hss := env.stat_le_stack
  have hk : ∀ a : Word, a.toNat < env.stackLimit.toNat → M'.getMem a = M.getMem a := fun a ha =>
    hf a fun h => by omega
  refine ⟨hF.trans hf fun a h => HeapW.stack h.1 h.2, env.static_frameW hS hf fun a h => .inr (by omega),
    hc.trans hcode, fun j hj => ?_, fun j hj => ?_, h0, h1, h2,
    ⟨Rv64mc.ProofF.Whir.SubspaceAt.allocAt_stack (top := regs .x2) hA hf, h3, h4, h5⟩, h6, h7, h8, h9⟩
  · have := Rv64mc.ProofF.Whir.SubspaceAt.le_alignSize (8 * rcap)
    obtain ⟨e, hb⟩ := heap_word hA (List.mem_cons_self ..) (j := j) (by omega)
    rw [hk _ (by rw [e]; omega)]; exact hRW j hj
  · have := Rv64mc.ProofF.Whir.SubspaceAt.le_alignSize (8 * n)
    obtain ⟨e, hb⟩ := heap_word hA (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (j := j) (by omega)
    rw [hk _ (by rw [e]; omega)]; exact hLW j hj

/-- **Stores of the words already there change no read.** -/
theorem stores_self {top : Word} : ∀ (l : List (Word × Word)) {M : MachineState},
    (∀ p ∈ l, M.getMem (top + p.1) = p.2) → ∀ a, (stores M top l).getMem a = M.getMem a
  | [], _, _, _ => rfl
  | (c, v) :: l, M, h, a => by
    have h0 : M.getMem (top + c) = v := h (c, v) (List.mem_cons_self ..)
    have hs := Rv64mc.ProofF.Whir.SubspaceAt.setMem_same h0
    show (stores (M.setMem (top + c) v) top l).getMem a = _
    rw [stores_self l (fun p hp => by rw [hs]; exact h p (List.mem_cons_of_mem _ hp)) a, hs]

theorem stores_append {top : Word} : ∀ (l₁ l₂ : List (Word × Word)) (M : MachineState),
    stores (stores M top l₁) top l₂ = stores M top (l₁ ++ l₂)
  | [], _, _ => rfl
  | (c, v) :: l, l₂, M => stores_append l l₂ (M.setMem (top + c) v)

/-- **The last store at `a`** among `l`'s, if any. -/
def lookupS (top : Word) : List (Word × Word) → Word → Option Word
  | [], _ => none
  | (c, v) :: l, a => (lookupS top l a).or (if a = top + c then some v else none)

theorem stores_get {top : Word} : ∀ (l : List (Word × Word)) (X : MachineState) (a : Word),
    (stores X top l).getMem a = (lookupS top l a).getD (X.getMem a)
  | [], _, _ => rfl
  | (c, v) :: l, X, a => by
    show (stores (X.setMem (top + c) v) top l).getMem a = _
    rw [stores_get l]
    simp only [lookupS]
    cases lookupS top l a with
    | some w => rfl
    | none =>
      by_cases h : a = top + c
      · subst h; simp
      · simp [h, MachineState.getMem_setMem_ne h]

theorem lookupS_none {top a : Word} : ∀ {l : List (Word × Word)}, (∀ p ∈ l, a ≠ top + p.1) → lookupS top l a = none
  | [], _ => rfl
  | (c, v) :: l, h => by
    simp only [lookupS, lookupS_none fun p hp => h p (List.mem_cons_of_mem _ hp),
      ite_eq_right (h (c, v) (List.mem_cons_self ..)), Option.or_none]

theorem lookupS_some {top a : Word} {w : Word} : ∀ {l : List (Word × Word)}, lookupS top l a = some w →
    ∃ p ∈ l, a = top + p.1
  | [], h => by simp [lookupS] at h
  | (c, v) :: l, h => by
    simp only [lookupS] at h
    cases hl : lookupS top l a with
    | some w' => obtain ⟨p, hp, e⟩ := lookupS_some hl; exact ⟨p, List.mem_cons_of_mem _ hp, e⟩
    | none =>
      rw [hl] at h
      by_cases hc : a = top + c
      · exact ⟨(c, v), List.mem_cons_self .., hc⟩
      · simp [hc] at h

theorem lookupS_ne {top a : Word} : ∀ {l : List (Word × Word)}, lookupS top l a = none → ∀ p ∈ l, a ≠ top + p.1
  | [], _, _, hp => absurd hp (List.not_mem_nil)
  | (c, v) :: l, h, p, hp => by
    simp only [lookupS] at h
    cases hl : lookupS top l a with
    | some w => rw [hl] at h; simp at h
    | none =>
      rw [hl] at h
      rcases List.mem_cons.1 hp with rfl | hp'
      · intro e; simp [e] at h
      · exact lookupS_ne hl p hp'

/-- **Stores over the same addresses overwrite earlier ones.** -/
theorem stores_overwrite {top : Word} {l₁ l₂ : List (Word × Word)} (h : l₁.map Prod.fst = l₂.map Prod.fst)
    (Y : MachineState) (a : Word) : (stores (stores Y top l₁) top l₂).getMem a = (stores Y top l₂).getMem a := by
  rw [stores_get, stores_get, stores_get]
  cases h2 : lookupS top l₂ a with
  | some w => rfl
  | none =>
    have : lookupS top l₁ a = none := by
      cases h1 : lookupS top l₁ a with
      | none => rfl
      | some w =>
        obtain ⟨p, hp, e⟩ := lookupS_some h1
        have : p.1 ∈ l₂.map Prod.fst := h ▸ List.mem_map_of_mem hp
        obtain ⟨q, hq, hqe⟩ := List.mem_map.1 this
        exact absurd (hqe ▸ e) (lookupS_ne h2 q hq)
    simp [this]

theorem tmpL_fst (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Word) :
    (tmpL a0 a1 a2 a3 a4 a5).map Prod.fst = (tmpL b0 b1 b2 b3 b4 b5).map Prod.fst := rfl

/-- **The inner loop's spills of the words already there.** -/
theorem tmp_self (Y : MachineState) (top a : Word) :
    (stores Y top (tmpL (Y.getMem (top + 0xffffffffffffff38#64)) (Y.getMem (top + 0xffffffffffffff10#64))
      (Y.getMem (top + 0xffffffffffffff28#64)) (Y.getMem (top + 0xffffffffffffff30#64))
      (Y.getMem (top + 0xffffffffffffff20#64)) (Y.getMem (top + 0xffffffffffffff18#64)))).getMem a = Y.getMem a :=
  stores_self _ (fun p hp => by simp only [tmpL, List.mem_cons, List.not_mem_nil, or_false] at hp
                                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) a

/-- **A memory holding the outer loop's and pass `i`'s words is its own chain.** -/
theorem chain_self {M : MachineState} {top : Word} {regs : Reg → Word} {A lc lp nw rc rp len : Word} {n i : Nat}
    {le rt : Word} (h : ∀ p ∈ outList regs A lc lp nw rc rp len ++ itcList n i le rt, M.getMem (top + p.1) = p.2)
    (a : Word) : M.getMem a = (itC (outC M top regs A lc lp nw rc rp len) top n i le rt).getMem a := by
  unfold itC outC
  rw [stores_append]
  exact (stores_self _ h a).symm

/-- **The words of pass `i` over two memories agreeing from `sp` up.** -/
theorem itC_congr {M Y : MachineState} {sp top : Word} (h : ∀ a, sp ≤ a → M.getMem a = Y.getMem a) (n i : Nat)
    (le rt : Word) (a : Word) (ha : sp ≤ a) :
    (stores M top (itcList n i le rt)).getMem a = (itC Y top n i le rt).getMem a :=
  stores_congr h _ a ha

/-- **`Common` across one word of the layer rewritten**, after writes to the stack. -/
theorem common_store {env : EnvH} {live : List Hole} {τ : Nat} {regs : Reg → Word} {m M Ms : MachineState}
    {n rcap i j : Nat} {rp lp : Word} {g : LHeap} (hj : j < (st n i).2.length)
    (h : Common env live τ regs m n rcap rp lp (st n i).1 (midLayer n i j) g M)
    (hf : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) M Ms)
    (hc : Ms.code = M.code) :
    Common env live τ regs m n rcap rp lp (st n i).1 (midLayer n i (j + 1)) g
      (Ms.setMem (lp + BitVec.ofNat 64 (8 * j))
        (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf n i) (st n i).2[j]).toBitVec) := by
  have h' := common_stack h hf hc
  obtain ⟨hF, hS, hcode, hRW, hLW, h0, h1, h2, ⟨hA, h3, h4, h5⟩, h6, h7, h8, h9⟩ := h'
  have e0 : (midLayer n i j).length = (st n i).2.length := midLayer_length ..
  have e1 : (midLayer n i (j + 1)).length = (st n i).2.length := midLayer_length ..
  have hl := env.layout
  have hsh := env.alloc_ok.2.2.1
  have hlb := Rv64mc.ProofF.Whir.SubspaceAt.le_alignSize (8 * n)
  obtain ⟨eq, hqb⟩ := heap_word hA (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (j := j) (by omega)
  have hlh := Rv64mc.ProofF.Whir.SubspaceAt.live_in_heap hA (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Hole.stop] at hlh
  have hdisj : ∀ c ∈ ⟨rp.toNat, alignSize (8 * rcap)⟩ :: live, Disj ⟨lp.toNat, alignSize (8 * n)⟩ c := by
    intro c hc
    have hd := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact (List.pairwise_cons.1 hd).1 _ (List.mem_cons_self ..) |>.symm
    · exact (List.pairwise_cons.1 (List.pairwise_cons.1 hd).2).1 c hc'
  have hmem : (⟨lp.toNat, alignSize (8 * n)⟩ : Hole).Mem (lp + BitVec.ofNat 64 (8 * j)).toNat := by
    simp only [Hole.Mem, Hole.stop]; omega
  refine ⟨hF.setMem ?_, EnvH.static_setMem hS (.inl (by omega)), by simp [hcode], fun t ht => ?_, fun t ht => ?_,
    by omega, h1, h2, ⟨?_, h3, h4, h5⟩, h6, h7, h8, h9⟩
  · exact Rv64mc.ProofF.Whir.SubspaceAt.free_heapW (fun c hc => hdisj c (List.mem_cons_of_mem _ hc)) hmem
      (by omega) (by omega)
  · have hrb := Rv64mc.ProofF.Whir.SubspaceAt.live_in_heap hA (List.mem_cons_self ..)
    have := Rv64mc.ProofF.Whir.SubspaceAt.le_alignSize (8 * rcap)
    obtain ⟨er, -⟩ := heap_word hA (List.mem_cons_self ..) (j := t) (by omega)
    have hd := hdisj _ (List.mem_cons_self ..)
    rw [MachineState.getMem_setMem_ne fun e => ?_]
    · exact hRW t ht
    · have := congrArg BitVec.toNat e
      rw [er, eq] at this
      simp only [Disj, Hole.stop] at hd
      omega
  · have ht' : t < (st n i).2.length := by omega
    obtain ⟨et, -⟩ := heap_word hA (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (j := t) (by omega)
    by_cases htj : t = j
    · subst htj
      rw [MachineState.getMem_setMem_eq, midLayer_get _ _ _ _ ht', ite_eq_left (by omega)]
    · rw [MachineState.getMem_setMem_ne fun e => htj (by have := congrArg BitVec.toNat e; rw [et, eq] at this; omega),
        hLW t (by omega), midLayer_get _ _ _ _ ht', midLayer_get _ _ _ _ ht']
      by_cases htl : t < j
      · rw [ite_eq_left htl, ite_eq_left (by omega)]
      · rw [ite_eq_right htl, ite_eq_right (by omega)]
  · refine Rv64mc.ProofF.Heap.allocAt_keep' hA ((FrameW.refl _ _).setMem rfl) fun a ha => ?_
    subst ha
    refine ⟨by omega, fun c hc hm => (Canon.hole_live hA.1.2.2.1 hc
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))).not_mem hm hmem⟩

/-- **The last value stored at offset `c`** among `l`'s, if any. -/
def lookupO : List (Word × Word) → Word → Option Word
  | [], _ => none
  | (c', v) :: l, c => (lookupO l c).or (if c = c' then some v else none)

/-- **A word of a chain at an offset**, by `lookupO`. -/
theorem stores_getO {top : Word} (l : List (Word × Word)) (X : MachineState) (c : Word) :
    (stores X top l).getMem (top + c) = (lookupO l c).getD (X.getMem (top + c)) := by
  rw [stores_get]
  congr 1
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c', v⟩ := p
    simp only [lookupS, lookupO, ih, BitVec.add_right_inj]

/-- **A chain's word at an offset none of its stores hits.** -/
theorem stores_getO_none {top : Word} {l : List (Word × Word)} {c : Word} (h : lookupO l c = none) (X : MachineState) :
    (stores X top l).getMem (top + c) = X.getMem (top + c) := by
  rw [stores_getO, h]; rfl

/-- **The last root's address**, as the code computes it from the roots' length `i + 1`. -/
theorem addr_last (rp : Word) {i : Nat} (h : 8 * (i + 1) < 2 ^ 64) :
    rp + BitVec.ofNat 64 (i + 1) <<< 3 + 0xfffffffffffffff8#64 = rp + BitVec.ofNat 64 (8 * i) := by
  rw [BitVec.add_assoc, BitVec.add_right_inj]
  apply BitVec.eq_of_toNat_eq
  have e : (0xfffffffffffffff8#64 : Word).toNat = 2 ^ 64 - 8 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (a := i + 1) (by omega), Nat.mod_eq_of_lt (a := (i + 1) * 2 ^ 3) (by omega),
    Nat.mod_eq_of_lt (a := 8 * i) (by omega)]
  omega

end Rv64mc.ProofF.Whir.SubspaceRoots
