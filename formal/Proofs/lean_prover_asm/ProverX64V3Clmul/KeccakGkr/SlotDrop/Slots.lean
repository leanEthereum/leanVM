module

public import ProverX64V3Clmul.KeccakGkr.SlotDrop.Loop
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock

/-!
# The slots of `prove_layer`'s reductions, and the layouts of their drops

`prove_layer`'s reductions with `parallel::map_reduce_with_state` keep vectors of `Slot`s, each a
worker's state and accumulator, or empty. Their drops (`PartVec`, `SumsVec`, `SumsVec2`, `PartMap`)
free, for each full slot, the buffers of the slot's vectors whose capacity is not zero:

- `PartSlot`: `Slot<((Vec<[Part; 1600]>, Vec<[Part; 192]>), Vec<F192Unreduced>)>`, 128 bytes, its
  three vectors at bytes 0, 24 and 48; a first capacity of `-1` marks an empty slot.
- `SumsSlot`: `Slot<((Vec<u64>, Vec<u64>), Sums)>`, 640 bytes, its two vectors at bytes 0 and 24; a
  first capacity of `-1` marks an empty slot.
- `sums2Blocks`: `Slot<(((), Vec<u64>), Sums)>`, 640 bytes, its vector at byte 0; the drop frees
  the buffer when the capacity's top bit is clear and it is not zero (a capacity above
  `isize::MAX` marks an empty slot).

A vector is its capacity and buffer words at its byte `o` (`VecAt`), `VecBuf.n` its buffer's size.
`vecL W c` is the layout of the drop of a `Vec` of `W`-byte slots whose cursor is `c` bytes in.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotDrop

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.DropSkipBlock (VecBuf)

@[expose] public section

/-- The capacity that marks an empty slot. -/
abbrev noneCap : BitVec 64 := BitVec.ofNat 64 18446744073709551615

/-- A vector's buffer as a list: empty if its capacity is zero. -/
def vb (v : VecBuf) : List Blk := opt (v.cap != 0) (v.buf, v.n)

/-- A vector's capacity and buffer words at byte `o` of `s`. -/
def VecAt (d : DataMem) (s : BitVec 64) (o : Nat) (v : VecBuf) : Prop :=
  KeccakF.WordAt d (s + BitVec.ofNat 64 o) v.cap ∧ KeccakF.WordAt d (s + BitVec.ofNat 64 (o + 8)) v.buf

/-- A `pack_products_buckets` slot's three vectors. -/
structure PartSlot where
  v0 : VecBuf
  v1 : VecBuf
  v2 : VecBuf

/-- The blocks a `PartSlot`'s drop frees, in order: none for an empty slot. -/
def PartSlot.blocks (s : PartSlot) : List Blk :=
  if s.v0.cap = noneCap then [] else vb s.v0 ++ vb s.v1 ++ vb s.v2

/-- A `PartSlot`'s words at `a`. -/
def PartSlot.At (d : DataMem) (a : BitVec 64) (s : PartSlot) : Prop :=
  VecAt d a 0 s.v0 ∧ VecAt d a 24 s.v1 ∧ VecAt d a 48 s.v2

/-- A `Sums` slot's two vectors. -/
structure SumsSlot where
  v0 : VecBuf
  v1 : VecBuf

/-- The blocks a `SumsSlot`'s drop frees, in order: none for an empty slot. -/
def SumsSlot.blocks (s : SumsSlot) : List Blk :=
  if s.v0.cap = noneCap then [] else vb s.v0 ++ vb s.v1

/-- A `SumsSlot`'s words at `a`. -/
def SumsSlot.At (d : DataMem) (a : BitVec 64) (s : SumsSlot) : Prop :=
  VecAt d a 0 s.v0 ∧ VecAt d a 24 s.v1

/-- The blocks the drop of a slot with one vector `v` frees: its buffer if its capacity's top bit is
clear and it is not zero. -/
def sums2Blocks (v : VecBuf) : List Blk := opt (!(v.cap.msb || v.cap == 0)) (v.buf, v.n)

/-- **The layout of a `Vec<T>`'s drop**, `T` `W` bytes: five pushes (RBX, R12 to R15), the vector
in R14, the cursor `c` bytes into a slot in R12, the slots left in R15, `free` in R13, the buffer in
RBX, RBP kept. -/
def vecL (W c : Nat) : Lay where
  P := 40
  H := 24
  capOff := 0
  W := W
  c := c
  rHdr := .r14
  rCur := .r12
  rCnt := .r15
  rFree := .r13
  tregs := [(.rbx, .buf), (.rbp, .entry)]
  saved := [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]
  bufAt := []

end

public section

theorem vb_zero {v : VecBuf} (h : v.cap = 0) : vb v = [] := by simp [vb, opt, h]

theorem vb_ne {v : VecBuf} (h : v.cap ≠ 0) : vb v = [(v.buf, v.n)] := by
  unfold vb opt
  rw [show (v.cap != 0) = true from bne_iff_ne.mpr h]
  rfl

/-- A vector's buffer freed next, among a prefix of blocks. -/
theorem vb_pfx {d r l : List Blk} {v : VecBuf} (h : d ++ vb v ++ r <+: l) (hf : (v.cap != 0) = true) :
    d ++ (v.buf, v.n) :: r <+: l := by
  rw [vb_ne (bne_iff_ne.mp hf)] at h
  simpa using h

theorem vecL_ok {W c : Nat} (hW : 0 < W) : (vecL W c).Ok where
  cs := by simp [vecL, calleeSaved]
  cover r hr := by cases r <;> simp_all [calleeSaved, vecL]
  saved := by simp [vecL]
  bufAt := by simp [vecL]
  cap := by simp [vecL]
  pos := hW

end

end ProverX64V3Clmul.KeccakGkr.SlotDrop
