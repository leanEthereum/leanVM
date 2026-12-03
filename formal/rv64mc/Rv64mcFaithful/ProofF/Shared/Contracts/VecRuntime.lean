/-
  Rv64mcFaithful.ProofF.Shared.Contracts.VecRuntime

  **Track T's wave T3 contracts of the small runtime functions** (frozen in T3): `Box::new_uninit`, `Vec<E>::clone`,
  `vec![E::ZERO; n]`, the drop of a `RingWeight`, and `frobenius_8`.

  * `BoxNewUninitC`: `Box::<T>::new_uninit()` (the image's one instance, `T` of `80` bytes, a constant of the code):
    the inlined `GlobalAlloc::alloc` of `80` bytes, aligned to `8`, the block's address in `a0`; it halts only
    without `Room` for the block. Legacy `Spec/Runtime/Boxed.lean`.
  * `CloneEC`: `<Vec<E> as Clone>::clone`, as compiled: `sret` in `a0`, the source's pointer and length in `a1`,
    `a2` (the slice's `to_vec`); it allocates `16 n` bytes **also for `n = 0`** (the image's code has no zero-size
    check: the block of `alignSize 0` is then live and owned by no `Vec`, a leak the post names), writes the header
    `(n, ptr, n)` and copies the source. The std's `try_allocate_in` has the zero-size test and `to_vec` a `len > 0`
    guard on the copy; LLVM removed both because the image's one call site (`walk`, `public_point.clone()`, after
    `public_point[0]`'s bounds check) has `len ≠ 0`, so `n = 0` is the machine code's behaviour on an input the
    program never passes, not the Rust's. Legacy `Spec/Runtime/CloneR.lean`.
  * `FromElemEC`: `<E as SpecFromElem>::from_elem` specialised to `E::ZERO` (`vec![E::ZERO; n]`): `sret` in `a0`, `n`
    in `a1`; for `n ≠ 0` one block of `alignSize (16 n)` bytes, zeroed (`memset` of all but the last element, then
    the last's two stores), the header `(n, ptr, n)`; for `n = 0` the header `(0, 8, 0)` and no block. `RawVec`'s
    `capacity_overflow` (`16 n > isize::MAX`) is excluded by the `Pre`. Legacy `Spec/Runtime/Vec.lean` (the zeroed
    `vec!`).
  * `RingWeightDropC`: `drop_glue::<RingWeight>`, a `consume` drop: the point's and the coefficients' `Vec<E>`s at
    `a0` and `a0 + 24`, each buffer freed when its capacity is nonzero (`DropGlueVecPairs`' shape).
  * `Frobenius8C`: `frobenius_8(value, p)`, a leaf: `value`'s limbs in `a0`, `a1`, `p` in `a2`; `value` squared
    `8 p` times (`Model.frobenius8Rust`) in `a0`, `a1`, for `8 p < 2 ^ 64` (`ring_target` passes `p < 8`); it
    reads `E::square`'s mask `0xaaaa…` from the static data and writes nothing. Legacy `Spec/Whir/Frobenius8.lean`.

  ## Main definitions

  * `boxB`, `BoxNewUninitC`, `CloneEC`, `FromElemEC`, `RingWeightAtH`, `RingWeightDropC`, `Frobenius8C`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecFormDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueClaimDefs
import Rv64mc.Model.RingSwitch

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters

/-- `Box::<T>::new_uninit`'s object size, the code's constant. -/
abbrev boxB : Nat := 80

/-- **`Box::<T>::new_uninit()`**: a new block of `alignSize 80` bytes at `a0`, 8-aligned, the live set grown by it
alone; it stops only without `Room` for that block. Peak and drift the block's size. -/
def BoxNewUninitC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need (fun _ own _ _ _ => own = [])
    (fun live _ _ _ _ r' _ live' => ∃ b : Hole, live'.Perm (b :: live) ∧ b ∉ live ∧
      b.addr = (r' .x10).toNat ∧ b.size = alignSize boxB ∧ InHeapB env b)
    (fun _ _ _ => False) (fun _ _ => alignSize boxB) (fun _ _ => alignSize boxB)

/-- **`<Vec<E> as Clone>::clone`** (`sret` in `a0`, the source `xs` at `(a1, a2)`): the source a slice
(`ESliceH`) off the free heap and apart from `sret`, `16 |xs|` at most `isize::MAX`; on return a `Vec<E>` of `xs`
with capacity `|xs|` at `sret`, owning the new block `b` of `alignSize (16 |xs|)` bytes, which is in use and new
(for `xs = []` the `Vec` owns nothing and `b` is leaked, still in use: the code has no zero-size test, since its
one call site has `xs ≠ []`). It stops only without `Room` for `b`. -/
def CloneEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs : List E, ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ Contracts.ESliceH env (regs .x2) (regs .x11) (regs .x12) xs m ∧
      OffFree env live (regs .x11) (eB * xs.length) ∧ SretOk env live regs ∧
      (xs = [] ∨ Apart (regs .x10) vecB (regs .x11) (eB * xs.length)) ∧ eB * xs.length ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => ∃ b : Hole, live'.Perm (b :: live) ∧ b ∉ live ∧
      b.size = alignSize (eB * xs.length) ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = BitVec.ofNat 64 b.addr ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 xs.length ∧
      EVecAtH m' (regs .x10) (xs.map Model.limbs) (if xs = [] then [] else [b]))
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
    (fun regs _ => alignSize (eB * (regs .x12).toNat)) (fun regs _ => alignSize (eB * (regs .x12).toNat))

/-- **`vec![E::ZERO; n]`** (`sret` in `a0`, `n` in `a1`, `16 n` at most `isize::MAX`): a new `Vec<E>` of `n` zeros
with capacity `n` at `sret`, its buffer (none for `n = 0`) new and in use. It stops only without `Room` for the
buffer. -/
def FromElemEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need
    (fun live own _ regs _ => own = [] ∧ SretOk env live regs ∧ eB * (regs .x11).toNat ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (List.replicate (regs .x11).toNat (0, 0)) ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = regs .x11)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
    (fun regs _ => allocP (eB * (regs .x11).toNat)) (fun regs _ => allocP (eB * (regs .x11).toNat))

/-- **The `RingWeight` at `a`**: its point's `Vec<E>` at `a` owning `bp`, its coefficients' at `a + 24` owning
`bc` (`GenF.Layouts.RingWeight`). -/
def RingWeightAtH (M : MachineState) (a : Word) (pt cs : List (Word × Word)) (bp bc : List Hole) : Prop :=
  EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.RingWeight.point) pt bp ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.RingWeight.coefficients) cs bc

/-- **`drop_glue::<RingWeight>`** (`consume`, `P = D = 0`; its stop is `HeapStop` at peak `0`, which the code, with
no halt, never takes): for the `RingWeight` at `a0` owning
`bp ++ bc`, distinct and owned by the call, its 48 bytes 8-aligned on the caller's stack or inside a block in use
that is not one of them (`HdrAtN`), every one of `bp ++ bc` freed and nothing else (`DropPost`). -/
def RingWeightDropC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (pt cs : List (Word × Word)) (bp bc : List Hole), ContractTH env p i need
    (fun live own _ regs m => RingWeightAtH m (regs .x10) pt cs bp bc ∧
      Drop.Claim.HdrAtN live (bp ++ bc) (regs .x2) (regs .x10).toNat GenF.Layouts.RingWeight.byteSize ∧
      (bp ++ bc).Nodup ∧ ∀ b ∈ bp ++ bc, b ∈ own)
    (fun live _ _ _ _ _ _ => Drop.VecVecForm.DropPost live (bp ++ bc))
    (fun _ _ _ => False) (fun _ _ => 0) (fun _ _ => 0)

/-- **`frobenius_8(value, p)`**: for `value`'s limbs in `a0`, `a1` and `8 p < 2 ^ 64` (`p` in `a2`),
`Model.frobenius8Rust value p`'s limbs in `a0`, `a1`; it writes nothing (no frame) and never stops. -/
def Frobenius8C (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ v : E, HoldsTH env p i need
    (fun regs _ => regs .x10 = (Model.limbs v).1 ∧ regs .x11 = (Model.limbs v).2 ∧ 8 * (regs .x12).toNat < 2 ^ 64)
    (fun regs _ r' _ => r' .x10 = (Model.limbs (Model.frobenius8Rust v (regs .x12).toNat)).1 ∧
      r' .x11 = (Model.limbs (Model.frobenius8Rust v (regs .x12).toNat)).2)
    (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

end Rv64mc.ProofF.Shared
