# Wave T2 defence: transcript contracts, keccak_hash, the transcript functions

(In progress; the full defence follows the wave. This file starts with the frozen statements changed under review.)

## Frozen statement changed (unification): `SliceEAt` from F's `ESliceH`, `ConcatSliceEC` over `List (List E)`

- **What.** `SliceEAt env sp M a xs` is now F1's `ESliceH` (`Shared/Contracts/Multilinear.lean`) of the pointer and length words of the slice struct at `a`, so the campaign has one slice predicate; `ConcatSliceEC` quantifies over `ss : List (List E)` (Model elements, as `ESliceH`) and its post is `EVecAtH` of `ss.flatten.map Model.limbs`. The apartness of each nonempty slice from `sret` stays, guarded by `ss[k] = []`. Approved by the lead before the change.
- **Why.** `SliceEAt` and `ESliceH` stated the same thing (length, elements, readable when nonempty) with different element types; one predicate lets a caller bridge from `EVecAtH` once (`ESliceH.of_eVecAtH`, `Shared/Lemmas/Slice.lean`), and `ESliceH` adds the nonempty slice's 8-alignment the code's doubleword loads need.
- **Claims.** The new `Pre` (with `ESliceH`'s alignment, window and off-stack facts of every nonempty slice) holds at every real `ConcatSliceEC` call on the fixtures, and the post (heap, frame, stop by the fixed `capture.py`'s hooks) holds.
- **Evidence.** `capture.py --mode contracts --contracts concatslice --flips 1 --seed 753 --jobs 16` on the 36 words files (12 fixtures, honest, flipped, truncated, each with one random stream flip): `summary: contracts concatslice, 72 runs, 1708 calls checked, 0 failures (Pre 0, other 0), 0 shadow/ABI errors` (`run_capture_t2c_753.log`).
- **Before** (`b61a333554`, with `f56df37aac`'s guard):

```lean
/-- **The `&[E]` at `a` is `es`**: its pointer and length (`GenF.Layouts.SliceE`), the elements readable by a callee
whose stack pointer is `sp`. -/
def SliceEAt (env : EnvH) (sp : Word) (M : MachineState) (a : Word) (es : List (Word × Word)) : Prop :=
  M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.len) = BitVec.ofNat 64 es.length ∧
    ReadOk env sp (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)) (16 * es.length) ∧
    ∀ k (h : k < es.length), EAtH M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr) +
      BitVec.ofNat 64 (16 * k)) es[k]

/-- **`<[&[E]] as Concat<E>>::concat`**: for the slices `ss` from `a1` (count in `a2`), readable, each nonempty one
apart from `sret` (an empty slice's pointer is never constrained: it may dangle), a new `Vec<E>` of `ss.flatten` at
`sret`. -/
def ConcatSliceEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ss : List (List (Word × Word)), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ regs .x12 = BitVec.ofNat 64 ss.length ∧
      ReadOk env (regs .x2) (regs .x11) (16 * ss.length) ∧
      (∀ k (h : k < ss.length), SliceEAt env (regs .x2) m (regs .x11 + BitVec.ofNat 64 (16 * k)) ss[k] ∧
        (ss[k] = [] ∨
          Apart (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k))) (16 * ss[k].length) (regs .x10) 24)) ∧
      SretOk env live regs ∧ Apart (regs .x10) 24 (regs .x11) (16 * ss.length) ∧
      16 * ss.flatten.length ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' ss.flatten)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
    (fun regs m => allocP (16 * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k + 8))).toNat).sum)))
    (fun regs m => allocP (16 * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k + 8))).toNat).sum)))
```

- **After:**

```lean
/-- **The `&[E]` at `a` is `xs`**: F's `ESliceH` (`Contracts/Multilinear.lean`) of the pointer and length words the
slice holds (`GenF.Layouts.SliceE`): the length, the elements' limbs, and, when nonempty, the pointer 8-aligned, in a
window and off the callee's stack. One slice predicate for the campaign. -/
def SliceEAt (env : EnvH) (sp : Word) (M : MachineState) (a : Word) (xs : List E) : Prop :=
  Contracts.ESliceH env sp (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr))
    (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.len)) xs M

/-- **`<[&[E]] as Concat<E>>::concat`**: for the slices `ss` from `a1` (count in `a2`), each `SliceEAt`, each
nonempty one apart from `sret` (an empty slice's pointer is never constrained: it may dangle), a new `Vec<E>` of
`ss.flatten`'s limbs at `sret`. -/
def ConcatSliceEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ss : List (List E), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ regs .x12 = BitVec.ofNat 64 ss.length ∧
      ReadOk env (regs .x2) (regs .x11) (16 * ss.length) ∧
      (∀ k (h : k < ss.length), SliceEAt env (regs .x2) m (regs .x11 + BitVec.ofNat 64 (16 * k)) ss[k] ∧
        (ss[k] = [] ∨
          Apart (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k))) (16 * ss[k].length) (regs .x10) 24)) ∧
      SretOk env live regs ∧ Apart (regs .x10) 24 (regs .x11) (16 * ss.length) ∧
      16 * ss.flatten.length ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (ss.flatten.map Model.limbs))
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
```
