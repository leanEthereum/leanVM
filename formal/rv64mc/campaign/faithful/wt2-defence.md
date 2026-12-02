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

## Frozen statements changed (alignment and `OffFree`)

- **What.** (1) `InHeapB` (`ProofAtH`'s blocks) adds `b.addr % 8 = 0`. (2) `OffFree env live a n` (empty, outside the heap, or inside a block in use) in `Contracts/Transcript.lean`; `SretOk` asks `OffFree` of `sret` in place of its apartness from every block in use; `NextScalarsC` asks `OffFree` of its slot, the transcript and the `Proof`'s 48 bytes, and the slot apart from the proof's blocks; `ConcatVecEC`, `ConcatSliceEC`, `FromElemOptEC` ask `OffFree` of every input the code reads after its allocation (the headers, the slices' array and each nonempty slice's elements, the element). Approved by the lead.
- **Why.** (1) `next_scalar` and `grind_check` read stream elements with aligned doubleword loads: with the buffer at `0x20040004` both fault (`unaligned load 20040004 at 800106ac`, `... at 80010558`; `scratchpad/t2/cex_unaligned.py`), and nothing in the old `Pre` excluded it, so `NextScalarC` and `GrindCheckC` were false. Every block the allocator hands out is 8-aligned, the fact `ESliceH.of_eVecAtH` already takes. (2) An allocating callee may hand out a free hole and write it: a `sret` (or an input) there is overwritten. The old `SretOk` asked `sret` apart from every block in use, which with `DstOk` admitted exactly a free hole.
- **Evidence.** Negative controls: `wt2.py unaligned 500 736`, the code faults at every case that reads a scalar from an unaligned buffer (`('fault', 210), ('no read', 290)`); `wt2.py sretfree 300 737`, `concat` with `sret` in the hole its allocation takes breaks its post every time (`('post broken', 300)`). Positive: the unit runs with 8-aligned buffers (`run_wt2_nextscalar_735.log`, `run_wt2_grind_735.log`, 0 failures) and the capture rerun on every fixture with the amended references (`run_capture_t2_761.log`, see the commit).

- `InHeapB`, before:

```lean
def InHeapB (env : EnvH) (b : Hole) : Prop := env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top
```

  after:

```lean
def InHeapB (env : EnvH) (b : Hole) : Prop :=
  env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0
```

- `SretOk`, before:

```lean
def SretOk (env : EnvH) (live : List Hole) (regs : Reg → Word) : Prop :=
  DstOk env (regs .x2) (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧
    ∀ b ∈ live, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) 24
```

  after:

```lean
def SretOk (env : EnvH) (live : List Hole) (regs : Reg → Word) : Prop :=
  DstOk env (regs .x2) (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ OffFree env live (regs .x10) 24
```

- `NextScalarsC`, before:

```lean
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧ (∀ b ∈ bs, b ∈ live) ∧ TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ live, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultVecE.byteSize)
    (fun live _ _ regs _ _ m' live' => match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧ TranscriptAtH env m' (regs .x11) t' bs
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧ ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)
```

  after:

```lean
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧ (∀ b ∈ bs, b ∈ live) ∧ TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      OffFree env live (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧
      OffFree env live (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      OffFree env live (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultVecE.byteSize)
    (fun live _ _ regs _ _ m' live' => match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧ TranscriptAtH env m' (regs .x11) t' bs
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧ ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)
```

- `ConcatVecEC`, before:

```lean
def ConcatVecEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (xs ys : List (Word × Word)) (bx by' : List Hole), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ EVecAtH m (regs .x11) xs bx ∧ EVecAtH m (regs .x11 + 24#64) ys by' ∧
      (∀ b ∈ bx ++ by', b ∈ live) ∧ ReadOk env (regs .x2) (regs .x11) 48 ∧ SretOk env live regs ∧
      Apart (regs .x10) 24 (regs .x11) 48 ∧ 16 * (xs.length + ys.length) ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (xs ++ ys))
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
    (fun regs m => allocP (16 * ((m.getMem (regs .x11 + 16#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat)))
    (fun regs m => allocP (16 * ((m.getMem (regs .x11 + 16#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat)))
```

  after:

```lean
def ConcatVecEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (xs ys : List (Word × Word)) (bx by' : List Hole), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ EVecAtH m (regs .x11) xs bx ∧ EVecAtH m (regs .x11 + 24#64) ys by' ∧
      (∀ b ∈ bx ++ by', b ∈ live) ∧ ReadOk env (regs .x2) (regs .x11) 48 ∧ OffFree env live (regs .x11) 48 ∧
      SretOk env live regs ∧
      Apart (regs .x10) 24 (regs .x11) 48 ∧ 16 * (xs.length + ys.length) ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (xs ++ ys))
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
    (fun regs m => allocP (16 * ((m.getMem (regs .x11 + 16#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat)))
    (fun regs m => allocP (16 * ((m.getMem (regs .x11 + 16#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat)))
```

- `ConcatSliceEC`, before:

```lean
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
    (fun regs m => allocP (16 * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k + 8))).toNat).sum)))
    (fun regs m => allocP (16 * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k + 8))).toNat).sum)))
```

  after:

```lean
def ConcatSliceEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ss : List (List E), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ regs .x12 = BitVec.ofNat 64 ss.length ∧
      ReadOk env (regs .x2) (regs .x11) (16 * ss.length) ∧ OffFree env live (regs .x11) (16 * ss.length) ∧
      (∀ k (h : k < ss.length), SliceEAt env (regs .x2) m (regs .x11 + BitVec.ofNat 64 (16 * k)) ss[k] ∧
        (ss[k] = [] ∨
          Apart (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k))) (16 * ss[k].length) (regs .x10) 24 ∧
            OffFree env live (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k))) (16 * ss[k].length))) ∧
      SretOk env live regs ∧ Apart (regs .x10) 24 (regs .x11) (16 * ss.length) ∧
      16 * ss.flatten.length ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (ss.flatten.map Model.limbs))
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
    (fun regs m => allocP (16 * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k + 8))).toNat).sum)))
    (fun regs m => allocP (16 * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k + 8))).toNat).sum)))
```

- `FromElemOptEC`, before:

```lean
def FromElemOptEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o : Option (Word × Word), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ OptEAtH m (regs .x11) o ∧
      ReadOk env (regs .x2) (regs .x11) GenF.Layouts.OptionE.byteSize ∧ SretOk env live regs ∧
      Apart (regs .x10) 24 (regs .x11) GenF.Layouts.OptionE.byteSize ∧
      GenF.Layouts.OptionE.byteSize * (regs .x12).toNat ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      OptEVecAtH m' (regs .x10) (List.replicate (regs .x12).toNat o) bufs)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
    (fun regs _ => allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
    (fun regs _ => allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
```

  after:

```lean
def FromElemOptEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o : Option (Word × Word), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ OptEAtH m (regs .x11) o ∧
      ReadOk env (regs .x2) (regs .x11) GenF.Layouts.OptionE.byteSize ∧
      OffFree env live (regs .x11) GenF.Layouts.OptionE.byteSize ∧ SretOk env live regs ∧
      Apart (regs .x10) 24 (regs .x11) GenF.Layouts.OptionE.byteSize ∧
      GenF.Layouts.OptionE.byteSize * (regs .x12).toNat ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      OptEVecAtH m' (regs .x10) (List.replicate (regs .x12).toNat o) bufs)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
    (fun regs _ => allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
    (fun regs _ => allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
```

## Frozen statements changed (review wt2-contracts round 1)

- **What.** R1-2: `ConcatVecEC`, `ConcatSliceEC`, `FromElemOptEC` require `a1` 8-aligned (the code loads through it with `ld`). R1-3: `ConcatSliceEC` requires `ss ≠ []` (its loops are do-while: the code loads before the exit test). R1-4: `OffFree`'s outside-the-heap case also excludes the allocator's static `[alloc.heap, alloc.heap + statSize)`, which every allocation writes; `OffFree` moves to `Contracts/Mem.lean` beside `ReadOk`, `DstOk` (R1-8). R1-5: each `some` post of `NextScalarC`, `GrindCheckC`, `NextScalarsC` adds `proofAddr m' a = proofAddr m a`, so a caller re-establishes the next call's `TranscPre`. R1-8: `Apart` is the legacy `Spec.Transcript.Apart` (exported, no second definition); `ConcatVecEC`'s and `ConcatSliceEC`'s offsets by `GenF.Layouts` names (`vecB`, `sliceB`, `sliceLen`, `eB`, `concatBytes`); the `Err` posts' silence on the transcript documented.
- **Why.** The review's kernel-checked counterexamples (`scratchpad/review/wt2c/Cex.lean`) and readings of the disassembly.
- **Evidence.** Negative controls, `wt2.py badargs 300 738`: `('a1-used broken', 103), ('odd-a1 fault', 96), ('ss-empty broken', 101)` (an odd `a1` faults, `ss = []` runs the loop past its end, an element at the `used` word is overwritten by the allocation): each excluded case breaks the code or its post. Peak claim on a fresh heap (R1-7), `wt2.py peak 600 739`: 0 failures; its mutation (`runtime-P-zero`, `scalars-P-low`) caught 167 of 200 (`run_wt2_peak_mut_839.log`). Capture on every fixture with the amended references: `run_capture_t2_771.log` (in the commit message).

- `OffFree`, before:

```lean
def OffFree (env : EnvH) (live : List Hole) (a : Word) (n : Nat) : Prop :=
  n = 0 ∨ a.toNat + n ≤ env.alloc.bottom ∨ env.alloc.top ≤ a.toNat ∨
    ∃ b ∈ live, b.addr ≤ a.toNat ∧ a.toNat + n ≤ b.addr + b.size
```

  after:

```lean
def OffFree (env : EnvH) (live : List Hole) (a : Word) (n : Nat) : Prop :=
  n = 0 ∨
    ((a.toNat + n ≤ env.alloc.bottom ∨ env.alloc.top ≤ a.toNat) ∧
      (a.toNat + n ≤ env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat)) ∨
    ∃ b ∈ live, b.addr ≤ a.toNat ∧ a.toNat + n ≤ b.addr + b.size
```

- `NextScalarC`, before:

```lean
def NextScalarC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), HoldsTH env p i need
    (fun regs m => TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultE.byteSize)
    (fun regs _ _ m' => match Model.TM.nextScalar.run t with
      | some (v, t') => ResultEAt m' (regs .x10) (some v) ∧ TranscriptAtH env m' (regs .x11) t' bs
      | none => ResultEAt m' (regs .x10) none ∧ ¬ nextScalarFail t)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) a)
    (fun _ _ r' _ => r' .x10 = 2 ∧ nextScalarFail t)
```

  after:

```lean
def NextScalarC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), HoldsTH env p i need
    (fun regs m => TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultE.byteSize)
    (fun regs m _ m' => match Model.TM.nextScalar.run t with
      | some (v, t') => ResultEAt m' (regs .x10) (some v) ∧ TranscriptAtH env m' (regs .x11) t' bs ∧
          proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => ResultEAt m' (regs .x10) none ∧ ¬ nextScalarFail t)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) a)
    (fun _ _ r' _ => r' .x10 = 2 ∧ nextScalarFail t)
```

- `GrindCheckC`, before:

```lean
def GrindCheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), HoldsTH env p i need
    (fun regs m => TranscPre env (regs .x2) (regs .x10) t bs m ∧ (regs .x11).toNat < 2 ^ 32)
    (fun regs _ r' m' => match (Model.TM.grindCheck (regs .x11).toNat).run t with
      | some ((), t') => r' .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧
          TranscriptAtH env m' (regs .x10) t' bs
      | none => r' .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧ ¬ grindFail (regs .x11).toNat t)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Transcript.byteSize) a)
    (fun regs _ r' _ => r' .x10 = 2 ∧ grindFail (regs .x11).toNat t)

/-! ## `next_scalars`: a `Vec<E>` collected -/

/-- `next_scalars`' failure: some step of `Model.TM.nextScalars n` fails at `absorb`'s assertion. -/
def nextScalarsFail : Nat → Model.TState → Prop
  | 0, _ => False
  | n + 1, t => nextScalarFail t ∨ ∃ v t', Model.TM.nextScalar.run t = some (v, t') ∧ nextScalarsFail n t'

/-- The capacities a collected `Vec<E>` of `n` elements passes through: `4`, then doubling, up to the first at
least `n` (none for `n = 0`). -/
def collectCaps (n : Nat) : List Nat :=
  if n = 0 then [] else ((List.range 64).filter fun j => j = 0 ∨ 4 * 2 ^ (j - 1) < n).map fun j => 4 * 2 ^ j

/-- **`next_scalars`' peak and drift**: every buffer the growth allocates, `alignSize`-charged. -/
def collectP (n : Nat) : Nat := ((collectCaps n).map fun c => alignSize (16 * c)).sum

/-- **The `Result<Vec<E>, VerifierError>` at `a`**: `Err` the niche `2^64 - 1` in its first word; `Ok` the
`Vec<E>` of `es` owning `bufs`. -/
def ResultVecEAt (M : MachineState) (a : Word) : Option (List (Word × Word)) → List Hole → Prop
  | some es, bufs => EVecAtH M a es bufs
  | none, bufs => bufs = [] ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) = BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag

/-- **`Transcript::next_scalars(&mut self, count) -> Result<Vec<E>, VerifierError>`** (`sret` slot in `a0`,
transcript in `a1`, `count` in `a2`), owning nothing: for every transcript `t` owning `bs` (blocks in use), where
`Model.TM.nextScalars count` gives `(vs, t')`, `Ok` with a `Vec<E>` of `vs` whose buffer (none when `count = 0`) is
new and in use, and the transcript `t'`; where it is `none` without `absorb`'s panic, an `Err` and the live set as it
was; it stops only without `Room` for `collectP count` or at the panic (`nextScalarsFail`). Peak and drift
`collectP count`. It writes its stack, the slot, the transcript and the heap outside the blocks in use. -/
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧ (∀ b ∈ bs, b ∈ live) ∧ TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      OffFree env live (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧
      OffFree env live (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      OffFree env live (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultVecE.byteSize)
    (fun live _ _ regs _ _ m' live' => match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧ TranscriptAtH env m' (regs .x11) t' bs
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧ ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)
```

  after:

```lean
def GrindCheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), HoldsTH env p i need
    (fun regs m => TranscPre env (regs .x2) (regs .x10) t bs m ∧ (regs .x11).toNat < 2 ^ 32)
    (fun regs m r' m' => match (Model.TM.grindCheck (regs .x11).toNat).run t with
      | some ((), t') => r' .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧
          TranscriptAtH env m' (regs .x10) t' bs ∧ proofAddr m' (regs .x10) = proofAddr m (regs .x10)
      | none => r' .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧ ¬ grindFail (regs .x11).toNat t)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Transcript.byteSize) a)
    (fun regs _ r' _ => r' .x10 = 2 ∧ grindFail (regs .x11).toNat t)

/-! ## `next_scalars`: a `Vec<E>` collected -/

/-- `next_scalars`' failure: some step of `Model.TM.nextScalars n` fails at `absorb`'s assertion. -/
def nextScalarsFail : Nat → Model.TState → Prop
  | 0, _ => False
  | n + 1, t => nextScalarFail t ∨ ∃ v t', Model.TM.nextScalar.run t = some (v, t') ∧ nextScalarsFail n t'

/-- The capacities a collected `Vec<E>` of `n` elements passes through: `4`, then doubling, up to the first at
least `n` (none for `n = 0`). -/
def collectCaps (n : Nat) : List Nat :=
  if n = 0 then [] else ((List.range 64).filter fun j => j = 0 ∨ 4 * 2 ^ (j - 1) < n).map fun j => 4 * 2 ^ j

/-- **`next_scalars`' peak and drift**: every buffer the growth allocates, `alignSize`-charged. -/
def collectP (n : Nat) : Nat := ((collectCaps n).map fun c => alignSize (16 * c)).sum

/-- **The `Result<Vec<E>, VerifierError>` at `a`**: `Err` the niche `2^64 - 1` in its first word; `Ok` the
`Vec<E>` of `es` owning `bufs`. -/
def ResultVecEAt (M : MachineState) (a : Word) : Option (List (Word × Word)) → List Hole → Prop
  | some es, bufs => EVecAtH M a es bufs
  | none, bufs => bufs = [] ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) = BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag

/-- **`Transcript::next_scalars(&mut self, count) -> Result<Vec<E>, VerifierError>`** (`sret` slot in `a0`,
transcript in `a1`, `count` in `a2`), owning nothing: for every transcript `t` owning `bs` (blocks in use), where
`Model.TM.nextScalars count` gives `(vs, t')`, `Ok` with a `Vec<E>` of `vs` whose buffer (none when `count = 0`) is
new and in use, and the transcript `t'`; where it is `none` without `absorb`'s panic, an `Err` and the live set as it
was; it stops only without `Room` for `collectP count` or at the panic (`nextScalarsFail`). Peak and drift
`collectP count`. It writes its stack, the slot, the transcript and the heap outside the blocks in use. -/
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧ (∀ b ∈ bs, b ∈ live) ∧ TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      OffFree env live (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧
      OffFree env live (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      OffFree env live (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultVecE.byteSize)
    (fun live _ _ regs m _ m' live' => match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧ TranscriptAtH env m' (regs .x11) t' bs ∧
          proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧ ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)
```

- `NextScalarsC`, before:

```lean
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧ (∀ b ∈ bs, b ∈ live) ∧ TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      OffFree env live (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧
      OffFree env live (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      OffFree env live (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultVecE.byteSize)
    (fun live _ _ regs _ _ m' live' => match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧ TranscriptAtH env m' (regs .x11) t' bs
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧ ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)
```

  after:

```lean
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧ (∀ b ∈ bs, b ∈ live) ∧ TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      OffFree env live (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧
      OffFree env live (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      OffFree env live (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultVecE.byteSize)
    (fun live _ _ regs m _ m' live' => match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧ TranscriptAtH env m' (regs .x11) t' bs ∧
          proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧ ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)
```

- `ConcatVecEC`, before:

```lean
def ConcatVecEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (xs ys : List (Word × Word)) (bx by' : List Hole), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ EVecAtH m (regs .x11) xs bx ∧ EVecAtH m (regs .x11 + 24#64) ys by' ∧
      (∀ b ∈ bx ++ by', b ∈ live) ∧ ReadOk env (regs .x2) (regs .x11) 48 ∧ OffFree env live (regs .x11) 48 ∧
      SretOk env live regs ∧
      Apart (regs .x10) 24 (regs .x11) 48 ∧ 16 * (xs.length + ys.length) ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (xs ++ ys))
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
    (fun regs m => allocP (16 * ((m.getMem (regs .x11 + 16#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat)))
    (fun regs m => allocP (16 * ((m.getMem (regs .x11 + 16#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat)))
```

  after:

```lean
def ConcatVecEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (xs ys : List (Word × Word)) (bx by' : List Hole), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ (regs .x11).toNat % 8 = 0 ∧ EVecAtH m (regs .x11) xs bx ∧
      EVecAtH m (regs .x11 + BitVec.ofNat 64 GenF.Layouts.Vec.byteSize) ys by' ∧
      (∀ b ∈ bx ++ by', b ∈ live) ∧ ReadOk env (regs .x2) (regs .x11) (2 * vecB) ∧
      OffFree env live (regs .x11) (2 * vecB) ∧
      SretOk env live regs ∧
      Apart (regs .x10) vecB (regs .x11) (2 * vecB) ∧ eB * (xs.length + ys.length) ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (xs ++ ys))
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
    (fun regs m => allocP (concatBytes regs m)) (fun regs m => allocP (concatBytes regs m))
```

- `ConcatSliceEC`, before:

```lean
def ConcatSliceEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ss : List (List E), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ regs .x12 = BitVec.ofNat 64 ss.length ∧
      ReadOk env (regs .x2) (regs .x11) (16 * ss.length) ∧ OffFree env live (regs .x11) (16 * ss.length) ∧
      (∀ k (h : k < ss.length), SliceEAt env (regs .x2) m (regs .x11 + BitVec.ofNat 64 (16 * k)) ss[k] ∧
        (ss[k] = [] ∨
          Apart (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k))) (16 * ss[k].length) (regs .x10) 24 ∧
            OffFree env live (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k))) (16 * ss[k].length))) ∧
      SretOk env live regs ∧ Apart (regs .x10) 24 (regs .x11) (16 * ss.length) ∧
      16 * ss.flatten.length ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (ss.flatten.map Model.limbs))
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
    (fun regs m => allocP (16 * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k + 8))).toNat).sum)))
    (fun regs m => allocP (16 * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (16 * k + 8))).toNat).sum)))
```

  after:

```lean
def ConcatSliceEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ss : List (List E), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ ss ≠ [] ∧ (regs .x11).toNat % 8 = 0 ∧ regs .x12 = BitVec.ofNat 64 ss.length ∧
      ReadOk env (regs .x2) (regs .x11) (sliceB * ss.length) ∧ OffFree env live (regs .x11) (sliceB * ss.length) ∧
      (∀ k (h : k < ss.length), SliceEAt env (regs .x2) m (regs .x11 + BitVec.ofNat 64 (sliceB * k)) ss[k] ∧
        (ss[k] = [] ∨
          Apart (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k))) (eB * ss[k].length) (regs .x10) vecB ∧
            OffFree env live (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k))) (eB * ss[k].length))) ∧
      SretOk env live regs ∧ Apart (regs .x10) vecB (regs .x11) (sliceB * ss.length) ∧
      eB * ss.flatten.length ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (ss.flatten.map Model.limbs))
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
    (fun regs m => allocP (eB * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat).sum)))
    (fun regs m => allocP (eB * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat).sum)))
```

- `FromElemOptEC`, before:

```lean
def FromElemOptEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o : Option (Word × Word), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ OptEAtH m (regs .x11) o ∧
      ReadOk env (regs .x2) (regs .x11) GenF.Layouts.OptionE.byteSize ∧
      OffFree env live (regs .x11) GenF.Layouts.OptionE.byteSize ∧ SretOk env live regs ∧
      Apart (regs .x10) 24 (regs .x11) GenF.Layouts.OptionE.byteSize ∧
      GenF.Layouts.OptionE.byteSize * (regs .x12).toNat ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      OptEVecAtH m' (regs .x10) (List.replicate (regs .x12).toNat o) bufs)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
    (fun regs _ => allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
    (fun regs _ => allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
```

  after:

```lean
def FromElemOptEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o : Option (Word × Word), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ (regs .x11).toNat % 8 = 0 ∧ OptEAtH m (regs .x11) o ∧
      ReadOk env (regs .x2) (regs .x11) GenF.Layouts.OptionE.byteSize ∧
      OffFree env live (regs .x11) GenF.Layouts.OptionE.byteSize ∧ SretOk env live regs ∧
      Apart (regs .x10) vecB (regs .x11) GenF.Layouts.OptionE.byteSize ∧
      GenF.Layouts.OptionE.byteSize * (regs .x12).toNat ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      OptEVecAtH m' (regs .x10) (List.replicate (regs .x12).toNat o) bufs)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
    (fun regs _ => allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
    (fun regs _ => allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
```

## Frozen statements changed (review wt2-contracts round 2)

- **What.** R2-1: `MerkleC`'s and `SumcheckC`'s `some` posts add `proofAddr m' a = proofAddr m a` (`verify_stacked_opening` calls `merkle` twice, then `sumcheck`). R2-2: `qs = [] ∨ a4 % 8 = 0` in `MerkleC` (queries loaded with `ld` at `80010b9c`), `eqs = [] ∨ a5 % 8 = 0` in `SumcheckC` (tags at `80012c64`). R2-3: `KSliceAtH`'s nonempty case says the pointer is the block's start (the path's leaf buffer). R2-4: `InputOk`'s apartness from the transcript only for `n ≠ 0`. R2-5: `TranscSlotPre` moves to `Contracts/Transcript.lean` and states `NextScalarsC`'s `Pre` (the same conjuncts); `MerkleC`'s docstring says its `Err` post is silent on the transcript. R1-7's leftovers: the reference's `transc_pre` checks every proof block's alignment and distinctness and `opening_le`; the posts compare the opening offset, `checked` and the proof reference.
- **Evidence.** Unit runs: `wt2b.py merkle 2000 763` (err 961, err no room 95, ok 854, ok no room 26, stop no room 64), `wt2b.py sumcheck 2000 764` (err 559, err no room 25, ok 977, ok no room 3, stop no room 225, stop panic 211), `wt2.py nextscalar 2000 741`, `grind 2000 741`, 0 failures each; capture on every fixture, `run_capture_t2_781.log` (in the commit message).

- `InputOk`, before:

```lean
def InputOk (env : EnvH) (live : List Hole) (sp a x : Word) (n : Nat) : Prop :=
  ReadOk env sp x n ∧ OffFree env live x n ∧ Apart x n a GenF.Layouts.Transcript.byteSize
```

  after:

```lean
def InputOk (env : EnvH) (live : List Hole) (sp a x : Word) (n : Nat) : Prop :=
  ReadOk env sp x n ∧ OffFree env live x n ∧ (n = 0 ∨ Apart x n a GenF.Layouts.Transcript.byteSize)
```

- `KSliceAtH`, before:

```lean
def KSliceAtH (bs : List Hole) (M : MachineState) (a : Word) (row : List Word) : Prop :=
  M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.len) = BitVec.ofNat 64 row.length ∧
    WordsAt M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)) row ∧
    (row = [] ∨ ∃ b ∈ bs, b.addr ≤ (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)).toNat ∧
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)).toNat + GenF.Layouts.K.byteSize * row.length ≤
        b.addr + b.size)
```

  after:

```lean
def KSliceAtH (bs : List Hole) (M : MachineState) (a : Word) (row : List Word) : Prop :=
  M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.len) = BitVec.ofNat 64 row.length ∧
    WordsAt M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)) row ∧
    (row = [] ∨ ∃ b ∈ bs, b.addr = (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)).toNat ∧
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)).toNat + GenF.Layouts.K.byteSize * row.length ≤
        b.addr + b.size)
```

- `MerkleC`, before:

```lean
def MerkleC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (root : List (BitVec 8)) (qs : List Word), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecE.byteSize t m ∧
      DigestAtH m (regs .x12) root ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x12) GenF.Layouts.Digest.byteSize ∧
      regs .x15 = BitVec.ofNat 64 qs.length ∧ WordsAt m (regs .x14) qs ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x14) (GenF.Layouts.K.byteSize * qs.length) ∧
      regs .x13 ≠ 0#64)
    (fun live _ _ regs _ _ m' live' => match (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t with
      | some (rows, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          PVecAtH GenF.Layouts.SliceE.byteSize (KSliceAtH bs) m' (regs .x10) rows bufs ∧
          TranscriptAtH env m' (regs .x11) t' bs
      | none => live'.Perm live ∧ m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag)
    (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => merkleP (regs .x16).toNat (regs .x15).toNat) (fun regs _ => merkleD (regs .x15).toNat)
    (fun _ _ _ _ _ => False)
```

  after:

```lean
def MerkleC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (root : List (BitVec 8)) (qs : List Word), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecE.byteSize t m ∧
      DigestAtH m (regs .x12) root ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x12) GenF.Layouts.Digest.byteSize ∧
      regs .x15 = BitVec.ofNat 64 qs.length ∧ WordsAt m (regs .x14) qs ∧ (qs = [] ∨ (regs .x14).toNat % 8 = 0) ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x14) (GenF.Layouts.K.byteSize * qs.length) ∧
      regs .x13 ≠ 0#64)
    (fun live _ _ regs m _ m' live' => match (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t with
      | some (rows, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          PVecAtH GenF.Layouts.SliceE.byteSize (KSliceAtH bs) m' (regs .x10) rows bufs ∧
          TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag)
    (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => merkleP (regs .x16).toNat (regs .x15).toNat) (fun regs _ => merkleD (regs .x15).toNat)
    (fun _ _ _ _ _ => False)
```

- `SumcheckC`, before:

```lean
def SumcheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (claim : E) (eqs : List (Option E)), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecEE.byteSize t m ∧
      regs .x12 = (Model.limbs claim).1 ∧ regs .x13 = (Model.limbs claim).2 ∧ 2 ≤ (regs .x14).toNat ∧
      regs .x16 = BitVec.ofNat 64 eqs.length ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x15) (GenF.Layouts.OptionE.byteSize * eqs.length) ∧
      ∀ k (h : k < eqs.length),
        OptEAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k)) (eqs[k].map Model.limbs))
    (fun live _ _ regs _ _ m' live' => match (Model.TM.sumcheck claim (regs .x14).toNat eqs).run t with
      | some ((point, c), t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          EVecAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (point.map Model.limbs) bufs ∧
          EAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs c) ∧
          TranscriptAtH env m' (regs .x11) t' bs
      | none => live'.Perm live ∧ m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧ ¬ sumcheckFail (regs .x14).toNat eqs ([], claim) t)
    (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => sumcheckP (regs .x14).toNat (regs .x16).toNat)
    (fun regs _ => allocP (GenF.Layouts.E.byteSize * (regs .x16).toNat))
    (fun _ _ _ regs _ => sumcheckFail (regs .x14).toNat eqs ([], claim) t)
```

  after:

```lean
def SumcheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (claim : E) (eqs : List (Option E)), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecEE.byteSize t m ∧
      regs .x12 = (Model.limbs claim).1 ∧ regs .x13 = (Model.limbs claim).2 ∧ 2 ≤ (regs .x14).toNat ∧
      regs .x16 = BitVec.ofNat 64 eqs.length ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x15) (GenF.Layouts.OptionE.byteSize * eqs.length) ∧
      (eqs = [] ∨ (regs .x15).toNat % 8 = 0) ∧
      ∀ k (h : k < eqs.length),
        OptEAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k)) (eqs[k].map Model.limbs))
    (fun live _ _ regs m _ m' live' => match (Model.TM.sumcheck claim (regs .x14).toNat eqs).run t with
      | some ((point, c), t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          EVecAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (point.map Model.limbs) bufs ∧
          EAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs c) ∧
          TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧ ¬ sumcheckFail (regs .x14).toNat eqs ([], claim) t)
    (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => sumcheckP (regs .x14).toNat (regs .x16).toNat)
    (fun regs _ => allocP (GenF.Layouts.E.byteSize * (regs .x16).toNat))
    (fun _ _ _ regs _ => sumcheckFail (regs .x14).toNat eqs ([], claim) t)
```

- `NextScalarsC`, before:

```lean
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧ (∀ b ∈ bs, b ∈ live) ∧ TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultVecE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      OffFree env live (regs .x10) GenF.Layouts.ResultVecE.byteSize ∧
      OffFree env live (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      OffFree env live (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultVecE.byteSize)
    (fun live _ _ regs m _ m' live' => match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧ TranscriptAtH env m' (regs .x11) t' bs ∧
          proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧ ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)
```

  after:

```lean
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecE.byteSize t m)
    (fun live _ _ regs m _ m' live' => match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧ TranscriptAtH env m' (regs .x11) t' bs ∧
          proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧ ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)
```
