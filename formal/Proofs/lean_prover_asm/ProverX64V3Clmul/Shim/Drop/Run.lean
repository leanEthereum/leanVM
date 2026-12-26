module

public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.Calib.Run
public import NativeRustcX64.KeccakF.Bytes
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# A drop glue's run: the blocks it frees, in order, and its frame

A drop glue pushes callee-saved registers and keeps locals below them (`P` bytes in all, the locals
the `L` at the bottom), reads caller objects (`objs`: the value it drops, a jump table), and gives
the runtime back, in order, the heap blocks `all`, through `free` or a callee's drop. `Pre` is what
it needs at its entry, `Post` what it gives: the runtime's `RtPost`, every block of `all` given back
and no longer live.

The run's invariant after the pushes (`Pushed`) is `Tail`: RSP `P` below the entry's, and the run's
effect since the pushes a `Frame` that writes only the calls' stacks and the locals and gives back
`d`, a prefix of `all`. Memory the run has not given back keeps its entry value (`Tail.get_eq`): the
objects, the blocks not yet freed, `free`'s GOT slot. The steps, each from a block the symbolic
executor runs in an environment whose region 0 is the frame (`frm`):

- `Tail.test`: no writes;
- `Tail.write`: writes in the locals;
- `Tail.call`: a call of `free` on the next block;
- `Tail.callDrop`: a call of a drop whose contract gives back the next blocks;
- `Pre.sub`: an area inside an object or a block of `all`, for an environment's region;
- `ret_done`, `free_done`: the epilogue, a return or a tail call of `free` on the last block.
-/

namespace ProverX64V3Clmul.Shim.Drop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr
open NativeRustcX64.Sym.Cfg (RtPostFree)

@[expose] public section

/-- A heap block: its address and byte count. -/
abbrev Blk : Type := BitVec 64 × Nat

/-- **A drop's frame**: the bytes below the entry's RSP its prologue takes (`P`), the locals' at the
bottom (`L`), and the pushed registers' offsets above the frame's base (`saved`). -/
structure Fr where
  P : Nat
  L : Nat
  saved : List (Reg64 × Nat)

/-- **What the proofs need of a frame**: the pushed registers above the locals and the call's
return address, inside the frame. -/
structure Fr.Ok (F : Fr) : Prop where
  saved : ∀ x ∈ F.saved, 8 + F.L ≤ x.2 ∧ x.2 + 8 ≤ F.P + 8
  loc : F.L ≤ F.P

/-- The stack frame: the `P` bytes below the entry's RSP, the 8 below them (a call's return
address), and the return address. -/
abbrev frm (F : Fr) (m0 : MachineData) : Blk := (stackBelow m0 (F.P + 8), F.P + 16)

/-- The locals, the `L` bytes from RSP after the prologue. -/
def Loc [Kraken.Labels] (F : Fr) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 F.P) F.L a

/-- **A drop's precondition**, for the runtime `rt` with a stack budget `S` for its calls: the
runtime's precondition with `P + 8` more bytes of stack, the direction flag clear; each object data
memory not wrapping around, no byte of it the runtime's or on the stack, apart from the GOT slots and
from each other; the blocks `all` live and distinct, no byte of them on the stack or in an object. -/
structure Pre [Kraken.Labels] (F : Fr) (rt : Runtime) (S : Nat) (σ : RtState) (objs all : List Blk)
    (m : MachineData) : Prop where
  ok : F.Ok
  pre : RtPre rt (S + F.P + 8) σ m
  df : m.df = false
  obj : ∀ o ∈ objs, Mapped m.dmem o.1 o.2 ∧ NoWrap o.1 o.2 ∧
    (∀ i < o.2, ¬ σ.own (o.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m (S + F.P + 8) (o.1 + BitVec.ofNat 64 i)) ∧
    GotApart o.1 o.2
  objsApart : objs.Pairwise fun o o' ↦ Apart o.1 o.2 o'.1 o'.2
  live : ∀ b ∈ all, b ∈ σ.live
  nodup : all.Nodup
  blocks : ∀ b ∈ all, ∀ i < b.2, ¬ scratchRet m (S + F.P + 8) (b.1 + BitVec.ofNat 64 i) ∧
    ∀ o ∈ objs, ¬ InRange o.1 o.2 (b.1 + BitVec.ofNat 64 i)

/-- **A drop's postcondition**: the runtime's `RtPostFree` with the blocks `all` given back, and the live
blocks without them. -/
def Post [Kraken.Labels] (F : Fr) (rt : Runtime) (S : Nat) (σ : RtState) (all : List Blk)
    (m m' : MachineData) : Prop :=
  ∃ σ', RtPostFree rt (S + F.P + 8) σ σ' (InBlocks all) m m' ∧ σ'.live = eraseAll all σ.live ∧ m'.df = false

end

/-! ## Addresses -/

public section

theorem inRange_eq_add {b a : BitVec 64} {n : Nat} (h : InRange b n a) :
    a = b + BitVec.ofNat 64 (a - b).toNat ∧ (a - b).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem add_add_ofNat (b : BitVec 64) (o j : Nat) :
    b + BitVec.ofNat 64 o + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- Two areas not wrapping around, no byte of the first (of some bytes) in the second: apart. -/
theorem apart_of_off {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (hn : 0 < n)
    (hk : 0 < k) (h : ∀ i < n, ¬ InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · have := h (b.toNat - a.toNat) (by omega)
    rw [Runtime.inRange_iff hb, toNat_add_of_lt (by omega)] at this
    omega
  · have := h 0 hn
    rw [Runtime.inRange_iff hb, toNat_add_of_lt (by omega)] at this
    omega

/-- A block freed after the blocks `d`, `d ++ b :: r` a prefix of distinct blocks, is not among `d`. -/
theorem not_mem_of_prefix {d r l : List Blk} {b : Blk} (hp : d ++ b :: r <+: l) (hn : l.Nodup) :
    b ∉ d := by
  obtain ⟨t, ht⟩ := hp
  have hn' : (d ++ b :: (r ++ t)).Nodup := by rw [← ht] at hn; simpa using hn
  rw [List.nodup_append] at hn'
  exact fun h ↦ hn'.2.2 b h b List.mem_cons_self rfl

/-- A block among `r`, `d ++ r` a prefix of distinct blocks, is not among `d`. -/
theorem notin_of_pfx {d r l : List Blk} {b : Blk} (h : d ++ r <+: l) (hn : l.Nodup) (hb : b ∈ r) :
    b ∉ d := by
  have hn' := hn.sublist h.sublist
  rw [List.nodup_append] at hn'
  exact fun h' ↦ hn'.2.2 b h' b hb rfl

/-- The `n` bytes from `a` lie within the `m` from `b`. -/
@[expose] def Within (a : BitVec 64) (n : Nat) (b : BitVec 64) (m : Nat) : Prop :=
  b.toNat ≤ a.toNat ∧ a.toNat + n ≤ b.toNat + m

theorem Within.apart {a b c : BitVec 64} {n m k : Nat} (h : Within a n b m) (hap : Apart b m c k) :
    Apart a n c k := by
  unfold Within at h; unfold Apart at *; omega

theorem Within.apart' {a b c : BitVec 64} {n m k : Nat} (h : Within a n b m) (hap : Apart c k b m) :
    Apart c k a n := by
  unfold Within at h; unfold Apart at *; omega

theorem Within.trans {a b c : BitVec 64} {n m p : Nat} (h : Within a n b m) (h' : Within b m c p) :
    Within a n c p := by
  unfold Within at *; omega

theorem Within.noWrap {a b : BitVec 64} {n m : Nat} (h : Within a n b m) (hb : NoWrap b m) :
    NoWrap a n := by
  unfold Within at h; unfold NoWrap at *; omega

/-- A byte of an area within `(b, m)` is in it. -/
theorem Within.inRange {a b : BitVec 64} {n m : Nat} (h : Within a n b m) (hb : NoWrap b m) {i : Nat}
    (hi : i < n) : InRange b m (a + BitVec.ofNat 64 i) := by
  unfold Within at h; unfold NoWrap at hb
  rw [Runtime.inRange_iff hb, toNat_add_of_lt (by omega)]
  omega

theorem Within.mapped {d : DataMem} {a b : BitVec 64} {n m : Nat} (h : Within a n b m)
    (hb : NoWrap b m) (hm : ∀ q, InRange b m q → (d.get? q).isSome = true) : Mapped d a n :=
  fun _ hi ↦ hm _ (h.inRange hb hi)

/-- An area at an offset of a base. -/
theorem within_add {b : BitVec 64} {m o n : Nat} (hb : NoWrap b m) (h : o + n ≤ m) (hn : 0 < n) :
    Within (b + BitVec.ofNat 64 o) n b m := by
  unfold NoWrap at hb
  unfold Within
  rw [toNat_add_of_lt (by omega)]
  omega

/-- Two memories that agree on the `n` bytes from `a` read the same word there. -/
theorem wordOf_eq_of {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = d'.get? (a + BitVec.ofNat 64 i)) :
    wordOf d a n = wordOf d' a n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

/-- The frame's base, 8 bytes up, is RSP after the prologue. -/
theorem frm8 [Kraken.Labels] {F : Fr} {m0 : MachineData} :
    stackBelow m0 (F.P + 8) + BitVec.ofInt 64 8 = rspOf m0 - BitVec.ofNat 64 F.P := by
  unfold stackBelow
  rw [show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 F.P = x
  bv_omega

/-- The frame's base is a call's return address's slot after the prologue. -/
theorem frm0 [Kraken.Labels] {F : Fr} {m0 : MachineData} :
    stackBelow m0 (F.P + 8) + BitVec.ofInt 64 0 = rspOf m0 - BitVec.ofNat 64 F.P - 8#64 := by
  unfold stackBelow
  rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 F.P = x
  bv_omega

end

/-! ## The run -/

public section
variable [Host] {F : Fr} {rt : Runtime} {S : Nat} {σ : RtState} {objs all : List Blk}
  {m0 mp : MachineData}

/-- After the prologue: RSP `P` lower, the saved registers in the frame, nothing else written, and
the runtime's precondition with `S + 8` bytes. -/
structure Pushed (F : Fr) (rt : Runtime) (S : Nat) (σ : RtState) (m0 mp : MachineData) : Prop where
  rsp : rspOf mp = rspOf m0 - BitVec.ofNat 64 F.P
  kept : Kept m0.dmem mp.dmem
  same : SameOutside m0.dmem mp.dmem (InRange (rspOf m0 - BitVec.ofNat 64 F.P) F.P)
  words : ∀ x ∈ F.saved,
    KeccakF.WordAt mp.dmem (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 x.2) (m0.regs.get64 x.1)
  pre : RtPre rt (S + 8) σ mp

/-- The writes a run may make since the prologue: the calls' stacks and the locals. -/
@[expose] def Wr [Kraken.Labels] (F : Fr) (S : Nat) (m0 mp : MachineData) (a : BitVec 64) : Prop :=
  scratch mp (S + 8) a ∨ Loc F m0 a

/-- **What a run has left of the entry's memory** `m0`, the blocks `d` (a prefix of `all`) given back: every byte that
was not the runtime's and is in none of them is still data memory in `dm`. -/
@[expose] def Left (σ : RtState) (all d : List Blk) (m0 : MachineData) (dm : DataMem) : Prop :=
  d <+: all ∧ KeptOff (fun p ↦ σ.own p ∨ InBlocks d p) m0.dmem dm

omit [Host] in
theorem Left.of_kept {m : MachineData} {dm : DataMem} (h : Kept m.dmem dm) : Left σ all [] m dm :=
  ⟨List.nil_prefix, fun p _ ↦ h p⟩

/-- **The run since the prologue**, the blocks `d` given back (a prefix of `all`): RSP `P` below the
entry's, the direction flag clear, the effect a `Frame` that writes only `Wr` and gives back `d`,
and the hole left alone (`HoleKept`). -/
structure Tail (F : Fr) (rt : Runtime) (S : Nat) (σ : RtState) (all : List Blk) (m0 mp : MachineData)
    (d : List Blk) (st : MachineState) : Prop where
  rsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 F.P
  df : st.data.df = false
  frame : ∃ σ', Frame rt σ σ' (Wr F S m0 mp) (InBlocks d) mp st.data ∧ σ'.live = eraseAll d σ.live
  pfx : d <+: all
  hole : HoleKept mp st.data

/-- **Each callee-saved register at the end**: pushed, or untouched since the entry and left as it
is by the epilogue `Sx`. -/
@[expose] def Cover (F : Fr) (m0 : MachineData) (st : MachineState) (Sx : SState) : Prop :=
  ∀ r, calleeSaved r = true → (∃ o, (r, o) ∈ F.saved) ∨
    (st.data.regs.get64 r = m0.regs.get64 r ∧ Sx.reg r = some (.reg r))

omit [Host] in
/-- `Cover` from its statement. -/
theorem Cover.of {F : Fr} {m0 : MachineData} {st : MachineState} {Sx : SState}
    (h : ∀ r, calleeSaved r = true → (∃ o, (r, o) ∈ F.saved) ∨
      (st.data.regs.get64 r = m0.regs.get64 r ∧ Sx.reg r = some (.reg r))) : Cover F m0 st Sx := h

/-- The drop's end: back at the entry's return address, RSP 8 above, `Post`, the hole left alone. -/
@[expose] def Done (F : Fr) (rt : Runtime) (S : Nat) (σ : RtState) (all : List Blk) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post F rt S σ all m0 st.data ∧
    HoleKept m0 st.data

/-- What `Done` says: the return, RSP 8 above the entry's, `Post`. -/
theorem Done.spec {F : Fr} {rt : Runtime} {S : Nat} {σ : RtState} {all : List Blk} {m0 : MachineData}
    {st : MachineState} (h : Done F rt S σ all m0 st) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post F rt S σ all m0 st.data :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- At `Done`, the hole left alone since the entry. -/
theorem Done.hole {F : Fr} {rt : Runtime} {S : Nat} {σ : RtState} {all : List Blk} {m0 : MachineData}
    {st : MachineState} (h : Done F rt S σ all m0 st) : HoleKept m0 st.data := h.2.2.2

section
variable {d : List Blk} {st : MachineState}

/-- `Tail` at a state with the same RSP, memory and direction flag. -/
theorem Tail.keep (B : Tail F rt S σ all m0 mp d st) {st' : MachineState}
    (hr : rspOf st'.data = rspOf st.data) (hd : st'.data.dmem = st.data.dmem)
    (hdf : st'.data.df = st.data.df) : Tail F rt S σ all m0 mp d st' := by
  obtain ⟨σ', hf, hl⟩ := B.frame
  exact ⟨hr.trans B.rsp, hdf.trans B.df, ⟨σ', hf.congr hd, hl⟩, B.pfx, fun p hp hn ↦ by
    rw [hd]; exact B.hole p hp hn⟩

variable (V : Pre F rt S σ objs all m0) (P : Pushed F rt S σ m0 mp)
include V

theorem Pre.T : S + F.P + 8 ≤ (rspOf m0).toNat := V.pre.1.1
theorem Pre.top : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := V.pre.1.2.1
theorem Pre.stk : (rspOf m0 - BitVec.ofNat 64 (S + F.P + 8)).toNat = (rspOf m0).toNat - (S + F.P + 8) :=
  KeccakGkr.toNat_sub_of_le V.T
theorem Pre.base : (stackBelow m0 (F.P + 8)).toNat = (rspOf m0).toNat - (F.P + 8) :=
  stackBelow_toNat (by have := V.T; omega)

/-- A byte of the drop's stack is data memory. -/
theorem Pre.stk_mapped {a : BitVec 64} (h : scratchRet m0 (S + F.P + 8) a) : (m0.dmem.get? a).isSome = true :=
  KeccakGkr.stackOk_mapped V.pre.1 h

/-- A block of `all`: live, mapped, not wrapping around, the runtime owning none of it. -/
theorem Pre.blk {b : Blk} (hb : b ∈ all) : b ∈ σ.live ∧ Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 :=
  let h := V.pre.2.2.1.2.2 b (V.live b hb)
  ⟨V.live b hb, h.1, h.2.1⟩

/-- A byte of a block of `all` is off the drop's stack. -/
theorem Pre.blk_off {b : Blk} (hb : b ∈ all) {a : BitVec 64} (ha : InRange b.1 b.2 a) :
    ¬ scratchRet m0 (S + F.P + 8) a := by
  obtain ⟨e, hi⟩ := inRange_eq_add ha
  rw [e]
  exact (V.blocks b hb _ hi).1

theorem Pre.blk_mapped {b : Blk} (hb : b ∈ all) {a : BitVec 64} (ha : InRange b.1 b.2 a) :
    (m0.dmem.get? a).isSome = true := by
  obtain ⟨e, hi⟩ := inRange_eq_add ha
  rw [e]
  exact (V.blk hb).2.1 _ hi

theorem Pre.blk_own {b : Blk} (hb : b ∈ all) {a : BitVec 64} (ha : InRange b.1 b.2 a) : ¬ σ.own a := by
  obtain ⟨e, hi⟩ := inRange_eq_add ha
  rw [e]
  exact V.pre.2.2.1.1 b (V.live b hb) _ hi

/-- The blocks `d`, a prefix of `all`, hold no byte of the drop's stack. -/
theorem Pre.blocks_off (hd : d <+: all) {a : BitVec 64} (ha : InBlocks d a) :
    ¬ scratchRet m0 (S + F.P + 8) a := by
  obtain ⟨b, hb, h⟩ := ha
  exact V.blk_off (hd.subset hb) h

/-- The bytes of a block of `all` not among `d` are in none of `d`'s. -/
theorem Pre.blk_not_blocks (hd : d <+: all) {b : Blk} (hb : b ∈ all) (hbd : b ∉ d) {a : BitVec 64}
    (ha : InRange b.1 b.2 a) : ¬ InBlocks d a := by
  rintro ⟨c, hc, h⟩
  have hc' := hd.subset hc
  have hne : b ≠ c := fun e ↦ hbd (e ▸ hc)
  exact not_inRange_of_apart' (V.blk hb).2.2 (V.blk hc').2.2
    (apart_of_pairwise V.pre.2.2.1.2.1 (V.live b hb) (V.live c hc') hne) ha h

/-- An object's bytes. -/
theorem Pre.obj_off {o : Blk} (ho : o ∈ objs) {a : BitVec 64} (ha : InRange o.1 o.2 a) :
    ¬ σ.own a ∧ ¬ scratchRet m0 (S + F.P + 8) a ∧ (m0.dmem.get? a).isSome = true := by
  obtain ⟨e, hi⟩ := inRange_eq_add ha
  rw [e]
  obtain ⟨hm, -, hs, -⟩ := V.obj o ho
  exact ⟨(hs _ hi).1, (hs _ hi).2, hm _ hi⟩

/-- An object's bytes are in no block of `all`. -/
theorem Pre.obj_not_blocks (hd : d <+: all) {o : Blk} (ho : o ∈ objs) {a : BitVec 64}
    (ha : InRange o.1 o.2 a) : ¬ InBlocks d a := by
  rintro ⟨b, hb, h⟩
  obtain ⟨e, hi⟩ := inRange_eq_add h
  rw [e] at ha
  exact (V.blocks b (hd.subset hb) _ hi).2 o ho ha

/-- The prologue lies in the drop's stack. -/
theorem Pre.push_in {a : BitVec 64} (h : InRange (rspOf m0 - BitVec.ofNat 64 F.P) F.P a) :
    scratchRet m0 (S + F.P + 8) a := by
  have := V.T
  have := V.top
  rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at h
  rw [scratchRet_iff V.T V.top]
  omega

include P in
/-- The calls' stacks and the locals lie in the drop's stack: the calls' below the prologue, the
locals at its bottom. -/
theorem Pre.wr_in {a : BitVec 64} (h : Wr F S m0 mp a) : scratchRet m0 (S + F.P + 8) a ∧
    (rspOf m0).toNat - (S + F.P + 8) ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - F.P + F.L := by
  have := V.T
  have := V.top
  have hL := V.ok.loc
  have e : (rspOf mp).toNat = (rspOf m0).toNat - F.P := by rw [P.rsp]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have hP : (rspOf m0 - BitVec.ofNat 64 F.P).toNat = (rspOf m0).toNat - F.P := KeccakGkr.toNat_sub_of_le (by omega)
  have hb : (rspOf m0).toNat - (S + F.P + 8) ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - F.P + F.L := by
    rcases h with h | h
    · rw [scratch_iff (by omega), e] at h
      omega
    · unfold Loc at h
      rw [inRange_num hP (by omega)] at h
      omega
  refine ⟨?_, hb⟩
  rw [scratchRet_iff V.T V.top]
  omega

include P in
/-- The prologue leaves the hole alone: it writes only the drop's stack. -/
theorem Pushed.hole0 : HoleKept m0 mp := HoleKept.of_sameOutside P.same fun _ h ↦ V.stk_mapped (V.push_in h)

omit V in
include P in
theorem Tail.kept (B : Tail F rt S σ all m0 mp d st) : Left σ all d m0 st.data.dmem := by
  obtain ⟨σ', hf, -⟩ := B.frame
  exact ⟨B.pfx, fun a ha h ↦ hf.1 a ha (P.kept a h)⟩

include P in
/-- **Memory a run has not given back**: a byte the runtime does not own, off the drop's stack, in
none of the blocks given back, keeps its entry value. -/
theorem Tail.get_eq (B : Tail F rt S σ all m0 mp d st) {a : BitVec 64} (ho : ¬ σ.own a)
    (hs : ¬ scratchRet m0 (S + F.P + 8) a) (hb : ¬ InBlocks d a) (hm : (m0.dmem.get? a).isSome = true) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨σ', hf, -⟩ := B.frame
  rw [hf.get_eq ho (fun h ↦ hs (V.wr_in P h).1) hb (P.kept a hm)]
  exact P.same a fun h ↦ hs (V.push_in h)

include P in
/-- The frame above the locals keeps its values since the prologue. -/
theorem Tail.frame_eq (B : Tail F rt S σ all m0 mp d st) {a : BitVec 64}
    (ha : (rspOf m0).toNat - F.P + F.L ≤ a.toNat) (ha' : a.toNat < (rspOf m0).toNat + 8) :
    st.data.dmem.get? a = mp.dmem.get? a := by
  have hT := V.T
  have hL := V.ok.loc
  have hsr : scratchRet m0 (S + F.P + 8) a := by rw [scratchRet_iff V.T V.top]; omega
  obtain ⟨σ', hf, -⟩ := B.frame
  refine hf.get_eq (V.pre.2.2.2.1 a hsr) (fun h ↦ ?_) (fun h ↦ V.blocks_off B.pfx h hsr) (P.kept a ?_)
  · have := (V.wr_in P h).2.2
    omega
  · have := V.pre.1.2.2 ((a - (rspOf m0 - BitVec.ofNat 64 (S + F.P + 8))).toNat) (by
      rw [BitVec.toNat_sub, V.stk]; have := a.isLt; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

include P in
/-- A block of `all` not given back keeps its entry values. -/
theorem Tail.get_blk (B : Tail F rt S σ all m0 mp d st) {b : Blk} (hb : b ∈ all) (hbd : b ∉ d)
    {a : BitVec 64} (ha : InRange b.1 b.2 a) : st.data.dmem.get? a = m0.dmem.get? a :=
  B.get_eq V P (V.blk_own hb ha) (V.blk_off hb ha) (V.blk_not_blocks B.pfx hb hbd ha) (V.blk_mapped hb ha)

include P in
/-- A word in a block of `all` not given back keeps its entry value. -/
theorem Tail.wordOf_blk (B : Tail F rt S σ all m0 mp d st) {b : Blk} (hb : b ∈ all) (hbd : b ∉ d)
    {a : BitVec 64} {n : Nat} (ha : Within a n b.1 b.2) : wordOf st.data.dmem a n = wordOf m0.dmem a n :=
  wordOf_eq_of fun _ hi ↦ B.get_blk V P hb hbd (ha.inRange (V.blk hb).2.2 hi)

include P in
/-- An object keeps its entry values. -/
theorem Tail.get_obj (B : Tail F rt S σ all m0 mp d st) {o : Blk} (ho : o ∈ objs) {a : BitVec 64}
    (ha : InRange o.1 o.2 a) : st.data.dmem.get? a = m0.dmem.get? a :=
  let h := V.obj_off ho ha
  B.get_eq V P h.1 h.2.1 (V.obj_not_blocks B.pfx ho ha) h.2.2

include P in
/-- A word of an object keeps its entry value. -/
theorem Tail.wordOf_obj (B : Tail F rt S σ all m0 mp d st) {o : Blk} (ho : o ∈ objs)
    {a : BitVec 64} {n : Nat} (ha : Within a n o.1 o.2) : wordOf st.data.dmem a n = wordOf m0.dmem a n :=
  wordOf_eq_of fun _ hi ↦ B.get_obj V P ho (ha.inRange (V.obj o ho).2.1 hi)

include P in
/-- A word of an object keeps its entry value. -/
theorem Tail.word_obj (B : Tail F rt S σ all m0 mp d st) {o : Blk} (ho : o ∈ objs) {off : Nat}
    (hoff : off + 8 ≤ o.2) {w : BitVec 64} (hw : KeccakF.WordAt m0.dmem (o.1 + BitVec.ofNat 64 off) w) :
    KeccakF.WordAt st.data.dmem (o.1 + BitVec.ofNat 64 off) w := by
  have hnw := (V.obj o ho).2.1
  unfold NoWrap at hnw
  refine BytesAt.of_same hw fun j hj ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  rw [add_add_ofNat]
  refine B.get_obj V P ho ?_
  rw [Runtime.inRange_iff hnw, toNat_add_of_lt (by omega)]
  omega

include P in
/-- `free`'s GOT slot keeps its entry value. -/
theorem Tail.get_got (B : Tail F rt S σ all m0 mp d st) {j : Nat} (hj : j < 8) :
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) := by
  have hgs := V.pre.2.2.2.2.1
  have hnw := (hgs.1 "free" (by decide)).2.1
  refine B.get_eq V P ((hgs.1 "free" (by decide)).2.2 j hj) (V.pre.2.2.2.2.2 "free" (by decide) j hj)
    (fun ⟨b, hb, h⟩ ↦ hgs.2.1 b (V.live b (B.pfx.subset hb)) "free" (by decide) j hj h)
    ((hgs.1 "free" (by decide)).1.1 j hj)

/-! ## The environments -/

/-- The frame is data memory. -/
theorem Pre.frm_mapped (hk : Left σ all d m0 st.data.dmem) :
    Mapped st.data.dmem (stackBelow m0 (F.P + 8)) (F.P + 16) :=
  fun j hj ↦ by
    have hsr : scratchRet m0 (S + F.P + 8) (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 j) := by
      have := V.T; have := V.top
      rw [scratchRet_iff V.T V.top, toNat_add_of_lt (by rw [V.base]; omega), V.base]
      omega
    refine hk.2 _ (fun h ↦ h.elim (V.pre.2.2.2.1 _ hsr) fun h ↦ V.blocks_off hk.1 h hsr) ?_
    have := V.pre.1.2.2 (S + j) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (S + F.P + 8) + BitVec.ofNat 64 (S + j) =
      stackBelow m0 (F.P + 8) + BitVec.ofNat 64 j from BitVec.eq_of_toNat_eq (by
        have := V.T; have := V.top
        rw [toNat_add_of_lt (by rw [V.stk]; omega), V.stk, toNat_add_of_lt (by rw [V.base]; omega), V.base]
        omega)] at this

theorem Pre.frm_noWrap : NoWrap (stackBelow m0 (F.P + 8)) (F.P + 16) := by
  unfold NoWrap; rw [V.base]; have := V.T; have := V.top; omega

/-- The frame is apart from an object. -/
theorem Pre.frm_obj {o : Blk} (ho : o ∈ objs) (hpos : 0 < o.2) :
    Apart (stackBelow m0 (F.P + 8)) (F.P + 16) o.1 o.2 := by
  obtain ⟨-, hnw, hs, -⟩ := V.obj o ho
  have := apart_of_off hnw V.frm_noWrap hpos (by omega) fun i hi h ↦ (hs i hi).2 (by
    rw [scratchRet_iff V.T V.top]
    rw [Runtime.inRange_iff V.frm_noWrap, V.base] at h
    have := V.T
    omega)
  exact apart_symm this

/-- The frame is apart from a block of `all`. -/
theorem Pre.frm_blk {b : Blk} (hb : b ∈ all) (hpos : 0 < b.2) :
    Apart (stackBelow m0 (F.P + 8)) (F.P + 16) b.1 b.2 := by
  have := apart_of_off (V.blk hb).2.2 V.frm_noWrap hpos (by omega) fun i hi h ↦ (V.blocks b hb i hi).1 (by
    rw [scratchRet_iff V.T V.top]
    rw [Runtime.inRange_iff V.frm_noWrap, V.base] at h
    have := V.T
    omega)
  exact apart_symm this

/-- A block of `all` is apart from an object. -/
theorem Pre.blk_obj {b : Blk} (hb : b ∈ all) (hpos : 0 < b.2) {o : Blk} (ho : o ∈ objs)
    (hopos : 0 < o.2) : Apart b.1 b.2 o.1 o.2 :=
  apart_of_off (V.blk hb).2.2 (V.obj o ho).2.1 hpos hopos fun i hi ↦ (V.blocks b hb i hi).2 o ho

/-- `free`'s GOT slot is apart from the frame. -/
theorem Pre.got_frm : Apart (gotAddr "free") 8 (stackBelow m0 (F.P + 8)) (F.P + 16) := by
  have hnw := (V.pre.2.2.2.2.1.1 "free" (by decide)).2.1
  refine apart_of_off hnw V.frm_noWrap (by decide) (by omega) fun i hi h ↦ V.pre.2.2.2.2.2 "free" (by decide) i hi ?_
  rw [scratchRet_iff V.T V.top]
  rw [Runtime.inRange_iff V.frm_noWrap, V.base] at h
  have := V.T
  omega

/-- `free`'s GOT slot is apart from an object. -/
theorem Pre.got_obj {o : Blk} (ho : o ∈ objs) (hpos : 0 < o.2) : Apart (gotAddr "free") 8 o.1 o.2 :=
  apart_of_off (V.pre.2.2.2.2.1.1 "free" (by decide)).2.1 (V.obj o ho).2.1 (by decide) hpos
    fun i hi ↦ (V.obj o ho).2.2.2 "free" (by decide) i hi

/-- `free`'s GOT slot is apart from a block of `all`. -/
theorem Pre.got_blk {b : Blk} (hb : b ∈ all) (hpos : 0 < b.2) : Apart (gotAddr "free") 8 b.1 b.2 :=
  apart_of_off (V.pre.2.2.2.2.1.1 "free" (by decide)).2.1 (V.blk hb).2.2 (by decide) hpos
    fun i hi ↦ V.pre.2.2.2.2.1.2.1 b (V.live b hb) "free" (by decide) i hi

/-- An area of an object: data memory, not wrapping around, apart from the frame. -/
theorem Pre.area_obj (hk : Left σ all d m0 st.data.dmem) {o : Blk} (ho : o ∈ objs) {a : BitVec 64}
    {n : Nat} (ha : Within a n o.1 o.2) (hn : 0 < n) :
    (Mapped st.data.dmem a n ∧ NoWrap a n) ∧ Apart (stackBelow m0 (F.P + 8)) (F.P + 16) a n :=
  ⟨⟨fun _ hi ↦ hk.2 _ (fun h ↦ h.elim (V.obj_off ho (ha.inRange (V.obj o ho).2.1 hi)).1
      (V.obj_not_blocks hk.1 ho (ha.inRange (V.obj o ho).2.1 hi)))
      (V.obj_off ho (ha.inRange (V.obj o ho).2.1 hi)).2.2, ha.noWrap (V.obj o ho).2.1⟩,
    ha.apart' (V.frm_obj ho (by unfold Within at ha; omega))⟩

/-- An area of a block of `all`: data memory, not wrapping around, apart from the frame. -/
theorem Pre.area_blk (hk : Left σ all d m0 st.data.dmem) {b : Blk} (hb : b ∈ all) (hbd : b ∉ d) {a : BitVec 64}
    {n : Nat} (ha : Within a n b.1 b.2) (hn : 0 < n) :
    (Mapped st.data.dmem a n ∧ NoWrap a n) ∧ Apart (stackBelow m0 (F.P + 8)) (F.P + 16) a n :=
  ⟨⟨fun _ hi ↦ hk.2 _ (fun h ↦ h.elim (V.blk_own hb (ha.inRange (V.blk hb).2.2 hi))
      (V.blk_not_blocks hk.1 hb hbd (ha.inRange (V.blk hb).2.2 hi))) (V.blk_mapped hb (ha.inRange (V.blk hb).2.2 hi)), ha.noWrap (V.blk hb).2.2⟩,
    ha.apart' (V.frm_blk hb (by unfold Within at ha; omega))⟩

/-- `free`'s GOT slot: data memory, not wrapping around, apart from the frame. -/
theorem Pre.area_got (hk : Left σ all d m0 st.data.dmem) :
    (Mapped st.data.dmem (gotAddr "free") 8 ∧ NoWrap (gotAddr "free") 8) ∧
      Apart (stackBelow m0 (F.P + 8)) (F.P + 16) (gotAddr "free") 8 :=
  ⟨⟨fun j hj ↦ hk.2 _ (fun h ↦ h.elim ((V.pre.2.2.2.2.1.1 "free" (by decide)).2.2 j hj)
      fun ⟨b, hb, h⟩ ↦ V.pre.2.2.2.2.1.2.1 b (V.live b (hk.1.subset hb)) "free" (by decide) j hj h)
      ((V.pre.2.2.2.2.1.1 "free" (by decide)).1.1 j hj),
    (V.pre.2.2.2.2.1.1 "free" (by decide)).2.1⟩, apart_symm V.got_frm⟩

/-- An area of an object is apart from an area of a block of `all`. -/
theorem Pre.apart_ob {o b : Blk} (ho : o ∈ objs) (hb : b ∈ all) {a c : BitVec 64} {n k : Nat}
    (ha : Within a n o.1 o.2) (hc : Within c k b.1 b.2) (hn : 0 < n) (hk : 0 < k) : Apart a n c k :=
  hc.apart' (ha.apart (apart_symm (V.blk_obj hb (by unfold Within at hc; omega) ho
    (by unfold Within at ha; omega))))

/-- An area of an object is apart from `free`'s GOT slot. -/
theorem Pre.apart_og {o : Blk} (ho : o ∈ objs) {a : BitVec 64} {n : Nat} (ha : Within a n o.1 o.2)
    (hn : 0 < n) : Apart a n (gotAddr "free") 8 :=
  ha.apart (apart_symm (V.got_obj ho (by unfold Within at ha; omega)))

/-- An area of a block of `all` is apart from `free`'s GOT slot. -/
theorem Pre.apart_bg {b : Blk} (hb : b ∈ all) {a : BitVec 64} {n : Nat} (ha : Within a n b.1 b.2)
    (hn : 0 < n) : Apart a n (gotAddr "free") 8 :=
  ha.apart (apart_symm (V.got_blk hb (by unfold Within at ha; omega)))

omit V [Host] in
/-- An environment whose regions are data memory, do not wrap around and are apart. -/
theorem wf_of_list [Kraken.Labels] {m : MachineData} {rs : List Blk} {v : Nat → BitVec 64} {ret : BitVec 64}
    (hall : ∀ x ∈ rs, Mapped m.dmem x.1 x.2 ∧ NoWrap x.1 x.2)
    (hpw : rs.Pairwise fun e e' ↦ Apart e.1 e.2 e'.1 e'.2) : (Env.ofMachine m rs v ret).WF := by
  refine Env.wf_of ?_ hpw
  show AllOf _ rs
  clear hpw
  induction rs with
  | nil => trivial
  | cons x rs ih =>
    exact ⟨hall x List.mem_cons_self, ih fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)⟩

/-- **The prologue**: a state after the pushes, in the entry's environment, its writes the saved
registers and the locals, RSP `P` below the entry's. -/
theorem Pre.pushed {rest : List Blk} {v : Nat → BitVec 64} {ret : BitVec 64} {Sx : SState}
    {m : MachineData} (hwf : (Env.ofMachine m0 (frm F m0 :: rest) v ret).WF)
    (hmx : Match (Env.ofMachine m0 (frm F m0 :: rest) v ret) Sx m)
    (hfind : ∀ x ∈ F.saved, ∀ j < 8, findWrite 0 (x.2 + j) Sx.mem = some (.reg x.1, j))
    (hwr : ∀ w ∈ Sx.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ F.P + 8)
    (hrsp : Sx.reg .rsp = some (.ptr 0 8)) : Pushed F rt S σ m0 m := by
  have := V.T; have := V.top; have hF := V.base
  have hb0 : (Env.ofMachine m0 (frm F m0 :: rest) v ret).regions[0]? = some (frm F m0) := rfl
  have ersp : rspOf m = rspOf m0 - BitVec.ofNat 64 F.P := by
    show m.regs.get64 .rsp = _
    rw [hmx.regs .rsp _ hrsp]
    exact frm8
  have hso : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 F.P) F.P) := by
    intro a ha
    refine hmx.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ ha ?_
    obtain ⟨hr, h8, hP⟩ := hwr w hw'
    rw [hr, hb0] at hbs
    cases hbs
    rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)]
    rw [hF] at h1 h2
    omega
  have hkept : Kept m0.dmem m.dmem := hmx.kept hwf
  refine ⟨ersp, hkept, hso, fun x hx ↦ ?_, RtPre.of_push (j := F.P) (S := S + 8) (σ := σ)
    (show RtPre rt (S + 8 + F.P) σ m0 by rw [show S + 8 + F.P = S + F.P + 8 by omega]; exact V.pre)
    ersp hkept hso⟩
  exact hmx.bytesAt_write (o := x.2) (n := 8) hb0 (by have := V.ok.saved x hx; omega) (hfind x hx)

omit V [Host] in
/-- A word of the frame a block writes: the written value. -/
theorem loc_written [Kraken.Labels] {env : Env} {S' : SState} {m' : MachineData} (hm' : Match env S' m')
    (h0 : env.regions[0]? = some (frm F m0)) {off : Nat} (hle : off + 8 ≤ F.P + 16) {v : Sym}
    (hw : ∀ j < 8, findWrite 0 (off + j) S'.mem = some (v, j)) :
    wordOf m'.dmem (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 off) 8 = (v.eval env).toNat :=
  (LibcWitness.wordAt_of_byteOf (hm'.bytesAt_write h0 hle hw)).2

omit V [Host] in
/-- A word of the frame no write of a block covers keeps its value. -/
theorem loc_kept [Kraken.Labels] {env : Env} {S' : SState} {m' : MachineData} (hwf : env.WF)
    (hm' : Match env S' m') (h0 : env.regions[0]? = some (frm F m0))
    (hnw : NoWrap (stackBelow m0 (F.P + 8)) (F.P + 16)) {off : Nat} (hle : off + 8 ≤ F.P + 16)
    (hw : ∀ w ∈ S'.mem, w.r = 0 ∧ (w.off + w.n ≤ off ∨ off + 8 ≤ w.off)) :
    wordOf m'.dmem (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 off) 8 =
      wordOf env.mem0 (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 off) 8 := by
  unfold NoWrap at hnw
  refine wordOf_eq_of fun i hi ↦ hm'.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ ?_
  obtain ⟨hr, hc⟩ := hw w hw'
  rw [hr, h0] at hb
  cases hb
  rw [add_add_ofNat, toNat_add_of_lt (by omega)] at h1 h2
  omega

/-! ## The steps -/

omit V in
include P in
/-- The writes a run makes are none of `σ'`'s, and miss the GOT slots. -/
theorem Pre.loc_own (V : Pre F rt S σ objs all m0) {σ' : RtState}
    (hf : Frame rt σ σ' (Wr F S m0 mp) (InBlocks d) mp st.data) (hd : d <+: all) {a : BitVec 64}
    (ha : Loc F m0 a) : ¬ σ'.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := by
  have hsr := (V.wr_in P (.inr ha)).1
  refine ⟨fun ho ↦ ?_, fun l hl i hi e ↦ V.pre.2.2.2.2.2 l hl i hi (e ▸ hsr)⟩
  rcases hf.2.2.2.2.1 a ho with h | h | h
  · exact V.pre.2.2.2.1 a hsr h
  · have hm : (m0.dmem.get? a).isSome = true := by
      have := V.pre.1.2.2 ((a - (rspOf m0 - BitVec.ofNat 64 (S + F.P + 8))).toNat) (by
        rw [scratchRet_iff V.T V.top] at hsr
        rw [BitVec.toNat_sub, V.stk]; have := a.isLt; omega)
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact not_isNone_of_isSome (P.kept a hm) h
  · exact V.blocks_off hd h hsr

omit V in
/-- **A block without writes ending in a branch**: `Tail` after it, memory unchanged. -/
theorem Tail.test (hdk : DfKept) (B : Tail F rt S σ all m0 mp d st) {env : Env}
    {S0 S' : SState} {bt : List Directive} {kt : Nat} {c : SBool} {l : Label} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt S0 = some (S', .cond c l)) (hwf : env.WF)
    (hm : Match env S0 st.data) (hd : st.data.dmem = env.mem0) (hmem : S'.mem = [])
    (hrsp : S'.reg .rsp = S0.reg .rsp ∧ (S0.reg .rsp).isSome = true) (hpc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Tail F rt S σ all m0 mp d st' → Match env S' st'.data → st'.data.dmem = st.data.dmem →
      st'.pc = (if c.eval env then Kraken.label! l else Host.addrOf (kt + bt.length)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  test_block hdk hk hx hwf hm hd hmem hpc fun st' hm' hd' hpc' hdf' ↦
    cont st' (B.keep (reg_kept hm hm' hrsp.1 hrsp.2) hd' hdf') hm' hd' hpc'

omit V in
/-- **A block without writes ending in a jump**: `Tail` after it, memory unchanged. -/
theorem Tail.jump (hdk : DfKept) (B : Tail F rt S σ all m0 mp d st) {env : Env}
    {S0 S' : SState} {bt : List Directive} {kt : Nat} {l : Label} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt S0 = some (S', .jump l)) (hwf : env.WF)
    (hm : Match env S0 st.data) (hd : st.data.dmem = env.mem0) (hmem : S'.mem = [])
    (hrsp : S'.reg .rsp = S0.reg .rsp ∧ (S0.reg .rsp).isSome = true) (hpc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Tail F rt S σ all m0 mp d st' → Match env S' st'.data → st'.data.dmem = st.data.dmem →
      st'.pc = Kraken.label! l → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  jump_block hdk hk hx hwf hm hd hmem hpc fun st' hm' hd' hpc' hdf' ↦
    cont st' (B.keep (reg_kept hm hm' hrsp.1 hrsp.2) hd' hdf') hm' hd' hpc'

include P in
/-- **A block whose writes are in the locals**, not a call: `Tail` after it, memory unchanged outside
the locals. -/
theorem Tail.write (hdk : DfKept) (B : Tail F rt S σ all m0 mp d st) {env : Env}
    {S0 S' : SState} {bt : List Directive} {kt : Nat} {x : Exit} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt S0 = some (S', x)) (hnc : ∀ l, x ≠ .call l)
    (hwf : env.WF) (hm : Match env S0 st.data) (hd : st.data.dmem = env.mem0)
    (h0 : env.regions[0]? = some (frm F m0))
    (hw : ∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 8 + F.L)
    (hrsp : S'.reg .rsp = S0.reg .rsp ∧ (S0.reg .rsp).isSome = true) (hpc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Tail F rt S σ all m0 mp d st' → Match env S' st'.data →
      (∀ a, ¬ Loc F m0 a → st'.data.dmem.get? a = st.data.dmem.get? a) →
      PcOk env x (Host.addrOf (kt + bt.length)) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine df_then hdk (exec_at (R := fun st' ↦ Match env S' st'.data ∧
      PcOk env x (Host.addrOf (kt + bt.length)) st') hk hx hwf (fun l h ↦ absurd h (hnc l)) hpc hm
    fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st' ⟨hm', hpc'⟩ hdf' ↦ ?_
  have hb0 : env.base 0 = stackBelow m0 (F.P + 8) := Env.base_eq h0
  have := V.T; have := V.top; have hF := V.base
  have hL := V.ok.loc
  have hso : SameOutside st.data.dmem st'.data.dmem (Loc F m0) := fun a ha ↦ by
    rw [hd]
    refine hm'.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ ha ?_
    obtain ⟨hr, h8, hL'⟩ := hw w hw'
    rw [hr, h0] at hbs
    cases hbs
    unfold Loc
    rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)]
    rw [hF] at h1 h2
    omega
  have hk' : Kept st.data.dmem st'.data.dmem := hd ▸ hm'.kept hwf
  obtain ⟨σ', hf, hl⟩ := B.frame
  have hf' : Frame rt σ' σ' (Loc F m0) (fun _ ↦ False) st.data st'.data := by
    refine ⟨fun p _ ↦ hk' p, rt.inv_frame σ' _ _ hf.2.1 fun p hp ↦ hso p fun h ↦ (Pre.loc_own P V hf B.pfx h).1 hp,
      LiveApart.of_kept hf.2.2.1 hk', fun p hp ↦ hso p fun h ↦ hp (.inr (.inl h)), fun p hp ↦ .inl hp,
      GotSlots.of_sameOutside hf.2.2.2.2.2.1 hso fun l hl i hi h ↦ (Pre.loc_own P V hf B.pfx h).2 l hl i hi rfl, rfl, rfl⟩
  refine cont st' ⟨(reg_kept hm hm' hrsp.1 hrsp.2).trans B.rsp, hdf'.trans B.df, ⟨σ',
    (hf.trans hf').mono (fun q hq ↦ hq.elim id .inr) (fun q hq ↦ hq.elim id False.elim), hl⟩, B.pfx,
    B.hole.trans (HoleKept.of_sameOutside hso fun a ha ↦ (B.kept P).2 a (fun h ↦ h.elim (V.pre.2.2.2.1 _ (V.wr_in P (.inr ha)).1)
      fun h ↦ V.blocks_off B.pfx h (V.wr_in P (.inr ha)).1)
      (V.stk_mapped (V.wr_in P (.inr ha)).1))⟩
    hm' (fun a ha ↦ (hso a ha)) hpc'

omit V [Host] in
/-- The calls' stack with less budget. -/
theorem scratch_mono {m : MachineData} {T T' : Nat} (hT : T ≤ T') (hr : T' ≤ (rspOf m).toNat) {a : BitVec 64}
    (h : scratch m T a) : scratch m T' a := by
  rw [scratch_iff (by omega)] at h
  rw [scratch_iff hr]
  omega

include P in
/-- **A block that calls `free` on the next block `b`**, its only write the return address in the
frame's first 8 bytes: `Tail` after it, `b` given back, the callee-saved registers and the memory
outside the call's stack and `b` kept. -/
theorem Tail.call (hdk : DfKept) {Sf : Nat} (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf)
    (B : Tail F rt S σ all m0 mp d st)
    {env : Env} {S0 S' : SState} {bc : List Directive} {kc : Nat} {b : Blk} {dv : Sym}
    {R : MachineState → Prop}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc S0 = some (S', .call "free")) (hwf : env.WF)
    (hret : env.ret = (Host.addrOf (kc + bc.length)).toBitVec) (hm : Match env S0 st.data)
    (hd : st.data.dmem = env.mem0) (h0 : env.regions[0]? = some (frm F m0))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hkeep : keeps S0 S' = true) (hrdi : S'.reg .rdi = some dv) (hdv : dv.eval env = b.1)
    (hpc : st.pc = Host.addrOf kc) {r : List Blk} (hp : d ++ b :: r <+: all)
    (cont : ∀ st3, Tail F rt S σ all m0 mp (d ++ [b]) st3 →
      st3.pc = Host.addrOf (kc + bc.length) →
      (∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ a, Loc F m0 a → st3.data.dmem.get? a = st.data.dmem.get? a) →
      Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st := by
  have hb : b ∈ all := hp.subset (List.mem_append_right _ List.mem_cons_self)
  have hl : b ∈ eraseAll d σ.live := mem_eraseAll (V.live b hb) (not_mem_of_prefix hp V.nodup)
  have hp' : d ++ [b] <+: all := (List.prefix_append (d ++ [b]) r).trans (by simpa using hp)
  obtain ⟨σ', hf, hlv⟩ := B.frame
  have := V.T; have := V.top; have hF := V.base
  have hrs : rspOf st.data = rspOf mp := B.rsp.trans P.rsp.symm
  have hpre : RtPre rt (Sf + 8) σ' st.data := RtPre.of_frame P.pre hf hrs (by omega)
    fun a h hs ↦ V.blocks_off B.pfx h (by
      rw [scratchRet_iff (by rw [P.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega)
        (by rw [P.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega), P.rsp, KeccakGkr.toNat_sub_of_le (by omega)] at hs
      rw [scratchRet_iff V.T V.top]
      omega)
  have hb0 : env.base 0 = stackBelow m0 (F.P + 8) := Env.base_eq h0
  have hst : (rspOf st.data - 8#64).toNat = (rspOf m0).toNat - (F.P + 8) := by
    rw [B.rsp, KeccakGkr.toNat_sub_of_le (S := 8) (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega), KeccakGkr.toNat_sub_of_le (by omega)]
    omega
  have hrmp : (rspOf mp).toNat = (rspOf m0).toNat - F.P := by rw [P.rsp]; exact KeccakGkr.toNat_sub_of_le (by omega)
  refine block_call_free_hole (n := b.2) hdk hfree hk hx hwf hret hm hd hrsp ?_ ?_ hkeep hrdi hdv hpc hpre
    B.df (by rw [hlv]; exact hl)
    (fun i hi h ↦ (V.blocks b hb i hi).1 (by
      rw [scratchRet_iff (by rw [B.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega)
        (by rw [B.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega), B.rsp, KeccakGkr.toNat_sub_of_le (by omega)] at h
      rw [scratchRet_iff V.T V.top]
      omega))
    fun st3 σ'' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 hk3 ↦ cont st3
      ⟨hrsp3.trans B.rsp, hdf3, ⟨σ'', (hf.trans hf3).mono
        (fun q hq ↦ hq.elim id fun h ↦ .inl (by
          rw [scratch_congr hrs] at h
          exact scratch_mono (by omega) (by rw [hrmp]; omega) h))
        (fun q hq ↦ InBlocks.concat hq), by rw [hl3, hlv, eraseAll_concat]⟩, hp', B.hole.trans hk3⟩ hpc3 hsv3
      fun a ha ↦ ?_
  · show env.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, frm0, B.rsp]
  · rintro a ⟨w, hw, b', sz, hbs, h1, h2⟩
    rw [hmem, List.mem_singleton] at hw
    subst hw
    rw [h0] at hbs
    cases hbs
    simp only at h1 h2
    rw [inRange_num hst (by omega)]
    rw [hF] at h1 h2
    omega
  · -- The locals: none of `σ'`'s, above the call's stack, in no block.
    have hw := V.wr_in P (.inr ha)
    have hloc : (rspOf m0).toNat - F.P ≤ a.toNat := by
      unfold Loc at ha
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by have := V.ok.loc; omega)] at ha
      omega
    refine hf3.get_eq (Pre.loc_own P V hf B.pfx ha).1 (fun h ↦ ?_) (fun h ↦ ?_) ((B.kept P).2 a (fun h ↦ h.elim (V.pre.2.2.2.1 _ (V.wr_in P (.inr ha)).1)
      fun h ↦ V.blocks_off B.pfx h (V.wr_in P (.inr ha)).1) ?_)
    · rw [scratch_iff (by rw [B.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega), B.rsp,
        KeccakGkr.toNat_sub_of_le (by omega)] at h
      omega
    · exact V.blk_off hb h hw.1
    · have := V.pre.1.2.2 ((a - (rspOf m0 - BitVec.ofNat 64 (S + F.P + 8))).toNat) (by
        have := hw.1
        rw [scratchRet_iff V.T V.top] at this
        rw [BitVec.toNat_sub, V.stk]; have := a.isLt; omega)
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

include P in
/-- **A block that calls a drop whose contract gives back the next blocks `dsC`**, its only write
the return address in the frame's first 8 bytes: the callee's precondition from the caller's, its
objects inside the caller's or inside a block of `all` given back after `dsC` (an element of a
buffer); `Tail` after it, `dsC` given back, the callee-saved registers and the locals kept. -/
theorem Tail.callDropIn (hdk : DfKept) {Fc : Fr} {Sc : Nat} (hSc : Sc + Fc.P + 8 ≤ S) (hokC : Fc.Ok)
    {objsC dsC : List Blk} {l : Label} {X : MachineData → Prop}
    (hcallee : ∀ σc, Spec (Kraken.label! l) (fun m ↦ Pre Fc rt Sc σc objsC dsC m ∧ X m)
      (fun m m' ↦ Post Fc rt Sc σc dsC m m' ∧ HoleKept m m'))
    (B : Tail F rt S σ all m0 mp d st)
    (hobjs : ∀ o ∈ objsC, NoWrap o.1 o.2 ∧ GotApart o.1 o.2 ∧
      ∀ i < o.2, (∃ o' ∈ objs, InRange o'.1 o'.2 (o.1 + BitVec.ofNat 64 i)) ∨
        ∃ b ∈ all, b ∉ d ++ dsC ∧ InRange b.1 b.2 (o.1 + BitVec.ofNat 64 i))
    (hpw : objsC.Pairwise fun o o' ↦ Apart o.1 o.2 o'.1 o'.2)
    {env : Env} {S0 S' : SState} {bc : List Directive} {kc : Nat} {R : MachineState → Prop}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc S0 = some (S', .call l)) (hwf : env.WF)
    (hret : env.ret = (Host.addrOf (kc + bc.length)).toBitVec) (hm : Match env S0 st.data)
    (hd : st.data.dmem = env.mem0) (h0 : env.regions[0]? = some (frm F m0))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hkeep : keeps S0 S' = true) (hpc : st.pc = Host.addrOf kc) {r : List Blk}
    (hp : d ++ dsC ++ r <+: all)
    (hX : ∀ m, Match env S' m → SameOutside st.data.dmem m.dmem (InRange (rspOf st.data - 8#64) 8) → X m)
    (cont : ∀ st3, Tail F rt S σ all m0 mp (d ++ dsC) st3 →
      st3.pc = Host.addrOf (kc + bc.length) →
      (∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ a, Loc F m0 a → st3.data.dmem.get? a = st.data.dmem.get? a) →
      Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st := by
  have hp' : d ++ dsC <+: all := (List.prefix_append _ r).trans hp
  have hnd : (d ++ dsC).Nodup := V.nodup.sublist hp'.sublist
  obtain ⟨σ', hf, hlv⟩ := B.frame
  have := V.T; have := V.top; have hF := V.base
  have hrs : rspOf st.data = rspOf mp := B.rsp.trans P.rsp.symm
  have hrmp : (rspOf mp).toNat = (rspOf m0).toNat - F.P := by
    rw [P.rsp]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have hrst : (rspOf st.data).toNat = (rspOf m0).toNat - F.P := by rw [hrs, hrmp]
  have hpre : RtPre rt (S + 8) σ' st.data := RtPre.of_frame P.pre hf hrs le_rfl
    fun a h hs ↦ V.blocks_off B.pfx h (by
      rw [scratchRet_iff (by omega) (by omega), hrmp] at hs
      rw [scratchRet_iff V.T V.top]
      omega)
  have hb0 : env.base 0 = stackBelow m0 (F.P + 8) := Env.base_eq h0
  have hst : (rspOf st.data - 8#64).toNat = (rspOf m0).toNat - (F.P + 8) := by
    rw [KeccakGkr.toNat_sub_of_le (S := 8) (by omega), hrst]
    omega
  refine df_then hdk (exec_at (R := fun st' ↦ Match env S' st'.data ∧
      PcOk env (.call l) (Host.addrOf (kc + bc.length)) st') hk hx hwf (fun _ _ ↦ hret) hpc
    hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have hsv := hm.saved hm2 hwf hd hkeep
  have hrsp2 : rspOf st2.data = rspOf st.data - 8#64 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, frm0, B.rsp]
  have hso : SameOutside st.data.dmem st2.data.dmem (InRange (rspOf st.data - 8#64) 8) := by
    intro q hq
    rw [hd]
    refine hm2.get?_mem0 hwf fun ⟨w, hw, b', sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem, List.mem_singleton] at hw
    subst hw
    rw [h0] at hbs
    cases hbs
    simp only at h1 h2
    rw [inRange_num hst (by omega)]
    rw [hF] at h1 h2
    omega
  have hpre2 : RtPre rt S σ' st2.data := RtPre.of_push (j := 8) hpre hrsp2 hsv.2 hso
  have hh2 : HoleKept st.data st2.data := HoleKept.of_sameOutside hso fun q hq ↦
    KeccakGkr.stackOk_mapped hpre.1 (by
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratchRet_iff (by omega) (by omega)]
      omega)
  have hf1 : Frame rt σ' σ' (InRange (rspOf st.data - 8#64) 8) (fun _ ↦ False) st.data st2.data :=
    Frame.of_writes hpre hsv.2 hso fun q hq ↦ by
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratchRet_iff (by omega) (by omega)]
      omega
  have hr2 : (rspOf st2.data).toNat = (rspOf m0).toNat - F.P - 8 := by
    rw [hrsp2, KeccakGkr.toNat_sub_of_le (S := 8) (by omega), hrst]
  -- The callee's stack is in the caller's.
  have hin : ∀ a, scratchRet st2.data (Sc + Fc.P + 8) a → scratchRet m0 (S + F.P + 8) a := fun a h ↦ by
    rw [scratchRet_iff (by omega) (by omega), hr2] at h
    rw [scratchRet_iff V.T V.top]
    omega
  -- The callee's objects.
  have hown : ∀ a, ((∃ o' ∈ objs, InRange o'.1 o'.2 a) ∨ ∃ b ∈ all, b ∉ d ++ dsC ∧ InRange b.1 b.2 a) →
      ¬ σ'.own a ∧ ¬ scratchRet m0 (S + F.P + 8) a ∧ (st.data.dmem.get? a).isSome = true := by
    rintro a (⟨o', ho', ha⟩ | ⟨b, hb, hbn, ha⟩)
    · obtain ⟨h1, h2, h3⟩ := V.obj_off ho' ha
      refine ⟨fun ho ↦ ?_, h2, (B.kept P).2 a (fun h ↦ h.elim h1 (V.obj_not_blocks B.pfx ho' ha)) h3⟩
      rcases hf.2.2.2.2.1 a ho with h | h | h
      · exact h1 h
      · exact not_isNone_of_isSome (P.kept a h3) h
      · exact V.obj_not_blocks B.pfx ho' ha h
    · have hbd : b ∉ d := fun h ↦ hbn (List.mem_append_left _ h)
      refine ⟨fun ho ↦ ?_, V.blk_off hb ha, (B.kept P).2 a (fun h ↦ h.elim (V.blk_own hb ha)
        (V.blk_not_blocks B.pfx hb hbd ha)) (V.blk_mapped hb ha)⟩
      rcases hf.2.2.2.2.1 a ho with h | h | h
      · exact V.blk_own hb ha h
      · exact not_isNone_of_isSome (P.kept a (V.blk_mapped hb ha)) h
      · exact V.blk_not_blocks B.pfx hb hbd ha h
  have hlive : ∀ b ∈ dsC, b ∈ σ'.live := fun b hb ↦ by
    rw [hlv]
    exact mem_eraseAll (V.live b (hp'.subset (List.mem_append_right _ hb)))
      (notin_of_pfx hp' V.nodup hb)
  have VC : Pre Fc rt Sc σ' objsC dsC st2.data := by
    refine ⟨hokC, KeccakGkr.RtPre.mono hpre2 hSc, hdf2.trans B.df, fun o ho ↦ ?_, hpw, hlive,
      List.Nodup.sublist (List.sublist_append_right _ _) hnd, fun b hb i hi ↦ ⟨?_, fun o ho h ↦ ?_⟩⟩
    · obtain ⟨hnw, hga, hsub⟩ := hobjs o ho
      refine ⟨fun i hi ↦ hsv.2 _ (hown _ (hsub i hi)).2.2, hnw, fun i hi ↦ ⟨(hown _ (hsub i hi)).1,
        fun h ↦ (hown _ (hsub i hi)).2.1 (hin _ h)⟩, hga⟩
    · exact fun h ↦ (V.blocks b (hp'.subset (List.mem_append_right _ hb)) i hi).1 (hin _ h)
    · obtain ⟨e, hj⟩ := inRange_eq_add h
      rcases (hobjs o ho).2.2 _ hj with ⟨o', ho', hin'⟩ | ⟨b', hb', hb'n, hin'⟩
      · rw [← e] at hin'
        exact (V.blocks b (hp'.subset (List.mem_append_right _ hb)) i hi).2 o' ho' hin'
      · rw [← e] at hin'
        have hself : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := by
          unfold InRange
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
        exact V.blk_not_blocks hp' hb' hb'n hin' ⟨b, List.mem_append_right _ hb, hself⟩
  refine Eventually.bind (Spec.apply (hcallee σ') hpc2.1 ⟨VC, hX _ hm2 hso⟩)
    fun st3 ⟨hpc3, hrsp3, ⟨σ'', hpost, hl3, hdf3⟩, hk3⟩ ↦ ?_
  have hf3 := Frame.of_postRel hpost fun _ h ↦ h
  have hrsp3' : rspOf st3.data = rspOf st.data := by
    rw [hrsp3, hrsp2]; exact BitVec.sub_add_cancel _ _
  refine cont st3 ⟨hrsp3'.trans B.rsp, hdf3, ⟨σ'', ((hf.trans hf1).trans hf3).mono
      (fun q hq ↦ ?_) (fun q hq ↦ ?_), by rw [hl3, hlv, eraseAll_append]⟩, hp', B.hole.trans (hh2.trans hk3)⟩
    (by rw [hpc3, hpc2.2]) (fun r hr ↦ (hpost.regs r hr).trans (hsv.1 r hr)) fun a ha ↦ ?_
  · rcases hq with (hq | hq) | hq
    · exact hq
    · left
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratch_iff (by omega), hrmp]
      omega
    · left
      rw [scratch_iff (by omega), hr2] at hq
      rw [scratch_iff (by omega), hrmp]
      omega
  · rcases hq with (⟨b, hb, h⟩ | h) | ⟨b, hb, h⟩
    · exact ⟨b, List.mem_append_left _ hb, h⟩
    · exact h.elim
    · exact ⟨b, List.mem_append_right _ hb, h⟩
  · -- The locals: above both calls' stacks, none of `σ'`'s, in none of `dsC`.
    have hw := V.wr_in P (.inr ha)
    have hloc : (rspOf m0).toNat - F.P ≤ a.toNat := by
      unfold Loc at ha
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by have := V.ok.loc; omega)] at ha
      omega
    have hma : (st.data.dmem.get? a).isSome = true := (B.kept P).2 a (fun h ↦ h.elim (V.pre.2.2.2.1 _ (V.wr_in P (.inr ha)).1)
      fun h ↦ V.blocks_off B.pfx h (V.wr_in P (.inr ha)).1) (by
      have := V.pre.1.2.2 ((a - (rspOf m0 - BitVec.ofNat 64 (S + F.P + 8))).toNat) (by
        have := hw.1
        rw [scratchRet_iff V.T V.top] at this
        rw [BitVec.toNat_sub, V.stk]; have := a.isLt; omega)
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this)
    have hloc' := (Pre.loc_own P V hf B.pfx ha).1
    refine ((hf1.trans hf3).get_eq hloc' (fun h ↦ ?_) (fun h ↦ ?_) hma)
    · rcases h with h | h
      · rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at h
        omega
      · rw [scratch_iff (by omega), hr2] at h
        omega
    · rcases h with h | ⟨b, hb, h⟩
      · exact h
      · exact V.blk_off (hp'.subset (List.mem_append_right _ hb)) h hw.1

include P in
/-- **A block that calls a drop whose contract gives back the next blocks `dsC`**, its objects
inside the caller's: `Tail.callDropIn`. -/
theorem Tail.callDrop (hdk : DfKept) {Fc : Fr} {Sc : Nat} (hSc : Sc + Fc.P + 8 ≤ S) (hokC : Fc.Ok)
    {objsC dsC : List Blk} {l : Label} {X : MachineData → Prop}
    (hcallee : ∀ σc, Spec (Kraken.label! l) (fun m ↦ Pre Fc rt Sc σc objsC dsC m ∧ X m)
      (fun m m' ↦ Post Fc rt Sc σc dsC m m' ∧ HoleKept m m'))
    (hobjs : ∀ o ∈ objsC, NoWrap o.1 o.2 ∧ GotApart o.1 o.2 ∧
      ∀ i < o.2, ∃ o' ∈ objs, InRange o'.1 o'.2 (o.1 + BitVec.ofNat 64 i))
    (hpw : objsC.Pairwise fun o o' ↦ Apart o.1 o.2 o'.1 o'.2)
    (B : Tail F rt S σ all m0 mp d st)
    {env : Env} {S0 S' : SState} {bc : List Directive} {kc : Nat} {R : MachineState → Prop}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc S0 = some (S', .call l)) (hwf : env.WF)
    (hret : env.ret = (Host.addrOf (kc + bc.length)).toBitVec) (hm : Match env S0 st.data)
    (hd : st.data.dmem = env.mem0) (h0 : env.regions[0]? = some (frm F m0))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hkeep : keeps S0 S' = true) (hpc : st.pc = Host.addrOf kc) {r : List Blk}
    (hp : d ++ dsC ++ r <+: all)
    (hX : ∀ m, Match env S' m → SameOutside st.data.dmem m.dmem (InRange (rspOf st.data - 8#64) 8) → X m)
    (cont : ∀ st3, Tail F rt S σ all m0 mp (d ++ dsC) st3 →
      st3.pc = Host.addrOf (kc + bc.length) →
      (∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ a, Loc F m0 a → st3.data.dmem.get? a = st.data.dmem.get? a) →
      Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st :=
  B.callDropIn V P hdk hSc hokC hcallee (fun o ho ↦ ⟨(hobjs o ho).1, (hobjs o ho).2.1,
    fun i hi ↦ .inl ((hobjs o ho).2.2 i hi)⟩) hpw hk hx hwf hret hm hd h0 hmem hrsp hkeep hpc hp hX cont

include P in
/-- The run's effect from the entry. -/
theorem Tail.frame0 (B : Tail F rt S σ all m0 mp d st) :
    ∃ σ', Frame rt σ σ' (scratch m0 (S + F.P + 8)) (InBlocks d) m0 st.data ∧
      σ'.live = eraseAll d σ.live := by
  obtain ⟨σ', hf, hl⟩ := B.frame
  have := V.T
  refine ⟨σ', ((Frame.of_writes V.pre P.kept P.same fun _ h ↦ V.push_in h).trans hf).mono
    (fun q hq ↦ ?_) (fun _ h ↦ h.elim False.elim id), hl⟩
  rw [scratch_iff V.T]
  rcases hq with hq | hq
  · rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by have := V.top; omega)] at hq
    omega
  · have := (V.wr_in P hq).2
    have := V.ok.loc
    omega

include P in
/-- The return address and the saved registers in the frame, at the end. -/
theorem Tail.frame_words (B : Tail F rt S σ all m0 mp d st) :
    (∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) ∧
    ∀ x ∈ F.saved, KeccakF.WordAt st.data.dmem (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 x.2)
      (m0.regs.get64 x.1) := by
  have := V.T; have := V.top; have hF := V.base
  have hL := V.ok.loc
  refine ⟨fun j hj ↦ ?_, fun x hx ↦ ?_⟩
  · have ha : (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j :=
      toNat_add_of_lt (by omega)
    rw [B.frame_eq V P (by omega) (by omega)]
    exact P.same _ fun h ↦ by
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega), ha] at h; omega
  · refine BytesAt.of_same (P.words x hx) fun j hj ↦ ?_
    simp only [List.length_map, List.length_range] at hj
    have hx2 := V.ok.saved x hx
    rw [add_add_ofNat]
    exact B.frame_eq V P (by rw [toNat_add_of_lt (by omega), hF]; omega)
      (by rw [toNat_add_of_lt (by omega), hF]; omega)

include P in
/-- The callee-saved registers of a state that loads each pushed register from its frame slot, in
the environment of an earlier state `stx` with the run's memory. -/
theorem Tail.saved_of_mem (B : Tail F rt S σ all m0 mp d st) {stx : MachineState}
    (hd : stx.data.dmem = st.data.dmem) {rest : List Blk} {Sx : SState} {m : MachineData}
    (hmx : Match (frameEnv m0 stx.data (F.P + 8) rest) Sx m)
    (hx : ∀ x ∈ F.saved, Sx.reg x.1 = some (.load 0 x.2 8)) (hcov : Cover F m0 stx Sx) :
    ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r := by
  intro r hr
  rcases hcov r hr with ⟨o, ho⟩ | ⟨hk, hs⟩
  · rw [hmx.regs _ _ (hx _ ho)]
    exact KeccakF.load_of_wordAt (env := frameEnv m0 stx.data (F.P + 8) rest) (by
      show KeccakF.WordAt stx.data.dmem _ _
      rw [hd]
      exact (B.frame_words V P).2 _ ho)
  · rw [hmx.regs _ _ hs]
    exact hk

include P in
/-- The callee-saved registers of a state that loads each pushed register from its frame slot. -/
theorem Tail.saved_of (B : Tail F rt S σ all m0 mp d st) {rest : List Blk} {Sx : SState} {m : MachineData}
    (hmx : Match (frameEnv m0 st.data (F.P + 8) rest) Sx m)
    (hx : ∀ x ∈ F.saved, Sx.reg x.1 = some (.load 0 x.2 8)) (hcov : Cover F m0 st Sx) :
    ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r :=
  B.saved_of_mem V P rfl hmx hx hcov

include P in
/-- **The epilogue's return**, the blocks all given back: `Done`. -/
theorem ret_done (hdk : DfKept) (B : Tail F rt S σ all m0 mp all st) {rest : List Blk}
    {S0 SR : SState} {bR : List Directive} {kR : Nat}
    (hk : bR.IsInfixAt Host.prog kR)
    (hx : exec bR S0 = some (SR, .ret (.load 0 (F.P + 8) 8)))
    (hwf : (frameEnv m0 st.data (F.P + 8) rest).WF) (hm : Match (frameEnv m0 st.data (F.P + 8) rest) S0 st.data)
    (hmem : SR.mem = []) (hrsp : SR.reg .rsp = some (.ptr 0 ((F.P + 8 + 8 : Nat) : Int)))
    (hsv : ∀ x ∈ F.saved, SR.reg x.1 = some (.load 0 x.2 8)) (hcov : Cover F m0 st SR)
    (hpc : st.pc = Host.addrOf kR) :
    Eventually (step1 Host.exe) (Done F rt S σ all m0) st := by
  have := V.T; have := V.top
  obtain ⟨hret, -⟩ := B.frame_words V P
  obtain ⟨σ', hf0, hl0⟩ := B.frame0 V P
  have hst : StackOk m0 (F.P + 8) := StackOk.mono V.pre.1 (by omega)
  refine df_then hdk (exec_at (R := fun st' ↦ Match (frameEnv m0 st.data (F.P + 8) rest) SR st'.data ∧
      PcOk (frameEnv m0 st.data (F.P + 8) rest) (.ret (.load 0 (F.P + 8) 8)) (Host.addrOf (kR + bR.length)) st')
    hk hx hwf (fun _ h ↦ by cases h) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ .done _ ?_
  have hd2 : st2.data.dmem = st.data.dmem := hm2.dmem_eq hwf hmem
  refine ⟨?_, ?_, ⟨σ', RtPostFree.of_frame (B.saved_of V P hm2 hsv hcov) (hf0.congr hd2) (fun _ h ↦ h), hl0,
    hdf2.trans B.df⟩, (P.hole0 V).trans (B.hole.trans fun p _ hn ↦ by rw [hd2]; exact hn)⟩
  · simp only [PcOk] at hpc2
    rw [hpc2]
    exact load_ret (F := F.P + 8) (rest := rest) hst hret
  · show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp]
    exact frame_rsp (rest := rest) (F.P + 8) 8

include P in
/-- **The epilogue's tail call of `free` on the last block `b`**, its block run in the environment of
an earlier state `stx` with the run's memory: `Done`. -/
theorem free_done_mem (hdk : DfKept) {Sf : Nat} (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf)
    {b : Blk} (hall : d ++ [b] = all) (B : Tail F rt S σ all m0 mp d st) {stx : MachineState}
    (hdx : stx.data.dmem = st.data.dmem) {rest : List Blk}
    {S0 SC : SState} {bC : List Directive} {kC : Nat} {e : Sym}
    (hk : bC.IsInfixAt Host.prog kC) (hx : exec bC S0 = some (SC, .jump "free"))
    (hwf : (frameEnv m0 stx.data (F.P + 8) rest).WF) (hm : Match (frameEnv m0 stx.data (F.P + 8) rest) S0 st.data)
    (hmem : SC.mem = []) (hrsp : SC.reg .rsp = some (.ptr 0 ((F.P + 8 + 0 : Nat) : Int)))
    (hsv : ∀ x ∈ F.saved, SC.reg x.1 = some (.load 0 x.2 8)) (hcov : Cover F m0 stx SC)
    (hrdi : SC.reg .rdi = some e)
    (he : e.eval (frameEnv m0 stx.data (F.P + 8) rest) = b.1) (hpc : st.pc = Host.addrOf kC) :
    Eventually (step1 Host.exe) (Done F rt S σ all m0) st := by
  have := V.T; have := V.top
  have hpfx : d <+: all := B.pfx
  have hb : b ∈ all := by rw [← hall]; exact List.mem_append_right _ List.mem_cons_self
  have hbd : b ∉ d := by
    have := V.nodup
    rw [← hall, List.nodup_append] at this
    exact fun h ↦ this.2.2 b h b List.mem_cons_self rfl
  obtain ⟨hret, -⟩ := B.frame_words V P
  obtain ⟨σ', hf0, hl0⟩ := B.frame0 V P
  refine df_then hdk (exec_at (R := fun st' ↦ Match (frameEnv m0 stx.data (F.P + 8) rest) SC st'.data ∧
      PcOk (frameEnv m0 stx.data (F.P + 8) rest) (.jump "free") (Host.addrOf (kC + bC.length)) st')
    hk hx hwf (fun _ h ↦ by cases h) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq hwf hmem).trans hdx
  have ersp : rspOf st2.data = rspOf m0 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp]
    exact (frame_rsp (rest := rest) (F.P + 8) 0).trans (BitVec.add_zero _)
  have erdi : reg st2.data .rdi = b.1 := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ hrdi, he]
  have hf2 := hf0.congr hd2
  have hpre : RtPre rt Sf σ' st2.data :=
    RtPre.of_frame V.pre hf2 ersp (by omega) fun a h ↦ V.blocks_off hpfx h
  simp only [PcOk] at hpc2
  refine free_call_off (n := b.2) hfree hpc2 hpre (hdf2.trans B.df)
    (by rw [erdi, hl0]; exact mem_eraseAll (V.live b hb) hbd)
    (fun i hi h ↦ (V.blocks b hb i hi).1 (by
      rw [erdi, scratchRet_iff (by rw [ersp]; omega) (by rw [ersp]; omega), ersp] at h
      rw [scratchRet_iff V.T V.top]
      omega))
    fun st3 σ'' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 hk3 ↦ .done _ ⟨?_, ?_, ⟨σ'', RtPostFree.of_frame
      (fun r hr ↦ (hsv3 r hr).trans (B.saved_of_mem V P hdx hm2 hsv hcov r hr))
      ((hf2.trans hf3).mono (fun q hq ↦ ?_) fun q hq ↦ ?_) (fun _ h ↦ h), ?_, hdf3⟩,
      (P.hole0 V).trans ((B.hole.trans fun p _ hn ↦ by rw [hd2]; exact hn).trans hk3)⟩
  · rw [hpc3]
    exact retOf_congr ersp fun j hj ↦ by rw [hd2]; exact hret j hj
  · rw [hrsp3, ersp]
  · rcases hq with hq | hq
    · exact hq
    · rw [scratch_iff (by rw [ersp]; omega), ersp] at hq
      rw [scratch_iff (by omega)]
      omega
  · rw [← hall]
    rcases hq with ⟨c, hc, h⟩ | hq
    · exact ⟨c, List.mem_append_left _ hc, h⟩
    · rw [erdi] at hq
      exact ⟨b, List.mem_append_right _ List.mem_cons_self, hq⟩
  · rw [hl3, erdi, hl0, ← hall, eraseAll_concat]

include P in
/-- **The epilogue's tail call of `free` on the last block `b`**: `Done`. -/
theorem free_done (hdk : DfKept) {Sf : Nat} (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf)
    {b : Blk} (hall : d ++ [b] = all) (B : Tail F rt S σ all m0 mp d st) {rest : List Blk}
    {S0 SC : SState} {bC : List Directive} {kC : Nat} {e : Sym}
    (hk : bC.IsInfixAt Host.prog kC) (hx : exec bC S0 = some (SC, .jump "free"))
    (hwf : (frameEnv m0 st.data (F.P + 8) rest).WF) (hm : Match (frameEnv m0 st.data (F.P + 8) rest) S0 st.data)
    (hmem : SC.mem = []) (hrsp : SC.reg .rsp = some (.ptr 0 ((F.P + 8 + 0 : Nat) : Int)))
    (hsv : ∀ x ∈ F.saved, SC.reg x.1 = some (.load 0 x.2 8)) (hcov : Cover F m0 st SC)
    (hrdi : SC.reg .rdi = some e)
    (he : e.eval (frameEnv m0 st.data (F.P + 8) rest) = b.1) (hpc : st.pc = Host.addrOf kC) :
    Eventually (step1 Host.exe) (Done F rt S σ all m0) st :=
  free_done_mem V P hdk hSf hfree hall B (stx := st) rfl hk hx hwf hm hmem hrsp hsv hcov hrdi he hpc

end

end

end ProverX64V3Clmul.Shim.Drop
