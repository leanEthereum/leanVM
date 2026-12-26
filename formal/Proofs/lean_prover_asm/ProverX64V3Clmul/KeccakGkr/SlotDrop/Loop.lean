module

public import ProverX64V3Clmul.KeccakGkr.Blocks
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Calib.Run

/-!
# The drop of a vector of slots, for any slot (x86-64)

`core::ptr::drop_glue` of a `Vec<T>`, or of an iterator over the rest of one, has one shape in the
prover pin when `T`'s drop frees heap blocks inline: it pushes callee-saved registers (`P` bytes),
keeps the header (the vector or the iterator, `H` bytes at RDI) in `rHdr`, and walks the slots (`W`
bytes each) with a cursor `c` bytes into the slot (`rCur`), the count of slots left (`rCnt`) and
`free`'s address (`rFree`); each slot's drop calls `free` through `rFree`. Last it frees the slots'
buffer by a tail call if the header's capacity (at byte `capOff`) is not zero, else returns. `Lay`
records these sizes and registers, `tregs` the other registers the loop keeps (the buffer, or a
callee-saved register it does not push), `saved` the frame offsets of the pushed ones and `bufAt`
those of the buffer, when the drop keeps it in the frame.

The slots are a list of blocks per slot (`bl`), the blocks its drop frees; `upTo bl i` those of the
first `i` slots. This module proves everything but a slot's drop, for any `Lay` and any `bl`:

- the contract, `Pre` and `Post`, and `VecPre`, `Pre` for a `Vec`'s 24-byte header;
- the run's invariants: after the pushes (`Pushed`); at the end, the blocks `d` freed (`Tail`); at
  slot `i` (`Body`). Memory a run has not given back keeps its entry value (`Tail.get_eq`);
- the blocks of a slot's drop: a test (`Body.test`), a call of `free` (`Body.call`), a jump
  (`Body.jump`), and one vector's buffer freed if its test says so (`vec_phase`);
- the entry (`entry_spec`), the move to the next slot (`next_spec`), the end (`tail_spec`) and the
  loop (`loop_spec`), each from its blocks' symbolic runs.

An instance runs its blocks, proves one slot's drop, and assembles the contract: `PartVec`,
`SumsVec`, `SumsVec2`, `PartMap`, `KeccakGkr.DropVec` and `KeccakGkr.DropMap` (their slots' drop is
`Box.slot_spec`), and `BitFold.DropVec`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotDrop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open NativeRustcX64.Sym.Cfg (RtPostFree)

@[expose] public section

/-- A heap block: its address and size. -/
abbrev Blk : Type := BitVec 64 × Nat

/-- `[b]` if `f`, else no block. -/
def opt (f : Bool) (b : Blk) : List Blk := if f then [b] else []

/-- What a register the loop keeps holds: the slots' buffer, or its value at the entry. -/
inductive TV where
  | buf
  | entry
  deriving DecidableEq, Repr

/-- **A drop's layout**: the bytes its pushes take (`P`), the header's size (`H`) and the offset of
its capacity in it (`capOff`), the slots' stride (`W`), the cursor's offset into a slot (`c`); the
header's, the cursor's, the count's and `free`'s registers; the other registers the loop keeps
(`tregs`), the pushed registers' offsets above the frame's base (`saved`), and those of words that
hold the slots' buffer (`bufAt`). -/
structure Lay where
  P : Nat
  H : Nat
  capOff : Nat
  W : Nat
  c : Nat
  rHdr : Reg64
  rCur : Reg64
  rCnt : Reg64
  rFree : Reg64
  tregs : List (Reg64 × TV)
  saved : List (Reg64 × Nat)
  bufAt : List Nat

/-- A kept register's value. -/
def TV.val (m0 : MachineData) (buf : BitVec 64) (r : Reg64) : TV → BitVec 64
  | .buf => buf
  | .entry => m0.regs.get64 r

/-- The registers kept at the end: RSP, the header's and `tregs`. -/
def tailRegs (L : Lay) : List Reg64 := .rsp :: L.rHdr :: L.tregs.map Prod.fst

/-- The registers kept through the loop: the cursor's, the count's, `free`'s and `tailRegs`. -/
def loopRegs (L : Lay) : List Reg64 := L.rCur :: L.rCnt :: L.rFree :: tailRegs L

/-- **What the proofs need of a layout**: the registers the loop keeps callee-saved; each
callee-saved register pushed or kept from the entry; the pushed ones and the buffer's words in the
frame, above the call's return address; the capacity in the header; slots of some bytes. -/
structure Lay.Ok (L : Lay) : Prop where
  cs : ∀ r ∈ L.rHdr :: L.rCur :: L.rCnt :: L.rFree :: L.tregs.map Prod.fst, calleeSaved r = true
  cover : ∀ r, calleeSaved r = true → (∃ o, (r, o) ∈ L.saved) ∨ (r, TV.entry) ∈ L.tregs
  saved : ∀ x ∈ L.saved, 8 ≤ x.2 ∧ x.2 + 8 ≤ L.P + 8
  bufAt : ∀ o ∈ L.bufAt, 8 ≤ o ∧ o + 8 ≤ L.P + 8
  cap : L.capOff + 8 ≤ L.H
  pos : 0 < L.W

/-- The blocks the first `i` slots' drops free. -/
def upTo (bl : Nat → List Blk) (i : Nat) : List Blk := (List.range i).flatMap bl

/-- The slots' buffer as a list: empty if the capacity is zero. -/
def outl (cap0 buf : BitVec 64) (nOut : Nat) : List Blk := opt (cap0 != 0) (buf, nOut)

/-- **The drop's precondition**, for the runtime `rt` with a stack budget `S` for `free`: the
runtime's precondition with `P + 8` more bytes of stack, the direction flag clear; the header's `H`
bytes at RDI data memory the runtime does not own, apart from the stack and from every block the
drop frees, its capacity `cap0` at `capOff`; `free`'s GOT slot; the blocks the `len` slots at `q`
free live and distinct; the slots in the buffer `(buf, nOut)`, live and not among them, if there are
slots; the buffer live if the capacity is not zero, which it is not if there are slots; every live
block apart from the stack. -/
structure Pre [Kraken.Labels] (L : Lay) (rt : Runtime) (S : Nat) (σ : RtState) (cap0 buf q : BitVec 64)
    (len nOut : Nat) (bl : Nat → List Blk) (m : MachineData) : Prop where
  pre : RtPre rt (S + L.P + 8) σ m
  df : m.df = false
  hm : Mapped m.dmem (reg m .rdi) L.H
  hnw : NoWrap (reg m .rdi) L.H
  hap : Apart (reg m .rdi) L.H (rspOf m - BitVec.ofNat 64 (S + L.P + 8)) (S + L.P + 16)
  hown : ∀ i < L.H, ¬ σ.own (reg m .rdi + BitVec.ofNat 64 i)
  got : GotAt m (S + L.P + 8) [(reg m .rdi, L.H)] ["free"]
  wcap : KeccakF.WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 L.capOff) cap0
  live : ∀ b ∈ upTo bl len, b ∈ σ.live
  nodup : (upTo bl len).Nodup
  out : 0 < len → (buf, nOut) ∈ σ.live ∧ buf.toNat ≤ q.toNat ∧ q.toNat + L.W * len ≤ buf.toNat + nOut ∧
    (buf, nOut) ∉ upTo bl len
  stack : ∀ b ∈ σ.live, Apart b.1 b.2 (rspOf m - BitVec.ofNat 64 (S + L.P + 8)) (S + L.P + 16)
  outLive : cap0 ≠ 0 → (buf, nOut) ∈ σ.live
  outCap : 0 < len → cap0 ≠ 0
  hdrApart : ∀ b ∈ upTo bl len, Apart b.1 b.2 (reg m .rdi) L.H

/-- **The precondition of a `Vec`'s drop**: `Pre` for its header, the capacity `cap0`, the buffer
`p` and the length `lenBV` at bytes 0, 8 and 16, the slots at the buffer's start. -/
structure VecPre [Kraken.Labels] (L : Lay) (rt : Runtime) (S : Nat) (σ : RtState) (cap0 p lenBV : BitVec 64)
    (nOut : Nat) (bl : Nat → List Blk) (m : MachineData) : Prop
    extends Pre L rt S σ cap0 p p lenBV.toNat nOut bl m where
  wptr : KeccakF.WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 8) p
  wlen : KeccakF.WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 16) lenBV

/-- **The drop's postcondition**: the runtime's `RtPostFree` with the blocks the slots free and the
buffer given back, and the live blocks without them. -/
def Post [Kraken.Labels] (L : Lay) (rt : Runtime) (S : Nat) (σ : RtState) (cap0 buf : BitVec 64)
    (len nOut : Nat) (bl : Nat → List Blk) (m m' : MachineData) : Prop :=
  let ds := upTo bl len ++ outl cap0 buf nOut
  ∃ σ', RtPostFree rt (S + L.P + 8) σ σ' (InBlocks ds) m m' ∧ σ'.live = eraseAll ds σ.live ∧ m'.df = false

/-- The stack frame: the `P + 8` bytes below the entry's RSP and the return address. -/
abbrev frm (L : Lay) (m0 : MachineData) : Blk := (stackBelow m0 (L.P + 8), L.P + 8 + 8)

/-- Slot `i`'s address. -/
abbrev sb (L : Lay) (q : BitVec 64) (i : Nat) : BitVec 64 := q + BitVec.ofNat 64 (L.W * i)

/-- The state at entry: region 0 the frame, region 1 the header, region 2 `free`'s GOT slot. -/
def eS (L : Lay) : SState :=
  (init [L.P + 8 + 8, L.H, 8] [(.rsp, .ptr 0 ((L.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- The state at a slot: region 1 the slot, the cursor `c` bytes into it. -/
def hS (L : Lay) : SState :=
  init [L.P + 8 + 8, L.W] [(.rsp, .ptr 0 8), (L.rCur, .ptr 1 (L.c : Int)), (L.rFree, .label "free")]

/-- The state at the end: region 1 the header, in `rHdr`, region 2 `free`'s GOT slot. -/
def tS (L : Lay) : SState :=
  (init [L.P + 8 + 8, L.H, 8] [(.rsp, .ptr 0 8), (L.rHdr, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- The state at the move to the next slot: no region. -/
def nS : SState := init []

/-- The environment at slot `i`. -/
abbrev hEnv (L : Lay) (m0 : MachineData) (q : BitVec 64) (i : Nat) (m : MachineData) (ret : BitVec 64) :
    Env :=
  Env.ofMachine m [frm L m0, (sb L q i, L.W)] (fun _ ↦ 0) ret

/-- The environment at the entry and the end. -/
abbrev tEnv [Kraken.Labels] (L : Lay) (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm L m0, (reg m0 .rdi, L.H), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- Each register of `tregs` holds, in `S` and the environment `env`, what the loop keeps in it. -/
def TregsOk [Kraken.Labels] (L : Lay) (env : Env) (S : SState) (m0 : MachineData) (buf : BitVec 64) : Prop :=
  ∀ x ∈ L.tregs, ∃ v, S.reg x.1 = some v ∧ v.eval env = x.2.val m0 buf x.1

end

/-! ## Blocks and addresses -/

public section

theorem opt_true (b : Blk) : opt true b = [b] := rfl

theorem opt_false (b : Blk) : opt false b = [] := rfl

theorem upTo_zero (bl : Nat → List Blk) : upTo bl 0 = [] := rfl

theorem upTo_succ (bl : Nat → List Blk) (i : Nat) : upTo bl (i + 1) = upTo bl i ++ bl i := by
  simp [upTo, List.range_succ, List.flatMap_append]

theorem upTo_prefix (bl : Nat → List Blk) {i j : Nat} (h : i ≤ j) : upTo bl i <+: upTo bl j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [upTo_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

theorem outl_zero {cap0 buf : BitVec 64} {n : Nat} (h : cap0 = 0) : outl cap0 buf n = [] := by
  simp [outl, opt, h]

theorem outl_ne {cap0 buf : BitVec 64} {n : Nat} (h : cap0 ≠ 0) : outl cap0 buf n = [(buf, n)] := by
  unfold outl opt
  rw [show (cap0 != 0) = true from bne_iff_ne.mpr h]
  rfl

theorem inRange_eq_add {b a : BitVec 64} {n : Nat} (h : InRange b n a) :
    a = b + BitVec.ofNat 64 (a - b).toNat ∧ (a - b).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem add_add_ofNat (b : BitVec 64) (o j : Nat) :
    b + BitVec.ofNat 64 o + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem mem_tailRegs_tregs {L : Lay} {x : Reg64 × TV} (h : x ∈ L.tregs) : x.1 ∈ tailRegs L :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h))

theorem mem_loopRegs_tail {L : Lay} {r : Reg64} (h : r ∈ tailRegs L) : r ∈ loopRegs L :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

/-- A block freed after the blocks `d`, `d ++ b :: r` a prefix of distinct blocks, is not among `d`. -/
theorem not_mem_of_prefix {d r l : List Blk} {b : Blk} (hp : d ++ b :: r <+: l) (hn : l.Nodup) :
    b ∉ d := by
  obtain ⟨t, ht⟩ := hp
  have hn' : (d ++ b :: (r ++ t)).Nodup := by rw [← ht] at hn; simpa using hn
  rw [List.nodup_append] at hn'
  exact fun h ↦ hn'.2.2 b h b List.mem_cons_self rfl

/-- A test of a capacity against zero, taken iff its buffer is not freed. -/
theorem cap_test [Kraken.Labels] {env : Env} {r o : Nat} {v : BitVec 64} (h : env.load r o 8 = v) :
    (SBool.cmp .eq .W64 (.load r o 8) (.lit 0)).eval env = !(v != 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h]
  rw [bne, Bool.not_not]
  rfl

/-- `cap_test` by `testq x, x`. -/
theorem cap_test_and [Kraken.Labels] {env : Env} {o : Nat} {v : BitVec 64} (h : env.load 1 o 8 = v) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 o 8) (.load 1 o 8)) (.lit 0)).eval env = !(v != 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, h, BitVec.and_self]
  rw [bne, Bool.not_not]
  rfl

/-- The frame's base, 8 bytes up, is RSP after the pushes. -/
theorem frm8 [Kraken.Labels] {L : Lay} {m0 : MachineData} :
    stackBelow m0 (L.P + 8) + BitVec.ofInt 64 8 = rspOf m0 - BitVec.ofNat 64 L.P := by
  unfold stackBelow
  rw [show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 L.P = x
  bv_omega

/-- The frame's base is a call's return address's slot after the pushes. -/
theorem frm0 [Kraken.Labels] {L : Lay} {m0 : MachineData} :
    stackBelow m0 (L.P + 8) + BitVec.ofInt 64 0 = rspOf m0 - BitVec.ofNat 64 L.P - 8#64 := by
  unfold stackBelow
  rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 L.P = x
  bv_omega

end

/-! ## The run -/

public section
variable [Host] {L : Lay} {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {cap0 buf q : BitVec 64}
  {len nOut : Nat} {bl : Nat → List Blk} {m0 mp : MachineData}

/-- After the pushes: RSP `P` lower, the saved registers and the buffer `buf` (at `bufAt`) in the
frame, nothing else written, and the runtime's precondition with `S + 8` bytes. -/
structure Pushed (L : Lay) (rt : Runtime) (S : Nat) (σ : RtState) (buf : BitVec 64) (m0 mp : MachineData) :
    Prop where
  rsp : rspOf mp = rspOf m0 - BitVec.ofNat 64 L.P
  kept : Kept m0.dmem mp.dmem
  same : SameOutside m0.dmem mp.dmem (InRange (rspOf m0 - BitVec.ofNat 64 L.P) L.P)
  words : ∀ x ∈ L.saved,
    KeccakF.WordAt mp.dmem (stackBelow m0 (L.P + 8) + BitVec.ofNat 64 x.2) (m0.regs.get64 x.1)
  wbuf : ∀ o ∈ L.bufAt, KeccakF.WordAt mp.dmem (stackBelow m0 (L.P + 8) + BitVec.ofNat 64 o) buf
  pre : RtPre rt (S + 8) σ mp

/-- **At the end**, the slots done: RSP `P` below the entry's, `rHdr` the header, `tregs` what they
keep, the direction flag clear, and the run's effect since the pushes a `Frame` that gives back the
blocks `d`. -/
structure Tail (L : Lay) (rt : Runtime) (S : Nat) (σ : RtState) (buf : BitVec 64) (m0 mp : MachineData)
    (d : List Blk) (st : MachineState) : Prop where
  rsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 L.P
  hdr : st.data.regs.get64 L.rHdr = reg m0 .rdi
  regs : ∀ x ∈ L.tregs, st.data.regs.get64 x.1 = x.2.val m0 buf x.1
  df : st.data.df = false
  frame : ∃ σ', Frame rt σ σ' (scratch mp (S + 8)) (InBlocks d) mp st.data ∧ σ'.live = eraseAll d σ.live

/-- **In the loop**, at slot `i` of `len`, the blocks `d` freed (a prefix of `upTo`): `Tail`, and
`rCnt` the slots left, `rCur` `c` bytes into slot `i`, `rFree` `free`. -/
structure Body (L : Lay) (rt : Runtime) (S : Nat) (σ : RtState) (buf q : BitVec 64) (len : Nat)
    (bl : Nat → List Blk) (m0 mp : MachineData) (i : Nat) (d : List Blk) (st : MachineState) : Prop
    extends Tail L rt S σ buf m0 mp d st where
  cnt : st.data.regs.get64 L.rCnt = BitVec.ofNat 64 (len - i)
  cur : st.data.regs.get64 L.rCur = sb L q i + BitVec.ofInt 64 (L.c : Int)
  free : st.data.regs.get64 L.rFree = (Kraken.label! "free").toBitVec
  pfx : d <+: upTo bl len
  il : i < len

/-- The drop's end: back at the entry's return address, RSP 8 above, `Post`. -/
@[expose] def Done (L : Lay) (rt : Runtime) (S : Nat) (σ : RtState) (cap0 buf : BitVec 64) (len nOut : Nat)
    (bl : Nat → List Blk) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post L rt S σ cap0 buf len nOut bl m0 st.data

section
variable {d : List Blk} {st : MachineState} {i : Nat}

/-- `Tail` at a state with the same memory, direction flag and `tailRegs`. -/
theorem Tail.keep (B : Tail L rt S σ buf m0 mp d st) {st' : MachineState}
    (hr : ∀ r ∈ tailRegs L, st'.data.regs.get64 r = st.data.regs.get64 r)
    (hd : st'.data.dmem = st.data.dmem) (hdf : st'.data.df = st.data.df) :
    Tail L rt S σ buf m0 mp d st' := by
  obtain ⟨σ', hf, hl⟩ := B.frame
  exact ⟨(hr .rsp List.mem_cons_self).trans B.rsp,
    (hr L.rHdr (List.mem_cons_of_mem _ List.mem_cons_self)).trans B.hdr,
    fun x hx ↦ (hr x.1 (mem_tailRegs_tregs hx)).trans (B.regs x hx), hdf.trans B.df, σ', hf.congr hd, hl⟩

/-- `Body` at a state with the same memory, direction flag and `loopRegs`. -/
theorem Body.keep (B : Body L rt S σ buf q len bl m0 mp i d st) {st' : MachineState}
    (hr : ∀ r ∈ loopRegs L, st'.data.regs.get64 r = st.data.regs.get64 r)
    (hd : st'.data.dmem = st.data.dmem) (hdf : st'.data.df = st.data.df) :
    Body L rt S σ buf q len bl m0 mp i d st' :=
  { toTail := B.toTail.keep (fun r h ↦ hr r (mem_loopRegs_tail h)) hd hdf
    cnt := (hr L.rCnt (List.mem_cons_of_mem _ List.mem_cons_self)).trans B.cnt
    cur := (hr L.rCur List.mem_cons_self).trans B.cur
    free := (hr L.rFree (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans B.free
    pfx := B.pfx
    il := B.il }

variable (V : Pre L rt S σ cap0 buf q len nOut bl m0) (P : Pushed L rt S σ buf m0 mp)
include V

theorem Pre.T : S + L.P + 8 ≤ (rspOf m0).toNat := V.pre.1.1
theorem Pre.top : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := V.pre.1.2.1
theorem Pre.stk : (rspOf m0 - BitVec.ofNat 64 (S + L.P + 8)).toNat = (rspOf m0).toNat - (S + L.P + 8) :=
  toNat_sub_of_le V.T
theorem Pre.F : (stackBelow m0 (L.P + 8)).toNat = (rspOf m0).toNat - (L.P + 8) :=
  stackBelow_toNat (by have := V.T; omega)

/-- A live block's bytes are off the drop's stack. -/
theorem Pre.live_off {b : Blk} (hb : b ∈ σ.live) {a : BitVec 64} (ha : InRange b.1 b.2 a) :
    ¬ scratchRet m0 (S + L.P + 8) a := by
  have hap := V.stack b hb
  have hnw := (V.pre.2.2.1.2.2 b hb).2.1
  unfold Apart NoWrap at *
  rw [V.stk] at hap
  rw [Runtime.inRange_iff hnw] at ha
  rw [scratchRet_iff V.T V.top]
  omega

theorem Pre.live_mapped {b : Blk} (hb : b ∈ σ.live) {a : BitVec 64} (ha : InRange b.1 b.2 a) :
    (m0.dmem.get? a).isSome = true := by
  obtain ⟨e, hi⟩ := inRange_eq_add ha
  rw [e]
  exact (V.pre.2.2.1.2.2 b hb).1 _ hi

theorem Pre.live_own {b : Blk} (hb : b ∈ σ.live) {a : BitVec 64} (ha : InRange b.1 b.2 a) :
    ¬ σ.own a := by
  obtain ⟨e, hi⟩ := inRange_eq_add ha
  rw [e]
  exact V.pre.2.2.1.1 b hb _ hi

/-- The blocks `d`, a prefix of the drop's, hold no byte of the drop's stack. -/
theorem Pre.blocks_off (hd : d <+: upTo bl len) {a : BitVec 64} (ha : InBlocks d a) :
    ¬ scratchRet m0 (S + L.P + 8) a := by
  obtain ⟨b, hb, h⟩ := ha
  exact V.live_off (V.live b (hd.subset hb)) h

/-- The bytes of a live block not among `d` are in none of `d`'s. -/
theorem Pre.live_not_blocks (hd : d <+: upTo bl len) {b : Blk} (hb : b ∈ σ.live) (hbd : b ∉ d)
    {a : BitVec 64} (ha : InRange b.1 b.2 a) : ¬ InBlocks d a := by
  rintro ⟨c, hc, h⟩
  have hcl := V.live c (hd.subset hc)
  have hne : b ≠ c := fun e ↦ hbd (e ▸ hc)
  exact not_inRange_of_apart' (V.pre.2.2.1.2.2 b hb).2.1 (V.pre.2.2.1.2.2 c hcl).2.1
    (apart_of_pairwise V.pre.2.2.1.2.1 hb hcl hne) ha h

/-- The pushes lie in the drop's stack. -/
theorem Pre.push_in {a : BitVec 64} (h : InRange (rspOf m0 - BitVec.ofNat 64 L.P) L.P a) :
    scratchRet m0 (S + L.P + 8) a := by
  have := V.T
  have := V.top
  rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)] at h
  rw [scratchRet_iff V.T V.top]
  omega

include P in
/-- The calls' stack lies in the drop's stack, below the pushes. -/
theorem Pre.scratch_in {a : BitVec 64} (h : scratch mp (S + 8) a) : scratchRet m0 (S + L.P + 8) a ∧
    ¬ InRange (rspOf m0 - BitVec.ofNat 64 L.P) L.P a ∧ (rspOf m0).toNat - (S + L.P + 8) ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat - L.P := by
  have := V.T
  have := V.top
  have e : (rspOf mp).toNat = (rspOf m0).toNat - L.P := by rw [P.rsp]; exact toNat_sub_of_le (by omega)
  rw [scratch_iff (by omega), e] at h
  rw [scratchRet_iff V.T V.top, inRange_num (toNat_sub_of_le (by omega)) (by omega)]
  omega

omit V in
include P in
theorem Tail.kept (B : Tail L rt S σ buf m0 mp d st) :
    KeptOff (fun p ↦ σ.own p ∨ InBlocks d p) m0.dmem st.data.dmem := by
  obtain ⟨σ', hf, -⟩ := B.frame
  exact fun a ha h ↦ hf.1 a ha (P.kept a h)

include P in
/-- **Memory a run has not given back**: a byte the runtime does not own, off the drop's stack, in
none of the blocks freed, keeps its entry value. -/
theorem Tail.get_eq (B : Tail L rt S σ buf m0 mp d st) {a : BitVec 64} (ho : ¬ σ.own a)
    (hs : ¬ scratchRet m0 (S + L.P + 8) a) (hb : ¬ InBlocks d a) (hm : (m0.dmem.get? a).isSome = true) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨σ', hf, -⟩ := B.frame
  rw [hf.get_eq ho (fun h ↦ hs (V.scratch_in P h).1) hb (P.kept a hm)]
  exact P.same a fun h ↦ hs (V.push_in h)

include P in
/-- The frame's bytes keep their values since the pushes. -/
theorem Tail.frame_eq (B : Tail L rt S σ buf m0 mp d st) (hd : d <+: upTo bl len) {a : BitVec 64}
    (ha : (rspOf m0).toNat - L.P ≤ a.toNat) (ha' : a.toNat < (rspOf m0).toNat + 8) :
    st.data.dmem.get? a = mp.dmem.get? a := by
  have hT := V.T
  have hsr : scratchRet m0 (S + L.P + 8) a := by rw [scratchRet_iff V.T V.top]; omega
  obtain ⟨σ', hf, -⟩ := B.frame
  refine hf.get_eq (V.pre.2.2.2.1 a hsr) (fun h ↦ ?_) (fun h ↦ V.blocks_off hd h hsr) (P.kept a ?_)
  · have := (V.scratch_in P h).2.2.2
    omega
  · have := V.pre.1.2.2 ((a - (rspOf m0 - BitVec.ofNat 64 (S + L.P + 8))).toNat) (by
      rw [BitVec.toNat_sub, V.stk]; have := a.isLt; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

include P in
/-- A live block's bytes, the block not among those freed, keep their entry values. -/
theorem Tail.get_live (B : Tail L rt S σ buf m0 mp d st) (hd : d <+: upTo bl len) {b : Blk}
    (hb : b ∈ σ.live) (hbd : b ∉ d) {a : BitVec 64} (ha : InRange b.1 b.2 a) :
    st.data.dmem.get? a = m0.dmem.get? a :=
  B.get_eq V P (V.live_own hb ha) (V.live_off hb ha) (V.live_not_blocks hd hb hbd ha)
    (V.live_mapped hb ha)

/-- The header's bytes are in none of the blocks freed. -/
theorem Pre.hdr_not_blocks (hd : d <+: upTo bl len) {j : Nat} (hj : j < L.H) :
    ¬ InBlocks d (reg m0 .rdi + BitVec.ofNat 64 j) := fun ⟨b, hb, h⟩ ↦ by
  have hnw := V.hnw
  have hbl := V.live b (hd.subset hb)
  have hba := V.hdrApart b (hd.subset hb)
  have hbw := (V.pre.2.2.1.2.2 b hbl).2.1
  unfold NoWrap at hnw hbw
  unfold Apart at hba
  have ha : (reg m0 .rdi + BitVec.ofNat 64 j).toNat = (reg m0 .rdi).toNat + j := toNat_add_of_lt (by omega)
  rw [Runtime.inRange_iff hbw, ha] at h
  omega

include P in
/-- The header's bytes keep their entry values. -/
theorem Tail.get_hdr (B : Tail L rt S σ buf m0 mp d st) (hd : d <+: upTo bl len) {j : Nat} (hj : j < L.H) :
    st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) := by
  have hnw := V.hnw
  have hap := V.hap
  unfold NoWrap Apart at *
  rw [V.stk] at hap
  have ha : (reg m0 .rdi + BitVec.ofNat 64 j).toNat = (reg m0 .rdi).toNat + j := toNat_add_of_lt (by omega)
  refine B.get_eq V P (V.hown j hj) (fun h ↦ ?_) (V.hdr_not_blocks hd hj) (V.hm j hj)
  rw [scratchRet_iff V.T V.top, ha] at h
  omega

include P in
/-- A word of the header keeps its entry value. -/
theorem Tail.word_hdr (B : Tail L rt S σ buf m0 mp d st) (hd : d <+: upTo bl len) {o : Nat}
    (ho : o + 8 ≤ L.H) {w : BitVec 64} (hw : KeccakF.WordAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) w) :
    KeccakF.WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) w := by
  refine BytesAt.of_same hw fun j hj ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  rw [add_add_ofNat]
  exact B.get_hdr V P hd (by omega)

include P in
/-- `free`'s GOT slot keeps its entry value. -/
theorem Tail.get_got (B : Tail L rt S σ buf m0 mp d st) (hd : d <+: upTo bl len) {j : Nat} (hj : j < 8) :
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) := by
  obtain ⟨-, hnw, hgs, -⟩ := V.got.1 "free" (List.mem_singleton_self _)
  unfold NoWrap at hnw
  unfold Apart at hgs
  rw [V.stk] at hgs
  have ha : (gotAddr "free" + BitVec.ofNat 64 j).toNat = (gotAddr "free").toNat + j :=
    toNat_add_of_lt (by omega)
  refine B.get_eq V P ((V.pre.2.2.2.2.1.1 "free" (by decide)).2.2 j hj) (fun h ↦ ?_)
    (fun ⟨b, hb, h⟩ ↦ V.pre.2.2.2.2.1.2.1 b (V.live b (hd.subset hb)) "free" (by decide) j hj h)
    (V.got.mapped (List.mem_singleton_self _) j hj)
  rw [scratchRet_iff V.T V.top, ha] at h
  omega

/-! ## The environments -/

/-- The frame is data memory. -/
theorem Pre.frm_mapped (hk : KeptOff (fun p ↦ σ.own p ∨ InBlocks d p) m0.dmem st.data.dmem) (hd : d <+: upTo bl len) :
    Mapped st.data.dmem (stackBelow m0 (L.P + 8)) (L.P + 8 + 8) :=
  fun j hj ↦ by
    have hsr : scratchRet m0 (S + L.P + 8) (stackBelow m0 (L.P + 8) + BitVec.ofNat 64 j) := by
      have := V.T; have := V.top
      rw [scratchRet_iff V.T V.top, toNat_add_of_lt (by rw [V.F]; omega), V.F]
      omega
    refine hk _ (fun h ↦ h.elim (V.pre.2.2.2.1 _ hsr) fun h ↦ V.blocks_off hd h hsr) ?_
    have := V.pre.1.2.2 (S + j) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (S + L.P + 8) + BitVec.ofNat 64 (S + j) =
      stackBelow m0 (L.P + 8) + BitVec.ofNat 64 j from BitVec.eq_of_toNat_eq (by
        have := V.T; have := V.top
        rw [toNat_add_of_lt (by rw [V.stk]; omega), V.stk, toNat_add_of_lt (by rw [V.F]; omega), V.F]
        omega)] at this

theorem Pre.frm_noWrap : NoWrap (stackBelow m0 (L.P + 8)) (L.P + 8 + 8) := by
  unfold NoWrap; rw [V.F]; have := V.T; have := V.top; omega

/-- The slots' buffer, when there are slots. -/
theorem Pre.outB (hi : i < len) :
    (buf, nOut) ∈ σ.live ∧ buf.toNat ≤ q.toNat ∧ q.toNat + L.W * len ≤ buf.toNat + nOut ∧
      buf.toNat + nOut ≤ 2 ^ 64 ∧ Apart buf nOut (rspOf m0 - BitVec.ofNat 64 (S + L.P + 8)) (S + L.P + 16) :=
  let h := V.out (by omega)
  ⟨h.1, h.2.1, h.2.2.1, (V.pre.2.2.1.2.2 _ h.1).2.1, V.stack _ h.1⟩

omit V [Host] in
theorem slot_le {W i len : Nat} (hi : i < len) : W * i + W ≤ W * len := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hi

theorem Pre.sb_toNat (hL : L.Ok) (hi : i < len) : (sb L q i).toNat = q.toNat + L.W * i := by
  obtain ⟨-, h0, h1, h2, -⟩ := V.outB hi
  have := slot_le (W := L.W) hi
  have := hL.pos
  exact toNat_add_of_lt (by omega)

/-- A byte of slot `i` is in the slots' buffer. -/
theorem Pre.slot_in (hL : L.Ok) (hi : i < len) {j : Nat} (hj : j < L.W) :
    InRange (buf, nOut).1 (buf, nOut).2 (sb L q i + BitVec.ofNat 64 j) := by
  obtain ⟨-, h0, h1, h2, -⟩ := V.outB hi
  have := V.sb_toNat hL hi
  have := slot_le (W := L.W) hi
  show InRange buf nOut _
  rw [Runtime.inRange_iff (by omega), toNat_add_of_lt (by omega)]
  omega

theorem Pre.wf_h (hL : L.Ok) (hi : i < len)
    (hk : KeptOff (fun p ↦ σ.own p ∨ InBlocks d p) m0.dmem st.data.dmem) (hd : d <+: upTo bl len) (ret : BitVec 64) :
    (hEnv L m0 q i st.data ret).WF := by
  obtain ⟨hO, h0, h1, h2, hap⟩ := V.outB hi
  have hsb := V.sb_toNat hL hi
  have := slot_le (W := L.W) hi
  have := V.T; have := V.top; have hF := V.F
  unfold Apart at hap
  rw [V.stk] at hap
  refine Env.wf_of ⟨⟨V.frm_mapped hk hd, V.frm_noWrap⟩, ⟨fun j hj ↦ hk _ (fun h ↦ ?_) ?_, ?_⟩, trivial⟩
    (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  · exact h.elim (V.live_own hO (V.slot_in hL hi hj))
      (V.live_not_blocks hd hO (fun h ↦ (V.out (by omega)).2.2.2 (hd.subset h)) (V.slot_in hL hi hj))
  · exact V.live_mapped hO (V.slot_in hL hi hj)
  · unfold NoWrap; rw [hsb]; omega
  · rw [List.mem_singleton] at he
    subst he
    show Apart (stackBelow m0 (L.P + 8)) (L.P + 8 + 8) (sb L q i) L.W
    unfold Apart
    rw [hF, hsb]
    omega

theorem Pre.wf_t (hk : KeptOff (fun p ↦ σ.own p ∨ InBlocks d p) m0.dmem st.data.dmem) (hd : d <+: upTo bl len)
    (ret : BitVec 64) : (tEnv L m0 st.data ret).WF := by
  obtain ⟨-, hgnw, hgs, hga⟩ := V.got.1 "free" (List.mem_singleton_self _)
  have hgo := hga _ (List.mem_singleton_self _)
  have := V.T; have := V.top; have hF := V.F
  have hap := V.hap
  have hnw := V.hnw
  dsimp only at hgo
  unfold Apart at hap hgs hgo
  unfold NoWrap at hnw hgnw
  rw [V.stk] at hap hgs
  refine Env.wf_of ⟨⟨V.frm_mapped hk hd, V.frm_noWrap⟩, ⟨fun j hj ↦ hk _ (fun h ↦ h.elim (V.hown j hj) (V.hdr_not_blocks hd hj)) (V.hm j hj), V.hnw⟩,
    ⟨fun j hj ↦ hk _ (fun h ↦ h.elim ((V.pre.2.2.2.2.1.1 "free" (by decide)).2.2 j hj)
      fun ⟨b, hb, h⟩ ↦ V.pre.2.2.2.2.1.2.1 b (V.live b (hd.subset hb)) "free" (by decide) j hj h)
      (V.got.mapped (List.mem_singleton_self _) j hj), hgnw⟩, trivial⟩
    (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
  · rcases List.mem_cons.mp he with rfl | he
    · show Apart (stackBelow m0 (L.P + 8)) (L.P + 8 + 8) (reg m0 .rdi) L.H
      unfold Apart; rw [hF]; omega
    · rw [List.mem_singleton] at he
      subst he
      show Apart (stackBelow m0 (L.P + 8)) (L.P + 8 + 8) (gotAddr "free") 8
      unfold Apart; rw [hF]; omega
  · rw [List.mem_singleton] at he
    subst he
    show Apart (reg m0 .rdi) L.H (gotAddr "free") 8
    unfold Apart; omega

/-! ## The blocks of a slot's drop -/

theorem Pre.scratchRet_mp {a : BitVec 64} (hr : rspOf mp = rspOf m0 - BitVec.ofNat 64 L.P)
    (h : scratchRet mp (S + 8) a) : scratchRet m0 (S + L.P + 8) a := by
  have := V.T; have := V.top
  have e : (rspOf mp).toNat = (rspOf m0).toNat - L.P := by rw [hr]; exact toNat_sub_of_le (by omega)
  rw [scratchRet_iff (by omega) (by omega), e] at h
  rw [scratchRet_iff V.T V.top]
  omega

omit V in
theorem Body.match_h (B : Body L rt S σ buf q len bl m0 mp i d st) (ret : BitVec 64) :
    Match (hEnv L m0 q i st.data ret) (hS L) st.data :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨B.rsp.trans frm8.symm, B.cur, B.free, trivial⟩ trivial trivial trivial

include P in
/-- A word of slot `i` in an environment at the slot. -/
theorem Body.load_slot (hL : L.Ok) (B : Body L rt S σ buf q len bl m0 mp i d st) {o : Nat}
    (ho : o + 8 ≤ L.W) {w : BitVec 64} (hw : KeccakF.WordAt m0.dmem (sb L q i + BitVec.ofNat 64 o) w)
    {env : Env} (henv : env.mem0 = st.data.dmem) (hb : env.base 1 = sb L q i) : env.load 1 o 8 = w := by
  obtain ⟨hO, -⟩ := V.outB B.il
  have hOd : (buf, nOut) ∉ d := fun h ↦ (V.out (by have := B.il; omega)).2.2.2 (B.pfx.subset h)
  refine KeccakF.load_of_wordAt ?_
  rw [henv, hb]
  refine BytesAt.of_same hw fun j hj ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  rw [add_add_ofNat]
  exact B.get_live V P B.pfx hO hOd (V.slot_in hL B.il (by omega))

omit V in
/-- **A block without writes ending in a conditional branch that keeps the loop's registers**:
`Body` after it. -/
theorem Body.test (hdk : DfKept) (B : Body L rt S σ buf q len bl m0 mp i d st) {env : Env}
    {S0 S' : SState} {bt : List Directive} {kt : Nat} {c : SBool} {l : Label} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt S0 = some (S', .cond c l)) (hwf : env.WF)
    (hm : Match env S0 st.data) (hd : st.data.dmem = env.mem0) (hmem : S'.mem = [])
    (hregs : ∀ r ∈ loopRegs L, S'.reg r = S0.reg r ∧ (S0.reg r).isSome = true)
    (hpc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Body L rt S σ buf q len bl m0 mp i d st' → Match env S' st'.data →
      st'.pc = (if c.eval env then Kraken.label! l else Host.addrOf (kt + bt.length)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  test_block hdk hk hx hwf hm hd hmem hpc fun st' hm' hd' hpc' hdf' ↦
    cont st' (B.keep (fun r hr ↦ reg_kept hm hm' (hregs r hr).1 (hregs r hr).2) hd' hdf') hm' hpc'

omit V in
/-- **A block without writes ending in a jump that keeps the loop's registers**: `Body` after it. -/
theorem Body.jump (hdk : DfKept) (B : Body L rt S σ buf q len bl m0 mp i d st) {env : Env}
    {S0 S' : SState} {bt : List Directive} {kt : Nat} {l : Label} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt S0 = some (S', .jump l)) (hwf : env.WF)
    (hm : Match env S0 st.data) (hd : st.data.dmem = env.mem0) (hmem : S'.mem = [])
    (hregs : ∀ r ∈ loopRegs L, S'.reg r = S0.reg r ∧ (S0.reg r).isSome = true)
    (hpc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Body L rt S σ buf q len bl m0 mp i d st' → st'.pc = Kraken.label! l →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  jump_block hdk hk hx hwf hm hd hmem hpc fun st' hm' hd' hpc' hdf' ↦
    cont st' (B.keep (fun r hr ↦ reg_kept hm hm' (hregs r hr).1 (hregs r hr).2) hd' hdf') hpc'

include P in
/-- **A block that calls `free` on the next block `b`**, its only write the return address in the
frame's first 8 bytes: `Body` after it, with `b` freed. -/
theorem Body.call (hL : L.Ok) (hdk : DfKept) (hfree : FreeSpec rt S)
    (B : Body L rt S σ buf q len bl m0 mp i d st)
    {env : Env} {S0 S' : SState} {bc : List Directive} {kc : Nat} {b : Blk} {dv : Sym}
    {R : MachineState → Prop}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc S0 = some (S', .call "free")) (hwf : env.WF)
    (hret : env.ret = (Host.addrOf (kc + bc.length)).toBitVec) (hm : Match env S0 st.data)
    (hd : st.data.dmem = env.mem0) (h0 : env.regions[0]? = some (frm L m0))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hkeep : keeps S0 S' = true) (hrdi : S'.reg .rdi = some dv) (hdv : dv.eval env = b.1)
    (hpc : st.pc = Host.addrOf kc) (hl : b ∈ eraseAll d σ.live) (hp : d ++ [b] <+: upTo bl len)
    (cont : ∀ st3, Body L rt S σ buf q len bl m0 mp i (d ++ [b]) st3 →
      st3.pc = Host.addrOf (kc + bc.length) →
      (∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨σ', hf, hlv⟩ := B.frame
  have hpre : RtPre rt (S + 8) σ' st.data := RtPre.of_frame P.pre hf (B.rsp.trans P.rsp.symm) le_rfl
    fun a h hs ↦ V.blocks_off B.pfx h (V.scratchRet_mp P.rsp hs)
  have hb0 : env.base 0 = stackBelow m0 (L.P + 8) := Env.base_eq h0
  have := V.T; have := V.top; have hF := V.F
  have hst : (rspOf st.data - 8#64).toNat = (rspOf m0).toNat - (L.P + 8) := by
    rw [B.rsp, toNat_sub_of_le (S := 8) (by rw [toNat_sub_of_le (by omega)]; omega), toNat_sub_of_le (by omega)]
    omega
  refine block_call_free (n := b.2) hdk hfree hk hx hwf hret hm hd hrsp ?_ ?_ hkeep hrdi hdv hpc hpre
    B.df (by rw [hlv]; exact hl)
    (fun i hi h ↦ V.live_off (V.live b (hp.subset (List.mem_append_right _ List.mem_cons_self))) (inRange_lt hi)
      (V.scratchRet_mp P.rsp (by rwa [scratchRet_congr (B.rsp.trans P.rsp.symm)] at h)))
    fun st3 σ'' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 ↦ cont st3
      { rsp := hrsp3.trans B.rsp
        hdr := (hsv3 L.rHdr (hL.cs _ List.mem_cons_self)).trans B.hdr
        regs := fun x hx ↦ (hsv3 x.1 (hL.cs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))))))).trans (B.regs x hx)
        df := hdf3
        frame := ⟨σ'', (hf.trans hf3).mono
          (fun q hq ↦ hq.elim id fun h ↦ by rwa [scratch_congr (B.rsp.trans P.rsp.symm)] at h)
          (fun q hq ↦ InBlocks.concat hq), by rw [hl3, hlv, eraseAll_concat]⟩
        cnt := (hsv3 L.rCnt (hL.cs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)))).trans B.cnt
        cur := (hsv3 L.rCur (hL.cs _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans B.cur
        free := (hsv3 L.rFree (hL.cs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))).trans B.free
        pfx := hp
        il := B.il } hpc3 hsv3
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

omit P in
/-- The next block freed: live still, and the blocks freed with it a prefix. -/
theorem Pre.pfx_call {r : List Blk} {b : Blk} (h : d ++ b :: r <+: upTo bl len) :
    b ∈ eraseAll d σ.live ∧ d ++ [b] <+: upTo bl len := by
  have hb : b ∈ upTo bl len := h.subset (List.mem_append_right _ List.mem_cons_self)
  refine ⟨mem_eraseAll (V.live b hb) (not_mem_of_prefix h V.nodup), ?_⟩
  exact (List.prefix_append (d ++ [b]) r).trans (by simpa using h)

include P in
/-- **A vector of slot `i`**, from the block that tests whether its buffer is freed (`bt`, from `S0`
in `env`, its branch taken iff not `f`) to the end of the call of `free` on the buffer `b` (`bc`,
RDI the word at `o` of the slot): `b` freed if `f`. -/
theorem vec_phase (hL : L.Ok) (hdk : DfKept) (hfree : FreeSpec rt S) {env : Env} {S0 St Sc : SState}
    {bt bc : List Directive} {kt kc : Nat} {c : SBool} {l : Label} {f : Bool} {b : Blk} {o : Nat}
    {r : List Blk}
    (hkt : bt.IsInfixAt Host.prog kt) (hxt : exec bt S0 = some (St, .cond c l)) (hwf : env.WF)
    (hm : Match env S0 st.data) (hd : st.data.dmem = env.mem0) (hmt : St.mem = [])
    (hlt : ∀ r ∈ loopRegs L, St.reg r = S0.reg r ∧ (S0.reg r).isSome = true)
    (hcv : c.eval env = !f) (hkc : kt + bt.length = kc) (hk : bc.IsInfixAt Host.prog kc)
    (hx : exec bc (hS L) = some (Sc, .call "free")) (hmem : Sc.mem = [⟨0, 0, 8, .retAddr⟩])
    (hrsp : Sc.reg .rsp = some (.ptr 0 0)) (hkeep : keeps (hS L) Sc = true)
    (hrdi : Sc.reg .rdi = some (.load 1 o 8)) (ho : o + 8 ≤ L.W)
    (hwb : KeccakF.WordAt m0.dmem (sb L q i + BitVec.ofNat 64 o) b.1)
    (B : Body L rt S σ buf q len bl m0 mp i d st) (hpc : st.pc = Host.addrOf kt)
    (hpf : f = true → d ++ b :: r <+: upTo bl len) :
    Eventually (step1 Host.exe) (fun st' ↦ ((f = false ∧ st'.pc = Kraken.label! l) ∨
      (f = true ∧ st'.pc = Host.addrOf (kc + bc.length))) ∧
      Body L rt S σ buf q len bl m0 mp i (d ++ opt f b) st') st := by
  refine B.test hdk hkt hxt hwf hm hd hmt hlt hpc fun st1 B1 _ hpc1 ↦ ?_
  rw [hcv] at hpc1
  cases f with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hpc1
    exact .done _ ⟨.inl ⟨rfl, hpc1⟩, by rw [opt_false, List.append_nil]; exact B1⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [hkc] at hpc1
    obtain ⟨hl, hp'⟩ := V.pfx_call (hpf rfl)
    have hdv : (Sym.load 1 o 8).eval (hEnv L m0 q i st1.data (Host.addrOf (kc + bc.length)).toBitVec) =
        b.1 :=
      B1.load_slot V P hL ho hwb (env := hEnv L m0 q i st1.data (Host.addrOf (kc + bc.length)).toBitVec)
        rfl rfl
    exact B1.call V P hL hdk hfree hk hx (V.wf_h hL B1.il (B1.toTail.kept P) B1.pfx _) rfl (B1.match_h _) rfl rfl
      hmem hrsp hkeep hrdi hdv hpc1 hl hp' fun st3 B3 hpc3 _ ↦
        .done _ ⟨.inr ⟨rfl, hpc3⟩, by rw [opt_true]; exact B3⟩

omit V in
/-- **The move to the next slot** (`bN`, from no region): the count one less, the cursor `W` on,
and the last slot done, the end (`kT`); else the next slot's head (`kH`). -/
theorem next_spec (hdk : DfKept) {bN : List Directive} {kN kH kT : Nat} {SN : SState} {lT : Label}
    {e : Sym}
    (hk : bN.IsInfixAt Host.prog kN)
    (hx : exec bN nS = some (SN, .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg L.rCnt) (.lit 1)) (.lit 0)) lT))
    (hmem : SN.mem = []) (hcnt : SN.reg L.rCnt = some (.bin .sub .W64 (.reg L.rCnt) (.lit 1)))
    (hcur : SN.reg L.rCur = some e)
    (he : ∀ env : Env, e.eval env = env.regs L.rCur + BitVec.ofNat 64 L.W)
    (hkeep : ∀ r ∈ L.rFree :: tailRegs L, SN.reg r = some (.reg r))
    (hlT : Kraken.label! lT = Host.addrOf kT) (hnx : kN + bN.length = kH) (hlen : len < 2 ^ 64)
    (B : Body L rt S σ buf q len bl m0 mp i (upTo bl (i + 1)) st) (hpc : st.pc = Host.addrOf kN) :
    Eventually (step1 Host.exe) (fun st' ↦
      (i + 1 = len ∧ st'.pc = Host.addrOf kT ∧ Tail L rt S σ buf m0 mp (upTo bl len) st') ∨
      (i + 1 < len ∧ st'.pc = Host.addrOf kH ∧
        Body L rt S σ buf q len bl m0 mp (i + 1) (upTo bl (i + 1)) st')) st := by
  have hm := match_nil (m := st.data) 0
  have hil := B.il
  refine test_block hdk hk hx (Env.wf_nil st.data) hm rfl hmem hpc
    fun st' hm' hd' hpc' hdf' ↦ .done _ ?_
  have ek : ∀ r ∈ L.rFree :: tailRegs L, st'.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ by
    rw [hm'.regs r _ (hkeep r hr)]; rfl
  have T : Tail L rt S σ buf m0 mp (upTo bl (i + 1)) st' :=
    B.toTail.keep (fun r hr ↦ ek r (List.mem_cons_of_mem _ hr)) hd' hdf'
  have ecnt : st'.data.regs.get64 L.rCnt = BitVec.ofNat 64 (len - (i + 1)) := by
    rw [hm'.regs L.rCnt _ hcnt]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, B.cnt]
    rw [show len - i = (len - (i + 1)) + 1 by omega, BitVec.ofNat_add]
    simp
  have ecur : st'.data.regs.get64 L.rCur = sb L q (i + 1) + BitVec.ofInt 64 (L.c : Int) := by
    rw [hm'.regs L.rCur _ hcur, he]
    simp only [Env.ofMachine_regs, B.cur, sb]
    rw [show L.W * (i + 1) = L.W * i + L.W by rw [Nat.mul_succ], BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (L.W * i) = x
    generalize BitVec.ofNat 64 L.W = w
    generalize BitVec.ofInt 64 (L.c : Int) = y
    bv_omega
  have hcond : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg L.rCnt) (.lit 1)) (.lit 0)).eval
      (Env.ofMachine st.data [] (fun _ ↦ 0) 0) = decide (i + 1 = len) := by
    simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, Env.ofMachine_regs, B.cnt]
    rw [show len - i = (len - (i + 1)) + 1 by omega, BitVec.ofNat_add]
    simp only [BitVec.add_sub_cancel]
    by_cases h : i + 1 = len
    · simp [h]
    · have : BitVec.ofNat 64 (len - (i + 1)) ≠ 0#64 := fun e ↦ by
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      simp [h, this]
  rw [hcond] at hpc'
  by_cases h : i + 1 = len
  · simp only [h, decide_true, ↓reduceIte] at hpc'
    rw [hlT] at hpc'
    exact .inl ⟨h, hpc', h ▸ T⟩
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc'
    rw [hnx] at hpc'
    exact .inr ⟨by omega, hpc',
      { toTail := T, cnt := ecnt, cur := ecur, free := (ek L.rFree List.mem_cons_self).trans B.free,
        pfx := B.pfx, il := by omega }⟩

/-! ## The end -/

include P in
/-- The run's effect from the entry. -/
theorem Tail.frame0 (B : Tail L rt S σ buf m0 mp d st) :
    ∃ σ', Frame rt σ σ' (scratch m0 (S + L.P + 8)) (InBlocks d) m0 st.data ∧
      σ'.live = eraseAll d σ.live := by
  obtain ⟨σ', hf, hl⟩ := B.frame
  have := V.T
  refine ⟨σ', ((Frame.of_writes V.pre P.kept P.same fun _ h ↦ V.push_in h).trans hf).mono
    (fun q hq ↦ ?_) (fun _ h ↦ h.elim False.elim id), hl⟩
  rw [scratch_iff V.T]
  rcases hq with hq | hq
  · rw [inRange_num (toNat_sub_of_le (by omega)) (by have := V.top; omega)] at hq
    omega
  · have := V.scratch_in P hq
    omega

include P in
/-- The return address and the saved registers in the frame, at the end. -/
theorem Tail.frame_words (hL : L.Ok) (B : Tail L rt S σ buf m0 mp (upTo bl len) st) :
    (∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) ∧
    (∀ x ∈ L.saved, KeccakF.WordAt st.data.dmem (stackBelow m0 (L.P + 8) + BitVec.ofNat 64 x.2)
      (m0.regs.get64 x.1)) ∧
    ∀ o ∈ L.bufAt, KeccakF.WordAt st.data.dmem (stackBelow m0 (L.P + 8) + BitVec.ofNat 64 o) buf := by
  have := V.T; have := V.top; have hF := V.F
  have hpfx : upTo bl len <+: upTo bl len := List.prefix_refl _
  refine ⟨fun j hj ↦ ?_, fun x hx ↦ ?_, fun o ho ↦ ?_⟩
  · have ha : (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j := toNat_add_of_lt (by omega)
    rw [B.frame_eq V P hpfx (by omega) (by omega)]
    exact P.same _ fun h ↦ by
      rw [inRange_num (toNat_sub_of_le (by omega)) (by omega), ha] at h; omega
  · refine BytesAt.of_same (P.words x hx) fun j hj ↦ ?_
    simp only [List.length_map, List.length_range] at hj
    have hx2 := hL.saved x hx
    rw [add_add_ofNat]
    exact B.frame_eq V P hpfx (by rw [toNat_add_of_lt (by omega), hF]; omega)
      (by rw [toNat_add_of_lt (by omega), hF]; omega)
  · refine BytesAt.of_same (P.wbuf o ho) fun j hj ↦ ?_
    simp only [List.length_map, List.length_range] at hj
    have ho2 := hL.bufAt o ho
    rw [add_add_ofNat]
    exact B.frame_eq V P hpfx (by rw [toNat_add_of_lt (by omega), hF]; omega)
      (by rw [toNat_add_of_lt (by omega), hF]; omega)

include P in
theorem Tail.match_t (B : Tail L rt S σ buf m0 mp (upTo bl len) st) (ret : BitVec 64) :
    Match (tEnv L m0 st.data ret) (tS L) st.data := by
  have hb := match_ofMachine (m := st.data)
    (regions := [frm L m0, (reg m0 .rdi, L.H), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [L.P + 8 + 8, L.H, 8])
    (known := [(.rsp, .ptr 0 8), (L.rHdr, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨B.rsp.trans frm8.symm, B.hdr.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro j hj
  simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
  rw [B.get_got V P (List.prefix_refl _) hj]
  exact V.got.byte (List.mem_singleton_self _) hj

include P in
/-- **The end** (`bT`, from `tS`): the buffer freed by a tail call of `free` (`bC`, RDI `e`, the
buffer, from the header, a register or the frame) if the header's capacity is not zero, else the return (`bR`). -/
theorem tail_spec (hL : L.Ok) (hdk : DfKept) (hfree : FreeSpec rt S)
    {bT bC bR : List Directive} {kT kR : Nat} {ST SC SR : SState} {lR : Label} {e : Sym}
    (hkT : bT.IsInfixAt Host.prog kT)
    (hxT : exec bT (tS L) = some (ST, .cond (.cmp .eq .W64 (.load 1 L.capOff 8) (.lit 0)) lR))
    (hmT : ST.mem = [])
    (hrT : ∀ r ∈ tailRegs L, ST.reg r = (tS L).reg r ∧ ((tS L).reg r).isSome = true)
    (hlR : Kraken.label! lR = Host.addrOf kR)
    (hkC : bC.IsInfixAt Host.prog (kT + bT.length))
    (hxC : exec bC (tS L) = some (SC, .jump "free")) (hmC : SC.mem = [])
    (hrspC : SC.reg .rsp = some (.ptr 0 ((L.P + 8 + 0 : Nat) : Int)))
    (hrdiC : SC.reg .rdi = some e)
    (hsC : ∀ x ∈ L.saved, SC.reg x.1 = some (.load 0 x.2 8))
    (heC : ∀ x ∈ L.tregs, x.2 = .entry → SC.reg x.1 = some (.reg x.1))
    (he : ∀ m : MachineData, (∀ j < L.H, m.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) =
        m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j)) →
      (∀ x ∈ L.tregs, m.regs.get64 x.1 = x.2.val m0 buf x.1) →
      (∀ o ∈ L.bufAt, KeccakF.WordAt m.dmem (stackBelow m0 (L.P + 8) + BitVec.ofNat 64 o) buf) →
      e.eval (tEnv L m0 m 0) = buf)
    (hkR : bR.IsInfixAt Host.prog kR)
    (hxR : exec bR (tS L) = some (SR, .ret (.load 0 (L.P + 8) 8))) (hmR : SR.mem = [])
    (hrspR : SR.reg .rsp = some (.ptr 0 ((L.P + 8 + 8 : Nat) : Int)))
    (hsR : ∀ x ∈ L.saved, SR.reg x.1 = some (.load 0 x.2 8))
    (heR : ∀ x ∈ L.tregs, x.2 = .entry → SR.reg x.1 = some (.reg x.1))
    (B : Tail L rt S σ buf m0 mp (upTo bl len) st) (hpc : st.pc = Host.addrOf kT) :
    Eventually (step1 Host.exe) (Done L rt S σ cap0 buf len nOut bl m0) st := by
  have hpfx : upTo bl len <+: upTo bl len := List.prefix_refl _
  have hwf := V.wf_t (B.kept P) (List.prefix_refl _) (st := st) 0
  have hm := B.match_t V P 0
  have := V.T; have := V.top
  obtain ⟨hret, hwords, hbufw⟩ := B.frame_words V P hL
  obtain ⟨σ', hf0, hl0⟩ := B.frame0 V P
  refine test_block hdk hkT hxT hwf hm rfl hmT hpc fun st1 hm1 hd1 hpc1 hdf1 ↦ ?_
  have hcap : (SBool.cmp .eq .W64 (.load 1 L.capOff 8) (.lit 0)).eval (tEnv L m0 st.data 0) =
      (cap0 == 0) := by
    have : (tEnv L m0 st.data 0).load 1 L.capOff 8 = cap0 :=
      KeccakF.load_of_wordAt (B.word_hdr V P hpfx hL.cap V.wcap)
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, this]
    rfl
  rw [hcap] at hpc1
  -- `bT` keeps `tailRegs` and writes nothing.
  have B1 : Tail L rt S σ buf m0 mp (upTo bl len) st1 :=
    B.keep (fun r hr ↦ reg_kept hm hm1 (hrT r hr).1 (hrT r hr).2) hd1 hdf1
  have hwf1 := V.wf_t (B1.kept P) (List.prefix_refl _) (st := st1) 0
  have hm1t := B1.match_t V P 0
  have hst : StackOk m0 (L.P + 8) := StackOk.mono V.pre.1 (by omega)
  have hw1 : ∀ x ∈ L.saved, (tEnv L m0 st1.data 0).load 0 x.2 8 = m0.regs.get64 x.1 := fun x hx ↦
    KeccakF.load_of_wordAt (by
      show KeccakF.WordAt st1.data.dmem _ _
      rw [hd1]
      exact hwords x hx)
  have hsaved : ∀ {m : MachineData} {Sx : SState}, Match (tEnv L m0 st1.data 0) Sx m →
      (∀ x ∈ L.saved, Sx.reg x.1 = some (.load 0 x.2 8)) →
      (∀ x ∈ L.tregs, x.2 = .entry → Sx.reg x.1 = some (.reg x.1)) →
      ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r := by
    intro m Sx hmx hs hen r hr
    rcases hL.cover r hr with ⟨o, ho⟩ | hx
    · rw [hmx.regs _ _ (hs _ ho)]
      exact hw1 _ ho
    · rw [hmx.regs _ _ (hen _ hx rfl)]
      exact B1.regs _ hx
  have hmem1 : ∀ j < 8, st1.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by rw [hd1]; exact hret j hj
  by_cases hc : cap0 = 0
  · -- No buffer: return.
    simp only [hc, beq_self_eq_true, ↓reduceIte] at hpc1
    rw [hlR] at hpc1
    refine df_then hdk (exec_at (R := fun st' ↦ Match (tEnv L m0 st1.data 0) SR st'.data ∧
        PcOk (tEnv L m0 st1.data 0) (.ret (.load 0 (L.P + 8) 8)) (Host.addrOf (kR + bR.length)) st') hkR hxR
      hwf1 (fun _ h ↦ by cases h) hpc1 hm1t fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ .done _ ?_
    have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq hwf1 hmR).trans hd1
    refine ⟨?_, ?_, σ', RtPostFree.of_frame (hsaved hm2 hsR heR)
      ((hf0.congr hd2).mono (fun _ h ↦ h) fun q h ↦ ?_) (fun _ h ↦ h), ?_, hdf2.trans (hdf1.trans B.df)⟩
    · simp only [PcOk] at hpc2
      rw [hpc2]
      exact load_ret (F := L.P + 8) (rest := [(reg m0 .rdi, L.H), (gotAddr "free", 8)]) hst hmem1
    · show st2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ hrspR]
      exact frame_rsp (rest := [(reg m0 .rdi, L.H), (gotAddr "free", 8)]) (L.P + 8) 8
    · obtain ⟨b, hb, h⟩ := h
      exact ⟨b, List.mem_append_left _ hb, h⟩
    · show _ = eraseAll (upTo bl len ++ outl cap0 buf nOut) σ.live
      rw [outl_zero hc, List.append_nil, hl0]
  · -- The tail call of `free` on the buffer.
    simp only [beq_iff_eq, hc, ↓reduceIte] at hpc1
    refine df_then hdk (exec_at (R := fun st' ↦ Match (tEnv L m0 st1.data 0) SC st'.data ∧
        PcOk (tEnv L m0 st1.data 0) (.jump "free") (Host.addrOf (kT + bT.length + bC.length)) st')
      hkC hxC hwf1 (fun _ h ↦ by cases h) hpc1 hm1t fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
    have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq hwf1 hmC).trans hd1
    have ersp : rspOf st2.data = rspOf m0 := by
      show st2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ hrspC]
      exact (frame_rsp (rest := [(reg m0 .rdi, L.H), (gotAddr "free", 8)]) (L.P + 8) 0).trans
        (BitVec.add_zero _)
    have erdi : reg st2.data .rdi = buf := by
      show st2.data.regs.get64 .rdi = _
      rw [hm2.regs .rdi _ hrdiC]
      exact he st1.data (fun j hj ↦ B1.get_hdr V P hpfx hj) B1.regs fun o ho ↦ by rw [hd1]; exact hbufw o ho
    have hf2 := hf0.congr hd2
    have hpre : RtPre rt S σ' st2.data :=
      RtPre.of_frame V.pre hf2 ersp (by omega) fun a h ↦ V.blocks_off hpfx h
    have hOd : (buf, nOut) ∉ upTo bl len := by
      rcases Nat.eq_zero_or_pos len with h0 | h0
      · rw [h0, upTo_zero]; exact List.not_mem_nil
      · exact (V.out h0).2.2.2
    simp only [PcOk] at hpc2
    refine free_call_off (n := nOut) hfree hpc2 hpre (hdf2.trans (hdf1.trans B.df))
      (by rw [erdi, hl0]; exact mem_eraseAll (V.outLive hc) hOd)
      (fun i hi h ↦ V.live_off (V.outLive hc) (a := buf + BitVec.ofNat 64 i) (inRange_lt hi) (by
        rw [erdi, scratchRet_iff (by rw [ersp]; omega) (by rw [ersp]; omega), ersp] at h
        rw [scratchRet_iff V.T V.top]
        omega))
      fun st3 σ'' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 _ ↦ .done _ ⟨?_, ?_, σ'', RtPostFree.of_frame
        (fun r hr ↦ (hsv3 r hr).trans (hsaved hm2 hsC heC r hr))
        ((hf2.trans hf3).mono (fun q hq ↦ ?_) fun q hq ↦ ?_) (fun _ h ↦ h), ?_, hdf3⟩
    · rw [hpc3]
      exact retOf_congr ersp fun j hj ↦ by rw [hd2]; exact hret j hj
    · rw [hrsp3, ersp]
    · rcases hq with hq | hq
      · exact hq
      · rw [scratch_iff (by rw [ersp]; omega), ersp] at hq
        rw [scratch_iff V.T]
        omega
    · rcases hq with ⟨b, hb, h⟩ | hq
      · exact ⟨b, List.mem_append_left _ hb, h⟩
      · rw [erdi] at hq
        refine ⟨(buf, nOut), List.mem_append_right _ ?_, hq⟩
        rw [outl_ne hc]
        exact List.mem_singleton_self _
    · rw [hl3, erdi, hl0, outl_ne hc, eraseAll_concat]

/-! ## The loop and the entry -/

omit V in
/-- **The slots, from slot `i` on**, then the end, from a slot's drop (`slot`), the move to the next
slot (`next`) and the end (`tail`). -/
theorem loop_spec {kH kN kT : Nat} {R : MachineState → Prop}
    (slot : ∀ i st, Body L rt S σ buf q len bl m0 mp i (upTo bl i) st → st.pc = Host.addrOf kH →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf kN ∧
        Body L rt S σ buf q len bl m0 mp i (upTo bl (i + 1)) st') st)
    (next : ∀ i st, Body L rt S σ buf q len bl m0 mp i (upTo bl (i + 1)) st → st.pc = Host.addrOf kN →
      Eventually (step1 Host.exe) (fun st' ↦
        (i + 1 = len ∧ st'.pc = Host.addrOf kT ∧ Tail L rt S σ buf m0 mp (upTo bl len) st') ∨
        (i + 1 < len ∧ st'.pc = Host.addrOf kH ∧
          Body L rt S σ buf q len bl m0 mp (i + 1) (upTo bl (i + 1)) st')) st)
    (tail : ∀ st, Tail L rt S σ buf m0 mp (upTo bl len) st → st.pc = Host.addrOf kT →
      Eventually (step1 Host.exe) R st) :
    ∀ n i (st : MachineState), len - i = n → Body L rt S σ buf q len bl m0 mp i (upTo bl i) st →
      st.pc = Host.addrOf kH → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro i st hn B _; have := B.il; omega
  | succ n ih =>
    intro i st hn B hpc
    refine Eventually.bind (slot i st B hpc) fun st1 ⟨hpc1, B1⟩ ↦ ?_
    refine Eventually.bind (next i st1 B1 hpc1) fun st2 h ↦ ?_
    rcases h with ⟨-, hpc2, T2⟩ | ⟨-, hpc2, B2⟩
    · exact tail st2 T2 hpc2
    · exact ih (i + 1) st2 (by omega) B2 hpc2

end

/-- **The entry**: the pushes, the buffer's words in the frame, and the header's registers (`b0`,
from `eS`), its exit to the end
(`kT`) iff there are no slots; else the cursor, the count and `free` (`b1`), on to the first slot
(`kH`). The continuations `tail` and `body` take the run from there. -/
theorem entry_spec (hL : L.Ok) (hdk : DfKept) (V : Pre L rt S σ cap0 buf q len nOut bl m0)
    {b0 b1 : List Directive} {k0 kH kT : Nat} {S0 S1 : SState} {c0 : SBool} {lT lH : Label} {ec eu : Sym}
    (hk0 : b0.IsInfixAt Host.prog k0) (hx0 : exec b0 (eS L) = some (S0, .cond c0 lT))
    (hfind : ∀ x ∈ L.saved, ∀ j < 8, findWrite 0 (x.2 + j) S0.mem = some (.reg x.1, j))
    (hwr : ∀ w ∈ S0.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ L.P + 8)
    (hfindB : ∀ o ∈ L.bufAt, ∃ v : Sym, (∀ j < 8, findWrite 0 (o + j) S0.mem = some (v, j)) ∧
      v.eval (tEnv L m0 m0 0) = buf)
    (hrsp0 : S0.reg .rsp = some (.ptr 0 8)) (hhdr0 : S0.reg L.rHdr = some (.ptr 1 0))
    (htr0 : TregsOk L (tEnv L m0 m0 0) S0 m0 buf)
    (hc0 : c0.eval (tEnv L m0 m0 0) = decide (len = 0)) (hlT : Kraken.label! lT = Host.addrOf kT)
    (hk1 : b1.IsInfixAt Host.prog (k0 + b0.length)) (hx1 : exec b1 S0 = some (S1, .jump lH))
    (hm1 : S1.mem = S0.mem) (hrsp1 : S1.reg .rsp = some (.ptr 0 8))
    (hhdr1 : S1.reg L.rHdr = some (.ptr 1 0)) (htr1 : TregsOk L (tEnv L m0 m0 0) S1 m0 buf)
    (hcnt1 : S1.reg L.rCnt = some ec) (hec : ec.eval (tEnv L m0 m0 0) = BitVec.ofNat 64 len)
    (hcur1 : S1.reg L.rCur = some eu) (heu : eu.eval (tEnv L m0 m0 0) = q + BitVec.ofInt 64 (L.c : Int))
    (hfree1 : S1.reg L.rFree = some (.label "free"))
    (hlH : Kraken.label! lH = Host.addrOf kH) {R : MachineState → Prop}
    (tail : ∀ mp st, Pushed L rt S σ buf m0 mp → Tail L rt S σ buf m0 mp (upTo bl len) st →
      st.pc = Host.addrOf kT → Eventually (step1 Host.exe) R st)
    (body : ∀ mp st, Pushed L rt S σ buf m0 mp → Body L rt S σ buf q len bl m0 mp 0 (upTo bl 0) st →
      st.pc = Host.addrOf kH → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf k0⟩ := by
  have := V.T; have := V.top
  have hwf := V.wf_t (st := ⟨m0, Host.addrOf k0⟩) (fun _ _ h ↦ h) List.nil_prefix 0
  have hm0 : Match (tEnv L m0 m0 0) (eS L) m0 := by
    have hb := match_ofMachine (m := m0) (regions := [frm L m0, (reg m0 .rdi, L.H), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [L.P + 8 + 8, L.H, 8])
      (known := [(.rsp, .ptr 0 ((L.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, L.H), (gotAddr "free", 8)]) (L.P + 8) 0).trans
          (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
    intro j hj
    simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    exact V.got.byte (List.mem_singleton_self _) hj
  refine df_then hdk (exec_then (R := fun st ↦ Match (tEnv L m0 m0 0) S0 st.data ∧
      PcOk (tEnv L m0 m0 0) (.cond c0 lT) (Host.addrOf (k0 + b0.length)) st) hk0 hx0 hwf
    (fun _ h ↦ by cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1', hpc1⟩ hdf1 ↦ ?_
  have hb0 : (tEnv L m0 m0 0).regions[0]? = some (stackBelow m0 (L.P + 8), L.P + 8 + 8) := rfl
  have hF := V.F
  -- After the pushes (`b0`, and `b1`, which writes nothing more): `Pushed`.
  have pushed : ∀ {Sx : SState} {m : MachineData}, Match (tEnv L m0 m0 0) Sx m →
      Sx.mem = S0.mem → Sx.reg .rsp = some (.ptr 0 8) → Pushed L rt S σ buf m0 m := by
    intro Sx m hmx hmem hrsp
    have ersp : rspOf m = rspOf m0 - BitVec.ofNat 64 L.P := by
      show m.regs.get64 .rsp = _
      rw [hmx.regs .rsp _ hrsp]
      exact frm8
    have hso : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 L.P) L.P) := by
      intro a ha
      refine hmx.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ ha ?_
      rw [hmem] at hw'
      obtain ⟨hr, h8, hP⟩ := hwr w hw'
      rw [hr, hb0] at hbs
      cases hbs
      rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)]
      rw [hF] at h1 h2
      omega
    have hkept : Kept m0.dmem m.dmem := hmx.kept hwf
    refine ⟨ersp, hkept, hso, fun x hx ↦ ?_, fun o ho ↦ ?_, RtPre.of_push (j := L.P) (S := S + 8) (σ := σ)
      (show RtPre rt (S + 8 + L.P) σ m0 by rw [show S + 8 + L.P = S + L.P + 8 by omega]; exact V.pre)
      ersp hkept hso⟩
    · exact hmx.bytesAt_write (o := x.2) (n := 8) hb0 (by have := hL.saved x hx; omega)
        (by rw [hmem]; exact hfind x hx)
    · obtain ⟨v, hv, hve⟩ := hfindB o ho
      rw [← hve]
      exact hmx.bytesAt_write (o := o) (n := 8) hb0 (by have := hL.bufAt o ho; omega)
        (by rw [hmem]; exact hv)
  -- The kept registers of a state in the entry's environment.
  have tregs : ∀ {Sx : SState} {m : MachineData}, Match (tEnv L m0 m0 0) Sx m →
      TregsOk L (tEnv L m0 m0 0) Sx m0 buf → ∀ x ∈ L.tregs, m.regs.get64 x.1 = x.2.val m0 buf x.1 := by
    intro Sx m hmx ht x hx
    obtain ⟨v, hv, hve⟩ := ht x hx
    rw [hmx.regs _ _ hv, hve]
  simp only [PcOk] at hpc1
  rw [hc0] at hpc1
  by_cases hz : len = 0
  · -- No slots: to the end.
    simp only [hz, decide_true, ↓reduceIte] at hpc1
    rw [hlT] at hpc1
    have P := pushed hm1' rfl hrsp0
    have T1 : Tail L rt S σ buf m0 st1.data [] st1 :=
      ⟨P.rsp, by rw [hm1'.regs _ _ hhdr0]; exact BitVec.add_zero _, tregs hm1' htr0, hdf1.trans V.df, σ,
        Frame.refl P.pre, rfl⟩
    exact tail st1.data st1 P (by rw [hz, upTo_zero]; exact T1) hpc1
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    -- `b1`: the cursor, the count, `free`; on to the first slot.
    refine df_then hdk (exec_at (R := fun st' ↦ Match (tEnv L m0 m0 0) S1 st'.data ∧
        PcOk (tEnv L m0 m0 0) (.jump lH) (Host.addrOf (k0 + b0.length + b1.length)) st') hk1 hx1
      hwf (fun _ h ↦ by cases h) hpc1 hm1' fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
    simp only [PcOk] at hpc2
    rw [hlH] at hpc2
    have P := pushed hm2 hm1 hrsp1
    refine body st2.data st2 P
      { rsp := P.rsp
        hdr := by rw [hm2.regs _ _ hhdr1]; exact BitVec.add_zero _
        regs := tregs hm2 htr1
        df := hdf2.trans (hdf1.trans V.df)
        frame := ⟨σ, Frame.refl P.pre, rfl⟩
        cnt := by rw [hm2.regs _ _ hcnt1, hec, Nat.sub_zero]
        cur := by rw [hm2.regs _ _ hcur1, heu, sb, Nat.mul_zero, BitVec.add_zero]
        free := by rw [hm2.regs _ _ hfree1]; rfl
        pfx := List.nil_prefix
        il := Nat.pos_of_ne_zero hz } hpc2

/-! ## A `Vec`'s header -/

section
variable {cap0 p lenBV : BitVec 64} (V : VecPre L rt S σ cap0 p lenBV nOut bl m0)
include V

theorem VecPre.ep : (tEnv L m0 m0 0).load 1 8 8 = p := KeccakF.load_of_wordAt V.wptr

theorem VecPre.elen : (tEnv L m0 m0 0).load 1 16 8 = lenBV := KeccakF.load_of_wordAt V.wlen

/-- The test of a `Vec`'s length: no slots iff it is zero. -/
theorem VecPre.len_test :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval (tEnv L m0 m0 0) =
      decide (lenBV.toNat = 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, V.elen, BitVec.and_self]
  by_cases h : lenBV = 0#64
  · subst h
    rfl
  · have : lenBV.toNat ≠ 0 := fun e ↦ h (BitVec.eq_of_toNat_eq (by simpa using e))
    rw [decide_eq_false this]
    exact beq_false_of_ne h

end

end

end ProverX64V3Clmul.KeccakGkr.SlotDrop
