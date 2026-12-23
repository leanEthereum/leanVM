module

public import ProverX64V3Clmul.KeccakGkr.DropSlots
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Field.BitFoldBitFoldVec
public meta import Bridge.ProverX64V3Clmul.Code.Field.BitFoldBitFoldVec

/-!
# The drop of a `Vec<BitFold>` (x86-64)

`core::ptr::drop_glue::<Vec<primitives_x86v3clmul::bit_fold::BitFold>>`, ingested as
`ProverX64V3Clmul.Field.BitFoldBitFoldVec`. The vector at RDI is its capacity, buffer and length;
each `BitFold` is 56 bytes, its byte tables' vector at byte `0` and its nibble entries' at byte `24`
(`Contract.lean`). The function saves five callee-saved registers and loads the buffer (RBX) and the
length (R15) (`b0`), takes R12 32 bytes into the first `BitFold` and `free`'s address into R13
(`b1`), then for each `BitFold` (`b4`) frees each vector's buffer whose capacity is not zero by
`callq *%r13` (`b5`, `b6`, `b7`, `b8`), and moves on (`b3`); last it frees the buffer by a tail
call (`b10`) if its capacity is not zero (`b9`), else returns (`b11`). `b2` is the loop's
alignment, never run.

`drop_vec_spec` proves the whole function under `FreeSpec`: it returns with the runtime's `RtPost`
for a stack budget of `S + 48` bytes, the blocks the `BitFold`s free (`upTo`) and the buffer given
back and no longer live.

The proof is `KeccakGkr.DropVec`'s: after the pushes (`Pushed`), each `BitFold`'s drop from a `Body`
state, which records RSP, the loop's registers and the run's effect since the pushes, a `Frame` that
gives back the blocks freed so far, a prefix of `upTo`. Memory a run has not given back keeps its
entry value (`Tail.get_eq`).
-/

namespace ProverX64V3Clmul.BitFold.DropVec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Field.BitFoldBitFoldVec
open ProverX64V3Clmul.KeccakGkr.DropSkipBlock (VecBuf)
open ProverX64V3Clmul.KeccakGkr.DropSlots (vbl vbl_zero vbl_ne not_mem_of_prefix)

@[expose] public section

/-- A `BitFold`'s two vectors: its byte tables' and its nibble entries'. -/
structure ElemV where
  tab : VecBuf
  nib : VecBuf

/-- The blocks a `BitFold`'s drop frees, in order. -/
def ElemV.blocks (e : ElemV) : List (BitVec 64 × Nat) := vbl e.tab ++ vbl e.nib

/-- The blocks the first `i` `BitFold`s' drops free. -/
def upTo (es : Nat → ElemV) (i : Nat) : List (BitVec 64 × Nat) :=
  (List.range i).flatMap fun j ↦ (es j).blocks

/-- **`BitFold` `i` at `p + 56 i`**: its vectors' capacity and buffer words, and the blocks it
frees live. -/
def ElemOk (σ : RtState) (d : DataMem) (p : BitVec 64) (i : Nat) (e : ElemV) : Prop :=
  let b := p + BitVec.ofNat 64 (56 * i)
  KeccakF.WordAt d (b + BitVec.ofNat 64 0) e.tab.cap ∧ KeccakF.WordAt d (b + BitVec.ofNat 64 8) e.tab.buf ∧
    KeccakF.WordAt d (b + BitVec.ofNat 64 24) e.nib.cap ∧
    KeccakF.WordAt d (b + BitVec.ofNat 64 32) e.nib.buf ∧ ∀ b ∈ e.blocks, b ∈ σ.live

/-- **The `BitFold`s**, `len` of them at the start of the live block `(p, nOut)`, for a drop whose
stack is the `T` bytes below RSP and the return address: each `ElemOk`; the blocks their drops free
distinct and other than the buffer; every live block apart from the stack. -/
structure ElemsPre (σ : RtState) (m : MachineData) (T : Nat) (p : BitVec 64) (len nOut : Nat)
    (es : Nat → ElemV) : Prop where
  ok : ∀ i < len, ElemOk σ m.dmem p i (es i)
  nodup : (upTo es len).Nodup
  out : 0 < len → (p, nOut) ∈ σ.live ∧ 56 * len ≤ nOut ∧ (p, nOut) ∉ upTo es len
  stack : ∀ b ∈ σ.live, Apart b.1 b.2 (rspOf m - BitVec.ofNat 64 T) (T + 8)

/-- The buffer as a list: empty if the vector's capacity is zero. -/
def outl (cap0 p : BitVec 64) (nOut : Nat) : List (BitVec 64 × Nat) :=
  if cap0 = 0 then [] else [(p, nOut)]

/-- **The drop's precondition**, for the runtime `rt` with a stack budget `S` for `free`: the
runtime's precondition with `48` more bytes of stack, the direction flag clear, the vector's 24
bytes at RDI (capacity `cap0`, buffer `p`, length `lenBV`) data memory the runtime does not own,
apart from the stack and from every block the drop frees, and `free`'s GOT slot; the `BitFold`s
(`ElemsPre`), and the buffer live if the capacity is not zero, which it is not if there are
`BitFold`s. -/
structure VecPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cap0 p lenBV : BitVec 64)
    (nOut : Nat) (es : Nat → ElemV) (m : MachineData) : Prop where
  pre : RtPre rt (S + 48) σ m
  df : m.df = false
  hm : Mapped m.dmem (reg m .rdi) 24
  hnw : NoWrap (reg m .rdi) 24
  hap : Apart (reg m .rdi) 24 (rspOf m - BitVec.ofNat 64 (S + 48)) (S + 56)
  hown : ∀ i < 24, ¬ σ.own (reg m .rdi + BitVec.ofNat 64 i)
  got : GotAt m (S + 48) [(reg m .rdi, 24)] ["free"]
  wcap : KeccakF.WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 0) cap0
  wptr : KeccakF.WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 8) p
  wlen : KeccakF.WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 16) lenBV
  sp : ElemsPre σ m (S + 48) p lenBV.toNat nOut es
  outLive : cap0 ≠ 0 → (p, nOut) ∈ σ.live
  outCap : 0 < lenBV.toNat → cap0 ≠ 0
  hdrApart : ∀ b ∈ upTo es lenBV.toNat, Apart b.1 b.2 (reg m .rdi) 24

/-- **The drop's postcondition**: the runtime's `RtPost` with the blocks the `BitFold`s free and the
buffer given back, and the live blocks without them. -/
def VecPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cap0 p lenBV : BitVec 64)
    (nOut : Nat) (es : Nat → ElemV) (m m' : MachineData) : Prop :=
  let ds := upTo es lenBV.toNat ++ outl cap0 p nOut
  ∃ σ', RtPost rt (S + 48) σ σ' (InBlocks ds) m m' ∧ σ'.live = eraseAll ds σ.live ∧ m'.df = false

/-- The stack frame: the 48 bytes below the entry's RSP and the return address. -/
abbrev frm (m0 : MachineData) : BitVec 64 × Nat := (stackBelow m0 48, 56)

/-- `BitFold` `i`'s address. -/
abbrev sb (p : BitVec 64) (i : Nat) : BitVec 64 := p + BitVec.ofNat 64 (56 * i)

/-- The state at entry: region 0 the frame, region 1 the vector, region 2 `free`'s GOT slot. -/
def eS : SState :=
  (init [56, 24, 8] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- The state at a `BitFold`: region 1 its first 48 bytes, R12 32 bytes into it. -/
def hS : SState := init [56, 48] [(.rsp, .ptr 0 8), (.r12, .ptr 1 32), (.r13, .label "free")]

/-- The state at the end: region 1 the vector, at R14, region 2 `free`'s GOT slot. -/
def tS : SState :=
  (init [56, 24, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- The state at the move to the next `BitFold`: no region. -/
def nS : SState := init []

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 tS
sym_part q3 := exec b3 nS
sym_part q4 := exec b4 hS
sym_part q5 := exec b5 hS
sym_part q6 := exec b6 hS
sym_part q7 := exec b7 hS
sym_part q8 := exec b8 hS
sym_part q9 := exec b9 tS
sym_part q10 := exec b10 tS
sym_part q11 := exec b11 tS

public section

/-- The loop's registers. -/
abbrev loopRegs : List Reg64 := [.rsp, .r12, .r13, .r14, .r15, .rbx, .rbp]

/-- The registers the pushes save, and the frame offsets they are saved at. -/
abbrev savedAt : List (Reg64 × Nat) := [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]

theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0))
    label_7 := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 8) ∧ q0.out.reg .r14 = some (.ptr 1 0) ∧
    q0.out.reg .rbx = some (.load 1 8 8) ∧ q0.out.reg .r15 = some (.load 1 16 8) ∧
    q0.out.reg .rbp = some (.reg .rbp) := by decide +kernel
theorem q0_find : ∀ q ∈ savedAt, ∀ j < 8, findWrite 0 (q.2 + j) q0.out.mem = some (.reg q.1, j) := by
  decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 48 := by decide +kernel

theorem q1_exit : q1.exit = .jump label_2 := by decide +kernel
theorem q1_mem : q1.out.mem = [] := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 8) ∧ q1.out.reg .r14 = some (.ptr 1 0) ∧
    q1.out.reg .r12 = some (.bin .add .W64 (.reg .rbx) (.lit 32)) ∧
    q1.out.reg .r13 = some (.label "free") ∧
    ∀ r ∈ [Reg64.rbx, .r15, .rbp], q1.out.reg r = some (.reg r) := by decide +kernel

theorem q3_exit : q3.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)) label_7 :=
  by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_regs : q3.out.reg .r12 = some (.bin .add .W64 (.lit 56) (.reg .r12)) ∧
    q3.out.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.lit 1)) ∧
    ∀ r ∈ [Reg64.rsp, .r13, .r14, .rbx, .rbp], q3.out.reg r = some (.reg r) := by decide +kernel

theorem q4_exit : q4.exit = .cond (.cmp .eq .W64 (.load 1 0 8) (.lit 0)) label_4 := by decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_loop : ∀ r ∈ loopRegs, q4.out.reg r = hS.reg r ∧ (hS.reg r).isSome = true := by decide +kernel

theorem q5_exit : q5.exit = .call "free" := by decide +kernel
theorem q5_mem : q5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q5_regs : q5.out.reg .rsp = some (.ptr 0 0) ∧ q5.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem q5_keeps : keeps hS q5.out = true := by decide +kernel

theorem q6_exit : q6.exit = .cond (.cmp .eq .W64 (.load 1 24 8) (.lit 0)) label_6 := by decide +kernel
theorem q6_mem : q6.out.mem = [] := by decide +kernel
theorem q6_loop : ∀ r ∈ loopRegs, q6.out.reg r = hS.reg r ∧ (hS.reg r).isSome = true := by decide +kernel

theorem q7_exit : q7.exit = .call "free" := by decide +kernel
theorem q7_mem : q7.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q7_regs : q7.out.reg .rsp = some (.ptr 0 0) ∧ q7.out.reg .rdi = some (.load 1 32 8) := by
  decide +kernel
theorem q7_keeps : keeps hS q7.out = true := by decide +kernel

theorem q8_exit : q8.exit = .jump label_6 := by decide +kernel
theorem q8_mem : q8.out.mem = [] := by decide +kernel
theorem q8_loop : ∀ r ∈ loopRegs, q8.out.reg r = hS.reg r ∧ (hS.reg r).isSome = true := by decide +kernel

theorem q9_exit : q9.exit = .cond (.cmp .eq .W64 (.load 1 0 8) (.lit 0)) label_8 := by decide +kernel
theorem q9_mem : q9.out.mem = [] := by decide +kernel
theorem q9_regs : ∀ r ∈ [Reg64.rsp, .r14, .rbx, .rbp], q9.out.reg r = tS.reg r ∧ (tS.reg r).isSome = true :=
  by decide +kernel

theorem q10_exit : q10.exit = .jump "free" := by decide +kernel
theorem q10_mem : q10.out.mem = [] := by decide +kernel
theorem q10_regs : q10.out.reg .rsp = some (.ptr 0 ((48 + 0 : Nat) : Int)) ∧
    q10.out.reg .rdi = some (.reg .rbx) ∧ q10.out.reg .rbp = some (.reg .rbp) ∧
    ∀ q ∈ savedAt, q10.out.reg q.1 = some (.load 0 q.2 8) := by decide +kernel

theorem q11_exit : q11.exit = .ret (.load 0 48 8) := by decide +kernel
theorem q11_mem : q11.out.mem = [] := by decide +kernel
theorem q11_regs : q11.out.reg .rsp = some (.ptr 0 ((48 + 8 : Nat) : Int)) ∧
    q11.out.reg .rbp = some (.reg .rbp) ∧
    ∀ q ∈ savedAt, q11.out.reg q.1 = some (.load 0 q.2 8) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b4Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b6Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b3Offset := by decide +kernel
theorem label_7_eq : label_7Offset = b9Offset := by decide +kernel
theorem label_8_eq : label_8Offset = b11Offset := by decide +kernel

/-! ## Addresses and the blocks freed -/

theorem inRange_eq_add {b a : BitVec 64} {n : Nat} (h : InRange b n a) :
    a = b + BitVec.ofNat 64 (a - b).toNat ∧ (a - b).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem add_add_ofNat (b : BitVec 64) (o j : Nat) :
    b + BitVec.ofNat 64 o + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem upTo_succ (es : Nat → ElemV) (i : Nat) : upTo es (i + 1) = upTo es i ++ (es i).blocks := by
  simp [upTo, List.range_succ, List.flatMap_append]

theorem upTo_prefix (es : Nat → ElemV) {i j : Nat} (h : i ≤ j) : upTo es i <+: upTo es j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [upTo_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

theorem mem_upTo {es : Nat → ElemV} {len : Nat} {b : BitVec 64 × Nat} (h : b ∈ upTo es len) :
    ∃ i < len, b ∈ (es i).blocks := by
  simp only [upTo, List.mem_flatMap, List.mem_range] at h
  exact h

/-- The blocks the drops free are live. -/
theorem ElemsPre.live {σ : RtState} {m : MachineData} {T : Nat} {p : BitVec 64} {len nOut : Nat}
    {es : Nat → ElemV} (P : ElemsPre σ m T p len nOut es) {b : BitVec 64 × Nat}
    (hb : b ∈ upTo es len) : b ∈ σ.live := by
  obtain ⟨i, hi, hb⟩ := mem_upTo hb
  exact (P.ok i hi).2.2.2.2 b hb

end

/-! ## The run -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {cap0 p lenBV : BitVec 64} {nOut : Nat}
  {es : Nat → ElemV} {m0 mp : MachineData}

/-- After the pushes: RSP 40 lower, the saved registers in the frame, nothing else written, and the
runtime's precondition with `S + 8` bytes. -/
structure Pushed (rt : Runtime) (S : Nat) (σ : RtState) (m0 mp : MachineData) : Prop where
  rsp : rspOf mp = rspOf m0 - 40#64
  kept : Kept m0.dmem mp.dmem
  same : SameOutside m0.dmem mp.dmem (InRange (rspOf m0 - 40#64) 40)
  words : ∀ q ∈ savedAt, KeccakF.WordAt mp.dmem (stackBelow m0 48 + BitVec.ofNat 64 q.2) (m0.regs.get64 q.1)
  pre : RtPre rt (S + 8) σ mp

/-- **At the end**, the `BitFold`s done: RSP 40 below the entry's, R14 the vector, RBX the buffer,
RBP the entry's, the direction flag clear, and the run's effect since the pushes a `Frame` that
gives back the blocks `d`. -/
structure Tail (rt : Runtime) (S : Nat) (σ : RtState) (p : BitVec 64) (m0 mp : MachineData)
    (d : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  rsp : rspOf st.data = rspOf m0 - 40#64
  r14 : st.data.regs.get64 .r14 = reg m0 .rdi
  rbx : st.data.regs.get64 .rbx = p
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp
  df : st.data.df = false
  frame : ∃ σ', Frame rt σ σ' (scratch mp (S + 8)) (InBlocks d) mp st.data ∧ σ'.live = eraseAll d σ.live

/-- **In the loop**, at `BitFold` `i` of `len`, the blocks `d` freed (a prefix of `upTo`): `Tail`,
and R15 the `BitFold`s left, R12 32 bytes into `BitFold` `i`, R13 `free`. -/
structure Body (rt : Runtime) (S : Nat) (σ : RtState) (p : BitVec 64) (len : Nat) (es : Nat → ElemV)
    (m0 mp : MachineData) (i : Nat) (d : List (BitVec 64 × Nat)) (st : MachineState) : Prop extends
    Tail rt S σ p m0 mp d st where
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (len - i)
  r12 : st.data.regs.get64 .r12 = sb p i + BitVec.ofInt 64 32
  r13 : st.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec
  pfx : d <+: upTo es len
  il : i < len

section
variable {d : List (BitVec 64 × Nat)} {st : MachineState} {i : Nat}
  (V : VecPre rt S σ cap0 p lenBV nOut es m0) (P : Pushed rt S σ m0 mp)
include V

theorem VecPre.T : S + 48 ≤ (rspOf m0).toNat := V.pre.1.1
theorem VecPre.top : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := V.pre.1.2.1
theorem VecPre.stk : (rspOf m0 - BitVec.ofNat 64 (S + 48)).toNat = (rspOf m0).toNat - (S + 48) :=
  KeccakGkr.toNat_sub_of_le V.T
theorem VecPre.F : (stackBelow m0 48).toNat = (rspOf m0).toNat - 48 :=
  stackBelow_toNat (by have := V.T; omega)

/-- A live block's bytes are off the drop's stack. -/
theorem VecPre.live_off {b : BitVec 64 × Nat} (hb : b ∈ σ.live) {a : BitVec 64}
    (ha : InRange b.1 b.2 a) : ¬ scratchRet m0 (S + 48) a := by
  have hap := V.sp.stack b hb
  have hnw := (V.pre.2.2.1.2.2 b hb).2.1
  unfold Apart NoWrap at *
  rw [V.stk] at hap
  rw [Runtime.inRange_iff hnw] at ha
  rw [scratchRet_iff V.T V.top]
  omega

theorem VecPre.live_mapped {b : BitVec 64 × Nat} (hb : b ∈ σ.live) {a : BitVec 64}
    (ha : InRange b.1 b.2 a) : (m0.dmem.get? a).isSome = true := by
  obtain ⟨e, hi⟩ := inRange_eq_add ha
  rw [e]
  exact (V.pre.2.2.1.2.2 b hb).1 _ hi

theorem VecPre.live_own {b : BitVec 64 × Nat} (hb : b ∈ σ.live) {a : BitVec 64}
    (ha : InRange b.1 b.2 a) : ¬ σ.own a := by
  obtain ⟨e, hi⟩ := inRange_eq_add ha
  rw [e]
  exact V.pre.2.2.1.1 b hb _ hi

/-- The blocks `d`, a prefix of the drop's, hold no byte of the drop's stack. -/
theorem VecPre.blocks_off (hd : d <+: upTo es lenBV.toNat) {a : BitVec 64} (ha : InBlocks d a) :
    ¬ scratchRet m0 (S + 48) a := by
  obtain ⟨b, hb, h⟩ := ha
  exact V.live_off (V.sp.live (hd.subset hb)) h

/-- The bytes of a live block not among `d` are in none of `d`'s. -/
theorem VecPre.live_not_blocks (hd : d <+: upTo es lenBV.toNat) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hbd : b ∉ d) {a : BitVec 64} (ha : InRange b.1 b.2 a) : ¬ InBlocks d a := by
  rintro ⟨c, hc, h⟩
  have hcl := V.sp.live (hd.subset hc)
  have hne : b ≠ c := fun e ↦ hbd (e ▸ hc)
  exact not_inRange_of_apart' (V.pre.2.2.1.2.2 b hb).2.1 (V.pre.2.2.1.2.2 c hcl).2.1
    (apart_of_pairwise V.pre.2.2.1.2.1 hb hcl hne) ha h

/-- The pushes and the calls' stack lie in the drop's stack. -/
theorem VecPre.push_in {a : BitVec 64} (h : InRange (rspOf m0 - 40#64) 40 a) :
    scratchRet m0 (S + 48) a := by
  have := V.T
  have := V.top
  rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at h
  rw [scratchRet_iff V.T V.top]
  omega

include P in
theorem VecPre.scratch_in {a : BitVec 64} (h : scratch mp (S + 8) a) : scratchRet m0 (S + 48) a ∧
    ¬ InRange (rspOf m0 - 40#64) 40 a ∧ (rspOf m0).toNat - (S + 48) ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat - 40 := by
  have := V.T
  have := V.top
  have e : (rspOf mp).toNat = (rspOf m0).toNat - 40 := by
    rw [P.rsp]; exact KeccakGkr.toNat_sub_of_le (by omega)
  rw [scratch_iff (by omega), e] at h
  rw [scratchRet_iff V.T V.top, inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)]
  omega

omit V in
include P in
theorem Tail.kept (B : Tail rt S σ p m0 mp d st) : Kept m0.dmem st.data.dmem := by
  obtain ⟨σ', hf, -⟩ := B.frame
  exact fun a h ↦ hf.1 a (P.kept a h)

include P in
/-- **Memory a run has not given back**: a byte the runtime does not own, off the drop's stack, in
none of the blocks freed, keeps its entry value. -/
theorem Tail.get_eq (B : Tail rt S σ p m0 mp d st) {a : BitVec 64} (ho : ¬ σ.own a)
    (hs : ¬ scratchRet m0 (S + 48) a) (hb : ¬ InBlocks d a) (hm : (m0.dmem.get? a).isSome = true) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨σ', hf, -⟩ := B.frame
  rw [hf.get_eq ho (fun h ↦ hs (V.scratch_in P h).1) hb (P.kept a hm)]
  exact P.same a fun h ↦ hs (V.push_in h)

include P in
/-- The frame's bytes keep their values since the pushes. -/
theorem Tail.frame_eq (B : Tail rt S σ p m0 mp d st) (hd : d <+: upTo es lenBV.toNat) {a : BitVec 64}
    (ha : (rspOf m0).toNat - 40 ≤ a.toNat) (ha' : a.toNat < (rspOf m0).toNat + 8) :
    st.data.dmem.get? a = mp.dmem.get? a := by
  have hT := V.T
  have hsr : scratchRet m0 (S + 48) a := by rw [scratchRet_iff V.T V.top]; omega
  obtain ⟨σ', hf, -⟩ := B.frame
  refine hf.get_eq (V.pre.2.2.2.1 a hsr) (fun h ↦ ?_) (fun h ↦ V.blocks_off hd h hsr) (P.kept a ?_)
  · have := (V.scratch_in P h).2.2.2
    omega
  · have := V.pre.1.2.2 ((a - (rspOf m0 - BitVec.ofNat 64 (S + 48))).toNat) (by
      rw [BitVec.toNat_sub, V.stk]; have := a.isLt; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

include P in
/-- A live block's bytes, the block not among those freed, keep their entry values. -/
theorem Tail.get_live (B : Tail rt S σ p m0 mp d st) (hd : d <+: upTo es lenBV.toNat)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hbd : b ∉ d) {a : BitVec 64} (ha : InRange b.1 b.2 a) :
    st.data.dmem.get? a = m0.dmem.get? a :=
  B.get_eq V P (V.live_own hb ha) (V.live_off hb ha) (V.live_not_blocks hd hb hbd ha)
    (V.live_mapped hb ha)

include P in
/-- The vector's bytes keep their entry values. -/
theorem Tail.get_hdr (B : Tail rt S σ p m0 mp d st) (hd : d <+: upTo es lenBV.toNat) {j : Nat}
    (hj : j < 24) :
    st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) := by
  have hnw := V.hnw
  have hap := V.hap
  unfold NoWrap Apart at *
  rw [V.stk] at hap
  have ha : (reg m0 .rdi + BitVec.ofNat 64 j).toNat = (reg m0 .rdi).toNat + j := toNat_add_of_lt (by omega)
  refine B.get_eq V P (V.hown j hj) (fun h ↦ ?_) (fun ⟨b, hb, h⟩ ↦ ?_) (V.hm j hj)
  · rw [scratchRet_iff V.T V.top, ha] at h
    omega
  · have hbl := V.sp.live (hd.subset hb)
    have hba := V.hdrApart b (hd.subset hb)
    have hbw := (V.pre.2.2.1.2.2 b hbl).2.1
    unfold NoWrap at hbw
    unfold Apart at hba
    rw [Runtime.inRange_iff hbw, ha] at h
    omega

include P in
/-- `free`'s GOT slot keeps its entry value. -/
theorem Tail.get_got (B : Tail rt S σ p m0 mp d st) (hd : d <+: upTo es lenBV.toNat) {j : Nat}
    (hj : j < 8) :
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) := by
  obtain ⟨-, hnw, hgs, -⟩ := V.got.1 "free" (List.mem_singleton_self _)
  unfold NoWrap at hnw
  unfold Apart at hgs
  rw [V.stk] at hgs
  have ha : (gotAddr "free" + BitVec.ofNat 64 j).toNat = (gotAddr "free").toNat + j :=
    toNat_add_of_lt (by omega)
  refine B.get_eq V P ((V.pre.2.2.2.2.1.1 "free" (by decide)).2.2 j hj) (fun h ↦ ?_)
    (fun ⟨b, hb, h⟩ ↦ V.pre.2.2.2.2.1.2.1 b (V.sp.live (hd.subset hb)) "free" (by decide) j hj h)
    (V.got.mapped (List.mem_singleton_self _) j hj)
  rw [scratchRet_iff V.T V.top, ha] at h
  omega

/-! ## The environments -/

omit V [Host] in
theorem frm8 [Kraken.Labels] : stackBelow m0 48 + BitVec.ofInt 64 8 = rspOf m0 - 40#64 := by
  unfold stackBelow
  rw [show BitVec.ofInt 64 8 = 8#64 by decide]
  bv_omega

/-- The frame is data memory. -/
theorem VecPre.frm_mapped (hk : Kept m0.dmem st.data.dmem) : Mapped st.data.dmem (stackBelow m0 48) 56 :=
  fun j hj ↦ hk _ (by
    have := V.pre.1.2.2 (S + j) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (S + 48) + BitVec.ofNat 64 (S + j) =
      stackBelow m0 48 + BitVec.ofNat 64 j from BitVec.eq_of_toNat_eq (by
        have := V.T; have := V.top
        rw [toNat_add_of_lt (by rw [V.stk]; omega), V.stk, toNat_add_of_lt (by rw [V.F]; omega), V.F]
        omega)] at this)

theorem VecPre.frm_noWrap : NoWrap (stackBelow m0 48) 56 := by
  unfold NoWrap; rw [V.F]; have := V.T; have := V.top; omega

/-- The buffer, when there are `BitFold`s. -/
theorem VecPre.out (hi : i < lenBV.toNat) :
    (p, nOut) ∈ σ.live ∧ 56 * lenBV.toNat ≤ nOut ∧ p.toNat + nOut ≤ 2 ^ 64 ∧
      Apart p nOut (rspOf m0 - BitVec.ofNat 64 (S + 48)) (S + 56) :=
  let h := V.sp.out (by omega)
  ⟨h.1, h.2.1, (V.pre.2.2.1.2.2 _ h.1).2.1, V.sp.stack _ h.1⟩

theorem VecPre.sb_toNat (hi : i < lenBV.toNat) : (sb p i).toNat = p.toNat + 56 * i := by
  obtain ⟨-, h1, h2, -⟩ := V.out hi
  exact toNat_add_of_lt (by omega)

/-- A byte of `BitFold` `i`'s first 48 is in the buffer. -/
theorem VecPre.slot_in (hi : i < lenBV.toNat) {j : Nat} (hj : j < 48) :
    InRange (p, nOut).1 (p, nOut).2 (sb p i + BitVec.ofNat 64 j) := by
  obtain ⟨-, h1, h2, -⟩ := V.out hi
  have := V.sb_toNat hi
  show InRange p nOut _
  rw [Runtime.inRange_iff (by omega), toNat_add_of_lt (by omega)]
  omega

/-- The environment at a `BitFold`. -/
abbrev hEnv (m0 : MachineData) (p : BitVec 64) (i : Nat) (m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm m0, (sb p i, 48)] (fun _ ↦ 0) ret

/-- The environment at the end. -/
abbrev tEnv (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm m0, (reg m0 .rdi, 24), (gotAddr "free", 8)] (fun _ ↦ 0) ret

theorem VecPre.wf_h (hi : i < lenBV.toNat) (hk : Kept m0.dmem st.data.dmem) (ret : BitVec 64) :
    (hEnv m0 p i st.data ret).WF := by
  obtain ⟨hO, h1, h2, hap⟩ := V.out hi
  have hsb := V.sb_toNat hi
  have := V.T; have := V.top; have hF := V.F
  unfold Apart at hap
  rw [V.stk] at hap
  refine Env.wf_of ⟨⟨V.frm_mapped hk, V.frm_noWrap⟩, ⟨fun j hj ↦ hk _ ?_, ?_⟩, trivial⟩
    (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  · obtain ⟨e, hjn⟩ := inRange_eq_add (V.slot_in hi hj)
    rw [e]
    exact (V.pre.2.2.1.2.2 _ hO).1 _ hjn
  · unfold NoWrap; rw [hsb]; omega
  · rw [List.mem_singleton] at he
    subst he
    show Apart (stackBelow m0 48) 56 (sb p i) 48
    unfold Apart
    rw [hF, hsb]
    omega

theorem VecPre.wf_t (hk : Kept m0.dmem st.data.dmem) (ret : BitVec 64) : (tEnv m0 st.data ret).WF := by
  obtain ⟨-, hgnw, hgs, hga⟩ := V.got.1 "free" (List.mem_singleton_self _)
  have hgo := hga _ (List.mem_singleton_self _)
  have := V.T; have := V.top; have hF := V.F
  have hap := V.hap
  have hnw := V.hnw
  dsimp only at hgo
  unfold Apart at hap hgs hgo
  unfold NoWrap at hnw hgnw
  rw [V.stk] at hap hgs
  refine Env.wf_of ⟨⟨V.frm_mapped hk, V.frm_noWrap⟩, ⟨fun j hj ↦ hk _ (V.hm j hj), V.hnw⟩,
    ⟨fun j hj ↦ hk _ (V.got.mapped (List.mem_singleton_self _) j hj), hgnw⟩, trivial⟩
    (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
  · rcases List.mem_cons.mp he with rfl | he
    · show Apart (stackBelow m0 48) 56 (reg m0 .rdi) 24
      unfold Apart; rw [hF]; omega
    · rw [List.mem_singleton] at he
      subst he
      show Apart (stackBelow m0 48) 56 (gotAddr "free") 8
      unfold Apart; rw [hF]; omega
  · rw [List.mem_singleton] at he
    subst he
    show Apart (reg m0 .rdi) 24 (gotAddr "free") 8
    unfold Apart; omega

/-! ## The states -/

theorem VecPre.scratchRet_mp {a : BitVec 64} (hr : rspOf mp = rspOf m0 - 40#64)
    (h : scratchRet mp (S + 8) a) : scratchRet m0 (S + 48) a := by
  have := V.T; have := V.top
  have e : (rspOf mp).toNat = (rspOf m0).toNat - 40 := by
    rw [hr]; exact KeccakGkr.toNat_sub_of_le (by omega)
  rw [scratchRet_iff (by omega) (by omega), e] at h
  rw [scratchRet_iff V.T V.top]
  omega

omit V in
theorem Body.match_h (B : Body rt S σ p lenBV.toNat es m0 mp i d st) (ret : BitVec 64) :
    Match (hEnv m0 p i st.data ret) hS st.data :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨B.rsp.trans frm8.symm, B.r12, B.r13, trivial⟩ trivial trivial trivial

include P in
/-- A word of `BitFold` `i` in the environment at it. -/
theorem Body.load_slot (B : Body rt S σ p lenBV.toNat es m0 mp i d st) {o : Nat} (ho : o + 8 ≤ 48)
    {w : BitVec 64} (hw : KeccakF.WordAt m0.dmem (sb p i + BitVec.ofNat 64 o) w)
    {env : Env} (henv : env.mem0 = st.data.dmem) (hb : env.base 1 = sb p i) : env.load 1 o 8 = w := by
  obtain ⟨hO, -, -, -⟩ := V.out B.il
  have hOd : (p, nOut) ∉ d := fun h ↦ (V.sp.out (by have := B.il; omega)).2.2 (B.pfx.subset h)
  refine KeccakF.load_of_wordAt ?_
  rw [henv, hb]
  refine BytesAt.of_same hw fun j hj ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  rw [add_add_ofNat]
  exact B.get_live V P B.pfx hO hOd (V.slot_in B.il (by omega))

omit V in
/-- **A block without writes that keeps the loop's registers**: `Body` after it. -/
theorem Body.test (hdk : DfKept) (B : Body rt S σ p lenBV.toNat es m0 mp i d st) {env : Env}
    {S0 S' : SState} {bt : List Directive} {kt : Nat} {c : SBool} {l : Label} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt S0 = some (S', .cond c l)) (hwf : env.WF)
    (hm : Match env S0 st.data) (hd : st.data.dmem = env.mem0) (hmem : S'.mem = [])
    (hregs : ∀ r ∈ loopRegs, S'.reg r = S0.reg r ∧ (S0.reg r).isSome = true)
    (hpc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Body rt S σ p lenBV.toNat es m0 mp i d st' →
      st'.pc = (if c.eval env then Kraken.label! l else Host.addrOf (kt + bt.length)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine test_block hdk hk hx hwf hm hd hmem hpc fun st' hm' hd' hpc' hdf' ↦ ?_
  have hr : ∀ r ∈ loopRegs, st'.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
    reg_kept hm hm' (hregs r hr).1 (hregs r hr).2
  obtain ⟨σ', hf, hl⟩ := B.frame
  refine cont st' ⟨⟨?_, ?_, ?_, ?_, ?_, σ', hf.congr hd', hl⟩, ?_, ?_, ?_, B.pfx, B.il⟩ hpc'
  · exact (hr .rsp (by simp)).trans B.rsp
  · exact (hr .r14 (by simp)).trans B.r14
  · exact (hr .rbx (by simp)).trans B.rbx
  · exact (hr .rbp (by simp)).trans B.rbp
  · exact hdf'.trans B.df
  · exact (hr .r15 (by simp)).trans B.r15
  · exact (hr .r12 (by simp)).trans B.r12
  · exact (hr .r13 (by simp)).trans B.r13

include P in
/-- **A block that calls `free` on the next block `b`**, its only write the return address in the
frame's first 8 bytes: `Body` after it, with `b` freed. -/
theorem Body.call (hdk : DfKept) (hfree : FreeSpec rt S) (B : Body rt S σ p lenBV.toNat es m0 mp i d st)
    {env : Env} {S0 S' : SState} {bc : List Directive} {kc : Nat} {b : BitVec 64 × Nat} {dv : Sym}
    {R : MachineState → Prop}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc S0 = some (S', .call "free")) (hwf : env.WF)
    (hret : env.ret = (Host.addrOf (kc + bc.length)).toBitVec) (hm : Match env S0 st.data)
    (hd : st.data.dmem = env.mem0) (h0 : env.regions[0]? = some (frm m0))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hkeep : keeps S0 S' = true) (hrdi : S'.reg .rdi = some dv) (hdv : dv.eval env = b.1)
    (hpc : st.pc = Host.addrOf kc) (hl : b ∈ eraseAll d σ.live) (hp : d ++ [b] <+: upTo es lenBV.toNat)
    (cont : ∀ st3, Body rt S σ p lenBV.toNat es m0 mp i (d ++ [b]) st3 →
      st3.pc = Host.addrOf (kc + bc.length) → Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨σ', hf, hlv⟩ := B.frame
  have hpre : RtPre rt (S + 8) σ' st.data := RtPre.of_frame P.pre hf (B.rsp.trans P.rsp.symm) le_rfl
    fun a h hs ↦ V.blocks_off B.pfx h (V.scratchRet_mp P.rsp hs)
  have hb0 : env.base 0 = stackBelow m0 48 := Env.base_eq h0
  have := V.T; have := V.top; have hF := V.F
  have hst : (rspOf st.data - 8#64).toNat = (rspOf m0).toNat - 48 := by
    rw [B.rsp, KeccakGkr.toNat_sub_of_le (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega),
      KeccakGkr.toNat_sub_of_le (by omega)]
    omega
  refine block_call_free (n := b.2) hdk hfree hk hx hwf hret hm hd hrsp ?_ ?_ hkeep hrdi hdv hpc hpre
    B.df (by rw [hlv]; exact hl) fun st3 σ'' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 ↦
      cont st3 ⟨⟨hrsp3.trans B.rsp, (hsv3.1 .r14 rfl).trans B.r14, (hsv3.1 .rbx rfl).trans B.rbx,
        (hsv3.1 .rbp rfl).trans B.rbp, hdf3, σ'', (hf.trans hf3).mono
        (fun q hq ↦ hq.elim id fun h ↦ by rwa [scratch_congr (B.rsp.trans P.rsp.symm)] at h)
        (fun q hq ↦ InBlocks.concat hq), by rw [hl3, hlv, eraseAll_concat]⟩,
        (hsv3.1 .r15 rfl).trans B.r15, (hsv3.1 .r12 rfl).trans B.r12, (hsv3.1 .r13 rfl).trans B.r13,
        hp, B.il⟩ hpc3
  · show env.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, B.rsp]
    unfold stackBelow
    rw [show BitVec.ofInt 64 0 = 0#64 by decide]
    bv_omega
  · rintro a ⟨w, hw, b', sz, hbs, h1, h2⟩
    rw [hmem, List.mem_singleton] at hw
    subst hw
    rw [h0] at hbs
    cases hbs
    simp only at h1 h2
    rw [inRange_num hst (by omega)]
    rw [hF] at h1 h2
    omega

omit V in
/-- **A block without writes ending in a jump that keeps the loop's registers**: `Body` after it. -/
theorem Body.jump (hdk : DfKept) (B : Body rt S σ p lenBV.toNat es m0 mp i d st) {env : Env}
    {S0 S' : SState} {bt : List Directive} {kt : Nat} {l : Label} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt S0 = some (S', .jump l)) (hwf : env.WF)
    (hm : Match env S0 st.data) (hd : st.data.dmem = env.mem0) (hmem : S'.mem = [])
    (hregs : ∀ r ∈ loopRegs, S'.reg r = S0.reg r ∧ (S0.reg r).isSome = true)
    (hpc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Body rt S σ p lenBV.toNat es m0 mp i d st' → st'.pc = Kraken.label! l →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine jump_block hdk hk hx hwf hm hd hmem hpc fun st' hm' hd' hpc' hdf' ↦ ?_
  have hr : ∀ r ∈ loopRegs, st'.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
    reg_kept hm hm' (hregs r hr).1 (hregs r hr).2
  obtain ⟨σ', hf, hl⟩ := B.frame
  refine cont st' ⟨⟨?_, ?_, ?_, ?_, ?_, σ', hf.congr hd', hl⟩, ?_, ?_, ?_, B.pfx, B.il⟩ hpc'
  · exact (hr .rsp (by simp)).trans B.rsp
  · exact (hr .r14 (by simp)).trans B.r14
  · exact (hr .rbx (by simp)).trans B.rbx
  · exact (hr .rbp (by simp)).trans B.rbp
  · exact hdf'.trans B.df
  · exact (hr .r15 (by simp)).trans B.r15
  · exact (hr .r12 (by simp)).trans B.r12
  · exact (hr .r13 (by simp)).trans B.r13

omit P in
/-- The next block freed: live still, and the blocks freed with it a prefix. -/
theorem VecPre.pfx_call {r : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}
    (h : d ++ b :: r <+: upTo es lenBV.toNat) :
    b ∈ eraseAll d σ.live ∧ d ++ [b] <+: upTo es lenBV.toNat := by
  have hb : b ∈ upTo es lenBV.toNat := h.subset (List.mem_append_right _ List.mem_cons_self)
  refine ⟨mem_eraseAll (V.sp.live hb) (not_mem_of_prefix h V.sp.nodup), ?_⟩
  exact (List.prefix_append (d ++ [b]) r).trans (by simpa using h)

include P in
/-- **A vector of `BitFold` `i`**, from the test of its capacity (`bt`, the word at `o` of region 1)
to the end of the call of `free` on its buffer (`bc`): the buffer freed if the capacity is not
zero. -/
theorem vec_phase (hdk : DfKept) (hfree : FreeSpec rt S) {bt bc : List Directive} {kt kc : Nat}
    {St Sc : SState} {o : Nat} {l : Label} {v : VecBuf} {r : List (BitVec 64 × Nat)}
    (hkt : bt.IsInfixAt Host.prog kt)
    (hxt : exec bt hS = some (St, .cond (.cmp .eq .W64 (.load 1 o 8) (.lit 0)) l)) (hmt : St.mem = [])
    (hlt : ∀ r ∈ loopRegs, St.reg r = hS.reg r ∧ (hS.reg r).isSome = true)
    (hkc : kt + bt.length = kc) (hk : bc.IsInfixAt Host.prog kc)
    (hx : exec bc hS = some (Sc, .call "free")) (hmem : Sc.mem = [⟨0, 0, 8, .retAddr⟩])
    (hrsp : Sc.reg .rsp = some (.ptr 0 0)) (hkeep : keeps hS Sc = true)
    (hrdi : Sc.reg .rdi = some (.load 1 (o + 8) 8)) (ho : o + 16 ≤ 48)
    (hwc : KeccakF.WordAt m0.dmem (sb p i + BitVec.ofNat 64 o) v.cap)
    (hwb : KeccakF.WordAt m0.dmem (sb p i + BitVec.ofNat 64 (o + 8)) v.buf)
    (B : Body rt S σ p lenBV.toNat es m0 mp i d st) (hpc : st.pc = Host.addrOf kt)
    (hpf : v.cap ≠ 0 → d ++ (v.buf, v.n) :: r <+: upTo es lenBV.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ ((v.cap = 0 ∧ st'.pc = Kraken.label! l) ∨
      (v.cap ≠ 0 ∧ st'.pc = Host.addrOf (kc + bc.length))) ∧
      Body rt S σ p lenBV.toNat es m0 mp i (d ++ vbl v) st') st := by
  refine B.test hdk hkt hxt (V.wf_h B.il (B.toTail.kept P) 0) (B.match_h 0) rfl hmt hlt hpc
    fun st1 B1 hpc1 ↦ ?_
  have hcv : (SBool.cmp .eq .W64 (.load 1 o 8) (.lit 0)).eval (hEnv m0 p i st.data 0) = (v.cap == 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64,
      B.load_slot V P (o := o) (by omega) hwc (env := hEnv m0 p i st.data 0) rfl rfl]
    rfl
  rw [hcv] at hpc1
  by_cases hc : v.cap = 0
  · simp only [hc, beq_self_eq_true, ↓reduceIte] at hpc1
    refine .done _ ⟨.inl ⟨hc, hpc1⟩, ?_⟩
    rw [vbl_zero hc, List.append_nil]
    exact B1
  · simp only [beq_iff_eq, hc, ↓reduceIte] at hpc1
    rw [hkc] at hpc1
    obtain ⟨hl, hp'⟩ := V.pfx_call (hpf hc)
    have hdv : (Sym.load 1 (o + 8) 8).eval (hEnv m0 p i st1.data (Host.addrOf (kc + bc.length)).toBitVec) =
        v.buf :=
      B1.load_slot V P (o := o + 8) (by omega) hwb
        (env := hEnv m0 p i st1.data (Host.addrOf (kc + bc.length)).toBitVec) rfl rfl
    refine B1.call V P hdk hfree (b := (v.buf, v.n)) hk hx (V.wf_h B1.il (B1.toTail.kept P) _) rfl
      (B1.match_h _) rfl rfl hmem hrsp hkeep hrdi hdv hpc1 hl hp' fun st3 B3 hpc3 ↦ .done _ ⟨.inr ⟨hc, hpc3⟩, ?_⟩
    rw [vbl_ne hc]
    exact B3

include P in
/-- **A `BitFold`'s drop**, from its head (`b4`) to the move to the next (`b3`). -/
theorem slot_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S)
    (B : Body rt S σ p lenBV.toNat es m0 mp i (upTo es i) st)
    (hpc : st.pc = Host.addrOf (k + b4Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
      Body rt S σ p lenBV.toNat es m0 mp i (upTo es (i + 1)) st') st := by
  have hil := B.il
  obtain ⟨hw0, hw8, hw24, hw32, -⟩ := V.sp.ok i hil
  set e := es i with he
  have hL : upTo es (i + 1) <+: upTo es lenBV.toNat := upTo_prefix es (by omega)
  have hU : upTo es (i + 1) = upTo es i ++ (vbl e.tab ++ vbl e.nib) := by
    rw [upTo_succ, ← he]
    rfl
  have hLL := hU ▸ hL
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk7 : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  -- The tables' vector: at `b6` after it.
  have ph1 : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b6Offset) ∧
      Body rt S σ p lenBV.toNat es m0 mp i (upTo es i ++ vbl e.tab) st') st := by
    refine Eventually.mono (vec_phase V P hdk hfree hk4 (q4_exit ▸ q4.run) q4_mem q4_loop
      (by rw [Nat.add_assoc, b4_next]) hk5 (q5_exit ▸ q5.run) q5_mem q5_regs.1 q5_keeps q5_regs.2
      (by omega) hw0 hw8 B hpc (r := vbl e.nib) fun hc ↦ by
        rw [vbl_ne hc] at hLL; simpa using hLL) fun st' ⟨hbr, B'⟩ ↦ ⟨?_, B'⟩
    rcases hbr with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, hp.label label_4_at, label_4_eq]
    · rw [h, Nat.add_assoc, b5_next]
  refine Eventually.bind ph1 fun st1 ⟨hpc1, B1⟩ ↦ ?_
  -- The nibbles' vector, then on to the next `BitFold`.
  have hfin : upTo es i ++ vbl e.tab ++ vbl e.nib = upTo es (i + 1) := by rw [hU]; simp
  refine Eventually.bind (vec_phase V P hdk hfree hk6 (q6_exit ▸ q6.run) q6_mem q6_loop
    (by rw [Nat.add_assoc, b6_next]) hk7 (q7_exit ▸ q7.run) q7_mem q7_regs.1 q7_keeps q7_regs.2
    (by omega) hw24 hw32 B1 hpc1 (r := []) fun hc ↦ by
      rw [vbl_ne hc] at hLL; simpa using hLL) fun st2 ⟨hbr, B2⟩ ↦ ?_
  rw [hfin] at B2
  rcases hbr with ⟨-, h⟩ | ⟨-, h⟩
  · refine .done _ ⟨?_, B2⟩
    rw [h, hp.label label_6_at, label_6_eq]
  · rw [Nat.add_assoc, b7_next] at h
    refine B2.jump hdk hk8 (q8_exit ▸ q8.run) (V.wf_h hil (B2.toTail.kept P) 0) (B2.match_h 0) rfl
      q8_mem q8_loop h fun st3 B3 hpc3 ↦ .done _ ⟨?_, B3⟩
    rw [hpc3, hp.label label_6_at, label_6_eq]

omit V [Host] in
theorem r12_step (p x : BitVec 64) :
    56#64 + (p + x + BitVec.ofInt 64 32) = p + (x + 56#64) + BitVec.ofInt 64 32 := by
  rw [show BitVec.ofInt 64 32 = 32#64 by decide]
  bv_omega

omit V in
/-- **The move to the next `BitFold`** (`b3`): the last one done, the end (`b9`); else the next
one's head (`b4`). -/
theorem next_spec (hp : Placed code k) (hdk : DfKept)
    (B : Body rt S σ p lenBV.toNat es m0 mp i (upTo es (i + 1)) st)
    (hpc : st.pc = Host.addrOf (k + b3Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (i + 1 = lenBV.toNat ∧ st'.pc = Host.addrOf (k + b9Offset) ∧
        Tail rt S σ p m0 mp (upTo es lenBV.toNat) st') ∨
      (i + 1 < lenBV.toNat ∧ st'.pc = Host.addrOf (k + b4Offset) ∧
        Body rt S σ p lenBV.toNat es m0 mp (i + 1) (upTo es (i + 1)) st')) st := by
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hm := match_nil (m := st.data) 0
  have hil := B.il
  have hlt := lenBV.isLt
  refine test_block hdk hk3 (q3_exit ▸ q3.run) (Env.wf_nil st.data) hm rfl q3_mem hpc
    fun st' hm' hd' hpc' hdf' ↦ .done _ ?_
  obtain ⟨hr12, hr15, hkr⟩ := q3_regs
  have e15 : st'.data.regs.get64 .r15 = BitVec.ofNat 64 (lenBV.toNat - (i + 1)) := by
    rw [hm'.regs .r15 _ hr15]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, B.r15]
    rw [show lenBV.toNat - i = (lenBV.toNat - (i + 1)) + 1 by omega, BitVec.ofNat_add]
    simp
  have e12 : st'.data.regs.get64 .r12 = sb p (i + 1) + BitVec.ofInt 64 32 := by
    rw [hm'.regs .r12 _ hr12]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, B.r12, sb]
    rw [show 56 * (i + 1) = 56 * i + 56 by ring, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (56 * i) = x
    exact r12_step p x
  have ek : ∀ r ∈ [Reg64.rsp, .r13, .r14, .rbx, .rbp], st'.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ by rw [hm'.regs r _ (hkr r hr)]; rfl
  obtain ⟨σ', hf, hl⟩ := B.frame
  have T : Tail rt S σ p m0 mp (upTo es (i + 1)) st' :=
    ⟨(ek .rsp (by simp)).trans B.rsp, (ek .r14 (by simp)).trans B.r14, (ek .rbx (by simp)).trans B.rbx,
      (ek .rbp (by simp)).trans B.rbp, hdf'.trans B.df, σ', hf.congr hd', hl⟩
  have hcond : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)).eval
      (Env.ofMachine st.data [] (fun _ ↦ 0) 0) = decide (i + 1 = lenBV.toNat) := by
    simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, Env.ofMachine_regs, B.r15]
    rw [show lenBV.toNat - i = (lenBV.toNat - (i + 1)) + 1 by omega, BitVec.ofNat_add]
    simp only [BitVec.add_sub_cancel]
    by_cases h : i + 1 = lenBV.toNat
    · simp [h]
    · have : BitVec.ofNat 64 (lenBV.toNat - (i + 1)) ≠ 0#64 := fun e ↦ by
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      simp [h, this]
  rw [hcond] at hpc'
  by_cases h : i + 1 = lenBV.toNat
  · simp only [h, decide_true, ↓reduceIte] at hpc'
    rw [hp.label label_7_at, label_7_eq] at hpc'
    exact .inl ⟨h, hpc', h ▸ T⟩
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc'
    rw [Nat.add_assoc, b3_next] at hpc'
    exact .inr ⟨by omega, hpc', ⟨T, e15, e12, (ek .r13 (by simp)).trans B.r13, B.pfx, by omega⟩⟩

omit V [Host] in
theorem savedAt_cover : ∀ r, calleeSaved r = true → r = .rbp ∨ ∃ o, (r, o) ∈ savedAt := by
  intro r hr
  cases r <;> simp_all [calleeSaved, savedAt]

/-- The drop's end: back at the entry's return address, RSP 8 above, `VecPost`. -/
def Done (rt : Runtime) (S : Nat) (σ : RtState) (cap0 p lenBV : BitVec 64) (nOut : Nat)
    (es : Nat → ElemV) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ VecPost rt S σ cap0 p lenBV nOut es m0 st.data

include P in
/-- The run's effect from the entry. -/
theorem Tail.frame0 (B : Tail rt S σ p m0 mp d st) :
    ∃ σ', Frame rt σ σ' (scratch m0 (S + 48)) (InBlocks d) m0 st.data ∧ σ'.live = eraseAll d σ.live := by
  obtain ⟨σ', hf, hl⟩ := B.frame
  have := V.T
  refine ⟨σ', ((Frame.of_writes V.pre P.kept P.same fun _ h ↦ V.push_in h).trans hf).mono
    (fun q hq ↦ ?_) (fun _ h ↦ h.elim False.elim id), hl⟩
  rw [scratch_iff V.T]
  rcases hq with hq | hq
  · rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by have := V.top; omega)] at hq
    omega
  · have := V.scratch_in P hq
    omega

include P in
/-- The return address and the saved registers in the frame, at the end. -/
theorem Tail.frame_words (B : Tail rt S σ p m0 mp (upTo es lenBV.toNat) st) :
    (∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) ∧
    ∀ q ∈ savedAt, KeccakF.WordAt st.data.dmem (stackBelow m0 48 + BitVec.ofNat 64 q.2)
      (m0.regs.get64 q.1) := by
  have := V.T; have := V.top; have hF := V.F
  have hpfx : upTo es lenBV.toNat <+: upTo es lenBV.toNat := List.prefix_refl _
  refine ⟨fun j hj ↦ ?_, fun q hq ↦ ?_⟩
  · have ha : (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j := toNat_add_of_lt (by omega)
    rw [B.frame_eq V P hpfx (by omega) (by omega)]
    exact P.same _ fun h ↦ by
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega), ha] at h; omega
  · refine BytesAt.of_same (P.words q hq) fun j hj ↦ ?_
    simp only [List.length_map, List.length_range] at hj
    have hq2 : 8 ≤ q.2 ∧ q.2 ≤ 40 := by
      simp only [savedAt, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [add_add_ofNat]
    exact B.frame_eq V P hpfx (by rw [toNat_add_of_lt (by omega), hF]; omega)
      (by rw [toNat_add_of_lt (by omega), hF]; omega)

include P in
theorem Tail.match_t (B : Tail rt S σ p m0 mp (upTo es lenBV.toNat) st) (ret : BitVec 64) :
    Match (tEnv m0 st.data ret) tS st.data := by
  have hb := match_ofMachine (m := st.data) (regions := [frm m0, (reg m0 .rdi, 24), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [56, 24, 8])
    (known := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨B.rsp.trans frm8.symm, B.r14.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro j hj
  simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
  rw [B.get_got V P (List.prefix_refl _) hj]
  exact V.got.byte (List.mem_singleton_self _) hj

include P in
/-- **The end** (`b9`): the buffer freed by a tail call if its capacity is not zero (`b10`), else
the return (`b11`). -/
theorem tail_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S)
    (B : Tail rt S σ p m0 mp (upTo es lenBV.toNat) st) (hpc : st.pc = Host.addrOf (k + b9Offset)) :
    Eventually (step1 Host.exe) (Done rt S σ cap0 p lenBV nOut es m0) st := by
  have hk9 : b9.IsInfixAt Host.prog (k + b9Offset) := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpfx : upTo es lenBV.toNat <+: upTo es lenBV.toNat := List.prefix_refl _
  have hwf := V.wf_t (B.kept P) (st := st) 0
  have hm := B.match_t V P 0
  have := V.T; have := V.top
  obtain ⟨hret, hwords⟩ := B.frame_words V P
  obtain ⟨σ', hf0, hl0⟩ := B.frame0 V P
  refine test_block hdk hk9 (q9_exit ▸ q9.run) hwf hm rfl q9_mem hpc
    fun st1 hm1 hd1 hpc1 hdf1 ↦ ?_
  have hcap : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval (tEnv m0 st.data 0) = (cap0 == 0) := by
    have : (tEnv m0 st.data 0).load 1 0 8 = cap0 := KeccakF.load_of_wordAt (by
      show KeccakF.WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 0) cap0
      refine BytesAt.of_same V.wcap fun j hj ↦ ?_
      simp only [List.length_map, List.length_range] at hj
      rw [add_add_ofNat]
      exact B.get_hdr V P hpfx (by omega))
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, this]
    rfl
  rw [hcap] at hpc1
  -- `b9` keeps RSP, R14, RBX and RBP and writes nothing.
  have e : ∀ r ∈ [Reg64.rsp, .r14, .rbx, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ reg_kept hm hm1 (q9_regs r hr).1 (q9_regs r hr).2
  have B1 : Tail rt S σ p m0 mp (upTo es lenBV.toNat) st1 :=
    ⟨(e .rsp (by simp)).trans B.rsp, (e .r14 (by simp)).trans B.r14, (e .rbx (by simp)).trans B.rbx,
      (e .rbp (by simp)).trans B.rbp, hdf1.trans B.df,
      let ⟨σ'', hf, hl⟩ := B.frame; ⟨σ'', hf.congr hd1, hl⟩⟩
  have hwf1 := V.wf_t (B1.kept P) (st := st1) 0
  have hm1t := B1.match_t V P 0
  have hst48 : StackOk m0 48 := StackOk.mono V.pre.1 (by omega)
  have hw1 : ∀ q ∈ savedAt, (tEnv m0 st1.data 0).load 0 q.2 8 = m0.regs.get64 q.1 := fun q hq ↦
    KeccakF.load_of_wordAt (by
      show KeccakF.WordAt st1.data.dmem _ _
      rw [hd1]
      exact hwords q hq)
  have hsaved : ∀ {m : MachineData} {Sx : SState}, Match (tEnv m0 st1.data 0) Sx m →
      Sx.reg .rbp = some (.reg .rbp) → (∀ q ∈ savedAt, Sx.reg q.1 = some (.load 0 q.2 8)) →
      ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r := by
    intro m Sx hmx hbp hx r hr
    rcases savedAt_cover r hr with rfl | ⟨o, ho⟩
    · rw [hmx.regs _ _ hbp]
      exact B1.rbp
    · rw [hmx.regs _ _ (hx _ ho)]
      exact hw1 _ ho
  have hmem1 : ∀ j < 8, st1.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by rw [hd1]; exact hret j hj
  by_cases hc : cap0 = 0
  · -- No buffer: return.
    simp only [hc, beq_self_eq_true, ↓reduceIte] at hpc1
    rw [hp.label label_8_at, label_8_eq] at hpc1
    have hk11 : b11.IsInfixAt Host.prog (k + b11Offset) := b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_then hdk (exec_at (R := fun st' ↦ Match (tEnv m0 st1.data 0) q11.out st'.data ∧
        PcOk (tEnv m0 st1.data 0) q11.exit (Host.addrOf (k + b11Offset + b11.length)) st') hk11 q11.run
      hwf1 (fun _ h ↦ by rw [q11_exit] at h; cases h) hpc1 hm1t fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ .done _ ?_
    rw [q11_exit] at hpc2
    have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq hwf1 q11_mem).trans hd1
    refine ⟨?_, ?_, σ', RtPost.of_frame (hsaved hm2 q11_regs.2.1 q11_regs.2.2)
      ((hf0.congr hd2).mono (fun _ h ↦ h) fun q h ↦ ?_) (fun _ h ↦ h), ?_, hdf2.trans (hdf1.trans B.df)⟩
    · simp only [PcOk] at hpc2
      rw [hpc2]
      exact load_ret (F := 48) (rest := [(reg m0 .rdi, 24), (gotAddr "free", 8)]) hst48 hmem1
    · show st2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ q11_regs.1]
      exact frame_rsp (rest := [(reg m0 .rdi, 24), (gotAddr "free", 8)]) 48 8
    · obtain ⟨b, hb, h⟩ := h
      exact ⟨b, List.mem_append_left _ hb, h⟩
    · show _ = eraseAll (upTo es lenBV.toNat ++ outl cap0 p nOut) σ.live
      simp only [hl0, outl, hc, ↓reduceIte, List.append_nil]
  · -- The tail call of `free` on the buffer.
    simp only [beq_iff_eq, hc, ↓reduceIte] at hpc1
    rw [Nat.add_assoc, b9_next] at hpc1
    have hk10 : b10.IsInfixAt Host.prog (k + b10Offset) := b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_then hdk (exec_at (R := fun st' ↦ Match (tEnv m0 st1.data 0) q10.out st'.data ∧
        PcOk (tEnv m0 st1.data 0) q10.exit (Host.addrOf (k + b10Offset + b10.length)) st') hk10 q10.run
      hwf1 (fun _ h ↦ by rw [q10_exit] at h; cases h) hpc1 hm1t fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
    rw [q10_exit] at hpc2
    have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq hwf1 q10_mem).trans hd1
    have ersp : rspOf st2.data = rspOf m0 := by
      show st2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ q10_regs.1]
      exact (frame_rsp (rest := [(reg m0 .rdi, 24), (gotAddr "free", 8)]) 48 0).trans (BitVec.add_zero _)
    have erdi : reg st2.data .rdi = p := by
      show st2.data.regs.get64 .rdi = _
      rw [hm2.regs .rdi _ q10_regs.2.1]
      exact B1.rbx
    have hf2 := hf0.congr hd2
    have hpre : RtPre rt S σ' st2.data :=
      RtPre.of_frame V.pre hf2 ersp (by omega) fun a h ↦ V.blocks_off hpfx h
    have hOd : (p, nOut) ∉ upTo es lenBV.toNat := by
      rcases Nat.eq_zero_or_pos lenBV.toNat with h0 | h0
      · simp [h0, upTo]
      · exact (V.sp.out h0).2.2
    refine free_call (n := nOut) hfree hpc2 hpre (hdf2.trans (hdf1.trans B.df))
      (by rw [erdi, hl0]; exact mem_eraseAll (V.outLive hc) hOd)
      fun st3 σ'' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 ↦ .done _ ⟨?_, ?_, σ'', RtPost.of_frame
        (fun r hr ↦ (hsv3.1 r hr).trans (hsaved hm2 q10_regs.2.2.1 q10_regs.2.2.2 r hr))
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
        refine ⟨(p, nOut), List.mem_append_right _ ?_, hq⟩
        simp only [outl, hc, ↓reduceIte, List.mem_singleton]
    · rw [hl3, erdi, hl0]
      simp only [outl, hc, ↓reduceIte]
      rw [eraseAll_concat]

include P in
/-- **The `BitFold`s, from `i` on**, then the end. -/
theorem loop_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) :
    ∀ n i (st : MachineState), lenBV.toNat - i = n →
      Body rt S σ p lenBV.toNat es m0 mp i (upTo es i) st →
      st.pc = Host.addrOf (k + b4Offset) →
      Eventually (step1 Host.exe) (Done rt S σ cap0 p lenBV nOut es m0) st := by
  intro n
  induction n with
  | zero => intro i st hn B _; have := B.il; omega
  | succ n ih =>
    intro i st hn B hpc
    refine Eventually.bind (slot_spec V P hp hdk hfree B hpc) fun st1 ⟨hpc1, B1⟩ ↦ ?_
    refine Eventually.bind (next_spec hp hdk B1 hpc1) fun st2 h ↦ ?_
    rcases h with ⟨-, hpc2, T2⟩ | ⟨-, hpc2, B2⟩
    · exact tail_spec V P hp hdk hfree T2 hpc2
    · exact ih (i + 1) st2 (by omega) B2 hpc2

end

/-- **The drop of a `Vec<BitFold>` meets its contract**, using `free`'s (`FreeSpec`). -/
theorem drop_vec_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (σ : RtState)
    (cap0 p lenBV : BitVec 64) (nOut : Nat) (es : Nat → ElemV) :
    Spec (Kraken.label! entryLabel) (VecPre rt S σ cap0 p lenBV nOut es)
      (VecPost rt S σ cap0 p lenBV nOut es) := by
  intro m0 V
  rw [hp.label entry_at, entry_eq]
  have := V.T; have := V.top
  have hwf := V.wf_t (st := ⟨m0, Host.addrOf k⟩) (fun _ h ↦ h) 0
  have hm0 : Match (tEnv m0 m0 0) eS m0 := by
    have hb := match_ofMachine (m := m0) (regions := [frm m0, (reg m0 .rdi, 24), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [56, 24, 8])
      (known := [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show rspOf m0 = stackBelow m0 48 + BitVec.ofInt 64 48
          unfold stackBelow
          rw [show BitVec.ofInt 64 48 = 48#64 by decide]
          bv_omega,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
    intro j hj
    simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    exact V.got.byte (List.mem_singleton_self _) hj
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match (tEnv m0 m0 0) q0.out st.data ∧
      PcOk (tEnv m0 m0 0) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 q0.run hwf
    (fun _ h ↦ by rw [q0_exit] at h; cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [q0_exit] at hpc1
  obtain ⟨hrsp0, hr140, hrbx0, hr150, hrbp0⟩ := q0_regs
  have hb0 : (tEnv m0 m0 0).regions[0]? = some (stackBelow m0 48, 56) := rfl
  have hF := V.F
  -- After the pushes.
  have ersp : rspOf st1.data = rspOf m0 - 40#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp0]
    exact frm8
  have hso : SameOutside m0.dmem st1.data.dmem (InRange (rspOf m0 - 40#64) 40) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    obtain ⟨hr, h8, h48⟩ := q0_written w hw'
    rw [hr, hb0] at hbs
    cases hbs
    rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)]
    rw [hF] at h1 h2
    omega
  have hkept : Kept m0.dmem st1.data.dmem := hm1.kept hwf
  have P : Pushed rt S σ m0 st1.data := by
    refine ⟨ersp, hkept, hso, fun q hq ↦ ?_, RtPre.of_push (j := 40) (S := S + 8) (σ := σ)
      (show RtPre rt (S + 8 + 40) σ m0 by rw [show S + 8 + 40 = S + 48 by omega]; exact V.pre) ersp
      hkept hso⟩
    have hq2 : q.2 + 8 ≤ 56 := by
      simp only [savedAt, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
    exact hm1.bytesAt_write hb0 hq2 (q0_find q hq)
  have ep : (tEnv m0 m0 0).load 1 8 8 = p := KeccakF.load_of_wordAt V.wptr
  have elen : (tEnv m0 m0 0).load 1 16 8 = lenBV := KeccakF.load_of_wordAt V.wlen
  have T1 : Tail rt S σ p m0 st1.data [] st1 :=
    ⟨ersp, by rw [hm1.regs .r14 _ hr140]; exact BitVec.add_zero _,
      by rw [hm1.regs .rbx _ hrbx0]; exact ep, by rw [hm1.regs .rbp _ hrbp0]; rfl, hdf1.trans V.df, σ,
      Frame.refl P.pre, rfl⟩
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval
      (tEnv m0 m0 0) = (lenBV == 0) := by
    simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, elen, BitVec.and_self]
    rfl
  simp only [PcOk] at hpc1
  rw [hcond] at hpc1
  by_cases hz : lenBV = 0
  · -- No `BitFold`s: to the end.
    simp only [hz, beq_self_eq_true, ↓reduceIte] at hpc1
    rw [hp.label label_7_at, label_7_eq] at hpc1
    have h0 : upTo es lenBV.toNat = [] := by rw [hz]; rfl
    exact tail_spec V P hp hdk hfree (h0 ▸ T1) hpc1
  · simp only [beq_iff_eq, hz, ↓reduceIte] at hpc1
    rw [Nat.add_assoc, b0_next] at hpc1
    have hpos : 0 < lenBV.toNat := by
      rcases Nat.eq_zero_or_pos lenBV.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hz
      · exact h
    -- `b1`: the first `BitFold`'s address, `free`'s address, on to the first `BitFold`.
    have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
    have hwf1 := V.wf_t (T1.kept P) (st := st1) 0
    have hm1t : Match (tEnv m0 st1.data 0) tS st1.data := by
      have hb := match_ofMachine (m := st1.data)
        (regions := [frm m0, (reg m0 .rdi, 24), (gotAddr "free", 8)])
        (vars := fun _ ↦ 0) (ret := 0) (sregions := [56, 24, 8])
        (known := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]) (labels := []) (bounds := [])
        (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
        ⟨T1.rsp.trans frm8.symm, T1.r14.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
        ⟨(BitVec.add_zero _).symm, trivial⟩
      apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
      intro j hj
      simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      rw [T1.get_got V P (List.nil_prefix) hj]
      exact V.got.byte (List.mem_singleton_self _) hj
    refine df_then hdk (exec_at (R := fun st' ↦ Match (tEnv m0 st1.data 0) q1.out st'.data ∧
        PcOk (tEnv m0 st1.data 0) q1.exit (Host.addrOf (k + b1Offset + b1.length)) st') hk1 q1.run
      hwf1 (fun _ h ↦ by rw [q1_exit] at h; cases h) hpc1 hm1t fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
    rw [q1_exit] at hpc2
    simp only [PcOk] at hpc2
    rw [hp.label label_2_at, label_2_eq] at hpc2
    obtain ⟨hrsp1, hr141, hr121, hr131, hkr1⟩ := q1_regs
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf1 q1_mem
    have ek : ∀ r ∈ [Reg64.rbx, .r15, .rbp], st2.data.regs.get64 r = st1.data.regs.get64 r :=
      fun r hr ↦ by rw [hm2.regs r _ (hkr1 r hr)]; rfl
    have B2 : Body rt S σ p lenBV.toNat es m0 st1.data 0 (upTo es 0) st2 := by
      refine ⟨⟨?_, ?_, (ek .rbx (by simp)).trans T1.rbx, (ek .rbp (by simp)).trans T1.rbp,
        hdf2.trans T1.df, σ, (Frame.refl P.pre).congr hd2, rfl⟩, ?_, ?_, ?_, List.nil_prefix, hpos⟩
      · show st2.data.regs.get64 .rsp = _
        rw [hm2.regs .rsp _ hrsp1]; exact frm8
      · show st2.data.regs.get64 .r14 = _
        rw [hm2.regs .r14 _ hr141]; exact BitVec.add_zero _
      · rw [ek .r15 (by simp), hm1.regs .r15 _ hr150, Nat.sub_zero]
        show (tEnv m0 m0 0).load 1 16 8 = _
        rw [elen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rw [hm2.regs .r12 _ hr121]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, T1.rbx, sb, Nat.mul_zero]
        rw [show BitVec.ofInt 64 32 = 32#64 by decide, BitVec.add_zero]
      · rw [hm2.regs .r13 _ hr131]; rfl
    exact loop_spec V P hp hdk hfree _ 0 st2 rfl B2 hpc2

end

/-- info: 'ProverX64V3Clmul.BitFold.DropVec.drop_vec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_vec_spec

end ProverX64V3Clmul.BitFold.DropVec
