module

public import ProverX64V3Clmul.KeccakGkr.Frame
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockSkipBlock
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockSkipBlock

/-!
# The drop of a `SkipBlock` (x86-64)

`core::ptr::drop_glue::<keccak_gkr::skip_clmul::SkipBlock>`, ingested as
`ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockSkipBlock`. Of `SkipBlock`'s fields
(`skip_clmul.rs`) only `weights: [Vec<u64>; 3]` owns memory; rustc places it at byte `30016` of the
block, each `Vec` as its capacity, pointer and length. The drop frees each vector's buffer whose
capacity is not zero, in order, the last by a tail call:

- `b0`: `push %rbx`, `%rbx = p`, the test of the first capacity; `b1`: `free` of the first buffer;
- `b2`, `b3`: the second; `b4`, then `b5` (`pop %rbx`, `jmp *free`) or `b6` (`pop %rbx`, `ret`).

`drop_spec` proves the whole function under `FreeSpec`: it returns with the runtime's `RtPostFree` for
a stack budget of `S + 16` bytes, the buffers of the vectors with a nonzero capacity given back
(`VecBuf.Blk`) and no longer live (`VecBuf.freed`).

The run keeps a `Mid` invariant at the tests `b2` and `b4`: RSP 8 below the entry's, RBX the block,
and the run's effect since the push a `Frame` with the buffers freed so far. `test_step` and
`call_step` are the test of a capacity and the call of `free` on its buffer, each from `Mid`, the
block run by the symbolic executor from `midS` in the environment `midEnv`: region 0 the 16 bytes
below the entry's RSP and the return address, region 1 the vectors' 72 bytes, region 2 `free`'s GOT
slot.
-/

namespace ProverX64V3Clmul.KeccakGkr.DropSkipBlock

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym.Cfg (RtPostFree)
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockSkipBlock ProverX64V3Clmul.Calib

@[expose] public section

/-- A `Vec<u64>`'s capacity, buffer, and the buffer's byte count as the allocator knows it. -/
structure VecBuf where
  cap : BitVec 64
  buf : BitVec 64
  n : Nat

/-- A byte of the vector's buffer, which the drop gives back when the capacity is not zero. -/
def VecBuf.Blk (v : VecBuf) (a : BitVec 64) : Prop := v.cap ≠ 0 ∧ InRange v.buf v.n a

/-- The live blocks after the vector's drop. -/
def VecBuf.freed (v : VecBuf) (l : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  if v.cap = 0 then l else l.erase (v.buf, v.n)

/-- The address of `weights`, the three vectors, in the block at RDI. -/
def hdrOf (m : MachineData) : BitVec 64 := reg m .rdi + 30016#64

/-- The vector at byte `o` of `weights` in `m`: its capacity and pointer words, and, if the capacity
is not zero, its buffer a live block of `σ` apart from the vectors and from the stack the drop
uses (the `S + 16` bytes below RSP and the return address). -/
def VecOk (σ : RtState) (m : MachineData) (S : Nat) (v : VecBuf) (o : Nat) : Prop :=
  KeccakF.WordAt m.dmem (hdrOf m + BitVec.ofNat 64 o) v.cap ∧
    KeccakF.WordAt m.dmem (hdrOf m + BitVec.ofNat 64 (o + 8)) v.buf ∧
    (v.cap ≠ 0 → (v.buf, v.n) ∈ σ.live ∧ Apart v.buf v.n (hdrOf m) 72 ∧
      Apart v.buf v.n (rspOf m - BitVec.ofNat 64 (S + 16)) (S + 24))

/-- The drop's precondition, for the runtime `rt` with a stack budget `S` for `free`: the runtime's
precondition with `16` more bytes of stack, the direction flag clear, the vectors' 72 bytes data
memory the runtime does not own, apart from the stack, and `free`'s GOT slot; the three vectors,
whose buffers, when their capacities are not zero, are distinct. -/
def DropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v1 v2 v3 : VecBuf)
    (m : MachineData) : Prop :=
  RtPre rt (S + 16) σ m ∧ m.df = false ∧ Mapped m.dmem (hdrOf m) 72 ∧ NoWrap (hdrOf m) 72 ∧
    Apart (hdrOf m) 72 (rspOf m - BitVec.ofNat 64 (S + 16)) (S + 24) ∧
    (∀ i < 72, ¬ σ.own (hdrOf m + BitVec.ofNat 64 i)) ∧ GotAt m (S + 16) [(hdrOf m, 72)] ["free"] ∧
    VecOk σ m S v1 0 ∧ VecOk σ m S v2 24 ∧ VecOk σ m S v3 48 ∧
    (v1.cap ≠ 0 → v2.cap ≠ 0 → v1.buf ≠ v2.buf) ∧ (v1.cap ≠ 0 → v3.cap ≠ 0 → v1.buf ≠ v3.buf) ∧
    (v2.cap ≠ 0 → v3.cap ≠ 0 → v2.buf ≠ v3.buf)

/-- The drop's postcondition: the runtime's `RtPostFree` with the buffers given back, and the live
blocks without them. -/
def DropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v1 v2 v3 : VecBuf)
    (m m' : MachineData) : Prop :=
  ∃ σ', RtPostFree rt (S + 16) σ σ' (fun a ↦ v1.Blk a ∨ v2.Blk a ∨ v3.Blk a) m m' ∧
    σ'.live = v3.freed (v2.freed (v1.freed σ.live)) ∧ m'.df = false

/-- The regions: the 16 bytes below the entry's RSP and the return address, the vectors, `free`'s
GOT slot. -/
def regsOf [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBelow m0 16, 16 + 8), (hdrOf m0, 72), (gotAddr "free", 8)]

/-- The environment of `m` with the entry `m0`'s regions. -/
abbrev midEnv [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m (regsOf m0) (fun _ ↦ 0) ret

/-- The state at entry. -/
def entryS : SState :=
  (init [24, 72, 8] [(.rsp, .ptr 0 16), (.rdi, .ptr 1 (-30016))] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- The state at a test (`b1` to `b6`): RSP below the saved RBX, RBX the block. -/
def midS : SState :=
  (init [24, 72, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-30016))] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- The test of the capacity at byte `o`. -/
def capZero (o : Nat) : SBool := .cmp .eq .W64 (.load 1 o 8) (.lit 0)

/-- A byte none of the drop's runs gives back: off its stack, the vectors, and `free`'s GOT slot. -/
def Off [Kraken.Labels] (m0 : MachineData) (S : Nat) (a : BitVec 64) : Prop :=
  ¬ scratchRet m0 (S + 16) a ∧ ¬ InRange (hdrOf m0) 72 a ∧ ¬ InRange (gotAddr "free") 8 a

/-- After the push: RSP 8 lower, the entry's RBX in the 8 bytes there, nothing else written, and
the runtime's precondition with `S + 8` bytes. -/
structure Pushed [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 mp : MachineData) :
    Prop where
  rsp : rspOf mp = rspOf m0 - 8#64
  kept : Kept m0.dmem mp.dmem
  same : SameOutside m0.dmem mp.dmem (InRange (rspOf m0 - 8#64) 8)
  slot : KeccakF.WordAt mp.dmem (rspOf m0 - 8#64) (reg m0 .rbx)
  pre : RtPre rt (S + 8) σ mp

/-- **At a test**: RSP 8 below the entry's, RBX the block, the direction flag clear, the other
callee-saved registers the entry's, and the run's effect since the push `mp` a `Frame` that gives
back `G`, the live blocks `live`. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 mp : MachineData)
    (G : BitVec 64 → Prop) (live : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  rsp : rspOf st.data = rspOf m0 - 8#64
  rbx : reg st.data .rbx = reg m0 .rdi
  df : st.data.df = false
  regs : ∀ r, calleeSaved r = true → r ≠ .rbx → st.data.regs.get64 r = m0.regs.get64 r
  frame : ∃ σ', Frame rt σ0 σ' (scratch mp (S + 8)) G mp st.data ∧ σ'.live = live

end

set_option Elab.async false

sym_part p0 := exec b0 entryS
sym_part p1 := exec b1 midS
sym_part p2 := exec b2 midS
sym_part p3 := exec b3 midS
sym_part p4 := exec b4 midS
sym_part p5 := exec b5 midS
sym_part p6 := exec b6 midS

public section

theorem p0_exit : p0.exit = .cond (capZero 0) label_2 := by decide +kernel
theorem p0_mem : p0.out.mem = [⟨0, 8, 8, .reg .rbx⟩] := by decide +kernel
theorem p0_regs : p0.out.reg .rsp = some (.ptr 0 8) ∧ p0.out.reg .rbx = some (.ptr 1 (-30016)) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], p0.out.reg r = some (.reg r) := by decide +kernel

theorem p1_exit : p1.exit = .call "free" := by decide +kernel
theorem p1_mem : p1.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p1_regs : p1.out.reg .rsp = some (.ptr 0 0) ∧ p1.out.reg .rdi = some (.load 1 8 8) :=
  by decide +kernel
theorem p1_keeps : keeps midS p1.out = true := by decide +kernel

theorem p2_exit : p2.exit = .cond (capZero 24) label_4 := by decide +kernel
theorem p2_mem : p2.out.mem = [] := by decide +kernel
theorem p2_rsp : p2.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p2_keeps : keeps midS p2.out = true := by decide +kernel

theorem p3_exit : p3.exit = .call "free" := by decide +kernel
theorem p3_mem : p3.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p3_regs : p3.out.reg .rsp = some (.ptr 0 0) ∧ p3.out.reg .rdi = some (.load 1 32 8) :=
  by decide +kernel
theorem p3_keeps : keeps midS p3.out = true := by decide +kernel

theorem p4_exit : p4.exit = .cond (capZero 48) label_5 := by decide +kernel
theorem p4_mem : p4.out.mem = [] := by decide +kernel
theorem p4_rsp : p4.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p4_keeps : keeps midS p4.out = true := by decide +kernel

theorem p5_exit : p5.exit = .jump "free" := by decide +kernel
theorem p5_mem : p5.out.mem = [] := by decide +kernel
theorem p5_regs : p5.out.reg .rsp = some (.ptr 0 ((16 + 0 : Nat) : Int)) ∧
    p5.out.reg .rdi = some (.load 1 56 8) ∧ p5.out.reg .rbx = some (.load 0 8 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], p5.out.reg r = some (.reg r) := by decide +kernel

theorem p6_exit : p6.exit = .ret (.load 0 16 8) := by decide +kernel
theorem p6_mem : p6.out.mem = [] := by decide +kernel
theorem p6_regs : p6.out.reg .rsp = some (.ptr 0 ((16 + 8 : Nat) : Int)) ∧
    p6.out.reg .rbx = some (.load 0 8 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], p6.out.reg r = some (.reg r) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b2Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b4Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b6Offset := by decide +kernel

theorem ofInt_neg (p : BitVec 64) : p + 30016#64 + BitVec.ofInt 64 (-30016) = p := by
  rw [show BitVec.ofInt 64 (-30016) = 0#64 - 30016#64 by decide]
  bv_omega

theorem calleeSaved_other {r : Reg64} (h : calleeSaved r = true) (hr : r ≠ .rbx) :
    r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15] := by
  cases r <;> simp_all [calleeSaved]

/-! ## Addresses -/

theorem inRange_of_add {b : BitVec 64} {n i : Nat} (hb : NoWrap b n) (hi : i < n) :
    InRange b n (b + BitVec.ofNat 64 i) := by
  unfold NoWrap at hb
  rw [Runtime.inRange_iff hb, toNat_add_of_lt (by omega)]
  omega


end

public section

variable [Kraken.Labels] {m0 mp : MachineData} {S : Nat}

omit [Kraken.Labels] in
theorem ptr8 : stackBelow m0 16 + BitVec.ofInt 64 8 = rspOf m0 - 8#64 := by
  unfold stackBelow
  rw [show BitVec.ofInt 64 8 = 8#64 by decide]
  bv_omega

omit [Kraken.Labels] in
/-- The 8 bytes below RSP, as numbers. -/
theorem slot_iff (h8 : 8 ≤ (rspOf m0).toNat) {a : BitVec 64} :
    InRange (rspOf m0 - 8#64) 8 a ↔ (rspOf m0).toNat - 8 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat :=
  by rw [inRange_num (toNat_sub_of_le h8) (by have := (rspOf m0).isLt; omega)]; omega

omit [Kraken.Labels] in
/-- The scratch stack after the push lies in the entry's stack, below the saved RBX. -/
theorem scratch_mp (hr : rspOf mp = rspOf m0 - 8#64) (hT : S + 16 ≤ (rspOf m0).toNat)
    (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {a : BitVec 64} (h : scratch mp (S + 8) a) :
    scratchRet m0 (S + 16) a ∧ ¬ InRange (rspOf m0 - 8#64) 8 a ∧ scratch m0 (S + 16) a := by
  have hmp : (rspOf mp).toNat = (rspOf m0).toNat - 8 := by rw [hr]; exact toNat_sub_of_le (by omega)
  rw [scratch_iff (by omega), hmp] at h
  rw [scratchRet_iff hT htop, slot_iff (by omega), scratch_iff hT]
  omega

omit [Kraken.Labels] in
theorem scratchRet_mp (hr : rspOf mp = rspOf m0 - 8#64) (hT : S + 16 ≤ (rspOf m0).toNat)
    (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {a : BitVec 64} (h : scratchRet mp (S + 8) a) :
    scratchRet m0 (S + 16) a := by
  have hmp : (rspOf mp).toNat = (rspOf m0).toNat - 8 := by rw [hr]; exact toNat_sub_of_le (by omega)
  rw [scratchRet_iff (by omega) (by omega), hmp] at h
  rw [scratchRet_iff hT htop]
  omega

omit [Kraken.Labels] in
theorem slot_scratchRet (hT : S + 16 ≤ (rspOf m0).toNat) (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    {a : BitVec 64} (h : InRange (rspOf m0 - 8#64) 8 a) : scratchRet m0 (S + 16) a := by
  rw [slot_iff (by omega)] at h
  rw [scratchRet_iff hT htop]
  omega

omit [Kraken.Labels] in
theorem slot_scratch (hT : S + 16 ≤ (rspOf m0).toNat) {a : BitVec 64}
    (h : InRange (rspOf m0 - 8#64) 8 a) : scratch m0 (S + 16) a := by
  rw [slot_iff (by omega)] at h
  rw [scratch_iff hT]
  omega

omit [Kraken.Labels] in
theorem ret_scratchRet (hT : S + 16 ≤ (rspOf m0).toNat) (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    {j : Nat} (hj : j < 8) : scratchRet m0 (S + 16) (rspOf m0 + BitVec.ofNat 64 j) := by
  rw [scratchRet_iff hT htop, toNat_add_of_lt (by omega)]
  omega

omit [Kraken.Labels] in
theorem ret_not_slot (hT : S + 16 ≤ (rspOf m0).toNat) (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    {j : Nat} (hj : j < 8) : ¬ InRange (rspOf m0 - 8#64) 8 (rspOf m0 + BitVec.ofNat 64 j) := by
  rw [slot_iff (by omega), toNat_add_of_lt (by omega)]
  omega

omit [Kraken.Labels] in
theorem ret_not_scratch_mp (hr : rspOf mp = rspOf m0 - 8#64) (hT : S + 16 ≤ (rspOf m0).toNat)
    (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {j : Nat} (hj : j < 8) :
    ¬ scratch mp (S + 8) (rspOf m0 + BitVec.ofNat 64 j) := fun h ↦ by
  have := (scratch_mp hr hT htop h).2.2
  rw [scratch_iff hT, toNat_add_of_lt (by omega)] at this
  omega

omit [Kraken.Labels] in
theorem stack_scratchRet (hT : S + 16 ≤ (rspOf m0).toNat) (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    {i : Nat} (hi : i < 24) : scratchRet m0 (S + 16) (stackBelow m0 16 + BitVec.ofNat 64 i) := by
  have h16 : (stackBelow m0 16).toNat = (rspOf m0).toNat - 16 := stackBelow_toNat (by omega)
  rw [scratchRet_iff hT htop, toNat_add_of_lt (by omega), h16]
  omega

omit [Kraken.Labels] in
theorem stackBelow_add_8 : stackBelow m0 16 + BitVec.ofNat 64 8 = rspOf m0 - 8#64 := by
  unfold stackBelow
  bv_omega

/-! ## The facts at entry -/

/-- What the steps need of the entry, besides `Pushed`. -/
structure Ctx (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  pre : RtPre rt (S + 16) σ0 m0
  hm : Mapped m0.dmem (hdrOf m0) 72
  hnw : NoWrap (hdrOf m0) 72
  hap : Apart (hdrOf m0) 72 (rspOf m0 - BitVec.ofNat 64 (S + 16)) (S + 24)
  hown : ∀ i < 72, ¬ σ0.own (hdrOf m0 + BitVec.ofNat 64 i)
  got : GotAt m0 (S + 16) [(hdrOf m0, 72)] ["free"]

variable {rt : Runtime} {σ0 : RtState}

theorem Ctx.T (C : Ctx rt S σ0 m0) : S + 16 ≤ (rspOf m0).toNat := C.pre.1.1
theorem Ctx.top (C : Ctx rt S σ0 m0) : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := C.pre.1.2.1

theorem Ctx.stk (C : Ctx rt S σ0 m0) :
    (rspOf m0 - BitVec.ofNat 64 (S + 16)).toNat = (rspOf m0).toNat - (S + 16) :=
  toNat_sub_of_le C.T

theorem Ctx.hdr_off (C : Ctx rt S σ0 m0) {i : Nat} (hi : i < 72) :
    ¬ scratchRet m0 (S + 16) (hdrOf m0 + BitVec.ofNat 64 i) := by
  have hap := C.hap
  have hnw := C.hnw
  unfold Apart NoWrap at *
  rw [C.stk] at hap
  rw [scratchRet_iff C.T C.top, toNat_add_of_lt (by omega)]
  omega

theorem Ctx.got_free (C : Ctx rt S σ0 m0) :
    NoWrap (gotAddr "free") 8 ∧ (∀ i < 8, ¬ scratchRet m0 (S + 16) (gotAddr "free" + BitVec.ofNat 64 i)) ∧
      ∀ i < 8, ¬ InRange (hdrOf m0) 72 (gotAddr "free" + BitVec.ofNat 64 i) := by
  obtain ⟨-, hnw, hgs, hga⟩ := C.got.1 "free" (List.mem_singleton_self _)
  have hgo := hga _ (List.mem_singleton_self _)
  have hhnw := C.hnw
  dsimp only at hgo
  unfold Apart NoWrap at *
  rw [C.stk] at hgs
  refine ⟨hnw, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [scratchRet_iff C.T C.top, toNat_add_of_lt (by omega)]
    omega
  · rw [Runtime.inRange_iff hhnw, toNat_add_of_lt (by omega)]
    omega

theorem Ctx.got_own (C : Ctx rt S σ0 m0) {i : Nat} (hi : i < 8) :
    ¬ σ0.own (gotAddr "free" + BitVec.ofNat 64 i) :=
  (C.pre.2.2.2.2.1.1 "free" (by decide)).2.2 i hi

/-- A vector's buffer is off the drop's stack, the vectors and the GOT slot. -/
theorem vec_off (C : Ctx rt S σ0 m0) {v : VecBuf} {o : Nat} (hv : VecOk σ0 m0 S v o) {a : BitVec 64}
    (ha : v.Blk a) : Off m0 S a := by
  obtain ⟨hc, ha⟩ := ha
  obtain ⟨hl, hh, hs⟩ := hv.2.2 hc
  obtain ⟨-, hbw, -⟩ := C.pre.2.2.1.2.2 _ hl
  change NoWrap v.buf v.n at hbw
  have hhnw := C.hnw
  have hgap := C.pre.2.2.2.2.1.2.1 _ hl "free" (by decide)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · unfold Apart NoWrap at *
    rw [C.stk] at hs
    rw [Runtime.inRange_iff hbw] at ha
    rw [scratchRet_iff C.T C.top] at h
    omega
  · unfold Apart NoWrap at *
    rw [Runtime.inRange_iff hbw] at ha
    rw [Runtime.inRange_iff hhnw] at h
    omega
  · have e : gotAddr "free" + BitVec.ofNat 64 (a - gotAddr "free").toNat = a := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    refine hgap _ h ?_
    rw [e]
    exact ha

/-! ## Memory at a test -/

/-- A byte that the push did not write and that neither the runtime, nor the drop's stack below the
push, nor the buffers given back cover keeps its entry value. -/
theorem Mid.get_eq {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}
    (M : Mid rt S σ0 m0 mp G live st) {a : BitVec 64}
    (ho : ¬ σ0.own a) (hs : ¬ scratch mp (S + 8) a) (hg : ¬ G a)
    (hm : (mp.dmem.get? a).isSome = true) : st.data.dmem.get? a = mp.dmem.get? a := by
  obtain ⟨σ', hf, -⟩ := M.frame
  exact hf.get_eq ho hs hg hm

theorem Mid.kept {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}
    (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st) :
    KeptOff (fun p ↦ σ0.own p ∨ G p) m0.dmem st.data.dmem := by
  obtain ⟨σ', hf, -⟩ := M.frame
  exact fun a ha h ↦ hf.1 a ha (P.kept a h)

section
variable {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}

/-- The vectors' bytes at a test are the entry's. -/
theorem Mid.hdr (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) {i : Nat} (hi : i < 72) :
    st.data.dmem.get? (hdrOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (hdrOf m0 + BitVec.ofNat 64 i) := by
  have hoff := C.hdr_off hi
  have hT := C.T
  have htop := C.top
  have hns : ¬ InRange (rspOf m0 - 8#64) 8 (hdrOf m0 + BitVec.ofNat 64 i) :=
    fun h ↦ hoff (slot_scratchRet hT htop h)
  rw [M.get_eq (C.hown i hi) (fun h ↦ hoff (scratch_mp P.rsp hT htop h).1)
    (fun h ↦ (hG _ h).2.1 (inRange_of_add C.hnw hi)) (P.kept _ (C.hm i hi))]
  exact P.same _ hns

/-- `free`'s GOT slot at a test holds what it held at entry. -/
theorem Mid.got (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) {i : Nat} (hi : i < 8) :
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hsr, -⟩ := C.got_free
  have hT := C.T
  have htop := C.top
  rw [M.get_eq (C.got_own hi) (fun h ↦ hsr i hi (scratch_mp P.rsp hT htop h).1)
    (fun h ↦ (hG _ h).2.2 (inRange_of_add hnw hi))
    (P.kept _ (C.got.mapped (List.mem_singleton_self _) i hi))]
  exact P.same _ fun h ↦ hsr i hi (slot_scratchRet hT htop h)

/-- The bytes at and above the entry's RSP at a test are the entry's. -/
theorem Mid.ret (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) {j : Nat} (hj : j < 8) :
    st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := by
  have hT := C.T
  have htop := C.top
  have hsr := ret_scratchRet hT htop hj
  have hmap : (m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).isSome = true := by
    have := C.pre.1.2.2 (S + 16 + j) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (S + 16) + BitVec.ofNat 64 (S + 16 + j) =
      rspOf m0 + BitVec.ofNat 64 j from BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [C.stk]; omega), C.stk, toNat_add_of_lt (by omega)]; omega)] at this
  rw [M.get_eq (C.pre.2.2.2.1 _ hsr) (ret_not_scratch_mp P.rsp hT htop hj)
    (fun h ↦ (hG _ h).1 hsr) (P.kept _ hmap)]
  exact P.same _ (ret_not_slot hT htop hj)

/-- The saved RBX at a test. -/
theorem Mid.slot (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) :
    KeccakF.WordAt st.data.dmem (rspOf m0 - 8#64) (reg m0 .rbx) := by
  have hT := C.T
  have htop := C.top
  refine BytesAt.of_same P.slot fun i hi ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  have hin : InRange (rspOf m0 - 8#64) 8 (rspOf m0 - 8#64 + BitVec.ofNat 64 i) := by
    rw [slot_iff (by omega), toNat_add_of_lt (by rw [toNat_sub_of_le (by omega)]; omega),
      toNat_sub_of_le (by omega)]
    omega
  have hsr := slot_scratchRet hT htop hin
  refine M.get_eq (C.pre.2.2.2.1 _ hsr) (fun h ↦ (scratch_mp P.rsp hT htop h).2.1 hin)
    (fun h ↦ (hG _ h).1 hsr) ?_
  rw [P.slot i (by simp [hi])]
  rfl

/-- The environment at a test is well formed. -/
theorem Mid.wf (C : Ctx rt S σ0 m0) (hk : KeptOff (fun p ↦ σ0.own p ∨ G p) m0.dmem st.data.dmem)
    (hG : ∀ a, G a → Off m0 S a) (ret : BitVec 64) :
    (midEnv m0 st.data ret).WF := by
  obtain ⟨hgnw, -, -⟩ := C.got_free
  obtain ⟨-, -, hgs, hga⟩ := C.got.1 "free" (List.mem_singleton_self _)
  have hgo := hga _ (List.mem_singleton_self _)
  have hT := C.T
  have htop := C.top
  have hap := C.hap
  have hhnw := C.hnw
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ (fun h ↦ ?_) ?_, ?_⟩,
    ⟨fun i hi ↦ hk _ (fun h ↦ h.elim (C.hown i hi) fun h ↦ (hG _ h).2.1 (inRange_of_add C.hnw hi)) (C.hm i hi), hhnw⟩,
    ⟨fun i hi ↦ hk _ (fun h ↦ h.elim (C.got_own hi) fun h ↦ (hG _ h).2.2 (inRange_of_add hgnw hi)) (C.got.mapped (List.mem_singleton_self _) i hi), hgnw⟩, trivial⟩ ?_
  · have hsr : scratchRet m0 (S + 16) (stackBelow m0 16 + BitVec.ofNat 64 i) := by
      rw [scratchRet_iff C.T C.top, toNat_add_of_lt (by rw [stackBelow_toNat (by omega)]; omega),
        stackBelow_toNat (by omega)]
      omega
    exact h.elim (C.pre.2.2.2.1 _ hsr) fun h ↦ (hG _ h).1 hsr
  · have := C.pre.1.2.2 (S + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (S + 16) + BitVec.ofNat 64 (S + i) =
      stackBelow m0 16 + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [C.stk]; omega), C.stk,
          toNat_add_of_lt (by rw [stackBelow_toNat (by omega)]; omega), stackBelow_toNat (by omega)]
        omega)] at this
  · unfold NoWrap; rw [stackBelow_toNat (by omega)]; omega
  · dsimp only at hgo
    unfold Apart NoWrap at *
    rw [C.stk] at hap hgs
    refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · rcases List.mem_cons.mp he with rfl | he
      · show Apart (stackBelow m0 16) (16 + 8) (hdrOf m0) 72
        unfold Apart
        rw [stackBelow_toNat (by omega)]
        omega
      · rw [List.mem_singleton] at he
        subst he
        show Apart (stackBelow m0 16) (16 + 8) (gotAddr "free") 8
        unfold Apart
        rw [stackBelow_toNat (by omega)]
        omega
    · rw [List.mem_singleton] at he
      subst he
      show Apart (hdrOf m0) 72 (gotAddr "free") 8
      unfold Apart
      omega

/-- **At a test, `midS` describes the machine.** -/
theorem Mid.match (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) (ret : BitVec 64) : Match (midEnv m0 st.data ret) midS st.data := by
  have hb := match_ofMachine (m := st.data) (regions := regsOf m0) (vars := fun _ ↦ 0) (ret := ret)
    (sregions := [24, 72, 8]) (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-30016))]) (labels := [])
    (bounds := []) (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨?_, ?_, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  · apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
    intro i hi
    simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, regsOf, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    rw [M.got C P hG hi]
    exact C.got.byte (List.mem_singleton_self _) hi
  · show rspOf st.data = stackBelow m0 16 + BitVec.ofInt 64 8
    rw [M.rsp, ptr8]
  · show reg st.data .rbx = hdrOf m0 + BitVec.ofInt 64 (-30016)
    rw [M.rbx]
    exact (ofInt_neg _).symm

theorem Mid.load (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) (ret : BitVec 64) {o : Nat} (ho : o + 8 ≤ 72) {w : BitVec 64}
    (hw : KeccakF.WordAt m0.dmem (hdrOf m0 + BitVec.ofNat 64 o) w) :
    (midEnv m0 st.data ret).load 1 o 8 = w := by
  refine KeccakF.load_of_wordAt (BytesAt.of_same hw fun i hi ↦ ?_)
  simp only [List.length_map, List.length_range] at hi
  show st.data.dmem.get? (hdrOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
    m0.dmem.get? (hdrOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [show hdrOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i = hdrOf m0 + BitVec.ofNat 64 (o + i) by
    rw [BitVec.ofNat_add, BitVec.add_assoc]]
  exact M.hdr C P hG (by omega)

theorem Mid.weaken (M : Mid rt S σ0 m0 mp G live st) {G' : BitVec 64 → Prop}
    {live' : List (BitVec 64 × Nat)} (hG : ∀ a, G a → G' a) (hl : live' = live) :
    Mid rt S σ0 m0 mp G' live' st := by
  obtain ⟨σ', hf, hl'⟩ := M.frame
  exact ⟨M.rsp, M.rbx, M.df, M.regs, σ', hf.mono (fun _ h ↦ h) hG, hl'.trans hl.symm⟩

end

end

/-! ## The steps -/

public section

variable {m0 mp : MachineData} {S : Nat} {rt : Runtime} {σ0 : RtState}

section
variable [Host] {k : Nat} {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}

/-- **A test of a capacity**: from a test with memory unchanged, the capacity zero takes the branch
to `l`, otherwise the run falls through; `Mid` holds either way. -/
theorem test_step (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (hdk : DfKept)
    {bt : List Directive} {kt : Nat} {S' : SState} {o : Nat} {l : Label} {v : VecBuf}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt midS = some (S', .cond (capZero o) l))
    (hmem : S'.mem = []) (hrsp : S'.reg .rsp = some (.ptr 0 8)) (hkeep : keeps midS S' = true)
    (ho : o + 8 ≤ 72) (hw : KeccakF.WordAt m0.dmem (hdrOf m0 + BitVec.ofNat 64 o) v.cap)
    (hpc : st.pc = Host.addrOf kt) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) :
    Eventually (step1 Host.exe) (fun st' ↦ ((v.cap = 0 ∧ st'.pc = Kraken.label! l) ∨
      (v.cap ≠ 0 ∧ st'.pc = Host.addrOf (kt + bt.length))) ∧ Mid rt S σ0 m0 mp G live st') st := by
  have hm := M.match C P hG 0
  have hwf := Mid.wf C (M.kept P) hG 0
  refine df_then hdk (exec_at (R := fun st' ↦ Match (midEnv m0 st.data 0) S' st'.data ∧
      PcOk (midEnv m0 st.data 0) (.cond (capZero o) l) (Host.addrOf (kt + bt.length)) st') hk hx hwf
    (fun _ h ↦ by cases h) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st' ⟨hm', hpc'⟩ hdf ↦ .done _ ?_
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hsv := hm.saved hm' hwf rfl hkeep
  have hcap : (capZero o).eval (midEnv m0 st.data 0) = (v.cap == 0) := by
    simp only [capZero, SBool.eval, Sym.eval, CmpOp.apply, low_W64, M.load C P hG 0 ho hw]
    rfl
  simp only [PcOk, hcap] at hpc'
  refine ⟨?_, ⟨?_, ?_, ?_, fun r hr hne ↦ ?_, ?_⟩⟩
  · by_cases hc : v.cap = 0
    · simp only [hc, beq_self_eq_true, ↓reduceIte] at hpc'
      exact .inl ⟨hc, hpc'⟩
    · simp only [beq_iff_eq, hc, ↓reduceIte] at hpc'
      exact .inr ⟨hc, hpc'⟩
  · show st'.data.regs.get64 .rsp = _
    rw [hm'.regs .rsp _ hrsp]
    exact ptr8
  · show st'.data.regs.get64 .rbx = _
    rw [hsv.1 .rbx rfl]
    exact M.rbx
  · rw [hdf]; exact M.df
  · rw [hsv.1 r hr]; exact M.regs r hr hne
  · obtain ⟨σ', hf, hl⟩ := M.frame
    exact ⟨σ', hf.congr hd, hl⟩

omit [Host] in
/-- A buffer apart from the stack `S` bytes below RSP (the `S + 8` bytes of the frame) has no
byte in the scratch window `[RSP - S, RSP + 8)`. -/
private theorem notScratch_of_apart {m0 : MachineData} {S : Nat} {b : BitVec 64} {n : Nat}
    (hnw : NoWrap b n) (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (hS0 : S ≤ (rspOf m0).toNat) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {i : Nat} (hi : i < n) :
    ¬ scratchRet m0 S (b + BitVec.ofNat 64 i) := fun hs => by
  rw [scratchRet_iff hS0 hS1, toNat_add_of_lt (a := b) (i := i) (by unfold NoWrap at hnw; omega)] at hs
  have hsub := toNat_sub_of_le (r := rspOf m0) (S := S) hS0
  unfold Apart NoWrap at *
  omega

/-- **A call of `free` on a vector's buffer**: from a test's fall-through, `free` takes the buffer
back and returns past the call, `Mid` with the buffer given back and no longer live. -/
theorem call_step (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (hdk : DfKept)
    (hfree : FreeSpec rt S) {bc : List Directive} {kc : Nat} {S' : SState} {o : Nat} {v : VecBuf}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc midS = some (S', .call "free"))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hrdi : S'.reg .rdi = some (.load 1 (o + 8) 8)) (hkeep : keeps midS S' = true)
    (ho : o + 16 ≤ 72) (hw : KeccakF.WordAt m0.dmem (hdrOf m0 + BitVec.ofNat 64 (o + 8)) v.buf)
    (hc : v.cap ≠ 0) (hl : (v.buf, v.n) ∈ live)
    (hnw : NoWrap v.buf v.n) (hav : Apart v.buf v.n (rspOf m0 - BitVec.ofNat 64 (S + 16)) (S + 24))
    (hpc : st.pc = Host.addrOf kc) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kc + bc.length) ∧
      Mid rt S σ0 m0 mp (fun a ↦ G a ∨ v.Blk a) (v.freed live) st') st := by
  let ret := (Host.addrOf (kc + bc.length)).toBitVec
  have hm := M.match C P hG ret
  have hwf := Mid.wf C (M.kept P) hG ret
  have hT := C.T
  have htop := C.top
  obtain ⟨σ', hf, hlive⟩ := M.frame
  refine df_then hdk (exec_at (R := fun st' ↦ Match (midEnv m0 st.data ret) S' st'.data ∧
      PcOk (midEnv m0 st.data ret) (.call "free") (Host.addrOf (kc + bc.length)) st') hk hx hwf
    (fun _ _ ↦ rfl) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have hsv := hm.saved hm2 hwf rfl hkeep
  have hrsp2 : rspOf st2.data = rspOf st.data - 8#64 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp, M.rsp]
    show stackBelow m0 16 + BitVec.ofInt 64 0 = _
    unfold stackBelow
    rw [show BitVec.ofInt 64 0 = 0#64 by decide]
    bv_omega
  have hrdi2 : reg st2.data .rdi = v.buf := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ hrdi]
    exact M.load C P hG ret (by omega) hw
  -- The call's return address, the only write.
  have hso : SameOutside st.data.dmem st2.data.dmem (InRange (rspOf st.data - 8#64) 8) := by
    intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    have hb : b = stackBelow m0 16 := by
      simp only [midEnv, Env.ofMachine_regions, regsOf, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hbs
      exact hbs.1.symm
    subst hb
    rw [M.rsp]
    unfold InRange stackBelow at *
    simp only at h1 h2
    generalize rspOf m0 = r at *
    bv_omega
  -- The runtime's precondition at the test, then at `free`'s entry.
  have hGmp : ∀ p, G p → ¬ scratchRet mp (S + 8) p := fun p h h' ↦
    (hG p h).1 (scratchRet_mp P.rsp hT htop h')
  have hpre1 : RtPre rt (S + 8) σ' st.data :=
    RtPre.of_frame P.pre hf (M.rsp.trans P.rsp.symm) le_rfl hGmp
  have hpre2 : RtPre rt S σ' st2.data := RtPre.of_push (j := 8) hpre1 hrsp2 hsv.2 hso
  have hf1 : Frame rt σ' σ' (InRange (rspOf st.data - 8#64) 8) (fun _ ↦ False) st.data st2.data :=
    Frame.of_writes hpre1 hsv.2 hso fun q hq ↦ by
      have h1 := hpre1.1.1
      have h2 := hpre1.1.2.1
      rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratchRet_iff h1 h2]
      omega
  have hdf2' : st2.data.df = false := hdf2.trans M.df
  have hl2' : (reg st2.data .rdi, v.n) ∈ σ'.live := by rw [hrdi2, hlive]; exact hl
  -- The buffer is apart from `free`'s scratch: its bytes are not below RSP at the entry.
  have hoff : ∀ i < v.n, ¬ scratchRet st2.data S (reg st2.data .rdi + BitVec.ofNat 64 i) := by
    intro i hi h
    rw [hrdi2] at h
    refine notScratch_of_apart hnw hav C.T htop hi ?_
    rw [scratchRet_iff hpre2.1.1 hpre2.1.2.1, hrsp2, M.rsp] at h
    rw [scratchRet_iff C.pre.1.1 C.pre.1.2.1]
    have hT := C.T
    have e1 := toNat_sub_of_le (r := rspOf m0) (S := 8) (by omega)
    have e2 := toNat_sub_of_le (r := rspOf m0 - 8#64) (S := 8) (by rw [e1]; omega)
    omega
  refine free_call_off (n := v.n) hfree hpc2.1 hpre2 hdf2' hl2' hoff
    fun st3 σ'' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 _ ↦ .done _ ⟨?_, ?_, ?_, hdf3, fun r hr hne ↦ ?_, ?_⟩
  · rw [hpc3, hpc2.2]
  · rw [hrsp3, hrsp2, M.rsp]
    bv_omega
  · show st3.data.regs.get64 .rbx = _
    rw [hsv3 .rbx rfl, hsv.1 .rbx rfl]
    exact M.rbx
  · rw [hsv3 r hr, hsv.1 r hr]
    exact M.regs r hr hne
  · refine ⟨σ'', ((hf.trans hf1).trans hf3).mono (fun q hq ↦ ?_) (fun q hq ↦ ?_), ?_⟩
    · rcases hq with (hq | hq) | hq
      · exact hq
      · have ep : (rspOf mp).toNat = (rspOf m0).toNat - 8 := by
          rw [P.rsp, toNat_sub_of_le (by omega)]
        rw [M.rsp, ← P.rsp, inRange_num (toNat_sub_of_le (by omega)) (by omega), ep] at hq
        rw [scratch_iff (by omega), ep]
        omega
      · have e2 : (rspOf st2.data).toNat = (rspOf m0).toNat - 16 := by
          rw [hrsp2, M.rsp, toNat_sub_of_le (by rw [toNat_sub_of_le (by omega)]; omega),
            toNat_sub_of_le (by omega)]
          omega
        have ep : (rspOf mp).toNat = (rspOf m0).toNat - 8 := by
          rw [P.rsp, toNat_sub_of_le (by omega)]
        rw [scratch_iff (by omega), e2] at hq
        rw [scratch_iff (by omega), ep]
        omega
    · rcases hq with (hq | hq) | hq
      · exact .inl hq
      · exact hq.elim
      · rw [hrdi2] at hq
        exact .inr ⟨hc, hq⟩
    · rw [hl3, hrdi2, hlive]
      unfold VecBuf.freed
      split
      · exact absurd ‹_› hc
      · rfl

end

/-! ## The run -/

/-- The buffers the drop gives back. -/
abbrev Gall (v1 v2 v3 : VecBuf) (a : BitVec 64) : Prop := v1.Blk a ∨ v2.Blk a ∨ v3.Blk a

theorem mem_freed {v : VecBuf} {b : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} (h : b ∈ l)
    (hne : v.cap ≠ 0 → b ≠ (v.buf, v.n)) : b ∈ v.freed l := by
  unfold VecBuf.freed
  split
  · exact h
  · exact (List.mem_erase_of_ne (hne ‹_›)).mpr h

theorem freed_zero {v : VecBuf} (h : v.cap = 0) (l : List (BitVec 64 × Nat)) : v.freed l = l := by
  unfold VecBuf.freed
  simp only [h, ↓reduceIte]

theorem pair_ne {a b : BitVec 64} {n n' : Nat} (h : a ≠ b) : (a, n) ≠ (b, n') :=
  fun e ↦ h (Prod.mk.inj e).1

section
variable [Host] {k : Nat} {v1 v2 v3 : VecBuf}

/-- The drop's end: back at the entry's return address, RSP 8 above, `DropPost`. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (v1 v2 v3 : VecBuf) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DropPost rt S σ0 v1 v2 v3 m0 st.data

/-- The writes before a test: the saved RBX and the scratch stack of the calls so far. -/
theorem w_mid {a : BitVec 64} (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp)
    (h : (InRange (rspOf m0 - 8#64) 8 a ∨ scratch mp (S + 8) a)) : scratch m0 (S + 16) a :=
  h.elim (slot_scratch C.T) fun h ↦ (scratch_mp P.rsp C.T C.top h).2.2

/-- The effect from the entry to a test. -/
theorem Mid.frame0 {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}
    (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st) :
    ∃ σ', Frame rt σ0 σ' (scratch m0 (S + 16)) G m0 st.data ∧ σ'.live = live := by
  obtain ⟨σ', hf, hl⟩ := M.frame
  refine ⟨σ', ((Frame.of_writes C.pre P.kept P.same fun _ h ↦ slot_scratchRet C.T C.top h).trans
    hf).mono (fun _ h ↦ w_mid C P h) (fun _ h ↦ h.elim False.elim id), hl⟩

/-- RBX restored from its slot by a block that reads it at offset 8 of region 0. -/
theorem rbx_restored {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}
    (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) : (midEnv m0 st.data 0).load 0 8 8 = reg m0 .rbx := by
  refine KeccakF.load_of_wordAt ?_
  show KeccakF.WordAt st.data.dmem (stackBelow m0 16 + BitVec.ofNat 64 8) _
  rw [stackBelow_add_8]
  exact M.slot C P hG

/-- **A tail call of `free`** on a live block, at a state with the entry's RSP, callee-saved
registers and return address, and the run's effect since the entry a `Frame`: `free` returns to
the entry's caller with the drop's `RtPostFree`, the block given back too and no longer live. -/
theorem tail_free (C : Ctx rt S σ0 m0) (hfree : FreeSpec rt S) {G : BitVec 64 → Prop} {σ' : RtState}
    {st5 : MachineState} (hpc : st5.pc = Kraken.label! "free") (ersp : rspOf st5.data = rspOf m0)
    (hsv : ∀ r, calleeSaved r = true → st5.data.regs.get64 r = m0.regs.get64 r)
    (hdf : st5.data.df = false) (hf : Frame rt σ0 σ' (scratch m0 (S + 16)) G m0 st5.data)
    (hG : ∀ a, G a → ¬ scratchRet m0 (S + 16) a) (hret : retOf st5.data = retOf m0) {n : Nat}
    (hl : (reg st5.data .rdi, n) ∈ σ'.live)
    (hoff : ∀ i < n, ¬ scratchRet m0 (S + 16) (reg st5.data .rdi + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      ∃ σ'', RtPostFree rt (S + 16) σ0 σ'' (fun a ↦ G a ∨ InRange (reg st5.data .rdi) n a) m0 st.data ∧
        σ''.live = σ'.live.erase (reg st5.data .rdi, n) ∧ st.data.df = false) st5 := by
  have hT := C.T
  have hpre : RtPre rt S σ' st5.data := RtPre.of_frame C.pre hf ersp (by omega) hG
  have hoff' : ∀ i < n, ¬ scratchRet st5.data S (reg st5.data .rdi + BitVec.ofNat 64 i) := by
    intro i hi h
    refine hoff i hi ?_
    rw [scratchRet_iff hpre.1.1 hpre.1.2.1, ersp] at h
    rw [scratchRet_iff C.pre.1.1 C.pre.1.2.1]
    omega
  refine free_call_off hfree hpc hpre hdf hl hoff'
    fun st6 σ'' hpc6 hrsp6 hsv6 hdf6 hf6 hl6 _ ↦ .done _ ⟨by rw [hpc6, hret], by rw [hrsp6, ersp], σ'',
      RtPostFree.of_frame (fun r hr ↦ (hsv6 r hr).trans (hsv r hr))
        ((hf.trans hf6).mono (fun q hq ↦ ?_) fun _ h ↦ h) fun _ h ↦ h, hl6, hdf6⟩
  rcases hq with hq | hq
  · exact hq
  · rw [scratch_iff (by rw [ersp]; omega), ersp] at hq
    rw [scratch_iff hT]
    omega

/-- **The last test**, at `b4`: the third vector's capacity zero returns (`b6`), else the tail call
of `free` on its buffer (`b5`). -/
theorem phase3 (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (C : Ctx rt S σ0 m0)
    (P : Pushed rt S σ0 m0 mp) (hv3 : VecOk σ0 m0 S v3 48) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset))
    (M : Mid rt S σ0 m0 mp (Gall v1 v2 v3) (v2.freed (v1.freed σ0.live)) st)
    (hG : ∀ a, Gall v1 v2 v3 a → Off m0 S a)
    (hl3 : v3.cap ≠ 0 → (v3.buf, v3.n) ∈ v2.freed (v1.freed σ0.live)) :
    Eventually (step1 Host.exe) (Done rt S σ0 v1 v2 v3 m0) st := by
  have hT := C.T
  have htop := C.top
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (test_step C P hdk hk4 (p4_exit ▸ p4.run) p4_mem p4_rsp p4_keeps (by decide)
    hv3.1 hpc M hG) fun st4 ⟨hbr, M4⟩ ↦ ?_
  have hst16 : StackOk m0 16 := StackOk.mono C.pre.1 (by omega)
  have hm := M4.match C P hG 0
  have hwf := Mid.wf C (M4.kept P) (st := st4) hG 0
  obtain ⟨σ', hf, hl⟩ := M4.frame0 C P
  rcases hbr with ⟨hc, hpc4⟩ | ⟨hc, hpc4⟩
  · -- No third buffer: return.
    rw [hp.label label_5_at, label_5_eq] at hpc4
    have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_then hdk (exec_at (R := fun st' ↦ Match (midEnv m0 st4.data 0) p6.out st'.data ∧
        PcOk (midEnv m0 st4.data 0) p6.exit (Host.addrOf (k + b6Offset + b6.length)) st') hk6 p6.run
      hwf (fun _ h ↦ by rw [p6_exit] at h; cases h) hpc4 hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st' ⟨hm', hpc'⟩ hdf6 ↦ .done _ ?_
    rw [p6_exit] at hpc'
    obtain ⟨hrsp6, hrbx6, hkr6⟩ := p6_regs
    have hd : st'.data.dmem = st4.data.dmem := hm'.dmem_eq hwf p6_mem
    refine ⟨?_, ?_, σ', RtPostFree.of_frame (fun r hr ↦ ?_) (hf.congr hd) fun _ h ↦ h, ?_, ?_⟩
    · simp only [PcOk] at hpc'
      rw [hpc']
      exact load_ret (rest := [(hdrOf m0, 72), (gotAddr "free", 8)]) hst16 fun j hj ↦ M4.ret C P hG hj
    · show st'.data.regs.get64 .rsp = _
      rw [hm'.regs .rsp _ hrsp6]
      exact frame_rsp (rest := [(hdrOf m0, 72), (gotAddr "free", 8)]) 16 8
    · by_cases hrb : r = .rbx
      · subst hrb
        rw [hm'.regs .rbx _ hrbx6]
        exact rbx_restored C P M4 hG
      · rw [hm'.regs r _ (hkr6 r (calleeSaved_other hr hrb))]
        exact M4.regs r hr hrb
    · rw [hl, freed_zero hc]
    · exact hdf6.trans M4.df
  · -- The tail call of `free` on the third buffer.
    rw [Nat.add_assoc, b4_next] at hpc4
    have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_then hdk (exec_at (R := fun st' ↦ Match (midEnv m0 st4.data 0) p5.out st'.data ∧
        PcOk (midEnv m0 st4.data 0) p5.exit (Host.addrOf (k + b5Offset + b5.length)) st') hk5 p5.run
      hwf (fun _ h ↦ by rw [p5_exit] at h; cases h) hpc4 hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st5 ⟨hm5, hpc5⟩ hdf5 ↦ ?_
    rw [p5_exit] at hpc5
    obtain ⟨hrsp5, hrdi5, hrbx5, hkr5⟩ := p5_regs
    have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq hwf p5_mem
    have ersp : rspOf st5.data = rspOf m0 := by
      show st5.data.regs.get64 .rsp = _
      rw [hm5.regs .rsp _ hrsp5]
      exact (frame_rsp (rest := [(hdrOf m0, 72), (gotAddr "free", 8)]) 16 0).trans (BitVec.add_zero _)
    have erdi : reg st5.data .rdi = v3.buf := by
      show st5.data.regs.get64 .rdi = _
      rw [hm5.regs .rdi _ hrdi5]
      exact M4.load C P hG 0 (by decide) hv3.2.1
    have hsv5 : ∀ r, calleeSaved r = true → st5.data.regs.get64 r = m0.regs.get64 r := by
      intro r hr
      by_cases hrb : r = .rbx
      · subst hrb
        rw [hm5.regs .rbx _ hrbx5]
        exact rbx_restored C P M4 hG
      · rw [hm5.regs r _ (hkr5 r (calleeSaved_other hr hrb))]
        exact M4.regs r hr hrb
    have hnw3 : NoWrap v3.buf v3.n := (C.pre.2.2.1.2.2 _ (hv3.2.2 hc).1).2.1
    have hoff3 : ∀ i < v3.n, ¬ scratchRet m0 (S + 16) (v3.buf + BitVec.ofNat 64 i) :=
      fun i hi ↦ notScratch_of_apart hnw3 (hv3.2.2 hc).2.2 C.T C.top hi
    refine Eventually.mono (tail_free C hfree hpc5 ersp hsv5 (hdf5.trans M4.df) (hf.congr hd5)
      (fun p h ↦ (hG p h).1) (retOf_congr ersp fun j hj ↦ by rw [hd5]; exact M4.ret C P hG hj)
      (n := v3.n) (by rw [erdi, hl]; exact hl3 hc) (fun i hi ↦ by rw [erdi]; exact hoff3 i hi))
      fun st6 ⟨h1, h2, σ'', hpost, hl6, hdf6⟩ ↦
      ⟨h1, h2, σ'', ?_, ?_, hdf6⟩
    · rw [erdi] at hpost
      exact hpost.mono_rt fun _ h ↦ h.elim id fun h ↦ .inr (.inr ⟨hc, h⟩)
    · rw [hl6, erdi, hl]
      unfold VecBuf.freed
      simp only [hc, ↓reduceIte]

/-- **The second test**, at `b2`: the second buffer freed (`b3`) unless its capacity is zero, then
`phase3`. -/
theorem phase2 (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (C : Ctx rt S σ0 m0)
    (P : Pushed rt S σ0 m0 mp) (hv2 : VecOk σ0 m0 S v2 24) (hv3 : VecOk σ0 m0 S v3 48)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset))
    (M : Mid rt S σ0 m0 mp (Gall v1 v2 v3) (v1.freed σ0.live) st)
    (hG : ∀ a, Gall v1 v2 v3 a → Off m0 S a)
    (hl2 : v2.cap ≠ 0 → (v2.buf, v2.n) ∈ v1.freed σ0.live)
    (hl3 : v3.cap ≠ 0 → (v3.buf, v3.n) ∈ v2.freed (v1.freed σ0.live)) :
    Eventually (step1 Host.exe) (Done rt S σ0 v1 v2 v3 m0) st := by
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (test_step C P hdk hk2 (p2_exit ▸ p2.run) p2_mem p2_rsp p2_keeps (by decide)
    hv2.1 hpc M hG) fun st2 ⟨hbr, M2⟩ ↦ ?_
  rcases hbr with ⟨hc, hpc2⟩ | ⟨hc, hpc2⟩
  · rw [hp.label label_4_at, label_4_eq] at hpc2
    exact phase3 hp hdk hfree C P hv3 hpc2 (M2.weaken (fun _ h ↦ h) (freed_zero hc _)) hG hl3
  · rw [Nat.add_assoc, b2_next] at hpc2
    have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine Eventually.bind (call_step C P hdk hfree hk3 (p3_exit ▸ p3.run) p3_mem p3_regs.1
      p3_regs.2 p3_keeps (by decide) hv2.2.1 hc (hl2 hc) (C.pre.2.2.1.2.2 _ (hv2.2.2 hc).1).2.1 (hv2.2.2 hc).2.2
      hpc2 M2 hG) fun st3 ⟨hpc3, M3⟩ ↦ ?_
    rw [Nat.add_assoc, b3_next] at hpc3
    exact phase3 hp hdk hfree C P hv3 hpc3
      (M3.weaken (fun _ h ↦ h.elim id fun h ↦ .inr (.inl h)) rfl) hG hl3

/-- **The first call**, at `b1`: the first buffer freed, then `phase2`. -/
theorem phase1 (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (C : Ctx rt S σ0 m0)
    (P : Pushed rt S σ0 m0 mp) (hv1 : VecOk σ0 m0 S v1 0) (hv2 : VecOk σ0 m0 S v2 24)
    (hv3 : VecOk σ0 m0 S v3 48) (hc : v1.cap ≠ 0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (M : Mid rt S σ0 m0 mp (Gall v1 v2 v3) σ0.live st)
    (hG : ∀ a, Gall v1 v2 v3 a → Off m0 S a)
    (hl2 : v2.cap ≠ 0 → (v2.buf, v2.n) ∈ v1.freed σ0.live)
    (hl3 : v3.cap ≠ 0 → (v3.buf, v3.n) ∈ v2.freed (v1.freed σ0.live)) :
    Eventually (step1 Host.exe) (Done rt S σ0 v1 v2 v3 m0) st := by
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (call_step C P hdk hfree hk1 (p1_exit ▸ p1.run) p1_mem p1_regs.1
    p1_regs.2 p1_keeps (by decide) hv1.2.1 hc (hv1.2.2 hc).1 (C.pre.2.2.1.2.2 _ (hv1.2.2 hc).1).2.1 (hv1.2.2 hc).2.2
    hpc M hG) fun st1 ⟨hpc1, M1⟩ ↦ ?_
  rw [Nat.add_assoc, b1_next] at hpc1
  exact phase2 hp hdk hfree C P hv2 hv3 hpc1 (M1.weaken (fun _ h ↦ h.elim id .inl) rfl) hG hl2 hl3

/-- **After the push**, the entry block's state (RBX pushed to the slot below the return address,
RBX the block, the other callee-saved registers kept): `Pushed`, and `Mid` with nothing freed. -/
theorem pushed_of {G : BitVec 64 → Prop} (C : Ctx rt S σ0 m0) (hwf : (midEnv m0 m0 0).WF)
    {S0 : SState} {st1 : MachineState} (hm1 : Match (midEnv m0 m0 0) S0 st1.data)
    (hmem : S0.mem = [⟨0, 8, 8, .reg .rbx⟩]) (hrsp : S0.reg .rsp = some (.ptr 0 8))
    (hrbx : S0.reg .rbx = some (.ptr 1 (-30016)))
    (hkr : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], S0.reg r = some (.reg r))
    (hdf1 : st1.data.df = false) :
    Pushed rt S σ0 m0 st1.data ∧ Mid rt S σ0 m0 st1.data G σ0.live st1 := by
  have hb0 : (midEnv m0 m0 0).regions[0]? = some (stackBelow m0 16, 16 + 8) := rfl
  have ersp : rspOf st1.data = rspOf m0 - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp]
    exact ptr8
  have hso : SameOutside m0.dmem st1.data.dmem (InRange (rspOf m0 - 8#64) 8) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    rw [hb0] at hbs
    cases hbs
    unfold InRange stackBelow at *
    simp only at h1 h2
    generalize rspOf m0 = r at *
    bv_omega
  have hslot : KeccakF.WordAt st1.data.dmem (rspOf m0 - 8#64) (reg m0 .rbx) := by
    have := hm1.bytesAt_write hb0 (o := 8) (n := 8) (by decide) (v := .reg .rbx)
      fun i hi ↦ by rw [hmem]; exact findWrite_head hi
    rwa [stackBelow_add_8] at this
  have hkept : Kept m0.dmem st1.data.dmem := hm1.kept hwf
  have P : Pushed rt S σ0 m0 st1.data :=
    ⟨ersp, hkept, hso, hslot, RtPre.of_push (j := 8) (S := S + 8) (σ := σ0)
      (show RtPre rt (S + 8 + 8) σ0 m0 by rw [show S + 8 + 8 = S + 16 by omega]; exact C.pre) ersp
      hkept hso⟩
  refine ⟨P, ersp, ?_, hdf1, fun r hr hne ↦ ?_, σ0, Frame.refl P.pre, rfl⟩
  · show st1.data.regs.get64 .rbx = _
    rw [hm1.regs .rbx _ hrbx]
    exact ofInt_neg _
  · rw [hm1.regs r _ (hkr r (calleeSaved_other hr hne))]
    rfl

/-- The environment at entry describes the machine. -/
theorem match_entry (C : Ctx rt S σ0 m0) : Match (midEnv m0 m0 0) entryS m0 := by
  have hb := match_ofMachine (m := m0) (regions := regsOf m0) (vars := fun _ ↦ 0) (ret := 0)
    (sregions := [24, 72, 8]) (known := [(.rsp, .ptr 0 16), (.rdi, .ptr 1 (-30016))]) (labels := [])
    (bounds := []) (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨?_, ?_, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  · apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
    intro i hi
    simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, regsOf, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    exact C.got.byte (List.mem_singleton_self _) hi
  · show rspOf m0 = stackBelow m0 16 + BitVec.ofInt 64 16
    unfold stackBelow
    rw [show BitVec.ofInt 64 16 = 16#64 by decide]
    bv_omega
  · show reg m0 .rdi = hdrOf m0 + BitVec.ofInt 64 (-30016)
    exact (ofInt_neg _).symm

/-- **The drop of a `SkipBlock` meets its contract**, using `free`'s (`FreeSpec`). -/
theorem drop_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (σ : RtState) :
    Spec (Kraken.label! entryLabel) (DropPre rt S σ v1 v2 v3) (DropPost rt S σ v1 v2 v3) := by
  intro m0 ⟨hpre, hdf, hm, hnw, hap, hown, hgot, hv1, hv2, hv3, h12, h13, h23⟩
  have C : Ctx rt S σ m0 := ⟨hpre, hm, hnw, hap, hown, hgot⟩
  have hG : ∀ a, Gall v1 v2 v3 a → Off m0 S a := fun a h ↦
    h.elim (vec_off C hv1) fun h ↦ h.elim (vec_off C hv2) (vec_off C hv3)
  have hl2 : v2.cap ≠ 0 → (v2.buf, v2.n) ∈ v1.freed σ.live := fun hc ↦
    mem_freed (hv2.2.2 hc).1 fun hc1 ↦ pair_ne (h12 hc1 hc).symm
  have hl3 : v3.cap ≠ 0 → (v3.buf, v3.n) ∈ v2.freed (v1.freed σ.live) := fun hc ↦
    mem_freed (mem_freed (hv3.2.2 hc).1 fun hc1 ↦ pair_ne (h13 hc1 hc).symm)
      fun hc2 ↦ pair_ne (h23 hc2 hc).symm
  rw [hp.label entry_at, entry_eq]
  have hwf := Mid.wf C (G := fun _ ↦ False) (st := ⟨m0, Host.addrOf k⟩) (fun _ _ h ↦ h) (fun _ h ↦ h.elim) 0
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match (midEnv m0 m0 0) p0.out st.data ∧
      PcOk (midEnv m0 m0 0) p0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 p0.run hwf
    (fun _ h ↦ by rw [p0_exit] at h; cases h) (match_entry C) fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [p0_exit] at hpc1
  obtain ⟨hrsp0, hrbx0, hkr0⟩ := p0_regs
  obtain ⟨P, M⟩ := pushed_of (G := Gall v1 v2 v3) C hwf hm1 p0_mem hrsp0 hrbx0 hkr0 (hdf1.trans hdf)
  have hcap : (capZero 0).eval (midEnv m0 m0 0) = (v1.cap == 0) := by
    simp only [capZero, SBool.eval, Sym.eval, CmpOp.apply, low_W64,
      KeccakF.load_of_wordAt (env := midEnv m0 m0 0) (r := 1) (off := 0) hv1.1]
    rfl
  simp only [PcOk, hcap] at hpc1
  by_cases hc : v1.cap = 0
  · simp only [hc, beq_self_eq_true, ↓reduceIte] at hpc1
    rw [hp.label label_2_at, label_2_eq] at hpc1
    exact phase2 hp hdk hfree C P hv2 hv3 hpc1 (M.weaken (fun _ h ↦ h) (freed_zero hc _)) hG hl2 hl3
  · simp only [beq_iff_eq, hc, ↓reduceIte] at hpc1
    rw [Nat.add_assoc, b0_next] at hpc1
    exact phase1 hp hdk hfree C P hv1 hv2 hv3 hc hpc1 M hG hl2 hl3

end

end

/-- info: 'ProverX64V3Clmul.KeccakGkr.DropSkipBlock.drop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_spec

end ProverX64V3Clmul.KeccakGkr.DropSkipBlock
