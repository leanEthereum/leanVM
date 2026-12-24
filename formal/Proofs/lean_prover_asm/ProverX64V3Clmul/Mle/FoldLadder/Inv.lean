module

public import ProverX64V3Clmul.Mle.FoldLadder.Facts
public import ProverX64V3Clmul.Mle.EqEval.Proof
public import ProverX64V3Clmul.Block
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Runtime.Common

/-!
# `fold_ladder`'s run: the call and its invariants (x86-64)

A call (`Call`): the runtime, the stack for `free`, the runtime's state, the vector's words, the
buffer's block, the table `cs` and the point `ps`, the entry state `m0`. `Ctx c m1`: the entry's
facts (`FoldPre`), and `m1`, memory after the entry block: the frame's words stored, memory the
same elsewhere.

After the entry block (`Frm`): RSP 72 below the entry's, RSI the table's length, memory changed
since `m1` only in the table's `24 len` bytes. In the loops (`Base`), also RDI the end of `point`,
R9 the buffer, R10 and R11 the evens below `len + 1` and `len`, XMM0 `G_SPILL_256`'s first 16 bytes. The table holds `c` (`BufAt`), and the
model from coordinate `j` on is `foldLadder c L (ps.drop j)` (`Model`):

- `Head` at the coordinates' head (directive 30), coordinate `j`'s address in RAX, `L` in R14;
- `Pair` at the pairs' head (44): pair `i` of `h = L / 2`, the table the pass after `i` pairs
  (`partPass`), the coordinate's operands in XMM1 to XMM3;
- `Next` at the next coordinate (26), the coordinate's pass done;
- `End` at the end (102): the table's entry 0 the result.

Memory the loops read and do not write is the entry's (`Frm.get_off`): the point, the vector's
words, the GOT slot, the return address.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverAsm.FieldE (F192 pair)
open ProverAsm.Mle (Buf foldLadder ladderPass)

@[expose] public section

/-- A call of `fold_ladder`. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  cap : BitVec 64
  buf : BitVec 64
  lenBV : BitVec 64
  n : Nat
  cs : List E
  ps : List E
  m0 : MachineData

namespace Call

/-- The table's length. -/
abbrev len (c : Call) : Nat := c.cs.length

/-- Coordinate `j`'s address. -/
abbrev pt (c : Call) (j : Nat) : BitVec 64 := reg c.m0 .rdx + BitVec.ofNat 64 (24 * j)

/-- The entry's precondition. -/
abbrev Pre [Kraken.Labels] (c : Call) : Prop :=
  FoldPre c.rt c.S c.σ c.cap c.buf c.lenBV c.n c.cs c.ps c.m0

/-- The bytes the entry block writes: the frame's 64 bytes below the entry's RSP. -/
abbrev fw (c : Call) : BitVec 64 := rspOf c.m0 - 64#64

end Call

/-- A byte the run does not write before `free`: off the frame's words and the table. -/
def Off (c : Call) (a : BitVec 64) : Prop := ¬ InRange c.fw 64 a ∧ ¬ InRange c.buf (24 * c.len) a

/-- **After the entry block**: the entry's facts, and `m1` with the frame's words, memory the same
elsewhere. -/
structure Ctx [Kraken.Labels] (c : Call) (m1 : MachineData) : Prop where
  V : c.Pre
  same : SameOutside c.m0.dmem m1.dmem (InRange c.fw 64)
  kept : Kept c.m0.dmem m1.dmem
  words : ∀ q ∈ savedAt, KeccakF.WordAt m1.dmem (stackBelow c.m0 80 + BitVec.ofNat 64 q.2)
    (c.m0.regs.get64 q.1)
  w16 : KeccakF.WordAt m1.dmem (stackBelow c.m0 80 + BitVec.ofNat 64 16) (reg c.m0 .rsi)
  w24 : KeccakF.WordAt m1.dmem (stackBelow c.m0 80 + BitVec.ofNat 64 24) (reg c.m0 .rdi)

/-- **After the entry block**: RSP 72 below the entry's, RSI the table's length, the direction flag
clear, memory changed since `m1` only in the table. -/
structure Frm (c : Call) (m1 : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = rspOf c.m0 - 72#64
  rsi : reg st.data .rsi = c.lenBV
  df : st.data.df = false
  same : SameOutside m1.dmem st.data.dmem (InRange c.buf (24 * c.len))
  kept : Kept m1.dmem st.data.dmem

/-- **In the loops**: `Frm`, and the registers the loops keep, XMM0 the reduction's table. -/
structure Base (c : Call) (m1 : MachineData) (st : MachineState) : Prop extends Frm c m1 st where
  rdi : reg st.data .rdi = c.pt c.ps.length
  r9 : reg st.data .r9 = c.buf
  r10 : (reg st.data .r10).toNat = 2 * ((c.len + 1) / 2)
  r11 : (reg st.data .r11).toNat = 2 * (c.len / 2)
  xmm0 : st.data.zmms.get (AvxReg.xmm .mm0) = ProverAsm.FieldE.gSpill

/-- The model from coordinate `j` on: `fold_ladder`'s result is `foldLadder t L (ps.drop j)`. -/
def Model (c : Call) (j : Nat) (t : Buf E) (L : Nat) : Prop :=
  foldLadder (curBuf c.cs) c.len c.ps = foldLadder t L (c.ps.drop j) ∧ L ≤ c.len

variable [Host] {k : Nat}

/-- **At the coordinates' head** (directive 30), coordinate `j` next, `L` in R14, the table `t`. -/
structure Head (k : Nat) (c : Call) (m1 : MachineData) (j : Nat) (t : Buf E) (L : Nat)
    (st : MachineState) : Prop extends Base c m1 st where
  pc : st.pc = Host.addrOf (k + 30)
  rax : reg st.data .rax = c.pt j
  hj : j < c.ps.length
  r14 : reg st.data .r14 = BitVec.ofNat 64 L
  tab : BufAt st.data.dmem c.buf c.len t
  model : Model c j t L

/-- **At the next coordinate** (directive 26), coordinate `j` done: the table `t`, `L` in R14. -/
structure Next (k : Nat) (c : Call) (m1 : MachineData) (j : Nat) (t : Buf E) (L : Nat)
    (st : MachineState) : Prop extends Base c m1 st where
  pc : st.pc = Host.addrOf (k + 26)
  rax : reg st.data .rax = c.pt j
  hj : j < c.ps.length
  r14 : reg st.data .r14 = BitVec.ofNat 64 L
  tab : BufAt st.data.dmem c.buf c.len t
  model : Model c (j + 1) t L

/-- **At the pairs' head** (directive 44), pair `i` of `h` next for coordinate `j`: the table the
pass after `i` pairs of the table `t`, the coordinate's operands in XMM1 to XMM3. -/
structure Pair (k : Nat) (c : Call) (m1 : MachineData) (j : Nat) (t : Buf E) (h i : Nat)
    (st : MachineState) : Prop extends Base c m1 st where
  pc : st.pc = Host.addrOf (k + 44)
  rax : reg st.data .rax = c.pt j
  hj : j < c.ps.length
  r14 : reg st.data .r14 = BitVec.ofNat 64 h
  r15 : reg st.data .r15 = BitVec.ofNat 64 (2 * h)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (2 * i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (24 * i)
  hi : i < h
  hh : 2 * h ≤ c.len
  coord : Coord st.data.zmms (ProverAsm.Mle.F192.ofE (c.ps[j]'hj))
  tab : BufAt st.data.dmem c.buf c.len (partPass (c.ps[j]'hj) t i)
  model : Model c (j + 1) (ladderPass (c.ps[j]'hj) h t) h

/-- **At the end** (directive 102): the table's entry 0 the result. -/
structure End (k : Nat) (c : Call) (m1 : MachineData) (t : Buf E) (st : MachineState) : Prop
    extends Frm c m1 st where
  pc : st.pc = Host.addrOf (k + 102)
  tab : BufAt st.data.dmem c.buf c.len t
  model : foldLadder (curBuf c.cs) c.len c.ps = t 0

end

/-! ## Numbers -/

public section

namespace Ctx

variable [Kraken.Labels] {c : Call} {m1 : MachineData} (C : Ctx c m1)
include C

theorem T : c.S + 80 ≤ (rspOf c.m0).toNat := C.V.pre.1.1
theorem top : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := C.V.pre.1.2.1
theorem stk : (rspOf c.m0 - BitVec.ofNat 64 (c.S + 80)).toNat = (rspOf c.m0).toNat - (c.S + 80) :=
  KeccakGkr.toNat_sub_of_le C.T
theorem F : (stackBelow c.m0 80).toNat = (rspOf c.m0).toNat - 80 :=
  Calib.stackBelow_toNat (by have := C.T; omega)
theorem fw_toNat : c.fw.toNat = (rspOf c.m0).toNat - 64 := by
  have := C.T
  exact KeccakGkr.toNat_sub_of_le (r := rspOf c.m0) (S := 64) (by omega)

/-- The table's block, when the table is not empty: live, data memory not wrapping around. -/
theorem live (h : 0 < c.len) : (c.buf, c.n) ∈ c.σ.live ∧ 24 * c.len ≤ c.n ∧ c.cap ≠ 0 ∧
    Mapped c.m0.dmem c.buf c.n ∧ NoWrap c.buf c.n := by
  obtain ⟨hc, hl, hn⟩ := C.V.live h
  have := C.V.pre.2.2.1.2.2 _ hl
  exact ⟨hl, hn, hc, this.1, this.2.1⟩

/-- The table does not wrap around. -/
theorem tabNW : c.buf.toNat + 24 * c.len ≤ 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos c.len with h | h
  · rw [h]; have := c.buf.isLt; omega
  · obtain ⟨-, hn, -, -, hnw⟩ := C.live h
    unfold NoWrap at hnw
    omega

theorem len_lt : c.len + 1 < 2 ^ 64 := by
  have := C.tabNW
  omega

theorem lenBV_eq : c.lenBV = BitVec.ofNat 64 c.len := by
  show c.lenBV = BitVec.ofNat 64 c.cs.length
  rw [← C.V.len, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A byte of a range off the stack the call may use is none of the frame's words. -/
theorem notFw {a : BitVec 64} {na i : Nat} (hnw : NoWrap a na)
    (hs : Apart a na (rspOf c.m0 - BitVec.ofNat 64 (c.S + 80)) (c.S + 88)) (hi : i < na) :
    ¬ InRange c.fw 64 (a + BitVec.ofNat 64 i) := by
  have := C.T
  have := C.top
  have hfw := C.fw_toNat
  exact notIn_of_apart hnw (by unfold NoWrap; omega) (apart_sub hs (by rw [hfw, C.stk]; omega)
    (by rw [hfw, C.stk]; omega)) hi

/-- **The table at the entry**, in `m1`: the entry block does not write it. -/
theorem tab0 : BufAt m1.dmem c.buf c.len (curBuf c.cs) := by
  intro x hx
  have h0 : 0 < c.len := by omega
  obtain ⟨-, hn, -, -, hnw⟩ := C.live h0
  have := C.V.cur x hx
  rw [curBuf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
  refine FoldLadder.EAt.of_agree this fun j hj ↦ C.same _ ?_
  rw [addr_add]
  exact C.notFw hnw C.V.bufStack (by omega)

/-- A byte of a range off the stack the call may use and apart from the table's block is `Off`. -/
theorem off {a : BitVec 64} {na i : Nat} (hnw : NoWrap a na)
    (hs : Apart a na (rspOf c.m0 - BitVec.ofNat 64 (c.S + 80)) (c.S + 88))
    (hb : 0 < c.len → Apart a na c.buf c.n) (hi : i < na) : Off c (a + BitVec.ofNat 64 i) := by
  have := C.T
  have := C.top
  have hfw := C.fw_toNat
  refine ⟨notIn_of_apart hnw (by unfold NoWrap; omega) (apart_sub hs (by rw [hfw, C.stk]; omega)
    (by rw [hfw, C.stk]; omega)) hi, ?_⟩
  rcases Nat.eq_zero_or_pos c.len with h0 | h0
  · intro h
    unfold InRange at h
    rw [h0] at h
    omega
  · have hl := C.live h0
    exact notIn_of_apart hnw (by have := C.tabNW; unfold NoWrap; omega)
      (apart_sub (hb h0) le_rfl (by omega)) hi

/-- The point's bytes are `Off`. -/
theorem off_pt {j i : Nat} (hj : j < c.ps.length) (hi : i < 24) : Off c (c.pt j + BitVec.ofNat 64 i) := by
  rw [addr_add]
  exact C.off (na := 24 * c.ps.length) (by have := C.V.ptsNW; unfold NoWrap; omega) C.V.ptsStack
    (fun _ ↦ C.V.ptsBuf) (by omega)

/-- The vector's words are `Off`. -/
theorem off_hdr {i : Nat} (hi : i < 24) : Off c (reg c.m0 .rsi + BitVec.ofNat 64 i) :=
  C.off C.V.hdrNW C.V.hdrStack (fun _ ↦ KeccakGkr.apart_symm C.V.bufHdr) hi

/-- `free`'s GOT slot is `Off`. -/
theorem off_got {i : Nat} (hi : i < 8) : Off c (gotAddr "free" + BitVec.ofNat 64 i) := by
  obtain ⟨-, hnw, hs, ha⟩ := C.V.got.1 "free" (List.mem_singleton_self _)
  exact C.off hnw hs (fun _ ↦ ha (c.buf, c.n) (by simp)) hi

/-- The return address is `Off`. -/
theorem off_ret {i : Nat} (hi : i < 8) : Off c (rspOf c.m0 + BitVec.ofNat 64 i) := by
  have := C.T
  have := C.top
  have hfw := C.fw_toNat
  have ha : (rspOf c.m0 + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat + i :=
    Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Runtime.inRange_iff (by omega), hfw, ha] at h
    omega
  · rcases Nat.eq_zero_or_pos c.len with h0 | h0
    · unfold InRange at h
      rw [h0] at h
      omega
    · have hs := C.V.bufStack
      have hl := C.live h0
      have hnw := C.tabNW
      unfold Apart at hs
      rw [C.stk] at hs
      rw [Runtime.inRange_iff hnw, ha] at h
      omega

/-- A frame byte at offset `o < 88` is not in the table. -/
theorem frame_notTab {o : Nat} (ho : o < 88) :
    ¬ InRange c.buf (24 * c.len) (stackBelow c.m0 80 + BitVec.ofNat 64 o) := by
  intro h
  rcases Nat.eq_zero_or_pos c.len with h0 | h0
  · unfold InRange at h
    rw [h0] at h
    omega
  · have hs := C.V.bufStack
    have hl := C.live h0
    have hnw := C.tabNW
    have := C.T
    have := C.top
    have hF := C.F
    unfold Apart at hs
    rw [C.stk] at hs
    rw [Runtime.inRange_iff hnw, Sym.toNat_add_ofNat _ _ (by omega), hF] at h
    omega

end Ctx

namespace Frm

variable [Kraken.Labels] {c : Call} {m1 : MachineData} {st : MachineState}

/-- **Memory the loops do not write** is the entry's. -/
theorem get_off (C : Ctx c m1) (B : Frm c m1 st) {a : BitVec 64} (ha : Off c a) :
    st.data.dmem.get? a = c.m0.dmem.get? a :=
  (B.same a ha.2).trans (C.same a ha.1)

/-- The frame's bytes at offsets `16` to `88` are `m1`'s. -/
theorem get_frame (C : Ctx c m1) (B : Frm c m1 st) {o : Nat} (ho : o < 88) :
    st.data.dmem.get? (stackBelow c.m0 80 + BitVec.ofNat 64 o) =
      m1.dmem.get? (stackBelow c.m0 80 + BitVec.ofNat 64 o) :=
  B.same _ (C.frame_notTab ho)

theorem frame_word (C : Ctx c m1) (B : Frm c m1 st) {o : Nat} (ho : o + 8 ≤ 88) {w : BitVec 64}
    (h : KeccakF.WordAt m1.dmem (stackBelow c.m0 80 + BitVec.ofNat 64 o) w) :
    KeccakF.WordAt st.data.dmem (stackBelow c.m0 80 + BitVec.ofNat 64 o) w := by
  refine Runtime.BytesAt.of_same h fun j hj ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  rw [addr_add]
  exact B.get_frame C (by omega)

/-- The point's coordinate `j`. -/
theorem pt (C : Ctx c m1) (B : Frm c m1 st) {j : Nat} (hj : j < c.ps.length) :
    EAt st.data.dmem (c.pt j) (c.ps[j]'hj) :=
  FoldLadder.EAt.of_agree (C.V.pts j hj) fun _ hi ↦ B.get_off C (C.off_pt hj hi)

end Frm

end

end ProverX64V3Clmul.Mle.FoldLadder
