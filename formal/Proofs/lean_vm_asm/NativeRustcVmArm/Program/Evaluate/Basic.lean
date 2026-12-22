module

public import NativeRustcVmArm.Program.Evaluate.Exec
public import NativeRustcVmArm.Spec.Program
public import NativeRustcVm.Program.Evaluate
public import NativeRustcVm.Arrays.ReadLemmas
public meta import NativeRustcVmArm.Program.Evaluate.Exec

/-!
# `evaluate`: arguments, frame, states (AArch64)

From the entry state `m0` (`out` X0, the words X1, X2, the point X3, X4, `low` X5, the `Scaled` X6):
the precondition's parts (`P`), the body (`Fr`, the 224-byte frame with `out`, `low` and the
`Scaled` as outputs), the model's names (`lowN`, `hpt`, `lowW`, `resE`), the loop's state (`LS`)
and the reads and environments of the blocks.
-/

namespace NativeRustcVmArm.Program.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVm.Program.Evaluate
open NativeRustcVm (Region wordOf wordsOf ewOf ewsOf WordAt EWAt EWsAt)
open NativeRustcVm.Transcript (OptEWAt off)

@[expose] public section

/-- The stack `evaluate` uses. -/
abbrev NE : Nat := programEvaluateStack

/-- The arguments. -/
abbrev oA (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
abbrev wA (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
abbrev wN (m0 : MachineData) : Nat := m0.regs.X2.toNat
abbrev pA (m0 : MachineData) : BitVec 64 := m0.regs.X3.toBitVec
abbrev pN (m0 : MachineData) : Nat := m0.regs.X4.toNat
abbrev lA (m0 : MachineData) : BitVec 64 := m0.regs.X5.toBitVec
abbrev sA (m0 : MachineData) : BitVec 64 := m0.regs.X6.toBitVec
abbrev nL : Nat := 24 * lowCount
abbrev nS : Nat := NativeRustcVm.Field.scaledBytes

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := m0.regs.SP.toBitVec - BitVec.ofNat 64 224

/-- The outputs: `out`, `low`, the `Scaled`. -/
def outs (m0 : MachineData) : List Region := [⟨oA m0, 32⟩, ⟨lA m0, nL⟩, ⟨sA m0, nS⟩]

/-- A state of the body. -/
abbrev Fr (m0 st : MachineData) : Prop := Frame m0 224 NE slots (outs m0) st

/-- The model's names. -/
abbrev lowN (m0 : MachineData) : Nat := min (pN m0) blockLog
abbrev lpt (m0 : MachineData) : Array EW := (ewsOf m0.dmem (pA m0) (lowN m0)).toArray
abbrev hA (m0 : MachineData) : BitVec 64 := pA m0 + BitVec.ofNat 64 (24 * lowN m0)
abbrev hN (m0 : MachineData) : Nat := pN m0 - lowN m0
abbrev hpt (m0 : MachineData) : Array EW := (ewsOf m0.dmem (hA m0) (hN m0)).toArray
abbrev lowW (m0 : MachineData) : Array EW := eqKernelScaled (lpt m0)
abbrev prg (m0 : MachineData) : NativeVm.Model.Program := progOf m0 m0.regs.X1 m0.regs.X2
abbrev resE (m0 : MachineData) : Option EW := (prg m0).evaluate (slice m0 m0.regs.X3 m0.regs.X4)

/-- What the contract asks of the state `evaluate` returns in. -/
abbrev Goal [Host] (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ ProgramEvaluatePost m0 st.data

/-- The precondition's parts. -/
structure P (m0 : MachineData) : Prop where
  st : StackOk m0 NE
  hdr : programHeader ≤ wN m0
  w : AreaOk m0 (wA m0) (8 * wN m0) NE
  p : SliceOk m0 m0.regs.X3 m0.regs.X4 NE
  l : AreaOk m0 (lA m0) nL NE
  s : AreaOk m0 (sA m0) nS NE
  o : AreaOk m0 (oA m0) 32 NE
  ow : Apart (oA m0) 32 (wA m0) (8 * wN m0)
  op : Apart (oA m0) 32 (pA m0) (24 * pN m0)
  ol : Apart (oA m0) 32 (lA m0) nL
  os : Apart (oA m0) 32 (sA m0) nS
  lw : Apart (lA m0) nL (wA m0) (8 * wN m0)
  lp : Apart (lA m0) nL (pA m0) (24 * pN m0)
  ls : Apart (lA m0) nL (sA m0) nS
  sw : Apart (sA m0) nS (wA m0) (8 * wN m0)
  sp : Apart (sA m0) nS (pA m0) (24 * pN m0)

theorem P.intro {m0 : MachineData} (h : ProgramEvaluatePre m0) : P m0 :=
  let ⟨st, hdr, w, p, l, s, o, ow, op, ol, os, lw, lp, ls, sw, sp⟩ := h
  ⟨st, hdr, w, p, l, s, o, ow, op, ol, os, lw, lp, ls, sw, sp⟩

/-- **The loop's state** before block `b` with the total and the cursor `acc`. -/
structure LS (m0 : MachineData) (b : Nat) (acc : EW × Nat) (st : MachineData) : Prop where
  fr : Fr m0 st
  x19 : st.regs.X19 = m0.regs.X5
  x20 : st.regs.X20 = m0.regs.X2
  x21 : st.regs.X21 = m0.regs.X1
  x22 : st.regs.X22.toNat = 2 ^ lowN m0
  x23 : st.regs.X23.toBitVec = hA m0
  x24 : st.regs.X24.toNat = hN m0
  x25 : st.regs.X25.toNat = b + 1
  x27 : st.regs.X27 = acc.1.c0
  x28 : st.regs.X28 = acc.1.c1
  x26 : st.regs.X26 = acc.1.c2
  x29 : st.regs.X29.toBitVec = fb m0 + BitVec.ofNat 64 72
  out : WordAt st.dmem (fb m0 + BitVec.ofNat 64 8) m0.regs.X0
  cur : WordAt st.dmem (fb m0 + BitVec.ofNat 64 16) acc.2.toUInt64
  low : EWsAt st.dmem (lA m0) (lowW m0).toList

end

public section

variable {m0 : MachineData}

theorem stack_eq : NE = 224 + max (max eqKernelScaledStack eqEvalFnStack)
    (max programBlockValueStack ewMulStack) := rfl

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 224 := by native_decide
theorem slots_ge : ∀ p ∈ slots, 128 ≤ p.1 := by native_decide
theorem x30_mem : XReg.X30 ∈ slots.map (·.2) :=
  List.mem_map.mpr ⟨(136, .X30), by simp [slots], rfl⟩

theorem F_le : 224 ≤ NE := by
  unfold NE programEvaluateStack; omega

theorem lowN_le : lowN m0 ≤ 13 := Nat.min_le_right _ _
theorem lowN_le_pN : lowN m0 ≤ pN m0 := Nat.min_le_left _ _

theorem wN_le (h : P m0) : wN m0 ≤ 2 ^ 61 := by
  have := h.w.1.2; unfold NoWrap at this; omega

theorem pow_lowN : 2 ^ lowN m0 ≤ 8192 := Nat.pow_le_pow_right (by native_decide) lowN_le

theorem lowW_length : (lowW m0).toList.length = 2 ^ lowN m0 := by
  rw [Array.length_toList, eqKernelScaled_size]
  simp [ewsOf]

theorem hlw : 24 * (lowW m0).toList.length ≤ nL := by
  rw [lowW_length]; have := pow_lowN (m0 := m0); show _ ≤ 24 * 8192; omega

theorem hpt_size : (hpt m0).size = hN m0 := by simp [ewsOf]

theorem prg_size : (prg m0).words.size = wN m0 := by simp [prg, progOf, wordsOf]

/-! ## The frame -/

theorem fb_toNat (h : P m0) : (fb m0).toNat = m0.regs.SP.toBitVec.toNat - 224 :=
  Frame.fb_toNat h.st F_le

theorem fb_ok (h : P m0) : Readable m0 (fb m0) 224 :=
  ⟨(frame_ok h.st F_le).1, (frame_ok h.st F_le).2.1⟩

/-- The frame's byte `o` as a number. -/
theorem fbo_toNat (h : P m0) {o : Nat} (ho : o < 224) :
    (fb m0 + BitVec.ofNat 64 o).toNat = m0.regs.SP.toBitVec.toNat - 224 + o := by
  have := (fb_ok h).2
  unfold NoWrap at this
  rw [NativeRustcVm.toNat_add_ofNat (by omega), fb_toNat h]

/-- An area of the entry apart from the stack is apart from the frame. -/
theorem in_frame (h : P m0) {a : BitVec 64} {n : Nat} (ha : OffStack m0 a n NE) :
    Apart a n (fb m0) 224 :=
  apart_frame ha F_le h.st.2.1

/-- The outputs, each apart from an area apart from all three. -/
theorem outs_apart {a : BitVec 64} {n : Nat} (h : P m0) (ho : Apart (oA m0) 32 a n)
    (hl : Apart (lA m0) nL a n) (hs : Apart (sA m0) nS a n) :
    ∀ r ∈ outs m0, Apart a n r.addr r.size ∧ NoWrap r.addr r.size := by
  intro r hr
  simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨NativeRustcVm.Apart.symm ho, h.o.1.2⟩
  · exact ⟨NativeRustcVm.Apart.symm hl, h.l.1.2⟩
  · exact ⟨NativeRustcVm.Apart.symm hs, h.s.1.2⟩

/-- **The words** in a body are the entry's. -/
theorem prog_same (h : P m0) {st : MachineData} (hfr : Fr m0 st) :
    progOf st m0.regs.X1 m0.regs.X2 = prg m0 := by
  unfold prg progOf
  rw [NativeRustcVm.wordsOf_congr (d := m0.dmem) fun j hj ↦ by
    exact hfr.get?_arg h.st ⟨h.w.1, h.w.2⟩ (outs_apart h h.ow h.lw h.sw) _ (by omega)]

/-- **The point's elements** `j` to `j + c` in a body are the entry's. -/
theorem point_same (h : P m0) {st : MachineData} (hfr : Fr m0 st) {j c : Nat}
    (hjc : j + c ≤ pN m0) :
    ewsOf st.dmem (pA m0 + BitVec.ofNat 64 (24 * j)) c =
      ewsOf m0.dmem (pA m0 + BitVec.ofNat 64 (24 * j)) c := by
  have e : pN m0 = m0.regs.X4.toNat := rfl
  refine NativeRustcVm.ewsOf_congr fun i hi ↦ ?_
  rw [NativeRustcVm.addr_add_add]
  exact hfr.get?_arg h.st ⟨h.p.1, h.p.2⟩ (outs_apart h h.op h.lp h.sp) _ (by omega)

/-- The word 4 of the program. -/
theorem len_eq (h : P m0) : (prg m0).len = wordOf m0.dmem (wA m0 + BitVec.ofNat 64 32) := by
  have h5 : 5 ≤ m0.regs.X2.toNat := h.hdr
  simp only [prg, progOf, Program.len, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    wordsOf, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

/-- **`evaluate` after its checks**, on the entry's reads. -/
theorem resE_eq (h64 : pN m0 < 64) (hlen : (prg m0).len.toNat = 2 ^ pN m0) :
    resE m0 = rest (prg m0) (lowW m0) (hpt m0) 0 (0, programHeader) := by
  have hs : (slice m0 m0.regs.X3 m0.regs.X4).size = pN m0 := by simp [slice]
  unfold resE
  rw [evaluate_eq _ _ (by rw [hs]; exact h64) (by rw [hs]; exact hlen),
    show slice m0 m0.regs.X3 m0.regs.X4 = (ewsOf m0.dmem (pA m0) (pN m0)).toArray from rfl,
    List.size_toArray, extract_high, extract_low _ _ (by simp [ewsOf])]
  have hl : (ewsOf m0.dmem (pA m0) (pN m0)).length = pN m0 := by simp [ewsOf]
  rw [hl]

/-- `evaluate` where a check fails. -/
theorem resE_none (h : ¬(pN m0 < 64 ∧ (prg m0).len.toNat = 2 ^ pN m0)) : resE m0 = none := by
  have hs : (slice m0 m0.regs.X3 m0.regs.X4).size = pN m0 := by simp [slice]
  exact evaluate_none _ _ (by rw [hs]; exact h)

/-- `b1`'s check of the words' count. -/
theorem beq_shl {w : UInt64} {n : Nat} (hn : n < 64) :
    (w.toBitVec == 1#64 <<< (n % 64)) = decide (w.toNat = 2 ^ n) := by
  rw [Nat.mod_eq_of_lt hn]
  have e : (1#64 <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.one_mod_two_pow (by decide : 0 < 64), Nat.shiftLeft_eq,
      Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by native_decide) hn)
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq, e]
  rfl

/-! ## Environments -/

/-- The frame (`frS`'s region). -/
theorem wf_fr [Labels] (h : P m0) {st : MachineData} (hfr : Fr m0 st) :
    (Env.ofMachine st [(fb m0, 224)]).WF :=
  wf_one (hfr.readable (fb_ok h)).1 (fb_ok h).2

theorem match_fr [Labels] (h : P m0) {st : MachineData} (hfr : Fr m0 st) :
    Match (Env.ofMachine st [(fb m0, 224)]) frS st :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st F_le rfl, trivial⟩
    (by rw [hfr.sp]; simp [Sym.eval]) trivial trivial trivial trivial

/-- The frame and `out` (`outS`'s regions). -/
theorem wf_out [Labels] (h : P m0) {st : MachineData} (hfr : Fr m0 st) :
    (Env.ofMachine st [(fb m0, 224), (oA m0, 32)]).WF := by
  have hf := hfr.readable (fb_ok h)
  have ho := hfr.readable h.o.1
  exact Env.wf_of ⟨⟨hf.1, hf.2⟩, ⟨ho.1, ho.2⟩, trivial⟩
    (List.pairwise_pair.mpr (NativeRustcVm.Apart.symm (in_frame h h.o.2)))

theorem match_out [Labels] (h : P m0) {st : MachineData} (hfr : Fr m0 st)
    (hout : WordAt st.dmem (fb m0 + BitVec.ofNat 64 8) m0.regs.X0) :
    Match (Env.ofMachine st [(fb m0, 224), (oA m0, 32)]) outS st := by
  have hl : (Env.ofMachine st [(fb m0, 224), (oA m0, 32)]).load 0 8 8 = oA m0 :=
    load_word (env := Env.ofMachine st [(fb m0, 224), (oA m0, 32)]) hout
  refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st F_le rfl, rfl, nofun, trivial⟩
    (by rw [hfr.sp]; simp [Sym.eval]) trivial trivial trivial ⟨?_, trivial⟩
  show Sym.eval _ (Sym.load 0 8 8) = _
  simp only [Sym.eval]
  rw [hl]
  exact (BitVec.add_zero _).symm

/-- A frame word loaded. -/
theorem load_fr {st : MachineData} {rs : List (BitVec 64 × Nat)} {o : Nat} {w : UInt64}
    (hw : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    (Env.ofMachine st ((fb m0, 224) :: rs)).load 0 o 8 = w.toBitVec :=
  load_word hw

/-! ## Memory kept -/

theorem word_keep {d d' : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    {a : BitVec 64} {w : UInt64} (hR : ∀ i < 8, ¬R (a + BitVec.ofNat 64 i)) (h : WordAt d a w) :
    WordAt d' a w :=
  NativeRustcVm.BytesAt.of_sameOutside h hs fun i hi ↦ hR i (by
    rw [NativeRustcVm.length_wordBytes] at hi; exact hi)

theorem ews_keep {d d' : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    {a : BitVec 64} {xs : List EW} (hR : ∀ i < 24 * xs.length, ¬R (a + BitVec.ofNat 64 i))
    (h : EWsAt d a xs) : EWsAt d' a xs :=
  NativeRustcVm.BytesAt.of_sameOutside h hs fun i hi ↦ hR i (by
    rw [NativeRustcVm.length_ewsBytes] at hi; exact hi)

/-- A frame byte `o + i` is not one of the frame's bytes from `o'` to `o' + n` when apart. -/
theorem fr_not_in (h : P m0) {o n o' i : Nat} (hon : o' + n ≤ 224) (hoi : o + i < 224)
    (hap : o + i < o' ∨ o' + n ≤ o + i) :
    ¬InRange (fb m0 + BitVec.ofNat 64 o') n (fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [NativeRustcVm.addr_add_add]
  by_cases hn : n = 0
  · subst hn; unfold InRange; omega
  have h1 := fbo_toNat h (o := o') (by omega)
  have h2 := fbo_toNat h (o := o + i) hoi
  have ht := m0.regs.SP.toBitVec.isLt
  have hs : 224 ≤ m0.regs.SP.toBitVec.toNat := Nat.le_trans F_le h.st.2.1
  rw [Sym.inRange_iff (by rw [h1]; omega), h1, h2]
  omega

/-- A frame byte is not in the stack below the frame (a callee's). -/
theorem fr_not_stack (h : P m0) {st : MachineData} (hfr : Fr m0 st) {N : Nat} (hN : 224 + N ≤ NE)
    {o : Nat} (ho : o < 224) :
    ¬InRange (stackBelow st N) N (fb m0 + BitVec.ofNat 64 o) := by
  unfold stackBelow
  rw [hfr.sp]
  have := m0.regs.SP.toNat_lt
  have hs : NE ≤ m0.regs.SP.toNat := h.st.2.1
  exact not_inRange_below (by omega)

/-- An entry area apart from the stack is not in a callee's stack. -/
theorem area_not_stack (h : P m0) {st : MachineData} (hfr : Fr m0 st) {N : Nat} (hN : 224 + N ≤ NE)
    {a : BitVec 64} {n : Nat} (ha : Readable m0 a n) (hs : OffStack m0 a n NE) {i : Nat}
    (hi : i < n) : ¬InRange (stackBelow st N) N (a + BitVec.ofNat 64 i) :=
  not_inRange_of_apart (hfr.offStack h.st hN hs) ha.2
    (stack_noWrap (hfr.stackOk h.st rfl hN)) hi

/-- **What a frame block changes**: its writes in region 0 (the frame) between `lo` and `hi`. -/
theorem frame_same [Labels] (h : P m0) {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {S : SState} (hm : Match (Env.ofMachine st ((fb m0, 224) :: rs)) S st')
    (hwf : (Env.ofMachine st ((fb m0, 224) :: rs)).WF) {lo hi : Nat} (hhi : hi ≤ 224)
    (hall : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) :
    SameOutside st.dmem st'.dmem (InRange (fb m0 + BitVec.ofNat 64 lo) (hi - lo)) := by
  intro q hq
  refine hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq ?_
  obtain ⟨hr, hl, hh⟩ := hall w hw
  rw [hr] at hb
  simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hf := fb_toNat h
  have hs : 224 ≤ m0.regs.SP.toBitVec.toNat := Nat.le_trans F_le h.st.2.1
  have ht := m0.regs.SP.toBitVec.isLt
  have hlo : (fb m0 + BitVec.ofNat 64 lo).toNat = m0.regs.SP.toBitVec.toNat - 224 + lo := by
    rw [NativeRustcVm.toNat_add_ofNat (by omega), hf]
  rw [Sym.inRange_iff (by rw [hlo]; omega), hlo]
  rw [hf] at h1 h2
  omega

/-- A frame word at `o` kept by a frame block writing between `lo` and `hi`, apart from it. -/
theorem fword_keep [Labels] (h : P m0) {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {S : SState} (hm : Match (Env.ofMachine st ((fb m0, 224) :: rs)) S st')
    (hwf : (Env.ofMachine st ((fb m0, 224) :: rs)).WF) {lo hi : Nat} (hlh : lo ≤ hi) (hhi : hi ≤ 224)
    (hall : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) {o : Nat} (ho : o + 8 ≤ 224)
    (hap : o + 8 ≤ lo ∨ hi ≤ o) {w : UInt64} (hw : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    WordAt st'.dmem (fb m0 + BitVec.ofNat 64 o) w :=
  word_keep (frame_same h hm hwf hhi hall)
    (fun i hi' ↦ fr_not_in h (by omega) (by omega) (by omega)) hw

/-- An entry area apart from the frame kept by a frame block. -/
theorem area_keep [Labels] (h : P m0) {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {S : SState} (hm : Match (Env.ofMachine st ((fb m0, 224) :: rs)) S st')
    (hwf : (Env.ofMachine st ((fb m0, 224) :: rs)).WF)
    (hall : ∀ w ∈ S.mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 224) {a : BitVec 64} {n : Nat}
    (ha : Readable m0 a n) (hs : OffStack m0 a n NE) {bs : List UInt8} (hl : bs.length ≤ n)
    (hb : NativeRustcVm.BytesAt st.dmem a bs) : NativeRustcVm.BytesAt st'.dmem a bs :=
  NativeRustcVm.BytesAt.of_sameOutside hb (frame_same h hm hwf (lo := 0) le_rfl hall)
    fun i hi hin ↦ not_inRange_of_apart (j := i) (in_frame h hs) ha.2 (fb_ok h).2 (by omega)
      (by rw [NativeRustcVm.addr_add_zero] at hin; exact hin)

/-- A subrange of the frame, as an argument to a callee. -/
theorem frame_arg (h : P m0) {st : MachineData} (hfr : Fr m0 st) {N o n : Nat}
    (hN : 224 + N ≤ NE) (ho : o + n ≤ 224) (hoi : o < 224) :
    AreaOk st (fb m0 + BitVec.ofNat 64 o) n N := by
  have hr := Readable.sub (hfr.readable (fb_ok h)) ho
  refine ⟨hr, ?_⟩
  have hS := h.st.2.1
  have hs : st.regs.SP.toNat = m0.regs.SP.toNat - 224 := toNat_sp_sub hfr.sp (by omega)
  have hs' : N ≤ st.regs.SP.toNat := by omega
  unfold OffStack Apart
  rw [fbo_toNat h hoi, toNat_stackBelow hs', hs]
  rw [UInt64.toNat_toBitVec]
  omega

/-- `low` and frame words survive changes confined to a callee's stack and any additional
ranges which miss them. -/
theorem low_call_keep (h : P m0) {st st' : MachineData} (hfr : Fr m0 st) {N : Nat}
    (hN : 224 + N ≤ NE) {R : BitVec 64 → Prop}
    (hs : SameOutside st.dmem st'.dmem (fun p ↦ R p ∨ InRange (stackBelow st N) N p))
    (hap : ∀ i < nL, ¬R (lA m0 + BitVec.ofNat 64 i))
    (hl : EWsAt st.dmem (lA m0) (lowW m0).toList) :
    EWsAt st'.dmem (lA m0) (lowW m0).toList :=
  ews_keep hs (fun i hi hg ↦ hg.elim
    (hap i (Nat.lt_of_lt_of_le hi hlw))
    (area_not_stack h hfr hN h.l.1 h.l.2 (Nat.lt_of_lt_of_le hi hlw))) hl

/-- A frame word outside the ranges written by a call is preserved. -/
theorem word_call_keep (h : P m0) {st st' : MachineData} (hfr : Fr m0 st) {N o : Nat}
    (hN : 224 + N ≤ NE) (ho : o + 8 ≤ 224) {R : BitVec 64 → Prop}
    (hs : SameOutside st.dmem st'.dmem (fun p ↦ R p ∨ InRange (stackBelow st N) N p))
    (hap : ∀ i < 8, ¬R (fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i))
    {w : UInt64} (hw : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    WordAt st'.dmem (fb m0 + BitVec.ofNat 64 o) w :=
  word_keep hs (fun i hi hg ↦ hg.elim (hap i hi) (fun hg' ↦
    fr_not_stack h hfr hN (o := o + i) (by omega) (by rwa [NativeRustcVm.addr_add_add] at hg'))) hw

/-- `low` is disjoint from any subrange of the frame. -/
theorem low_not_frame (h : P m0) {o n i : Nat} (hon : o + n ≤ 224) (hi : i < nL) :
    ¬InRange (fb m0 + BitVec.ofNat 64 o) n (lA m0 + BitVec.ofNat 64 i) :=
  fun hg ↦ not_inRange_of_apart (in_frame h h.l.2) h.l.1.2 (fb_ok h).2 hi
    (NativeRustcVm.InRange.of_sub hg (fb_ok h).2 hon)

/-- An instruction block writing only below the spilled registers keeps the frame. -/
theorem frame_write [Labels] (h : P m0) {st st' : MachineData} (hfr : Fr m0 st)
    {rs : List (BitVec 64 × Nat)} {S₀ S₁ : SState}
    (hm₀ : Match (Env.ofMachine st ((fb m0, 224) :: rs)) S₀ st)
    (hm : Match (Env.ofMachine st ((fb m0, 224) :: rs)) S₁ st')
    (hwf : (Env.ofMachine st ((fb m0, 224) :: rs)).WF)
    (hk : keepsRegs S₀ S₁ (freeRegs slots) = true) {len : Nat} (hle : len ≤ 128)
    (hall : ∀ w ∈ S₁.mem, w.r = 0 ∧ w.off + w.n ≤ len) : Fr m0 st' := by
  refine hfr.of_block hm₀ hm hwf rfl hk (r := 0) rfl (by omega) hall
    (fun p hp ↦ .inr (inRange_frame_sub h.st F_le (o := 0) (n := len) (by omega) (by simpa using hp)))
    (fun q hq i hi ↦ ?_)
  have hq' := slots_le q hq
  have hq'' := slots_ge q hq
  simpa using fr_not_in h (o := q.1) (o' := 0) (n := len) (i := i)
    (by omega) (by omega) (by omega)

end

end NativeRustcVmArm.Program.Evaluate
