module

public import X86.Pilot.RdStrEntry3
public import X86.Sym.Gf2

/-!
# `bytes::Reader::string`: the head's environment

`EH`: the frame, byte `i` of the slice, `out`; `EH_ok` its well-formedness and the head's match. `byte_kept`: the
slice's bytes as at the entry. The conditions of `wH` as numbers (`cap_cmp`, `full_cmp`, `msb_cmp`), the byte read
(`bS_low`), and `retRegs`: a return's address, RSP and callee-saved registers from the frame's words.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

theorem low8_byte (b : UInt8) : low .W8 (BitVec.ofNat 64 b.toNat) = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := b.toNat_lt
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
  omega

theorem load1 [Labels] (E : Env) (r off : Nat) :
    E.load r off 1 = BitVec.ofNat 64 ((E.mem0.get? (E.base r + BitVec.ofNat 64 off)).getD 0).toNat := by
  show BitVec.ofInt 64 (Int.ofBytes [(E.mem0.get? (E.base r + BitVec.ofNat 64 (off + 0))).getD 0]) = _
  rw [ofBytes_natCast, BitVec.ofInt_natCast, Nat.add_zero]
  show BitVec.ofNat 64 (Nat.ofBytes [] * 256 + _) = _
  rw [show Nat.ofBytes [] = 0 from rfl, Nat.zero_mul, Nat.zero_add]

theorem msb_byte (b : UInt8) : b.toBitVec.msb = decide (128 ≤ b.toNat) := by
  rw [BitVec.msb_eq_decide, UInt8.toNat_toBitVec]

variable [AllocModel]

/-- The slice's byte `i`, in data memory at the entry, as at the entry in every loop memory. -/
theorem byte_kept {m : MachineData} (hpre : Pre m) {i j : Nat} {d : DataMem} (h : SM m j d) (hi : i < nOf m)
    (hle : nOf m ≤ lnOf m) : d.get? (p0Of m + BitVec.ofNat 64 i) = m.dmem.get? (p0Of m + BitVec.ofNat 64 i) := by
  have hn : nOf m ≠ 0 := by omega
  have dN := hpre.dN hle
  have b0 := base_nw (self := ‹AllocModel›)
  refine h.fr _ fun hq => ?_
  rcases hq with hq | hq | hq | hq
  · exact not_inRange_of_apart (hpre.dS hle hn) dN hpre.sN hi hq
  · exact not_inRange_of_apart (hpre.dG hle hn) dN b0 hi hq
  · exact not_inRange_of_apart ((hpre.dW hle hn).mono (Nat.le_refl _) (by omega_only [])) dN
      ((wNw hpre).mono (by omega_only [])) hi hq
  · have := hpre.dM hle i hi
    rw [hq] at this
    exact absurd this (by decide)

omit [AllocModel] in
/-- Byte `i` is one of the model's bytes. -/
theorem byte_mem {m : MachineData} {i : Nat} (hi : i < nOf m) : byteAt m i ∈ bs m :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

variable [XHostV]

/-- The head's environment: the frame, byte `i`, `out`; `grow_amortized`'s return address. -/
abbrev EH (k : Nat) (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(B m, 88), (p0Of m + BitVec.ofNat 64 i, 1), (outOf m, 24)] (fun _ => 0)
    (Host.addrOf (k + 49)).toBitVec

/-- **The head's environment**: well-formed, and the head's state matches. -/
theorem EH_ok {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hH : H k m i st) :
    (EH k m st.data i).WF ∧ Match (EH k m st.data i) SH st.data := by
  have hM := hH.lp.mem
  have hi := hH.lp.lt
  have hle := hH.lp.le
  have hn : nOf m ≠ 0 := by omega
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  have dN := hpre.dN hle
  have dW := hpre.dW hle hn
  have dO := hpre.dO hle hn
  have oW := hpre.oW
  unfold NoWrap at dN
  unfold Apart at dW dO oW
  have hpi : (p0Of m + BitVec.ofNat 64 i).toNat = (p0Of m).toNat + i := toNat_add_ofNat _ _ (by omega)
  have pM : Mapped st.data.dmem (p0Of m + BitVec.ofNat 64 i) 1 :=
    ((hpre.dM hle).shift (o := i) (n' := 1) (by omega)).of_kept hM.kept
  have a1 : Apart (B m) 88 (p0Of m + BitVec.ofNat 64 i) 1 := by unfold Apart; rw [hpi]; omega
  have a2 : Apart (B m) 88 (outOf m) 24 := by unfold Apart; omega
  have a3 : Apart (p0Of m + BitVec.ofNat 64 i) 1 (outOf m) 24 := by unfold Apart; rw [hpi]; omega
  refine ⟨Env.wf_of ⟨⟨hBm, hBn⟩, ⟨pM, by unfold NoWrap; rw [hpi]; omega⟩, ⟨hpre.oM.of_kept hM.kept, hpre.oN⟩,
    trivial⟩ (by simp [a1, a2, a3]), ?_⟩
  refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.lp.r15.trans (eval_ptr rfl 8).symm,
    hH.lp.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
  · show reg st.data .rbx = (EH k m st.data i).base 2 + BitVec.ofInt 64 0
    rw [hH.lp.rbx, Env.base_eq (r := 2) rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · show BinOp.apply .add .W64 (reg st.data .r13) (reg st.data .r14) = (EH k m st.data i).base 1 + BitVec.ofInt 64 0
    rw [hH.lp.r13, hH.lp.r14, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]

/-- The test of the capacity against zero. -/
theorem cap_cmp {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hH : H k m i st) :
    (SBool.cmp .eq .W64 (.load 0 8 8) (.lit 0)).eval (EH k m st.data i) =
      decide (capAt st.data.dmem (hv m) = 0) := by
  obtain ⟨hBm, -⟩ := B_ok hpre hH.lp.mem.kept
  show CmpOp.apply .eq .W64 ((EH k m st.data i).load 0 8 8) (BitVec.ofNat 64 0) = _
  rw [load_eq (r := 0) rfl hBm (by decide), eqN]
  rfl

/-- The test of the length against the capacity. -/
theorem full_cmp {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hH : H k m i st) :
    (SBool.cmp .eq .W64 (.reg .r14) (.load 0 8 8)).eval (EH k m st.data i) =
      decide (i = capAt st.data.dmem (hv m)) := by
  obtain ⟨hBm, -⟩ := B_ok hpre hH.lp.mem.kept
  have hi := hH.lp.lt
  have := nOf_lt m
  show CmpOp.apply .eq .W64 (reg st.data .r14) ((EH k m st.data i).load 0 8 8) = _
  rw [load_eq (r := 0) rfl hBm (by decide), eqN, hH.lp.r14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

/-- **The byte read**: its low byte the slice's byte `i`. -/
theorem bS_low {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hH : H k m i st) :
    low .W8 (bS.eval (EH k m st.data i)) = (byteAt m i).toBitVec := by
  show low .W8 (BinOp.apply .merge .W8 (reg st.data .rbp)
    (UnOp.apply .trunc .W8 ((EH k m st.data i).load 1 0 1))) = _
  simp only [BinOp.apply, UnOp.apply, low_ext]
  rw [X86.Sym.Gf2.low8_replaceLow, load1, Env.base_eq (r := 1) rfl, add_ofNat_zero]
  show low .W8 (BitVec.ofNat 64 ((st.data.dmem.get? (p0Of m + BitVec.ofNat 64 i)).getD 0).toNat) = _
  rw [byte_kept hpre hH.lp.mem hH.lp.lt hH.lp.le]
  exact low8_byte _

/-- The sign test of the byte read. -/
theorem msb_cmp {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hH : H k m i st) :
    (SBool.msb .W8 (.bin .and .W8 bS bS)).eval (EH k m st.data i) = decide (128 ≤ (byteAt m i).toNat) := by
  show (low .W8 (BinOp.apply .and .W8 (bS.eval (EH k m st.data i)) (bS.eval (EH k m st.data i)))).msb = _
  simp only [BinOp.apply, low_ext, BitVec.and_self]
  rw [bS_low hpre hH, msb_byte]

omit [AllocModel] in
/-- **The callee-saved registers popped** from the frame's words. -/
theorem popsSaved {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hr : R[0]? = some (B m, 88)) (hBm : Mapped d.dmem (B m) 88) (hws : WordsAt d.dmem (B m) (ws m))
    {S : SState} {d' : MachineData} (hm' : Match (Env.ofMachine d R vars ret) S d')
    (hpops : popsOk S 0 pushes = true) : ∀ q, calleeSaved q = true → d'.regs.get64 q = m.regs.get64 q := by
  refine exit_saved (st := ⟨d', 0⟩) hm' hr hBm hpops (fun p hp => ?_) (fun q hq hn => ?_)
  · have hm6 : p ∈ pushes := hp
    simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hm6
    rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hws (32, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hws (40, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hws (48, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hws (56, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hws (64, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hws (72, reg m .rbp) (by simp [ws])⟩
  · have hm6 := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
    exact absurd (by rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]) hn

omit [AllocModel] in
/-- **A return's address, RSP and callee-saved registers**, from the frame's words. -/
theorem retRegs {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hr : R[0]? = some (B m, 88)) (hBm : Mapped d.dmem (B m) 88) (hws : WordsAt d.dmem (B m) (ws m))
    {S : SState} {st' : MachineState} (hm' : Match (Env.ofMachine d R vars ret) S st'.data)
    (hsp : S.reg .rsp = some (.ptr 0 88)) (hpops : popsOk S 0 pushes = true)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (Env.ofMachine d R vars ret))) :
    st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ∀ q, calleeSaved q = true → st'.data.regs.get64 q = m.regs.get64 q :=
  ⟨exit_ret hr hBm (o := 80) (by decide) (hws (80, word m.dmem (rspOf m)) (by simp [ws])) hpc',
    exit_rsp hm' hr hsp (k := 88) (b88 m), popsSaved hr hBm hws hm' hpops⟩

end

end X86.Pilot.RdStr
