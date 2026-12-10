module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Zero
public import NativeRustcVmX64.Spec.Scaled

/-!
# `slot_weights`: a segment's start (x86-64)

At `NativeRustcVmX64.Vm.SlotWeights.label_7` (`b9`) segment `s` starts (`SegHead`, R12 `s`): `b9`
loads the segment kernel's element `s` (its scale) and calls `Scaled::fill` on it into the
`Scaled`; `b10` sets the row base `25 (first + s)` in RBX, the bit counter `j` in R13 and its
byte offset in RBP (`seg_start`, to `Inner` at `j = 0`, at `NativeRustcVmX64.Vm.SlotWeights.label_8`).
For each bit `j` (`SlotWeights.Bit`, `SlotWeights.Store`): `b13` computes the row
`25 (first + s) + j / 64` (at most `49`: never past the rows), `b14` loads the weight `j` and
calls `Scaled::mul`, `b15` stores the product at the row's element `j % 64` (`p1`, `p2`), `b12`
counts. After the last bit, `b8` steps to the next segment or out (`seg_end`).
-/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.SlotWeights
open NativeRustcVm (Region)
open NativeRustcVm.Field (scaledBytes ScaledAt)
open NativeRustcVm.Transcript (off off_zero off_off toNat_off inRange_iff' not_inRange_of_apart
  Mapped.keeps bytesAt_congr inRange_off_self inRange_off_iff)
open NativeRustcVm.KeccakGkr (rowsFlat rowsBytes weightsBytes WeightsAt)

@[expose] public section

/-- The segment's scale. -/
abbrev scale (m0 : MachineData) (c : KeccakClaimW) (s : Nat) : EW :=
  (segK (reg m0 .rdi).toNat c).getD s 0

/-- The flat index of bit `j` of segment `s`. -/
abbrev flat (m0 : MachineData) (s j : Nat) : Nat := 1600 * ((reg m0 .r8).toNat + s) + j

/-- **The bit loop's head** at bit `j` of segment `s`: the `Scaled` holds the scale's tables. -/
structure Inner (m0 : MachineData) (c : KeccakClaimW) (s j : Nat) (st : MachineData) : Prop where
  ctx : Ctx m0 c st
  s_lt : s < (reg m0 .r9).toNat
  j_lt : j < 1600
  r12 : reg st .r12 = BitVec.ofNat 64 s
  r15 : reg st .r15 = wA m0
  rbx : reg st .rbx = BitVec.ofNat 64 (25 * ((reg m0 .r8).toNat + s))
  r13 : reg st .r13 = BitVec.ofNat 64 j
  rbp : reg st .rbp = BitVec.ofNat 64 (16 * j)
  sc : ScaledAt st.dmem (scA m0) (Scaled.fill (scale m0 c s))
  rows : ElemsAt st.dmem (rowsA m0) (prog (reg m0 .rdi).toNat c (reg m0 .r8).toNat (flat m0 s j))
    4096

/-- **A segment done**, at `b8`. -/
structure SegEnd (m0 : MachineData) (c : KeccakClaimW) (s : Nat) (st : MachineData) : Prop where
  ctx : Ctx m0 c st
  s_lt : s < (reg m0 .r9).toNat
  r12 : reg st .r12 = BitVec.ofNat 64 s
  r15 : reg st .r15 = wA m0
  rows : ElemsAt st.dmem (rowsA m0)
    (prog (reg m0 .rdi).toNat c (reg m0 .r8).toNat (1600 * ((reg m0 .r8).toNat + (s + 1)))) 4096

end

public section

variable {c : KeccakClaimW} {m0 : MachineData}

/-- **The context kept** by a step that keeps the frame and changes memory only in `Out`, off the
locals. -/
theorem Ctx.step {d d' : MachineData} (hc : Ctx m0 c d) (hf : Frame m0 144 slots 8 d')
    {R : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → Out m0 q)
    (hL : ∀ j, 8 ≤ j → j < 64 → ¬ R (off (fbA m0) j)) : Ctx m0 c d' :=
  ⟨hf, fun q hq ↦ (hs q fun h ↦ hq (hR q h)).trans (hc.same q hq), hc.loc.keep hs hL⟩

theorem segK_two (h : PreOk m0 c) : 2 ≤ (segK (reg m0 .rdi).toNat c).size := by
  rw [segK, NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, Nat.min_self]
  have := h.fit
  unfold SegmentsFit at this
  rcases (show c.point.size - ((reg m0 .rdi).toNat - 4) = 1 ∨
    c.point.size - ((reg m0 .rdi).toNat - 4) = 2 by omega) with e | e <;> rw [e] <;> decide

theorem flat_div {s j : Nat} (hj : j < 1600) :
    flat m0 s j / 1600 - (reg m0 .r8).toNat = s ∧ flat m0 s j % 1600 = j := by
  unfold flat; constructor <;> omega

/-- The frame's offsets from `j`, with the return address, are not in the frame's first `8`
bytes. -/
theorem not_low8 (h : PreOk m0 c) {j : Nat} (hj : 8 ≤ j) (hj' : j < 152) :
    ¬ NativeRustcVm.InRange (fbA m0) 8 (off (fbA m0) j) := by
  have hfnw : NativeRustcVm.NoWrap (fbA m0) (144 + 8) :=
    frame_noWrap h.st (by rw [stack_eq]; decide)
  intro hq
  unfold NativeRustcVm.NoWrap at hfnw
  have e : (off (fbA m0) j).toNat = (fbA m0).toNat + j := toNat_off (by omega)
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega), e] at hq
  omega

variable [Host] {k : Nat}

/-- `b9`, `Scaled::fill`, `b10`: segment `s`'s start. -/
theorem seg_start (hp : Placed code k) (h : PreOk m0 c)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost) {s : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b9Offset))
    (hI : SegHead m0 c s st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b13Offset) ∧
      Inner m0 c s 0 s'.data) st := by
  have hs1 := hI.s_lt
  have hc2 := h.cnt2
  have hfnw := frame_noWrap h.st (F := 144) (by rw [stack_eq]; decide)
  have hfb := fbA_toNat h
  have hsb := sb_toNat h
  rw [stack_eq] at hsb
  have hst := h.st.1
  have h8 := h.st.2.1
  rw [stack_eq] at hst
  -- `b9`: the scale, `call Scaled::fill`.
  have hwf := wf_body h hI.ctx.frame.kept (d := st.data) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b9Offset + b9.length)).toBitVec)
  have hsh : ((Sym.reg .r12).bin .shl .W64 (.lit 4) |>.eval
      (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0)
        (Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b9Offset + b9.length)).toBitVec)).toNat =
        16 * s := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0)
        (Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b9Offset + b9.length)).toBitVec).regs .r12 = _
          from hI.r12,
      show shiftCount .W64 (BitVec.ofNat 64 4) = 4 by decide, BitVec.toNat_shiftLeft,
      toNat_ofNat_lt (by omega), Nat.shiftLeft_eq]
    show _ % 2 ^ 64 = _
    omega
  have hm : Match (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b9Offset + b9.length)).toBitVec) segS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.ctx.frame.rsp_eval, trivial⟩ trivial
      ⟨(by rw [hsh]; omega : (((Sym.reg .r12).bin .shl .W64 (.lit 4) |>.eval
        (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0)
          (Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b9Offset + b9.length)).toBitVec)).toNat
            < 17)), trivial⟩ arg_alias
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_b9 hwf (fun _ _ ↦ rfl) hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hws1, hx6, hx2, hx7, hr12, hr15⟩ := ok_b9
  have hf1 : Frame m0 144 slots 0 st1.data := Frame.of_block hI.ctx.frame hwf hm1 hmid1 slots_le
  have hs1' : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem
      (NativeRustcVm.InRange (fbA m0) 8) :=
    sameOutside_low hwf hm1 (r := 0) rfl (by decide) hws1
  have hsp1 : rspOf st1.data = fbA m0 := by rw [hf1.sp, off_zero]
  have hseg := hI.ctx.loc.seg s (by omega)
  have hsg := NativeRustcVm.ewAt_iff.mp hseg
  have hl0 : (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b9Offset + b9.length)).toBitVec).load 0
        (32 + 16 * s) 8 = (scale m0 c s).c0.toBitVec := load_of_wordAt hsg.1
  have hl1 : (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b9Offset + b9.length)).toBitVec).load 0
        (40 + 16 * s) 8 = (scale m0 c s).c1.toBitVec := load_of_wordAt (by
          have := hsg.2
          rwa [NativeRustcVm.Transcript.off_add, show 32 + 16 * s + 8 = 40 + 16 * s by omega]
            at this)
  have hX6 : reg st1.data .rsi = (scale m0 c s).c0.toBitVec := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hx6, Sym.eval, hsh, hl0]
  have hX2 : reg st1.data .rdx = (scale m0 c s).c1.toBitVec := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hx2, Sym.eval, hsh, hl1]
  have hX7 : reg st1.data .rdi = scA m0 :=
    (hm1.regs .rdi _ hx7).trans (load_scaled h hI.ctx.same)
  have hfS : 144 + scaledFillStack ≤ slotWeightsStack := by rw [stack_eq]; decide
  have hpre : ScaledFillPre st1.data := by
    refine ⟨stackOk_callee h.st hf1.kept hsp1 hfS, ?_, ?_⟩ <;> rw [hX7]
    · exact ⟨Mapped.keeps h.sc.1 hf1.kept, h.sc.2⟩
    · exact apart_callee h.scS hsp1 h.st.1 hfS
  refine call_then hpc1 hfill hpre fun st2 hpc2 hrsp2 ⟨hsc2, hch2, hsv2⟩ ↦ ?_
  rw [hX7, hX6, hX2] at hsc2
  rw [hX7] at hch2
  have hcal : ∀ q, NativeRustcVm.InRange (stackBelow st1.data scaledFillStack) scaledFillStack q →
      NativeRustcVm.InRange (stackBelow m0 slotWeightsStack) slotWeightsStack q ∧
        ¬ NativeRustcVm.InRange (stackBelow m0 144) (144 + 8) q :=
    fun q hq ↦ inRange_callee hsp1 h.st.2.1 h.st.1 hfS hq
  have hnotF : ∀ j, j < 152 → ¬ (NativeRustcVm.InRange (scA m0) scaledBytes (off (fbA m0) j) ∨
      NativeRustcVm.InRange (stackBelow st1.data scaledFillStack) scaledFillStack
        (off (fbA m0) j)) := by
    rintro j hj (hq | hq)
    · exact sc_frame_disj h hq (inRange_off_self hj (by unfold NativeRustcVm.NoWrap at hfnw; omega))
    · exact (hcal _ hq).2 (inRange_off_self hj (by unfold NativeRustcVm.NoWrap at hfnw; omega))
  have hf2 : Frame m0 144 slots 8 st2.data :=
    Frame.call_at hf1 hsv2 hrsp2 hch2
      (fun p hp' i hi ↦ hnotF _ (by have := slots_le p hp'; omega))
      (fun j hj ↦ hnotF _ (by omega))
  have hso : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (fun q ↦
      NativeRustcVm.InRange (fbA m0) 8 q ∨ (NativeRustcVm.InRange (scA m0) scaledBytes q ∨
        NativeRustcVm.InRange (stackBelow st1.data scaledFillStack) scaledFillStack q)) :=
    NativeRustcVm.Transcript.SameOutside.trans hs1' hch2
  have hctx2 : Ctx m0 c st2.data :=
    hI.ctx.step hf2 hso
      (fun q hq ↦ hq.elim (fun hq ↦ frame_out h (inRange_mono hq (by decide)))
        fun hq ↦ hq.elim (fun hq ↦ Or.inr (Or.inl hq)) fun hq ↦ Or.inr (Or.inr (hcal q hq).1))
      (fun j hj hj' hq ↦ hq.elim (not_low8 h hj (by omega)) (hnotF j (by omega)))
  have hrows2 : ElemsAt st2.data.dmem (rowsA m0)
      (prog (reg m0 .rdi).toNat c (reg m0 .r8).toNat (1600 * ((reg m0 .r8).toNat + s))) 4096 :=
    hI.rows.keep hso (fun q hq hR ↦ by
      rcases hR with hR | hR | hR
      · exact rows_frame_disj h hq (inRange_mono hR (by decide))
      · exact not_inRange_of_apart h.rowsSc h.rows.2 h.sc.2 hq hR
      · exact not_inRange_of_apart h.rowsS h.rows.2 (noWrap_stackBelow h.st) hq
          (inRange_mono (hcal q hR).1 (by omega))) h.rows.2
  have hR12₂ : reg st2.data .r12 = BitVec.ofNat 64 s :=
    (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ hr12).trans hI.r12)
  have hR15₂ : reg st2.data .r15 = wA m0 :=
    (hsv2.1 .r15 rfl).trans ((hm1.regs .r15 _ hr15).trans hI.r15)
  -- `b10`: the row base, the counters.
  have hwf2 := wf_body h hf2.kept (d := st2.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) exit_b10 hwf2 nofun
    (hpc2.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.SlotWeights.b9_next))
    (match_callS hf2) fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hrbx3, hr133, hrbp3, hr123, hr153⟩ := ok_b10
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
  have hfirst : (frameEnv m0 st2.data 144 [(argA m0, 16)] (fun _ ↦ 0) 0).load 0 16 8 =
      BitVec.ofNat 64 (reg m0 .r8).toNat := by
    rw [load_of_wordAt hctx2.loc.first]; simp
  simp only [PcOk] at hpc3
  refine .done _ ⟨hpc3.trans (label_of_infix hp b13_in_code rfl),
    ⟨hctx2.of_block hwf2 hm3 hmid3 hmem3, hs1, by decide, (hm3.regs .r12 _ hr123).trans hR12₂,
      (hm3.regs .r15 _ hr153).trans hR15₂, ?_, hm3.regs .r13 _ hr133, hm3.regs .rbp _ hrbp3,
      by rw [hd3]; exact hsc2, ?_⟩⟩
  · apply BitVec.eq_of_toNat_eq
    rw [show reg st3.data .rbx = _ from hm3.regs .rbx _ hrbx3,
      rbxS_eval _ (s := s) (f := (reg m0 .r8).toNat)
        (by rw [show (frameEnv m0 st2.data 144 [(argA m0, 16)] (fun _ ↦ 0) 0).regs .r12 = _
          from hR12₂, toNat_ofNat_lt (by omega)])
        (by rw [hfirst, toNat_ofNat_lt (by omega)]) (by omega),
      toNat_ofNat_lt (by omega)]
    omega
  · rw [hd3, show flat m0 s 0 = 1600 * ((reg m0 .r8).toNat + s) by simp [flat]]
    exact hrows2

/-- `b8`: the next segment, or the segments done. -/
theorem seg_end (hp : Placed code k) (h : PreOk m0 c) {s : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b8Offset))
    (hI : SegEnd m0 c s st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s + 1 < (reg m0 .r9).toNat ∧
      s'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b9Offset) ∧ SegHead m0 c (s + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b16Offset) ∧
        Ctx m0 c s'.data ∧ ElemsAt s'.data.dmem (rowsA m0)
          (prog (reg m0 .rdi).toNat c (reg m0 .r8).toNat
            (1600 * ((reg m0 .r8).toNat + (reg m0 .r9).toNat))) 4096)) st := by
  have hs := hI.s_lt
  have hc2 := h.cnt2
  have hwf := wf_body h hI.ctx.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit_b8 hwf nofun hpc
    (match_callS hI.ctx.frame) fun s' hm' hpc' ↦ ?_
  obtain ⟨hmid, hmem, hr12, hr15⟩ := ok_b8
  have hd : s'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hctx := hI.ctx.of_block hwf hm' hmid hmem
  have h24 : (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0) 0).load 0 24 8 =
      BitVec.ofNat 64 (reg m0 .r9).toNat := by
    rw [load_of_wordAt hI.ctx.loc.count]; simp
  have h12 : (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0) 0).regs .r12 =
      BitVec.ofNat 64 s := hI.r12
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] at hpc'
  rw [h12, h24, add_ofNat, beq_ofNat (by omega) (by omega)] at hpc'
  by_cases hlast : s + 1 = (reg m0 .r9).toNat
  · rw [decide_eq_true hlast] at hpc'
    simp only [ite_true] at hpc'
    refine .done _ (Or.inr ⟨hpc'.trans (label_of_infix hp b16_in_code rfl), hctx, ?_⟩)
    rw [hd, ← hlast]; exact hI.rows
  · rw [decide_eq_false hlast] at hpc'
    simp only [Bool.false_eq_true, ite_false] at hpc'
    refine .done _ (Or.inl ⟨by omega, hpc'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.SlotWeights.b8_next),
      hctx, by omega, ?_,
      by rw [hd]; exact hI.rows, (hm'.regs .r15 _ hr15).trans hI.r15⟩)
    rw [show reg s'.data .r12 = _ from hm'.regs .r12 _ hr12]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [h12, add_ofNat]

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
