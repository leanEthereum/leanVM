module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Seg

/-!
# `slot_weights`: one bit's product (x86-64)

From the bit loop's head (`Inner`, at `NativeRustcVmX64.Vm.SlotWeights.label_8`): `b13` computes
the row (below `63`: it falls through), `b14` loads the weight and calls `Scaled::mul` on the
`Scaled` holding the scale's tables (`bit_mul`, to `AfterMul`: the product, by `Scaled.mul_fill`);
`p1`, `p2` store the product at the row's element, `b12` counts (`bit_store`).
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

/-- The weight of bit `j`. -/
abbrev wt (c : KeccakClaimW) (j : Nat) : EW := c.weights.getD j 0

/-- The row of bit `j` of segment `s`. -/
abbrev rowOf (m0 : MachineData) (s j : Nat) : Nat := 25 * ((reg m0 .r8).toNat + s) + j / 64

/-- **After `Scaled::mul`**: the product in RAX, RDX, the row in R14. -/
structure AfterMul (m0 : MachineData) (c : KeccakClaimW) (s j : Nat) (st : MachineData) :
    Prop where
  ctx : Ctx m0 c st
  s_lt : s < (reg m0 .r9).toNat
  j_lt : j < 1600
  r12 : reg st .r12 = BitVec.ofNat 64 s
  r15 : reg st .r15 = wA m0
  rbx : reg st .rbx = BitVec.ofNat 64 (25 * ((reg m0 .r8).toNat + s))
  r13 : reg st .r13 = BitVec.ofNat 64 j
  rbp : reg st .rbp = BitVec.ofNat 64 (16 * j)
  r14 : reg st .r14 = BitVec.ofNat 64 (rowOf m0 s j)
  rax : reg st .rax = (scale m0 c s * wt c j).c0.toBitVec
  rdx : reg st .rdx = (scale m0 c s * wt c j).c1.toBitVec
  sc : ScaledAt st.dmem (scA m0) (Scaled.fill (scale m0 c s))
  rows : ElemsAt st.dmem (rowsA m0) (prog (reg m0 .rdi).toNat c (reg m0 .r8).toNat (flat m0 s j))
    4096

end

public section

variable {c : KeccakClaimW} {m0 : MachineData}

/-- An empty range holds no byte. -/
theorem not_inRange_zero {a q : BitVec 64} : ¬ NativeRustcVm.InRange a 0 q := by
  unfold NativeRustcVm.InRange; omega

theorem q1_infix : q1.IsInfixAt code NativeRustcVmX64.Vm.SlotWeights.b14Offset :=
  (List.IsInfixAt.trans (infix_take b14 2) b14_in_code (by simp [b14]) :)

theorem q2_infix : q2.IsInfixAt code (NativeRustcVmX64.Vm.SlotWeights.b14Offset + q1.length) :=
  (List.IsInfixAt.trans (infix_drop b14 2) b14_in_code (by simp [b14]) :)

variable [Host] {k : Nat}

/-- **The product of bit `j`**: `b13`, `b14`, `Scaled::mul`. -/
theorem bit_mul (hp : Placed code k) (h : PreOk m0 c)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {s j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b13Offset))
    (hI : Inner m0 c s j st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SlotWeights.b15Offset) ∧
      AfterMul m0 c s j s'.data) st := by
  have hs := hI.s_lt
  have hj := hI.j_lt
  have hc2 := h.cnt2
  have hfs : (reg m0 .r8).toNat + s ≤ 1 := by omega
  have hrowlt : rowOf m0 s j < 63 := by unfold rowOf; omega
  have hfnw : NativeRustcVm.NoWrap (fbA m0) (144 + 8) := frame_noWrap h.st (by rw [stack_eq]; decide)
  -- `b13`: the row.
  have hwf := wf_body h hI.ctx.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) exit_b13 hwf nofun hpc
    (match_callS hI.ctx.frame) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hmem1, hr14, hr13, hrbp, hrbx, hr12, hr15⟩ := ok_b13
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem1
  have hctx1 := hI.ctx.of_block hwf hm1 hmid1 hmem1
  have hrow : rowS.eval (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0) 0) =
      BitVec.ofNat 64 (rowOf m0 s j) := by
    apply BitVec.eq_of_toNat_eq
    rw [rowS_eval _ (a := 25 * ((reg m0 .r8).toNat + s)) (j := j)
      (by rw [show (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0) 0).regs .rbx = _ from hI.rbx,
        toNat_ofNat_lt (by omega)])
      (by rw [show (frameEnv m0 st.data 144 [(argA m0, 16)] (fun _ ↦ 0) 0).regs .r13 = _ from hI.r13,
        toNat_ofNat_lt (by omega)]) (by omega) (by omega), toNat_ofNat_lt (by omega)]
  have hu : (BitVec.ofNat 64 (rowOf m0 s j)).ult (BitVec.ofNat 64 63) = true := by
    rw [BitVec.ult, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    exact decide_eq_true (by omega)
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, hrow, Sym.eval, hu, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, ite_false] at hpc1
  -- `b14`: the weight, `call Scaled::mul`.
  have hWs := weights_keep h hctx1.same
  have hwj : NativeRustcVm.EWAt st1.data.dmem (off (wA m0) (16 * j)) (wt c j) :=
    ewsAt_getD hWs.2 (by rw [hWs.1]; exact hj)
  have hwn : (wA m0).toNat + 25600 ≤ 2 ^ 64 := h.w.2
  have hfb := fbA_toNat h
  have hA := argA_toNat h
  have hargs := h.args.2
  have hwS : (stackBelow m0 slotWeightsStack).toNat + (slotWeightsStack + 8) ≤ (wA m0).toNat ∨
      (wA m0).toNat + 25600 ≤ (stackBelow m0 slotWeightsStack).toNat := h.wS
  rw [sb_toNat h, stack_eq] at hwS
  have hwjn : (off (wA m0) (16 * j)).toNat = (wA m0).toNat + 16 * j := toNat_off (by omega)
  have hst := h.st.2.1
  have hst1 := h.st.1
  rw [stack_eq] at hst1
  have hwf1 : (frameEnv m0 st1.data 144 [(off (wA m0) (16 * j), 16)] (fun _ ↦ 0) 0).WF :=
    frame_wf ⟨Mapped.keeps (frame_mapped h.st (by rw [stack_eq]; decide)) hctx1.frame.kept, hfnw⟩
      (fun x hx ↦ by
        rw [List.mem_singleton] at hx
        subst hx
        exact ⟨Mapped.keeps (mapped_off h.w.1 (by show 16 * j + 16 ≤ 25600; omega))
          hctx1.frame.kept, by show (off (wA m0) (16 * j)).toNat + 16 ≤ 2 ^ 64; rw [hwjn]; omega⟩)
      (List.pairwise_pair.mpr (by
        show (stackBelow m0 144).toNat + (144 + 8) ≤ (off (wA m0) (16 * j)).toNat ∨
          (off (wA m0) (16 * j)).toNat + 16 ≤ (stackBelow m0 144).toNat
        rw [hwjn, show (stackBelow m0 144).toNat = (rspOf m0).toNat - 144 from hfb]
        omega))
  have hm1' : Match (frameEnv m0 st1.data 144 [(off (wA m0) (16 * j), 16)] (fun _ ↦ 0) 0) mulS
      st1.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hctx1.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show (frameEnv m0 st1.data 144 [(off (wA m0) (16 * j), 16)] (fun _ ↦ 0) 0).regs .r15 = _
            from (hm1.regs .r15 _ hr15).trans hI.r15,
          show (frameEnv m0 st1.data 144 [(off (wA m0) (16 * j), 16)] (fun _ ↦ 0) 0).regs .rbp = _
            from (hm1.regs .rbp _ hrbp).trans hI.rbp,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl, trivial⟩
  refine exec_at (infix_of q1_infix (by simp [q1, b14]) hp) exit_q1 hwf1 nofun
    (hpc1.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.SlotWeights.b13_next))
    hm1' fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hmidq, hmemq, hx6, hx2, hr12q, hr13q, hrbpq, hr14q, hr15q, hrbxq⟩ := ok_q1
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf1 hmemq
  have hctx2 : Ctx m0 c st2.data := hctx1.of_block hwf1 hm2 hmidq hmemq
  have hwjw := NativeRustcVm.ewAt_iff.mp hwj
  have hX6 : reg st2.data .rsi = (wt c j).c0.toBitVec :=
    (hm2.regs .rsi _ hx6).trans (load_of_wordAt (r := 1) (o := 0) (by
      show NativeRustcVm.WordAt st1.data.dmem (off (wA m0) (16 * j) + BitVec.ofNat 64 0) _
      rw [NativeRustcVm.addr_add_zero]; exact hwjw.1))
  have hX2 : reg st2.data .rdx = (wt c j).c1.toBitVec :=
    (hm2.regs .rdx _ hx2).trans (load_of_wordAt (r := 1) (o := 8) hwjw.2)
  -- `q2`: the `Scaled`'s address, `call Scaled::mul`.
  have hwf2 := wf_body h hctx2.frame.kept (d := st2.data) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + (NativeRustcVmX64.Vm.SlotWeights.b14Offset + q1.length) +
      q2.length)).toBitVec)
  refine exec_at (infix_of q2_infix (by simp [q2, b14]) hp) exit_q2 hwf2 (fun _ _ ↦ rfl)
    (by simp only [PcOk] at hpc2; rw [hpc2, Nat.add_assoc]) (match_callS hctx2.frame)
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hws3, hx7, hx6', hx2', hr12', hr13', hrbp', hr14', hr15', hrbx'⟩ := ok_q2
  have hf3 : Frame m0 144 slots 0 st3.data := Frame.of_block hctx2.frame hwf2 hm3 hmid3 slots_le
  have hs3 : NativeRustcVm.SameOutside st2.data.dmem st3.data.dmem
      (NativeRustcVm.InRange (fbA m0) 8) :=
    sameOutside_low hwf2 hm3 (r := 0) rfl (by decide) hws3
  have hsp3 : rspOf st3.data = stackBelow m0 144 := by rw [hf3.sp, off_zero]
  have hX7 : reg st3.data .rdi = scA m0 :=
    (hm3.regs .rdi _ hx7).trans (load_scaled h hctx2.same)
  have hY6 : reg st3.data .rsi = (wt c j).c0.toBitVec := (hm3.regs .rsi _ hx6').trans hX6
  have hY2 : reg st3.data .rdx = (wt c j).c1.toBitVec := (hm3.regs .rdx _ hx2').trans hX2
  have hsc3 : ScaledAt st3.data.dmem (scA m0) (Scaled.fill (scale m0 c s)) :=
    NativeRustcVm.Field.ScaledAt.keep (hd2 ▸ hd1 ▸ hI.sc) h.sc.2 hs3 fun q hq hR ↦
      sc_frame_disj h hq (inRange_mono hR (by decide))
  have hmS : 144 + scaledMulStack ≤ slotWeightsStack := by rw [stack_eq]; decide
  have hpre : ScaledMulPre st3.data := by
    refine ⟨stackOk_callee h.st hf3.kept hsp3 hmS, ?_, ?_, ?_⟩ <;> rw [hX7]
    · exact Mapped.keeps h.sc.1 hf3.kept
    · exact h.sc.2
    · exact apart_callee h.scS hsp3 h.st.1 hmS
  refine call_then hpc3 hmul hpre fun st4 hpc4 hrsp4 ⟨hpost, hs4, hsv4⟩ ↦ ?_
  have hprod := hpost _ (by rw [hX7]; exact hsc3)
  rw [hY6, hY2] at hprod
  have hwe : (⟨UInt64.ofBitVec (wt c j).c0.toBitVec, UInt64.ofBitVec (wt c j).c1.toBitVec⟩ : EW) =
      wt c j := rfl
  rw [hwe, Scaled.mul_fill] at hprod
  have hf4 : Frame m0 144 slots 8 st4.data :=
    Frame.call_at hf3 hsv4 hrsp4 hs4 (fun _ _ _ _ ↦ not_inRange_zero) (fun _ _ ↦ not_inRange_zero)
  have hso : NativeRustcVm.SameOutside st1.data.dmem st4.data.dmem (fun q ↦
      NativeRustcVm.InRange (fbA m0) 8 q ∨
        NativeRustcVm.InRange (stackBelow st3.data scaledMulStack) scaledMulStack q) :=
    NativeRustcVm.Transcript.SameOutside.trans (hd2 ▸ hs3) hs4
  have hctx4 : Ctx m0 c st4.data :=
    hctx1.step hf4 hso
      (fun q hq ↦ hq.elim (fun hq ↦ frame_out h (inRange_mono hq (by decide)))
        fun hq ↦ absurd hq not_inRange_zero)
      (fun j hj hj' hq ↦ hq.elim (not_low8 h hj (by omega)) fun hq ↦ not_inRange_zero hq)
  refine .done _ ⟨hpc4.trans (by
      rw [Nat.add_assoc, Nat.add_assoc NativeRustcVmX64.Vm.SlotWeights.b14Offset,
        show q1.length + q2.length = b14.length by simp [q1, q2, b14]]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.SlotWeights.b14_next),
    ⟨hctx4, hs, hj, ?_, ?_, ?_, ?_, ?_, ?_, hprod.1, hprod.2, ?_, ?_⟩⟩
  · exact (hsv4.1 .r12 rfl).trans ((hm3.regs .r12 _ hr12').trans ((hm2.regs .r12 _ hr12q).trans
      ((hm1.regs .r12 _ hr12).trans hI.r12)))
  · exact (hsv4.1 .r15 rfl).trans ((hm3.regs .r15 _ hr15').trans ((hm2.regs .r15 _ hr15q).trans
      ((hm1.regs .r15 _ hr15).trans hI.r15)))
  · exact (hsv4.1 .rbx rfl).trans ((hm3.regs .rbx _ hrbx').trans ((hm2.regs .rbx _ hrbxq).trans
      ((hm1.regs .rbx _ hrbx).trans hI.rbx)))
  · exact (hsv4.1 .r13 rfl).trans ((hm3.regs .r13 _ hr13').trans ((hm2.regs .r13 _ hr13q).trans
      ((hm1.regs .r13 _ hr13).trans hI.r13)))
  · exact (hsv4.1 .rbp rfl).trans ((hm3.regs .rbp _ hrbp').trans ((hm2.regs .rbp _ hrbpq).trans
      ((hm1.regs .rbp _ hrbp).trans hI.rbp)))
  · exact (hsv4.1 .r14 rfl).trans ((hm3.regs .r14 _ hr14').trans ((hm2.regs .r14 _ hr14q).trans
      ((hm1.regs .r14 _ hr14).trans hrow)))
  · exact NativeRustcVm.Field.ScaledAt.keep hsc3 h.sc.2 hs4 fun _ _ hR ↦ not_inRange_zero hR
  · exact (hd1 ▸ hI.rows).keep hso (fun q hq hR ↦ hR.elim
      (fun hR ↦ rows_frame_disj h hq (inRange_mono hR (by decide)))
      fun hR ↦ not_inRange_zero hR) h.rows.2

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
