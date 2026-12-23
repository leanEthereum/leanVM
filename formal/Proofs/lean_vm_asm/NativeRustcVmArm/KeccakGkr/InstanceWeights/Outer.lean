module

public import NativeRustcVmArm.KeccakGkr.InstanceWeights.Loop

/-! Control flow and memory preservation for the mask loop. -/

namespace NativeRustcVmArm.KeccakGkr.InstanceWeights

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVmArm.Vm.InstanceWeights NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck

public section

variable {H : Host} {k : Nat} {m0 st : MachineData}

private theorem dst_bound {j : Nat} (hj : j < 16) : dataOff + 24 * j + 24 ≤ 976 := by
  change 592 + 24 * j + 24 ≤ 976
  omega

private theorem outerWF (h : InstanceWeightsPre m0) (hb : Body m0 st) {j : Nat} (hj : j < 16) :
    (Env.ofMachine st [(fb m0, bufOff), (embedRegion.addr, 128), (dst m0 j, 24)]).WF := by
  have ha := localOk h.1 hb (o := 0) (n := bufOff) (by native_decide)
  have ha' := local_apart_embed h (o := 0) (n := bufOff) (by native_decide) (by native_decide)
  have hj' := dst_bound hj
  have hb' := local_apart_embed h (o := dataOff + 24 * j) (n := 24) (by native_decide)
    (hj'.trans (by native_decide))
  rw [NativeRustcVm.addr_add_zero] at ha'
  have ha : NativeRustcVm.Region.Ok st.dmem ⟨fb m0, bufOff⟩ := by
    simpa only [NativeRustcVm.addr_add_zero] using ha
  have hd := localOk h.1 hb (o := dataOff + 24 * j) (n := 24) (hj'.trans (by native_decide))
  have hap := apart_in (frameOk h.1).2 (o := 0) (n := bufOff) (o' := dataOff + 24 * j)
    (n' := 24) (by change 584 ≤ 592 + 24 * j; omega) (hj'.trans (show 976 ≤ frameBytes by native_decide))
  rw [NativeRustcVm.addr_add_zero] at hap
  apply Env.wf_of
  · exact ⟨ha, embedOk h hb, hd, trivial⟩
  · exact .cons (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)
      (.cons (by simp only [List.mem_singleton, forall_eq]; exact hb'.symm) (List.pairwise_singleton _ _))

private theorem outerMatch {j : Nat} (hj : j < 16) (hi : Inv m0 j st) :
    Match (Env.ofMachine st [(fb m0, bufOff), (embedRegion.addr, 128), (dst m0 j, 24)]) outerS st := by
  apply match_ofMachine
  · exact ⟨rfl, by simp, rfl, by simp, rfl, by simp, trivial⟩
  · rfl
  · exact ⟨hi.x8.trans (NativeRustcVm.addr_add_zero _).symm, hi.x9, hi.x10, hi.x12, hi.x21, trivial⟩
  · trivial
  · refine ⟨?_, trivial⟩
    change (st.regs.X11.toBitVec).toNat < 16
    rw [hi.x11, BitVec.toNat_ofNat]
    omega
  · refine ⟨?_, trivial⟩
    change BinOp.apply .add .W64 (BinOp.apply .mul .W64 st.regs.X11.toBitVec 24#64)
      st.regs.X20.toBitVec = dst m0 j + BitVec.ofInt 64 0
    rw [hi.x11, hi.x20]
    simp only [BinOp.apply, low_W64, ext]
    change BitVec.ofNat 64 j * 24#64 + (fb m0 + 592#64) =
      (fb m0 + BitVec.ofNat 64 (592 + 24 * j)) + 0#64
    rw [BitVec.add_zero, BitVec.ofNat_add, Nat.mul_comm 24 j, BitVec.ofNat_mul]
    ac_rfl

/-- A write to one local subregion leaves any disjoint local object intact. -/
theorem keep_local_bytes {d d' : DataMem} {a : BitVec 64} {o n off : Nat} {bs : List UInt8}
    (hs : SameOutside d d' (InRange (a + BitVec.ofNat 64 o) n))
    (hb : NativeRustcVm.BytesAt d (a + BitVec.ofNat 64 off) bs)
    (hsmall : off + bs.length ≤ 2 ^ 63) (ho : o + n ≤ 2 ^ 63)
    (hdis : off + bs.length ≤ o ∨ o + n ≤ off) :
    NativeRustcVm.BytesAt d' (a + BitVec.ofNat 64 off) bs := by
  apply NativeRustcVm.BytesAt.of_sameOutside hb hs
  intro i hi
  rw [NativeRustcVm.addr_add_add]
  exact not_inRange_off (by omega) ho (by omega)

private theorem pair_loop (hp : Placed code k) {env : Env} (hwf : env.WF) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b5Offset)) (hm : Match env (it 0) s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b6Offset) ∧ Match env (it 12) s'.data) s := by
  refine Sym.loop (fun n s ↦ ∃ j, n = 12 - j ∧ j < 12 ∧ s.pc = Host.addrOf (k + b5Offset) ∧
      Match env (it j) s.data) ?_ ⟨0, rfl, by native_decide, hpc, hm⟩
  intro _ s ⟨j, hn, hj, hjpc, hjm⟩
  refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) (loop_exec hj) hwf hjpc hjm fun s' hm' hc ↦ ?_
  simp only [PcOk, SBool.eval, b5_length, b5Length] at hc
  by_cases hlast : j = 11
  · subst j
    exact .done _ (.inl ⟨by simpa [b5Offset, b6Offset] using hc, hm'⟩)
  · have hh : (j != 11) = true := by simpa using hlast
    simp only [hh, ite_true] at hc
    exact .done _ (.inr ⟨12 - (j + 1), by omega, j + 1, rfl, by omega,
      hc.trans (hp.label (j := b5Offset) label_2_at), hm'⟩)

/-- A local subregion below the saved slots is wholly within the writable locals. -/
theorem local_range (hS : StackOk m0 instanceWeightsStack) {o n : Nat} (h : o + n ≤ 976)
    {p : BitVec 64} (hp : InRange (fb m0 + BitVec.ofNat 64 o) n p) : InRange (fb m0) 976 p := by
  have hn : (fb m0).toNat + 1040 ≤ 2 ^ 64 := (frameOk hS).2
  have ha := NativeRustcVm.toNat_add_ofNat (a := fb m0) (i := o) (by omega)
  change NativeRustcVm.InRange _ _ _ at hp ⊢
  rw [NativeRustcVm.inRange_iff (show NativeRustcVm.NoWrap _ _ from by
    change (fb m0 + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64; rw [ha]; omega), ha] at hp
  rw [NativeRustcVm.inRange_iff (show NativeRustcVm.NoWrap (fb m0) 976 from by
    change (fb m0).toNat + 976 ≤ 2 ^ 64; omega)]
  omega

theorem outer_step (hp : Placed code k) (h : InstanceWeightsPre m0) {j : Nat} (hj : j < 16)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b4Offset)) (hi : Inv m0 j s.data)
    {P : MachineState → Prop}
    (cont : ∀ s', s'.pc = Host.addrOf (k + (if j + 1 = 16 then b7Offset else b4Offset)) →
      Inv m0 (j + 1) s'.data → Eventually (step1 Host.exe) P s') :
    Eventually (step1 Host.exe) P s := by
  let env := Env.ofMachine s.data [(fb m0, bufOff), (embedRegion.addr, 128), (dst m0 j, 24)]
  have hwf := outerWF h hi.body hj
  have hm := outerMatch hj hi
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) e4 hwf hpc hm fun s1 hm1 hc1 ↦ ?_
  have hh : Match env (it 0) s1.data := by rw [it_zero, after_eq e4]; exact hm1
  refine (pair_loop hp hwf (by simpa [PcOk, b4_length, b4Length, b4Offset, b5Offset] using hc1) hh).bind
    fun s2 ⟨hc2, hm2⟩ ↦ ?_
  refine exec_at (b6_in_code.trans hp.1 (by simp [b6])) store_exec hwf hc2 hm2 fun s3 hm3 hc3 ↦ ?_
  have hj' := dst_bound hj
  have hd := localOk h.1 hi.body (o := dataOff + 24 * j) (n := 24) (hj'.trans (by native_decide))
  have hwr : ∀ p, Written env (after b6 (it 12)) p → InRange (dst m0 j) 24 p :=
    fun p hw ↦ Written.inRange_le (r := 2) rfl hd.2 (Nat.le_refl 24) storeLocal hw
  have hs : SameOutside s.data.dmem s3.data.dmem (InRange (dst m0 j) 24) :=
    fun p hp' ↦ hm3.get?_mem0 hwf fun hw ↦ hp' (hwr _ hw)
  have body : Body m0 s3.data :=
    hi.body.write_local (lo := 976) h.1 hFrame slots_le (by native_decide) (wsOff h) hm hm3 hwf rfl free_ok
      (by rw [after_eq e6]; native_decide) fun p hw ↦ Or.inr
        (local_range h.1 hj' (hwr p hw))
  have h11 : (env.regs .X11).toNat = j := by
    change s.data.regs.X11.toBitVec.toNat = j
    rw [hi.x11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hval := item_write hm3 rfl hj (maskLoad_eval hj h11 (masksAt h hi.body)) hi.contents.powers
  have hpc3 : s3.pc = Host.addrOf (k + (if j + 1 = 16 then b7Offset else b4Offset)) := by
    have htest : moreMasks.eval env = !(BitVec.ofNat 64 (j + 1) == 16#64) := by
      simp only [moreMasks, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext]
      change (!(s.data.regs.X11.toBitVec + 1#64 == 16#64)) = _
      rw [hi.x11, ← BitVec.ofNat_add]
    change PcOk env _ _ _ at hc3
    simp only [PcOk, htest, b6_length, b6Length] at hc3
    split
    · rename_i he
      rw [he] at hc3
      simpa [b6Offset, b7Offset] using hc3
    · rename_i he
      have hh : (BitVec.ofNat 64 (j + 1) == 16#64) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro he'
        have this := congrArg BitVec.toNat he'
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact he this
      simp only [hh, Bool.not_false, ite_true] at hc3
      exact hc3.trans (hp.label (j := b4Offset) label_1_at)
  have keep (r : XReg) (hx : (after b6 (it 12)).reg r = outerS.reg r) :
      s3.data.regs.getXReg r = s.data.regs.getXReg r := by
    have h₀ : (outerS.reg r).isSome = true := by cases r <;> native_decide
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h₀
    exact Match.reg_eq hm hm3 hv (hx.trans hv)
  refine cont s3 hpc3 ⟨body, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hl := powers_bytes_length (scalar m0)
    exact keep_local_bytes hs hi.contents.powers (by rw [hl]; native_decide) (hj'.trans (by native_decide))
      (.inl (by rw [hl]; change 584 ≤ 592 + 24 * j; omega))
  · exact keep_local_bytes hs hi.contents.count (by native_decide) (hj'.trans (by native_decide))
      (.inl (by rw [NativeRustcVm.length_wordBytes]; change 592 ≤ 592 + 24 * j; omega))
  · intro i hil
    by_cases he : i = j
    · subst i; exact hval
    · exact keep_local_bytes hs (hi.weights i (by omega))
        (by rw [NativeRustcVm.length_ewBytes]; change 592 + 24 * i + 24 ≤ 2 ^ 63; omega)
        (hj'.trans (by native_decide))
        (.inl (by rw [NativeRustcVm.length_ewBytes]; change 592 + 24 * i + 24 ≤ 592 + 24 * j; omega))
  · exact (congrArg UInt64.toBitVec (keep .X8 (by rw [after_eq e6]; rfl))).trans hi.x8
  · exact (congrArg UInt64.toBitVec (keep .X9 (by rw [after_eq e6]; rfl))).trans hi.x9
  · exact (congrArg UInt64.toBitVec (keep .X10 (by rw [after_eq e6]; rfl))).trans hi.x10
  · have hh := hm3.regs .X11 (.bin .add .W64 (.reg .X11) (.lit 1)) (by rw [after_eq e6]; rfl)
    change s3.data.regs.X11.toBitVec = _ at hh
    simp only [Sym.eval, BinOp.apply, low_W64, ext] at hh
    change _ = s.data.regs.X11.toBitVec + 1#64 at hh
    rw [hh, hi.x11, ← BitVec.ofNat_add]
  · exact (congrArg UInt64.toBitVec (keep .X12 (by rw [after_eq e6]; rfl))).trans hi.x12
  · exact (keep .X19 (by rw [after_eq e6]; rfl)).trans hi.x19
  · exact (congrArg UInt64.toBitVec (keep .X20 (by rw [after_eq e6]; rfl))).trans hi.x20
  · exact (congrArg UInt64.toBitVec (keep .X21 (by rw [after_eq e6]; rfl))).trans hi.x21

theorem outer_loop (hp : Placed code k) (h : InstanceWeightsPre m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b4Offset)) (hi : Inv m0 0 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b7Offset) ∧ Inv m0 16 s'.data) s := by
  refine Sym.loop (fun n s ↦ ∃ j, n = 16 - j ∧ j < 16 ∧ s.pc = Host.addrOf (k + b4Offset) ∧ Inv m0 j s.data)
    ?_ ⟨0, rfl, by native_decide, hpc, hi⟩
  intro _ s ⟨j, hn, hj, hpc, hi⟩
  refine outer_step hp h hj hpc hi fun s' hc ho ↦ .done _ ?_
  by_cases hl : j + 1 = 16
  · exact .inl ⟨by simpa [hl] using hc, hl ▸ ho⟩
  · exact .inr ⟨16 - (j + 1), by omega, j + 1, rfl, by omega, by simpa [hl] using hc, ho⟩

end

end NativeRustcVmArm.KeccakGkr.InstanceWeights
