module

public import NativeRustcArm.XmssVerify.Fold.Glue

/-!
# The fold's loop head

At `b55`, level `z` with the current node in X9 and X8 (`Run.AtFold`): the node is spilled to
`4528`, the children (`children`: the node and path node `z`, bit `z` of `e` saying which is
left) go to `3800`, the node's address (`nodeAddr`) to `2640`, then `memset` zeroes hasher A at
`2704` (`head`, to `AtHash`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

/-- The address of the node above level `z`. -/
@[expose] def nodeAddr (r : Run) (z : Nat) : List UInt8 :=
  address (tweak 3 (z + 1).toUInt32 (r.e.toNat >>> (z + 1)).toUInt32)

/-- **After the loop head and `memset`** at level `z` from the value `cur`: hasher A zero, the
node's address at `2640`, the children at `3800`. -/
@[expose] def AtHash (r : Run) (z : Nat) (cur : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ Keep r z m ∧ BytesAt m.dmem (r.off 2704) (List.replicate 344 0) ∧
    BytesAt m.dmem (r.off 2640) (nodeAddr r z) ∧ BytesAt m.dmem (r.off 3800) (children r cur z)

/-! ## The values the loop head computes -/

section
variable [Labels] {r : Run} {m : MachineData} {z : Nat}

omit [Labels] in
/-- The level as the environment's variable `0`. -/
abbrev zVars (z : Nat) : Nat → BitVec 64 := fun _ ↦ BitVec.ofNat 64 z

theorem eval_pathS : pathS.eval (r.env m (zVars z)) = r.off (1084 + 16 * z) := by
  simp only [pathS, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, shiftW, Run.off]
  show r.base + BitVec.ofInt 64 1084 + BitVec.ofNat 64 z <<< 4 = _
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- Path node `z`'s offset from `1084`: `16 z`. -/
@[expose] def idxS : Sym := .un (.shift .LSL 4) .W64 (.var 0)

theorem eval_idx (hz : z < 32) : (idxS.eval (r.env m (zVars z))).toNat = 16 * z := by
  simp only [idxS, Sym.eval, UnOp.apply, low_W64, ext_W64, shiftW]
  show (BitVec.ofNat 64 z <<< 4).toNat = _
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem eval_next :
    (Sym.bin .add .W64 (.var 0) (.lit 1)).eval (r.env m (zVars z)) = BitVec.ofNat 64 (z + 1) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  show BitVec.ofNat 64 z + 1#64 = _
  apply BitVec.eq_of_toNat_eq
  simp

theorem eval_index (hz : z < 32) (h24 : Run.RegIs m .X24 r.e.toUInt64.toBitVec) :
    (Sym.un (.ubfm 1 63) .W64 (.bin .lsrv .W64 (.reg .X24) (.var 0))).eval (r.env m (zVars z)) =
      BitVec.ofNat 64 (r.e.toNat >>> (z + 1)) := by
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
  rw [h24]
  show evalUBFM (r.e.toUInt64.toBitVec.ushiftRight ((BitVec.ofNat 64 z).toNat % 64)) 1 63 = _
  apply BitVec.eq_of_toNat_eq
  simp [evalUBFM, Nat.shiftRight_add, BitVec.take, Nat.mod_eq_of_lt (show z < 64 by omega)]
  have : r.e.toNat >>> z >>> 1 < 2 ^ 32 := lt_of_le_of_lt (Nat.shiftRight_le _ _)
    (lt_of_le_of_lt (Nat.shiftRight_le _ _) r.e.toNat_lt)
  generalize r.e.toNat >>> z >>> 1 = x at *
  omega

theorem eval_level_hi (hz : z < 32) :
    (Sym.un (.ubfm 16 31) .W32 (.bin .add .W64 (.var 0) (.lit 1))).eval (r.env m (zVars z)) =
      0 := by
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64]
  show ext RegWidth.W32 (evalUBFM (Sym.low RegWidth.W32 (BitVec.ofNat 64 z + 1#64)) 16 31) = 0
  apply BitVec.eq_of_toNat_eq
  simp [evalUBFM, ext, Sym.low, BitVec.take, Nat.shiftRight_eq_div_pow]
  omega

/-! ## The test of bit `z` -/

/-- `b55`'s test: bit `z` of `e` is zero. -/
@[expose] def bitC : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .lslv .W64 (.lit 1) (.var 0)) (.reg .X24)) (.lit 0)

omit [Labels] in
/-- The test of bit `z`. -/
theorem bit_test (x : BitVec 64) {z : Nat} (hz : z < 64) :
    ((1#64 <<< z &&& x) == 0#64) = decide (x.toNat >>> z &&& 1 = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg (fun v : BitVec 64 ↦ v.getLsbD z) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero] at this
    have hb : x.getLsbD z = false := by
      simpa [hz, BitVec.getLsbD_one] using this
    rw [BitVec.getLsbD, Nat.testBit] at hb
    simpa [Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, Nat.and_comm] using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases hiz : i = z
    · subst hiz
      have : x.getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit]
        simpa [Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, Nat.and_comm] using h
      simp [this]
    · simp [BitVec.getLsbD_one]
      omega

theorem eval_bit (hz : z < 32) (h24 : Run.RegIs m .X24 r.e.toUInt64.toBitVec) :
    bitC.eval (r.env m (zVars z)) = decide (r.e.toNat >>> z &&& 1 = 0) := by
  simp only [bitC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    Env.ofMachine_regs]
  rw [h24]
  have hzz : (BitVec.ofNat 64 z).toNat % 64 = z := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  show ((BitVec.ofNat 64 1 <<< ((BitVec.ofNat 64 z).toNat % 64) &&&
    r.e.toUInt64.toBitVec) == BitVec.ofNat 64 0) = _
  rw [hzz, bit_test _ (by omega), UInt64.toNat_toBitVec, UInt32.toNat_toUInt64]

theorem eval_ite_true {env : Env} {c : SBool} {a b : Sym} (h : c.eval env = true) :
    (Sym.ite c a b).eval env = a.eval env := by
  simp [Sym.eval, h]

theorem eval_ite_false {env : Env} {c : SBool} {a b : Sym} (h : c.eval env = false) :
    (Sym.ite c a b).eval env = b.eval env := by
  simp [Sym.eval, h]

/-! ## Bytes the loop head writes -/

/-- **The bytes a block writes** in the frame: a value's `n` bytes. -/
theorem write_eval {m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {o : Nat} (n : Nat) (ho : o + n ≤ 4784) (v : Sym)
    (hw : covers S.mem 0 o n v = true) {bs : List UInt8}
    (hv : (List.range n).map (byteOf (v.eval (r.env m vars))) = bs) :
    BytesAt m'.dmem (r.off o) bs :=
  hv ▸ bytesAt_write_val hm (b := r.base) (sz := 4784) rfl ho hw

omit [Labels] in
/-- The level's three low bytes: its two low bytes and a zero. -/
theorem level_bytes (hz : z < 32) :
    (u32Bytes (z + 1).toUInt32).take 3 =
      (List.range 2).map (byteOf (BitVec.ofNat 64 (z + 1))) ++ (List.range 1).map (byteOf 0) := by
  rw [← u32Bytes_byteOf_ofNat _ (by omega)]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have : i < 3 := by simpa using h1
  interval_cases i
  · simp
  · simp
  · simp only [List.getElem_take, List.getElem_map, List.getElem_range, byteOf, BitVec.toNat_ofNat]
    rw [Nat.div_eq_of_lt (by omega)]
    rfl

omit [Labels] in
theorem length_nodeAddr (r : Run) (z : Nat) : (nodeAddr r z).length = 16 := by
  simp [nodeAddr, address, length_u32Bytes]

omit [Labels] in
theorem length_children {cur : List UInt8} (hc : cur.length = 16) (hz : z < 32) :
    (children r cur z).length = 32 := by
  unfold children
  split <;> simp [hc, length_sib hz]

end

/-! ## The loop head and `memset` -/

variable [NativeRustcArm.Host] {r : Run}

/-- **`b55` and `memset`**: from the loop head at level `z` to `b56`. -/
theorem head (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : r.AtFold z cur m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc b56Offset ∧ AtHash r z cur st.data) ⟨m, r.pc b55Offset⟩ := by
  obtain ⟨hz, hF, hI, hcur, h23, h24, h25, h20, h22, h19, h21, h26⟩ := h
  subst hcur
  have hwf := r.frame_wf hpre hF (zVars z)
  have hm0 : Match (r.env m (zVars z)) headS m :=
    r.match_frame hpre hF ⟨known_ptr h19, h20, known_ptr h21, h22, h23,
      h25.trans eval_pathS.symm, known_ptr h26, known_ptr hF.2.1, trivial⟩ trivial
      ⟨by show (BitVec.ofNat 64 z).toNat < 32; rw [BitVec.toNat_ofNat]; omega, trivial⟩ trivial
  refine blk r hp b55_in_code (List.cons_ne_nil _ _) run_b55 hwf hm0 fun st hm hpc ↦ ?_
  -- what the level keeps
  have hF1 := Run.Frame.of_match r hpre hF hm hwf rfl rfl (by decide)
  have hK : Keep r z st.data := ⟨hF1,
    ⟨r.bytesAt_kept hpre hm hwf (by rw [length_pkB]; decide) hI.1 (by rw [length_pkB]; decide),
      r.bytesAt_kept hpre hm hwf (by rw [length_sigMem']; decide) hI.2
        (by rw [length_sigMem']; decide)⟩,
    regIs_ptr hm rfl, regIs_lit hm rfl, regIs_ptr hm rfl, regIs_lit hm rfl,
    (hm.regs .X23 _ rfl).trans eval_next, regIs_reg hm rfl h24,
    (hm.regs .X25 _ rfl).trans eval_pathS, regIs_ptr hm rfl⟩
  -- the node's address
  have hA : BytesAt st.data.dmem (r.off 2640) (nodeAddr r z) := by
    rw [nodeAddr, address_node, level_bytes hz]
    simp only [List.append_assoc]
    refine BytesAt.cat (o' := 2644) (write_eval hm 4 (by decide)
      (.un (.ubfm 1 63) .W64 (.bin .lsrv .W64 (.reg .X24) (.var 0))) (by decide) (by
      rw [eval_index hz h24]
      exact u32Bytes_byteOf_ofNat _ (lt_of_le_of_lt (Nat.shiftRight_le _ _)
        (lt_trans r.e.toNat_lt (by decide))))) ?_ (by simp [length_u32Bytes])
    refine BytesAt.cat (o' := 2646) (write_eval hm 2 (by decide) (.bin .add .W64 (.var 0) (.lit 1)) (by decide)
      (by rw [eval_next])) ?_
      (by simp)
    refine BytesAt.cat (o' := 2647) (write_eval hm 1 (by decide)
      (.un (.ubfm 16 31) .W32 (.bin .add .W64 (.var 0) (.lit 1))) (by decide)
      (by rw [eval_level_hi hz])) ?_
      (by simp)
    exact BytesAt.cat (o' := 2648) (write_eval hm 1 (by decide) (.lit 3) (by decide)
      (by show (List.range 1).map (byteOf (BitVec.ofNat 64 3)) = [3]; decide))
      (write_eval hm 8 (by decide) (.lit 0) (by decide)
      (by show (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = _; decide)) (by simp)
  -- the children
  have hls := length_sib (r := r) hz
  have hsib := sib_bytes hI hz
  have sLo : (List.range 8).map (byteOf ((Sym.loadx 0 1084 idxS 8).eval (r.env m (zVars z)))) =
      (sib r z).take 8 := by
    show (List.range 8).map (byteOf ((r.env m (zVars z)).load 0
      (1084 + (idxS.eval (r.env m (zVars z))).toNat) 8)) = _
    rw [eval_idx hz]
    rw [← List.take_append_drop 8 (sib r z)] at hsib
    exact bytes_load (BytesAt.left hsib) (by simp [hls]) (by decide)
  have sHi : (List.range 8).map (byteOf ((Sym.loadx 0 1092 idxS 8).eval (r.env m (zVars z)))) =
      (sib r z).drop 8 := by
    show (List.range 8).map (byteOf ((r.env m (zVars z)).load 0
      (1092 + (idxS.eval (r.env m (zVars z))).toNat) 8)) = _
    rw [eval_idx hz]
    have := BytesAt.slice hsib 8 8
    rw [r.off_add, List.take_of_length_le (by simp [hls]),
      show 1084 + 16 * z + 8 = 1092 + 16 * z by omega] at this
    exact bytes_load this (by simp [hls]) (by decide)
  have c9 : (List.range 8).map (byteOf ((Sym.reg .X9).eval (r.env m (zVars z)))) =
      wordBytes (m.regs.getXReg .X9) := wordBytes_eq _
  have c8 : (List.range 8).map (byteOf ((Sym.reg .X8).eval (r.env m (zVars z)))) =
      wordBytes (m.regs.getXReg .X8) := wordBytes_eq _
  have hbit := eval_bit hz h24 (r := r)
  have hC : BytesAt st.data.dmem (r.off 3800)
      (children r (wordBytes (m.regs.getXReg .X9) ++ wordBytes (m.regs.getXReg .X8)) z) := by
    unfold children
    rw [← List.take_append_drop 8 (sib r z)]
    by_cases hb : r.e.toNat >>> z &&& 1 = 0
    · rw [Hasher.ite_pos' hb]
      have ht : bitC.eval (r.env m (zVars z)) = true := by rw [hbit]; exact decide_eq_true hb
      simp only [List.append_assoc]
      refine BytesAt.cat (o' := 3808) (write_eval hm 8 (by decide) (.ite bitC (.reg .X9) (.loadx 0 1084 idxS 8))
        (by decide) (by rw [eval_ite_true ht]; exact c9)) ?_ (by simp [length_wordBytes])
      refine BytesAt.cat (o' := 3816) (write_eval hm 8 (by decide) (.ite bitC (.reg .X8) (.loadx 0 1092 idxS 8))
        (by decide) (by rw [eval_ite_true ht]; exact c8)) ?_ (by simp [length_wordBytes])
      refine BytesAt.cat (o' := 3824) (write_eval hm 8 (by decide) (.ite bitC (.loadx 0 1084 idxS 8) (.reg .X9))
        (by decide) (by rw [eval_ite_true ht]; exact sLo)) ?_ (by simp [hls])
      exact write_eval hm 8 (by decide) (.ite bitC (.loadx 0 1092 idxS 8) (.reg .X8))
        (by decide) (by rw [eval_ite_true ht]; exact sHi)
    · rw [Hasher.ite_neg' hb]
      have hf : bitC.eval (r.env m (zVars z)) = false := by rw [hbit]; exact decide_eq_false hb
      simp only [List.append_assoc]
      refine BytesAt.cat (o' := 3808) (write_eval hm 8 (by decide) (.ite bitC (.reg .X9) (.loadx 0 1084 idxS 8))
        (by decide) (by rw [eval_ite_false hf]; exact sLo)) ?_ (by simp [hls])
      refine BytesAt.cat (o' := 3816) (write_eval hm 8 (by decide) (.ite bitC (.reg .X8) (.loadx 0 1092 idxS 8))
        (by decide) (by rw [eval_ite_false hf]; exact sHi)) ?_ (by simp [hls])
      refine BytesAt.cat (o' := 3824) (write_eval hm 8 (by decide) (.ite bitC (.loadx 0 1084 idxS 8) (.reg .X9))
        (by decide) (by rw [eval_ite_false hf]; exact c9)) ?_ (by simp [length_wordBytes])
      exact write_eval hm 8 (by decide) (.ite bitC (.loadx 0 1092 idxS 8) (.reg .X8))
        (by decide) (by rw [eval_ite_false hf]; exact c8)
  -- `memset`
  have r0 : Run.RegIs st.data .X0 (r.off 2704) := regIs_ptr hm rfl
  have r2 : st.data.regs.X2.toNat = 344 := x2_eq hm rfl (by decide)
  refine call_then hpc hc.2.1 (r.memset_pre hpre hF1 r0 r2 (by decide)) fun st' hpc' hpost ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memset_out r0 r2 hpost
  rw [x1_zero hm rfl] at hB
  have hlc := length_children (r := r)
    (cur := wordBytes (m.regs.getXReg .X9) ++ wordBytes (m.regs.getXReg .X8))
    (by simp [length_wordBytes]) hz
  refine .done _ ⟨by rw [hpc']; rfl, hz, hK.of_call hpre hS (by decide) (by decide) (by decide) hout,
    hB, ?_, ?_⟩
  · exact r.bytesAt_of_call hpre hF1 (by decide) (by decide) hout
      (by rw [length_nodeAddr]; decide) (by rw [length_nodeAddr]; decide) hA
  · exact r.bytesAt_of_call hpre hF1 (by decide) (by decide) hout
      (by rw [hlc]; decide) (by rw [hlc]; decide) hC

end

end NativeRustcArm.XmssVerifyProof.Fold
