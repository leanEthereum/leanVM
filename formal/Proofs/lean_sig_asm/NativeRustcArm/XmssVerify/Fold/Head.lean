module

public import NativeRustcArm.XmssVerify.Fold.Glue

/-!
# The fold's loop head

At `b46`, level `z` with the current node in `nodeRegs` (`Run.AtFold`): the node is spilled to
`6168`, the children (`children`: the node and path node `z`, bit `z` of `e` saying which is
left) go to `2856` (`bytesAt_child`), the node's address (`nodeAddr`) to `2776`, then `memset`
zeroes the hasher at `4456` (`head`, to `AtHash`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

/-- The address of the node above level `z`. -/
@[expose] def nodeAddr (r : Run) (z : Nat) : List UInt8 :=
  adrs 2 0 (z + 1).toUInt32 (r.e.toNat >>> (z + 1)).toUInt32

/-- **After the loop head and `memset`** at level `z` from the value `cur`: the hasher zero at
`4456`, the node's address at `2776`, the children at `2856`. -/
@[expose] def AtHash (r : Run) (z : Nat) (cur : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ cur.length = 20 ∧ Keep r z m ∧ BytesAt m.dmem (r.off 4456) (List.replicate 344 0) ∧
    BytesAt m.dmem (r.off 2776) (nodeAddr r z) ∧ BytesAt m.dmem (r.off 2856) (children r cur z)

/-- The level `z` as the environment's variable `0`, `20 z` as its variable `1`. -/
@[expose] def zVars (z : Nat) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 z
  | _ => BitVec.ofNat 64 (20 * z)

/-- `b46`'s test: bit `z` of `e` is zero. -/
@[expose] def bitC : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .lslv .W64 (.lit 1) (.var 0)) (.reg .X20)) (.lit 0)

/-- The writes of a child at `o`: its chunk `(k, n)` is `ite bitC x y`, `x` the node's bytes at
`6168 + k` (`nodeFirst`) or path node `z`'s at `512 + 20 z + k`, `y` the other. -/
@[expose] def childAt (ws : List Write) (o : Nat) (nodeFirst : Bool) : Bool :=
  [(0, 8), (8, 8), (16, 4)].all fun (k, n) ↦
    covers ws 0 (o + k) n (if nodeFirst then
      .ite bitC (Sym.loadSym ws 0 (6168 + k) n) (.loadx 0 (512 + k) (.var 1) n)
    else .ite bitC (.loadx 0 (512 + k) (.var 1) n) (Sym.loadSym ws 0 (6168 + k) n))

/-! ## The values the loop head computes -/

section
variable [Labels] {r : Run} {m : MachineData} {z : Nat}

theorem eval_pathS : pathS.eval (r.env m (zVars z)) = r.off (512 + 20 * z) := by
  simp only [pathS, Sym.eval, BinOp.apply, low_W64, ext_W64, Run.off]
  show r.base + BitVec.ofInt 64 512 + BitVec.ofNat 64 (20 * z) = _
  rw [BitVec.add_assoc, show BitVec.ofInt 64 512 = BitVec.ofNat 64 512 from rfl, ← BitVec.ofNat_add]

theorem eval_next :
    (Sym.bin .add .W64 (.var 0) (.lit 1)).eval (r.env m (zVars z)) = BitVec.ofNat 64 (z + 1) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  show BitVec.ofNat 64 z + 1#64 = _
  apply BitVec.eq_of_toNat_eq
  simp

theorem eval_index (hz : z < 32) (h23 : Run.RegIs m .X20 r.e.toUInt64.toBitVec) :
    (Sym.un (.ubfm 1 63) .W64 (.bin .lsrv .W64 (.reg .X20) (.var 0))).eval (r.env m (zVars z)) =
      BitVec.ofNat 64 (r.e.toNat >>> (z + 1)) := by
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
  rw [h23]
  show evalUBFM (r.e.toUInt64.toBitVec.ushiftRight ((BitVec.ofNat 64 z).toNat % 64)) 1 63 = _
  apply BitVec.eq_of_toNat_eq
  simp [evalUBFM, Nat.shiftRight_add, BitVec.take, Nat.mod_eq_of_lt (show z < 64 by omega)]
  have : r.e.toNat >>> z >>> 1 < 2 ^ 32 := lt_of_le_of_lt (Nat.shiftRight_le _ _)
    (lt_of_le_of_lt (Nat.shiftRight_le _ _) r.e.toNat_lt)
  generalize r.e.toNat >>> z >>> 1 = x at *
  omega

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

theorem eval_bit (hz : z < 32) (h23 : Run.RegIs m .X20 r.e.toUInt64.toBitVec) :
    bitC.eval (r.env m (zVars z)) = decide (r.e.toNat >>> z &&& 1 = 0) := by
  simp only [bitC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    Env.ofMachine_regs]
  rw [h23]
  have hzz : (BitVec.ofNat 64 z).toNat % 64 = z := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  show ((BitVec.ofNat 64 1 <<< ((BitVec.ofNat 64 z).toNat % 64) &&&
    r.e.toUInt64.toBitVec) == BitVec.ofNat 64 0) = _
  rw [hzz, bit_test _ (by omega), UInt64.toNat_toBitVec, UInt32.toNat_toUInt64]

/-! ## Bytes the loop head writes -/

/-- **The bytes a block writes** in the frame: a value's `n` bytes. -/
theorem write_eval {m' : MachineData} {S : SState} (hm : Match (r.env m (zVars z)) S m')
    {o : Nat} (n : Nat) (ho : o + n ≤ 6608) (v : Sym) (hw : covers S.mem 0 o n v = true)
    {bs : List UInt8} (hv : (List.range n).map (byteOf (v.eval (r.env m (zVars z)))) = bs) :
    BytesAt m'.dmem (r.off o) bs :=
  hv ▸ bytesAt_write_val hm (r := 0) (b := r.base) (sz := 6608) rfl ho hw

omit [Labels] in
/-- `n ≤ 20` bytes of 20 bytes in the frame. -/
theorem bytesOf_slice {d : DataMem} {o : Nat} {v : List UInt8} (h : BytesAt d (r.off o) v)
    (k n : Nat) (hk : k + n ≤ v.length) :
    bytesOf d (r.off (o + k)) n = (v.drop k).take n := by
  have hs := BytesAt.slice h k n
  rw [r.off_add] at hs
  have := bytesOf_of_bytesAt hs
  rwa [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at this

omit [Labels] in
/-- 20 bytes in the frame from their chunks `(0, 8)`, `(8, 8)`, `(16, 4)`. -/
theorem bytesAt_20 {d : DataMem} {o : Nat} {v : List UInt8} (hv : v.length = 20)
    (h0 : BytesAt d (r.off (o + 0)) ((v.drop 0).take 8))
    (h8 : BytesAt d (r.off (o + 8)) ((v.drop 8).take 8))
    (h16 : BytesAt d (r.off (o + 16)) ((v.drop 16).take 4)) : BytesAt d (r.off o) v := by
  have e : v = (v.drop 0).take 8 ++ ((v.drop 8).take 8 ++ (v.drop 16).take 4) := by
    have e3 : (v.drop 16).take 4 = v.drop 16 := List.take_of_length_le (by simp [hv])
    have e2 : (v.drop 8).drop 8 = v.drop 16 := by rw [List.drop_drop]
    rw [e3, ← e2, List.take_append_drop, List.drop_zero, List.take_append_drop]
  rw [e]
  refine BytesAt.cat (o' := o + 8) (by simpa using h0) (BytesAt.cat (o' := o + 16) h8 h16 ?_) ?_
  · simp [hv]
  · simp [hv]

/-- **A chunk of a child**: the `n` bytes at `o + k` are, by the bit, the node's bytes at
`6168 + k` or path node `z`'s at `512 + 20 z + k`. -/
theorem chunk (hpre : r.Pre) (hF : r.Frame m) {m' : MachineData} {S : SState}
    (hm : Match (r.env m (zVars z)) S m') (hz : z < 32) {o k n : Nat} (hk : k + n ≤ 20)
    (hn : n ≤ 8) (ho : o + 20 ≤ 6608) (nodeFirst : Bool)
    (hw : covers S.mem 0 (o + k) n (if nodeFirst then
      .ite bitC (Sym.loadSym S.mem 0 (6168 + k) n) (.loadx 0 (512 + k) (.var 1) n)
    else .ite bitC (.loadx 0 (512 + k) (.var 1) n) (Sym.loadSym S.mem 0 (6168 + k) n)) = true)
    {cur s : List UInt8} (hcur : BytesAt m'.dmem (r.off 6168) cur) (hl : cur.length = 20)
    (hsib : BytesAt m.dmem (r.off (512 + 20 * z)) s) (hs : s.length = 20) :
    BytesAt m'.dmem (r.off (o + k))
      (((if bitC.eval (r.env m (zVars z)) = nodeFirst then cur else s).drop k).take n) := by
  have hx : (List.range n).map (byteOf ((Sym.loadSym S.mem 0 (6168 + k) n).eval
      (r.env m (zVars z)))) = (cur.drop k).take n :=
    (bytes_loadSym hpre hF hm (by omega) hn).trans (bytesOf_slice hcur k n (by omega))
  have hy : (List.range n).map (byteOf ((Sym.loadx 0 (512 + k) (.var 1) n).eval
      (r.env m (zVars z)))) = (s.drop k).take n := by
    show (List.range n).map (byteOf ((r.env m (zVars z)).load 0
      (512 + k + (BitVec.ofNat 64 (20 * z)).toNat) n)) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 20 * z < 2 ^ 64 by omega)]
    have hs' := BytesAt.slice hsib k n
    rw [r.off_add, show 512 + 20 * z + k = 512 + k + 20 * z by omega] at hs'
    exact bytes_load hs' (by simp [hs]; omega) hn
  cases nodeFirst <;> cases hc : bitC.eval (r.env m (zVars z)) <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hw ⊢ <;>
    refine write_eval hm n (by omega) _ hw ?_ <;> simp only [Sym.eval, hc, ↓reduceIte] <;>
    assumption

/-- **A child** of 20 bytes at `o`: by the bit, the node or path node `z`. -/
theorem bytesAt_child (hpre : r.Pre) (hF : r.Frame m) {m' : MachineData} {S : SState}
    (hm : Match (r.env m (zVars z)) S m') (hz : z < 32) {o : Nat} (ho : o + 20 ≤ 6608)
    {nodeFirst : Bool} (hw : childAt S.mem o nodeFirst = true) {cur s : List UInt8}
    (hcur : BytesAt m'.dmem (r.off 6168) cur) (hl : cur.length = 20)
    (hsib : BytesAt m.dmem (r.off (512 + 20 * z)) s) (hs : s.length = 20) :
    BytesAt m'.dmem (r.off o)
      (if bitC.eval (r.env m (zVars z)) = nodeFirst then cur else s) := by
  simp only [childAt, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨h0, h8, h16⟩ := hw
  exact bytesAt_20 (by split <;> assumption)
    (chunk hpre hF hm hz (by native_decide) (by native_decide) ho nodeFirst h0 hcur hl hsib hs)
    (chunk hpre hF hm hz (by native_decide) (by native_decide) ho nodeFirst h8 hcur hl hsib hs)
    (chunk hpre hF hm hz (by native_decide) (by native_decide) ho nodeFirst h16 hcur hl hsib hs)

omit [Labels] in
theorem length_nodeAddr (r : Run) (z : Nat) : (nodeAddr r z).length = 22 :=
  length_adrs _ _ _ _

omit [Labels] in
theorem length_children {cur : List UInt8} (hc : cur.length = 20) (hz : z < 32) :
    (children r cur z).length = 40 := by
  unfold children
  split <;> simp [hc, length_sib hz]

end

/-! ## The loop head and `memset` -/

variable [NativeRustcArm.Host] {r : Run}

/-- **`b46` and `memset`**: from the loop head at level `z` to `b47`. -/
theorem head (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : r.AtFold z cur m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc b47Offset ∧ AtHash r z cur st.data) ⟨m, r.pc b46Offset⟩ := by
  obtain ⟨hz, hF, hI, hcur, h22, h23, h25, h27, h19, h20, h21, h24, h26⟩ := h
  have hlc : cur.length = 20 := by
    have := congrArg List.length hcur
    simp only [List.length_map] at this
    exact this.symm
  have hwf := r.frame_wf hpre hF (zVars z)
  have hb0 : (BitVec.ofNat 64 z).toNat < 32 := by rw [BitVec.toNat_ofNat]; omega
  have hb1 : (BitVec.ofNat 64 (20 * z)).toNat < 621 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 20 * z < 2 ^ 64 by omega)]; omega
  have hm0 : Match (r.env m (zVars z)) headS m :=
    r.match_frame hpre hF ⟨known_ptr h19, known_ptr h20, known_ptr h21, h22, known_ptr h24,
      h25.trans eval_pathS.symm, h27, known_ptr h26, known_ptr hF.2.1, trivial⟩
      trivial ⟨hb0, hb1, trivial⟩ trivial
  refine blk r hp b46_in_code (List.cons_ne_nil _ _) run_b46 hwf hm0 fun st hm hpc ↦ ?_
  -- what the level keeps
  have hF1 := Run.Frame.of_match r hpre hF hm hwf rfl rfl (by native_decide)
  have hK : Keep r z st.data := ⟨hF1,
    ⟨r.bytesAt_kept hpre hm hwf (by rw [length_keyMem]; native_decide) hI.1 (by rw [length_keyMem]; native_decide),
      r.bytesAt_kept hpre hm hwf (by rw [length_sigMem']; native_decide) hI.2
        (by rw [length_sigMem']; native_decide)⟩,
    regIs_ptr hm rfl, regIs_ptr hm rfl, regIs_ptr hm rfl, (hm.regs .X22 _ rfl).trans eval_next,
    regIs_reg hm rfl h23, regIs_ptr hm rfl, (hm.regs .X24 _ rfl).trans eval_pathS,
    regIs_lit hm rfl, regIs_ptr hm rfl⟩
  -- the node's address
  have hA : BytesAt st.data.dmem (r.off 2776) (nodeAddr r z) := by
    have hz4 : ∀ c, c = 0 → (List.range 4).map (byteOf (BitVec.ofNat 64 c)) = be32 0 := by
      rintro _ rfl; native_decide
    rw [nodeAddr, adrs, show List.replicate 9 (0 : UInt8) = [0] ++ List.replicate 8 0 from rfl]
    simp only [List.append_assoc]
    refine BytesAt.cat (o' := 2777) (write_eval hm 1 (by native_decide) (.lit 0) (by native_decide)
      (show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0] by native_decide)) ?_ (by simp)
    refine BytesAt.cat (o' := 2785) (write_eval hm 8 (by native_decide) (.lit 0) (by native_decide)
      (show (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = List.replicate 8 0 by native_decide)) ?_ (by simp)
    refine BytesAt.cat (o' := 2786) (write_eval hm 1 (by native_decide) (.lit 2) (by native_decide)
      (show (List.range 1).map (byteOf (BitVec.ofNat 64 2)) = [2] by native_decide)) ?_ (by simp)
    refine BytesAt.cat (o' := 2790) (write_eval hm 4 (by native_decide) (.lit 0) (by native_decide)
      (hz4 0 rfl)) ?_ (by simp [length_be32])
    refine BytesAt.cat (o' := 2794) (write_eval hm 4 (by native_decide)
      (.un .rev .W32 (.bin .add .W64 (.var 0) (.lit 1))) (by native_decide) ?_) ?_
      (by simp [length_be32])
    · show (List.range 4).map (byteOf (UnOp.apply .rev .W32
        ((Sym.bin .add .W64 (.var 0) (.lit 1)).eval (r.env m (zVars z))))) = _
      rw [eval_next, rev_bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · refine write_eval hm 4 (by native_decide)
        (.un .rev .W32 (.un (.ubfm 1 63) .W64 (.bin .lsrv .W64 (.reg .X20) (.var 0))))
        (by native_decide) ?_
      show (List.range 4).map (byteOf (UnOp.apply .rev .W32 ((Sym.un (.ubfm 1 63) .W64
        (.bin .lsrv .W64 (.reg .X20) (.var 0))).eval (r.env m (zVars z))))) = _
      rw [eval_index hz h23, rev_bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt
        (Nat.shiftRight_le _ _) (lt_trans r.e.toNat_lt (by native_decide)))]
  -- the children
  have hnode := bytesAt_regs hm (o := 6168) (by native_decide) (by native_decide) hlc hcur
  have hsib := sib_bytes hI hz
  have hls := length_sib (r := r) hz
  have hL := bytesAt_child hpre hF hm hz (o := 2856) (by native_decide) (nodeFirst := true) (by native_decide)
    hnode hlc hsib hls
  have hR := bytesAt_child hpre hF hm hz (o := 2876) (by native_decide) (nodeFirst := false) (by native_decide)
    hnode hlc hsib hls
  have hC : BytesAt st.data.dmem (r.off 2856) (children r cur z) := by
    rw [eval_bit hz h23] at hL hR
    unfold children
    by_cases hb : r.e.toNat >>> z &&& 1 = 0
    · simp only [hb, decide_true, ↓reduceIte, Bool.true_eq_false] at hL hR ⊢
      exact BytesAt.cat hL hR (by rw [hlc])
    · simp only [hb, decide_false, ↓reduceIte, Bool.false_eq_true] at hL hR ⊢
      exact BytesAt.cat hL hR (by rw [hls])
  -- `memset`
  have r0 : Run.RegIs st.data .X0 (r.off 4456) := regIs_ptr hm rfl
  have r2 : st.data.regs.X2.toNat = 344 := x2_eq hm rfl (by native_decide)
  refine call_then hpc hc.memset (r.memset_pre hpre hF1 r0 r2 (by native_decide)) fun st' hpc' hpost ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memset_out r0 r2 hpost
  rw [x1_zero hm rfl] at hB
  have hlch := length_children (r := r) hlc hz
  refine .done _ ⟨by rw [hpc']; rfl, hz, hlc,
    hK.of_call hpre hS (by native_decide) (by native_decide) (by native_decide) hout, hB, ?_, ?_⟩
  · exact r.bytesAt_of_call hpre hF1 (by native_decide) (by native_decide) hout
      (by rw [length_nodeAddr]; native_decide) (by rw [length_nodeAddr]; native_decide) hA
  · exact r.bytesAt_of_call hpre hF1 (by native_decide) (by native_decide) hout
      (by rw [hlch]; native_decide) (by rw [hlch]; native_decide) hC

end

end NativeRustcArm.XmssVerifyProof.Fold
