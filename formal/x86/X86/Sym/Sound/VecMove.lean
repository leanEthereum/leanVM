module

public import X86.Sym.Sound.Vec

/-!
# Vector moves, broadcasts and lane operations are sound

`AvxOk` for the moves between vector and general registers or memory (`VMOVD`, `VMOVQ`, `VMOVSD`, `VPEXTRQ`), the
broadcasts and widening moves (`VPBROADCAST*`, `VBROADCAST*`, `VPMOVSXB*`, `VPMOVZXB*`, whose narrow operand is
`Match.vreadN`), the 128-bit lane moves (`VINSERTI128`, `VINSERTF128`, `VEXTRACTI128`), `VPERMD`, `VPBLENDVB` and
`VPTEST`; and `avxOp_ok`, every vector instruction the executor steps.
-/

namespace X86.Sym

public section

variable [Labels] {env : Env} {S : SState} {m : MachineData}

/-! ## Lanes -/

omit [Labels] in
theorem bits_ge128 (w : AvxWidth) : 128 ≤ w.bits := by
  cases w <;> decide

omit [Labels] in
/-- Bits `c` to `c + d` of the low `k` bits are the whole's, for `c + d ≤ k`. -/
theorem extractLsb'_take {n : Nat} (x : BitVec n) {k c d : Nat} (h : c + d ≤ k) :
    (x.take k).extractLsb' c d = x.extractLsb' c d := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.take, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  rw [show 2 ^ k = 2 ^ c * 2 ^ (k - c) by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

omit [Labels] in
theorem low_extractLsb' (n : Width) (x : BitVec 512) : low n (x.extractLsb' 0 64) = x.extractLsb' 0 n.bits := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_low]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (bits_le n))

/-- A vector of one scalar lane, zero above it, is the scalar zero-extended. -/
theorem eval_lanes4_lo (a : Sym) (w : AvxWidth) {n : Nat} (y : BitVec n) (hn : n ≤ w.bits)
    (h : (a.eval env).toNat = y.toNat) :
    (VSym.lanes4 a (.lit 0) (.lit 0) (.lit 0)).eval env = vext w (y.zeroExtend w.bits) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_lanes4, vext, BitVec.toNat_setWidth_of_le (by cases w <;> decide), BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) hn)), ← h]
  simp [Sym.eval]

theorem eval_un_low (w : AvxWidth) (v : VSym) : (VSym.un .low w v).eval env = vext w (vlow w (v.eval env)) :=
  rfl

/-- A 128-bit lane's value. -/
theorem eval_mkExtract (j : Nat) (w : AvxWidth) (v : VSym) :
    (mkExtract j w v).eval env = VUn.apply (.extract128 j) w (v.eval env) := by
  unfold mkExtract
  split
  all_goals first
    | rfl
    | (rename_i a b c d
       apply BitVec.eq_of_toNat_eq
       have ha := (a.eval env).isLt
       have hb := (b.eval env).isLt
       have hc := (c.eval env).isLt
       have hd := (d.eval env).isLt
       simp only [VUn.apply, eval_un_low, vext, BitVec.lane, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
         toNat_vlow, toNat_lanes4, Nat.shiftRight_eq_div_pow, Sym.eval, BitVec.toNat_ofNat, AvxWidth.bits]
       omega)

/-! ## Narrow operands -/

/-- A scalar of width `n` loaded into a vector's low end is Kraken's narrow load. -/
theorem Match.vloadN (hm : Match env S m) (hwf : env.WF) {a : Sym} {n : Width} {v : VSym}
    (h : S.vloadN a n = some v) {A : BitVec 64} (hA : a.eval env = A) {ret : BitVec 128 → MachineData → Effects}
    {post : MachineState → Prop} (hret : (ret (vlow .W128 (v.eval env)) m).All post) :
    (m.load A n (fun x s => ret (x.setWidth 128) s)).All post := by
  simp only [SState.vloadN, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨u, hu, rfl⟩ := h
  refine load_All hm hwf hA hu fun hlt => ?_
  have he : (low n (u.eval env)).setWidth 128 =
      vlow .W128 ((VSym.lanes4 u (.lit 0) (.lit 0) (.lit 0)).eval env) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_vlow, toNat_lanes4, BitVec.toNat_setWidth, toNat_low, bits_eq n, Nat.mod_eq_of_lt hlt]
    simp [Sym.eval]
  rw [he]
  exact hret

/-- **A narrow vector operand is Kraken's** (`interpNarrow`): its value is the low 128 bits of the symbolic value
read. -/
theorem Match.vreadN (hm : Match env S m) (hwf : env.WF) {bits : Nat} {o : AvxRegOrMem .W128} {v : VSym}
    (h : S.vreadN bits o = some v) (p : Std.Rco Int64) {ret : BitVec 128 → MachineData → Effects}
    {post : MachineState → Prop} (hret : (ret (vlow .W128 (v.eval env)) m).All post) :
    (o.interpNarrow bits m p ret).All post := by
  cases o with
  | avx r => exact hm.vread hwf (o := .avx r) h p hret
  | mem a =>
    simp only [SState.vreadN, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hv⟩ := h
    have hA := (hm.addr hxa p).symm
    rcases (show bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64 ∨ (bits ≠ 8 ∧ bits ≠ 16 ∧ bits ≠ 32 ∧ bits ≠ 64)
      by omega) with rfl | rfl | rfl | rfl | ⟨h8, h16, h32, h64⟩
    · exact hm.vloadN hwf hv hA hret
    · exact hm.vloadN hwf hv hA hret
    · exact hm.vloadN hwf hv hA hret
    · exact hm.vloadN hwf hv hA hret
    · have hv' : S.vload xa .W128 = some v := by
        revert hv
        split <;> first | omega | exact id
      have hr := hm.vread hwf (o := .mem a) (by simp [SState.vread, hxa, hv']) p hret
      dsimp only [AvxRegOrMem.interpNarrow]
      split <;> first | omega | exact hr

/-! ## Instructions -/

/-- A unary operation of a narrow operand whose value is `F` of the operand. -/
theorem vunN_ok (op : VUn) (bits : Nat) {w : AvxWidth} (F : BitVec 128 → w.type)
    (hF : ∀ x, op.apply w x = vext w (F (vlow .W128 x))) (dst : AvxDst w) (a : AvxRegOrMem .W128)
    {S S' : SState} {x : Exit} {m : MachineData} (p : Std.Rco Int64) (hwf : env.WF) (hm : Match env S m)
    (h : Step.vunN op bits dst a S = some (S', x)) :
    (a.interpNarrow bits m p (fun va m => m.setAvx dst (F va) p (fun m' => .done ⟨m', p.upper⟩))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.vunN, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, ha, S1, hw, hf⟩ := h
  cases hf
  exact hm.vreadN hwf ha p (hm.vwrite hwf hw ((eval_mkVUn _ _ _).trans (hF _)) p fun _ h' => done_fall h')

/-- `VBROADCASTI128`, `VBROADCASTF128`. -/
theorem vbroadcast128_ok {w : AvxWidth} (dst : AvxDst w) (a : AvxRegOrMem .W128) {S S' : SState} {x : Exit}
    {m : MachineData} (p : Std.Rco Int64) (hwf : env.WF) (hm : Match env S m)
    (h : Step.vbroadcast128 dst a S = some (S', x)) :
    (a.interp m p (fun va m => m.setAvx dst (BitVec.ofLanes _ 128 fun _ => va) p
      (fun m' => .done ⟨m', p.upper⟩))).All (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.vbroadcast128, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, ha, S1, hw, hf⟩ := h
  cases hf
  exact hm.vread hwf ha p (hm.vwrite hwf hw rfl p fun _ h' => done_fall h')

/-- `VEXTRACTI128`, its value `F` of the operand. -/
theorem vextract_ok (j : Nat) {w : AvxWidth} (F : w.type → BitVec 128)
    (hF : ∀ x, VUn.apply (.extract128 j) w x = vext .W128 (F (vlow w x))) (dst : AvxDst .W128)
    (a : AvxRegOrMem w) {S S' : SState} {x : Exit} {m : MachineData} (p : Std.Rco Int64) (hwf : env.WF)
    (hm : Match env S m) (h : Step.vextract j dst a S = some (S', x)) :
    (a.interp m p (fun va m => m.setAvx dst (F va) p (fun m' => .done ⟨m', p.upper⟩))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.vextract, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, ha, S1, hw, hf⟩ := h
  cases hf
  exact hm.vread hwf ha p (hm.vwrite hwf hw (by rw [eval_mkExtract]; exact hF _) p fun _ h' => done_fall h')

/-- `VINSERTI128`, `VINSERTF128`, their value `F` of the operands. -/
theorem vinsert_ok (j : Nat) {w : AvxWidth} (F : w.type → BitVec 128 → w.type)
    (hF : ∀ x y, VBin.apply (.insert128 j) w x y = vext w (F (vlow w x) (vlow .W128 y))) (dst : AvxDst w)
    (a : AvxRegOrMem w) (b : AvxRegOrMem .W128) {S S' : SState} {x : Exit} {m : MachineData}
    (p : Std.Rco Int64) (hwf : env.WF) (hm : Match env S m) (h : Step.vinsert j dst a b S = some (S', x)) :
    (b.interp m p (fun vb m => a.interp m p (fun va m =>
      m.setAvx dst (F va vb) p (fun m' => .done ⟨m', p.upper⟩)))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.vinsert, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vb, hb, va, ha, S1, hw, hf⟩ := h
  cases hf
  exact hm.vread hwf hb p (hm.vread hwf ha p (hm.vwrite hwf hw (hF _ _) p fun _ h' => done_fall h'))

theorem ok_vpblendvb {w : AvxWidth} (dst : AvxDst w) (a b : AvxRegOrMem w) (mask : AvxReg w) :
    AvxOk env (.vpblendvb dst a b mask) := by
  intro S S' x m p hwf hm h
  change Step.vblendv dst a b mask S = some (S', x) at h
  simp only [Step.vblendv, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vb, hb, va, ha, vc, hc, S1, hw, hf⟩ := h
  cases hf
  unfold AvxOperation.interp
  refine hm.vread hwf hb p ?_
  refine hm.vread hwf ha p ?_
  refine hm.vwrite hwf hw ?_ p fun _ h' => done_fall h'
  simp only [VSym.eval]
  rw [← hm.vregs _ _ hc]
  rfl

theorem ok_vptest {w : AvxWidth} (a : AvxReg w) (b : AvxRegOrMem w) : AvxOk env (.vptest a b) := by
  intro S S' x m p hwf hm h
  change Step.vptest a b S = some (S', x) at h
  simp only [Step.vptest, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨vb, hb, va, ha, rfl, rfl⟩ := h
  unfold AvxOperation.interp
  refine hm.vread hwf hb p ?_
  refine done_fall (hm.setFlags _ ?_)
  have hA : m.zmms.get a = vlow w (va.eval env) := by
    show (m.zmms.get512 a.base).take w.bits = _
    rw [hm.vregs _ _ ha]
    rfl
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩ <;> cases hc
  · simp only [SBool.eval, VSym.eval, VBin.apply, vlow_vext, hA]
  · simp only [SBool.eval, VSym.eval, VBin.apply, vlow_vext, hA]
  · rfl
  · rfl

theorem ok_vmovIn {w : AvxWidth} (n : Width) (dst : AvxReg w) (src : RegOrMem n) :
    AvxOk env (.vmovIn n dst src) := by
  intro S S' x m p hwf hm h
  change Step.vmovIn n dst src S = some (S', x) at h
  simp only [Step.vmovIn, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨v, hv, rfl, rfl⟩ := h
  unfold AvxOperation.interp
  refine hm.readRM hwf hv p ?_
  exact done_fall (hm.setVReg dst (eval_lanes4_lo _ w _
    (Nat.le_trans (bits_le n) (Nat.le_trans (by decide) (bits_ge128 w)))
    (by rw [eval_mkUn]; exact toNat_ext n _)))

theorem ok_vmovsd {w : AvxWidth} (dst : AvxReg w) (src : RegOrMem .W64) : AvxOk env (.vmovsd dst src) :=
  fun S S' x m p hwf hm h => ok_vmovIn .W64 dst src S S' x m p hwf hm h

theorem ok_vmovq {w : AvxWidth} (dst src : AvxReg w) : AvxOk env (.vmovq dst src) := by
  intro S S' x m p hwf hm h
  change Step.vmovq dst src S = some (S', x) at h
  simp only [Step.vmovq, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨v, hv, rfl, rfl⟩ := h
  unfold AvxOperation.interp
  refine done_fall (hm.setVReg dst (eval_lanes4_lo _ w _ (Nat.le_trans (by decide) (bits_ge128 w)) ?_))
  rw [eval_mkVLane, ← hm.vregs _ _ hv]
  show _ = (((m.zmms.get512 src.base).take w.bits).extractLsb' 0 64).toNat
  rw [extractLsb'_take _ (Nat.le_trans (by decide) (bits_ge128 w))]

theorem ok_vmovOut {w : AvxWidth} (n : Width) (dst : Dst n) (src : AvxReg w) :
    AvxOk env (.vmovOut n dst src) := by
  intro S S' x m p hwf hm h
  change Step.vmovOut n dst src S = some (S', x) at h
  simp only [Step.vmovOut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, S1, hS, hf⟩ := h
  cases hf
  unfold AvxOperation.interp
  refine hm.writeDst hwf hS ?_ p fun _ hm' => done_fall hm'
  rw [eval_mkUn, eval_mkVLane, ← hm.vregs _ _ hv]
  show ext n (low n _) = ext n (((m.zmms.get512 src.base).take w.bits).extractLsb' 0 n.bits)
  rw [Nat.mul_zero, low_extractLsb' n,
    extractLsb'_take _ (by have := bits_le n; have := bits_ge128 w; omega)]

theorem ok_vpextrq {w : AvxWidth} (dst : Dst .W64) (src : AvxReg w) (imm : ConstExpr) :
    AvxOk env (.vpextrq dst src imm) := by
  intro S S' x m p hwf hm h
  simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  simp only [Step.vpextrq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, S1, hS, hf⟩ := h
  cases hf
  unfold AvxOperation.interp
  refine hm.writeDst hwf hS ?_ p fun _ hm' => done_fall hm'
  rw [ext_W64, eval_mkVLane, ← hm.vregs _ _ hv, immByte_toNat hk p]
  show _ = ((m.zmms.get512 src.base).take w.bits).extractLsb' (64 * (k % 2)) 64
  have := Nat.mod_lt k (show 2 > 0 by decide)
  have := bits_ge128 w
  rw [extractLsb'_take _ (by omega)]

/-- Every vector instruction the executor steps is sound. -/
theorem avxOp_ok {w : AvxWidth} (op : AvxOperation w) : AvxOk env op := by
  intro S S' x m p hwf hm h
  cases op with
  | vmovdqu dst src => exact vmov_ok dst src p hwf hm h
  | vmovups dst src => exact vmov_ok dst src p hwf hm h
  | vmovdqa dst src => exact vmovA_ok dst src p hwf hm h
  | vmovaps dst src => exact vmovA_ok dst src p hwf hm h
  | vpand dst a b => exact vbin_ok .and (· &&& ·) (fun _ _ => rfl) dst a b p hwf hm h
  | vpandn dst a b => exact vbin_ok .andn (fun x y => ~~~x &&& y) (fun _ _ => rfl) dst a b p hwf hm h
  | vpor dst a b => exact vbin_ok .or (· ||| ·) (fun _ _ => rfl) dst a b p hwf hm h
  | vpxor dst a b => exact vbin_ok .xor (· ^^^ ·) (fun _ _ => rfl) dst a b p hwf hm h
  | vxorps dst a b => exact vbin_ok .xor (· ^^^ ·) (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpcklbw dst a b => exact vbin_ok (.unpack 8 false) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpckhbw dst a b => exact vbin_ok (.unpack 8 true) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpcklwd dst a b => exact vbin_ok (.unpack 16 false) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpckhwd dst a b => exact vbin_ok (.unpack 16 true) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpckldq dst a b => exact vbin_ok (.unpack 32 false) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpckhdq dst a b => exact vbin_ok (.unpack 32 true) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpcklqdq dst a b => exact vbin_ok (.unpack 64 false) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpckhqdq dst a b => exact vbin_ok (.unpack 64 true) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vmovlhps dst a b => exact vbin_ok (.unpack 64 false) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpaddq dst a b => exact vbin_ok .addq _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpshufb dst a b => exact vbin_ok .shuffleBytes _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpermd dst a b =>
    exact vbin_ok .permd (fun x y => BitVec.ofLanes _ 32 fun i => y.lane 32 ((x.lane 32 i).toNat % 8))
      (fun _ _ => rfl) dst a b p hwf hm h
  | vperm2i128 dst a b imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vbin_ok (.permute128 n) (fun x y => BitVec.permute128 x y ((imm.interp p).toBitVec.take 8))
      (fun _ _ => by simp only [VBin.apply, immByte_spec hn]) dst a b p hwf hm h
  | vpclmulqdq dst a b imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vbin_ok (.clmul n) (fun x y => BitVec.clmulLanes x y ((imm.interp p).toBitVec.take 8))
      (fun _ _ => by simp only [VBin.apply, immByte_spec hn]) dst a b p hwf hm h
  | vgf2p8affineqb dst a b imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vbin_ok (.gf2p8affine n) (fun x y => BitVec.gf2p8affine x y ((imm.interp p).toBitVec.take 8))
      (fun _ _ => by simp only [VBin.apply, immByte_spec hn]) dst a b p hwf hm h
  | vpblendw dst a b imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vbin_ok (.blendWords n) (fun x y => x.blendWords y ((imm.interp p).toBitVec.take 8))
      (fun _ _ => by simp only [VBin.apply, immByte_spec hn]) dst a b p hwf hm h
  | vpsllq dst a imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vun_ok (.shlq n) (fun x => x.mapLanes 64 (fun v => if ((imm.interp p).toBitVec.take 8).toNat < 64
      then v <<< ((imm.interp p).toBitVec.take 8).toNat else 0#64))
      (fun _ => by simp only [VUn.apply, immByte_toNat hn]) dst a p hwf hm h
  | vpsrlq dst a imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vun_ok (.shrq n) (fun x => x.mapLanes 64 (fun v => if ((imm.interp p).toBitVec.take 8).toNat < 64
      then v >>> ((imm.interp p).toBitVec.take 8).toNat else 0#64))
      (fun _ => by simp only [VUn.apply, immByte_toNat hn]) dst a p hwf hm h
  | vpslldq dst a imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vun_ok (.shlBytes n) (fun x => x.shiftBytesLeft ((imm.interp p).toBitVec.take 8).toNat)
      (fun _ => by simp only [VUn.apply, immByte_toNat hn]) dst a p hwf hm h
  | vpshufd dst a imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vun_ok (.shuffleDwords n) (fun x => x.shuffleDwords ((imm.interp p).toBitVec.take 8))
      (fun _ => by simp only [VUn.apply, immByte_spec hn]) dst a p hwf hm h
  | vpermq dst a imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vun_ok (.permq n) (fun x => BitVec.ofLanes _ 64 fun i => x.lane 64
      ((((imm.interp p).toBitVec.take 8).toNat >>> (2 * i)) % 4))
      (fun _ => by simp only [VUn.apply, immByte_toNat hn]) dst a p hwf hm h
  | vpblendvb dst a b mask => exact ok_vpblendvb dst a b mask S S' x m p hwf hm h
  | vpbroadcast n dst src =>
    exact vunN_ok (.broadcast n.bits) n.bits (fun x => BitVec.ofLanes _ n.bits fun _ => x.take n.bits)
      (fun _ => rfl) dst src p hwf hm h
  | vbroadcastsd dst src =>
    exact vunN_ok (.broadcast 64) 64 (fun x => BitVec.ofLanes _ 64 fun _ => x.take 64) (fun _ => rfl) dst src p
      hwf hm h
  | vbroadcasti128 dst src => exact vbroadcast128_ok dst src p hwf hm h
  | vbroadcastf128 dst src => exact vbroadcast128_ok dst src p hwf hm h
  | vpmovx signed n dst src =>
    exact vunN_ok (.pmovx signed n.bits) (w.bits / n.bits * 8) (fun x => BitVec.ofLanes _ n.bits fun i =>
      if signed then (x.lane 8 i).signExtend n.bits else (x.lane 8 i).zeroExtend n.bits) (fun _ => rfl) dst src p
      hwf hm h
  | vextracti128 dst src imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vextract_ok _ (fun x => x.lane 128 (((imm.interp p).toBitVec.take 8).toNat % 2))
      (fun _ => by simp only [VUn.apply, immByte_toNat hn]) dst src p hwf hm h
  | vinserti128 dst a b imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vinsert_ok _ (fun x y => BitVec.ofLanes _ 128 fun i =>
      if i == ((imm.interp p).toBitVec.take 8).toNat % 2 then y else x.lane 128 i)
      (fun _ _ => by simp only [VBin.apply, immByte_toNat hn]) dst a b p hwf hm h
  | vinsertf128 dst a b imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vinsert_ok _ (fun x y => BitVec.ofLanes _ 128 fun i =>
      if i == ((imm.interp p).toBitVec.take 8).toNat % 2 then y else x.lane 128 i)
      (fun _ _ => by simp only [VBin.apply, immByte_toNat hn]) dst a b p hwf hm h
  | vmovIn n dst src => exact ok_vmovIn n dst src S S' x m p hwf hm h
  | vmovsd dst src => exact ok_vmovsd dst src S S' x m p hwf hm h
  | vmovOut n dst src => exact ok_vmovOut n dst src S S' x m p hwf hm h
  | vmovq dst src => exact ok_vmovq dst src S S' x m p hwf hm h
  | vpextrq dst src imm => exact ok_vpextrq dst src imm S S' x m p hwf hm h
  | vptest a b => exact ok_vptest a b S S' x m p hwf hm h
  | vzeroupper => exact ok_vzeroupper S S' x m p hwf hm h
  | _ => cases h

end

end X86.Sym
