module

public import Elf.X64.Sym.Sound.Vec

/-!
# Vector instructions are sound

`AvxOk env op`: from any state the symbolic step of the vector instruction `op` describes,
Kraken's semantics of `op` ends where the step says (`stepAvx_ok`). The executor's instruction
shapes are sound once the lanes they compute are the vector's (`vex2_ok`, `vex1_ok`, `leg2_ok`,
`leg1_ok`); each instruction's lanes are proved from Kraken's lane functions
(`NativeRustcX64.Sym.Lanes`): lane-wise addition, rotation and shifts, byte and dword shuffles, the
carry-less product by qwords (`BitVec.clmulQwords`), qword unpacks and permutations, dword blends,
broadcasts, and 128-bit inserts and extracts. The masks of top bits (`VPMOVMSKB`, `VMOVMSKPD`) and
`VPTEST`'s flags are folds over the lanes.
-/

namespace NativeRustcX64.Sym

public section

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-! ## Immediates -/

omit [Kraken.Labels] in
theorem imm8_spec {c : ConstExpr} {k : BitVec 8} (h : imm8 c = some k) :
    ∃ i : Int64, c = .int64 i ∧ k = i.toBitVec.take 8 := by
  cases c <;> simp [imm8, constInt] at h
  exact ⟨_, rfl, h.symm⟩

omit [Kraken.Labels] in
theorem withImm_spec {c : ConstExpr} {F : BitVec 8 → Option (List Sym)} {r : List Sym}
    (h : withImm c F = some r) : ∃ i : Int64, c = .int64 i ∧ F (i.toBitVec.take 8) = some r := by
  simp only [withImm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
  exact ⟨i, rfl, h⟩

omit [Kraken.Labels] in
theorem countImm_spec {c : AvxShiftCount} {k : Nat} (h : countImm c = some k) :
    ∃ i : Int64, c = .imm8 (.int64 i) ∧ k = (i.toBitVec.take 8).toNat := by
  cases c with
  | regOrMem _ => cases h
  | imm8 v =>
    simp only [countImm, Option.map_eq_some_iff] at h
    obtain ⟨k', hk, rfl⟩ := h
    obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
    exact ⟨i, rfl, rfl⟩

/-! ## Instruction shapes -/

/-- **A vector instruction is sound**: from a state `S` describes, Kraken's semantics of `op`
(64-bit addresses) ends in a state the symbolic step's `S'` describes, at the pc its exit says. -/
@[expose] def AvxOk (env : Env) {w : AvxWidth} (op : AvxOperation w) : Prop :=
  ∀ (S S' : SState) (x : Exit) (m : MachineData) (p : Std.Rco Int64), env.WFRo → Match env S m →
    stepAvx op S = some (S', x) →
    (op.interp p m (fun m' => .done ⟨m', p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st)

/-- **A VEX instruction of two sources** (`src2` read first) is sound when the lanes it computes
are those of its value `f a b`. -/
theorem vex2_ok {w : AvxWidth} (f : w.type → w.type → w.type)
    {F : List Sym → List Sym → Option (List Sym)}
    (hF : ∀ (la lb r : List Sym) (a b : w.type), F la lb = some r → VecOk env la a →
      VecOk env lb b → VecOk env r (f a b))
    {dst : AvxDst w} {src1 src2 : AvxRegOrMem w} {S S' : SState} {x : Exit} {m : MachineData}
    (hwf : env.WFRo) (hm : Match env S m) (h : VStep.vex2 F dst src1 src2 S = some (S', x))
    (p : Std.Rco Int64) :
    (src2.interp m p (fun b s => src1.interp s p (fun a s =>
      s.setAvx dst (f a b) p (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.vex2, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨lb, hb, la, ha, r, hr, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf hb p fun b hb' => hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (hF la lb r a b hr ha' hb') p fun _ hm' => done_fall hm'

/-- **The zero idiom** `VXORPS r, r, r` is sound: `x ^^^ x` is zero, whatever `x` is. -/
theorem xorSelf_ok {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.xorSelf dst src1 src2 S = some (S', x)) (p : Std.Rco Int64) :
    (src2.interp m p (fun b s => src1.interp s p (fun a s =>
      s.setAvx dst (a ^^^ b) p (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  unfold VStep.xorSelf at h
  split at h
  · rename_i r1 r2
    split at h
    · rename_i hr
      subst hr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨S₁, hS, h⟩ := h
      cases h
      have hz : VecOk env [] (m.zmms.get r1 ^^^ m.zmms.get r1) := fun j _ => by
        rw [BitVec.xor_self]
        simp [lane64, vlaneAt, Sym.eval]
      exact hm.writeV hwf hS hz p fun _ hm' => done_fall hm'
    · cases h
  · cases h

/-- **A VEX instruction of one source** is sound when its lanes are those of its value `f a`. -/
theorem vex1_ok {w : AvxWidth} (f : w.type → w.type) {F : List Sym → Option (List Sym)}
    (hF : ∀ (la r : List Sym) (a : w.type), F la = some r → VecOk env la a → VecOk env r (f a))
    {dst : AvxDst w} {src : AvxRegOrMem w} {S S' : SState} {x : Exit} {m : MachineData}
    (hwf : env.WFRo) (hm : Match env S m) (h : VStep.vex1 F dst src S = some (S', x))
    (p : Std.Rco Int64) :
    (src.interp m p (fun a s => s.setAvx dst (f a) p (fun m' => .done ⟨m', p.upper⟩))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.vex1, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨la, ha, r, hr, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (hF la r a hr ha') p fun _ hm' => done_fall hm'

/-- **A legacy SSE instruction of a source and the destination** (the source read first, aligned)
is sound when its lanes are those of its value `f b a`, `b` the destination's. -/
theorem leg2_ok {w : AvxWidth} (f : w.type → w.type → w.type)
    {F : List Sym → List Sym → Option (List Sym)}
    (hF : ∀ (lb la r : List Sym) (b a : w.type), F lb la = some r → VecOk env lb b →
      VecOk env la a → VecOk env r (f b a))
    {dst : AvxDst w} {src : AvxRegOrMem w} {S S' : SState} {x : Exit} {m : MachineData}
    (hwf : env.WFRo) (hm : Match env S m) (h : VStep.leg2 F dst src S = some (S', x))
    (p : Std.Rco Int64) :
    (src.interp m p (checkAlign := true) (fun a s => dst.interp s p (fun b s =>
      s.setAvxLegacy dst (f b a) p (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.leg2, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨la, ha, lb, hb, r, hr, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf ha p fun a ha' => hm.readV hwf hb p fun b hb' =>
    hm.writeLegacy hwf hS (hF lb la r b a hr hb' ha') p fun _ hm' => done_fall hm'

/-- **A legacy SSE instruction of one aligned source** is sound when its lanes are its value's. -/
theorem leg1_ok {w : AvxWidth} (f : w.type → w.type) {F : List Sym → Option (List Sym)}
    (hF : ∀ (la r : List Sym) (a : w.type), F la = some r → VecOk env la a → VecOk env r (f a))
    {dst : AvxDst w} {src : AvxRegOrMem w} {S S' : SState} {x : Exit} {m : MachineData}
    (hwf : env.WFRo) (hm : Match env S m) (h : VStep.leg1 F dst src S = some (S', x))
    (p : Std.Rco Int64) :
    (src.interp m p (checkAlign := true) (fun a s =>
      s.setAvxLegacy dst (f a) p (fun m' => .done ⟨m', p.upper⟩))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.leg1, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨la, ha, r, hr, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf ha p fun a ha' =>
    hm.writeLegacy hwf hS (hF la r a hr ha') p fun _ hm' => done_fall hm'

/-! ## Lanes of the instructions -/

/-- Every 64-bit lane of a vector, past its width zero, is a lane of its lanes `ls` restricted to
its width. -/
theorem VecOk.lane_fit {w : AvxWidth} {ls : List Sym} {x : BitVec w.bits} (h : VecOk env ls x)
    (j : Nat) : lane64 x j = (vlaneAt (Sym.mkLanes (vlanes w) (vlaneAt ls)) j).eval env := by
  have hk := bits_eq_lanes w
  by_cases hj : j < vlanes w
  · exact (h.fit (vlanes w) hk) j (by omega)
  · rw [vlaneAt_mkLanes, ite_neg hj, eval_lit_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_lane64, BitVec.getLsbD_of_ge x _ (by omega), Bool.and_false,
      BitVec.getLsbD_zero]

omit [Kraken.Labels] in
theorem lt_lanes {w : AvxWidth} {j : Nat} (hj : j < vlanes w) : j < w.bits / 64 := by
  rw [bits_eq_lanes]; omega

omit [Kraken.Labels] in
theorem lt_dwords {w : AvxWidth} {k : Nat} (hk : k < 2 * vlanes w) : k < w.bits / 32 := by
  rw [bits_eq_lanes]; omega

theorem eval_add64 (u v : Sym) : (mkBin .add .W64 u v).eval env = u.eval env + v.eval env := by
  simp [BinOp.apply]

theorem setWidth32_add (u v : Sym) :
    ((mkBin .add .W32 u v).eval env).setWidth 32 =
      (u.eval env).setWidth 32 + (v.eval env).setWidth 32 := by
  rw [eval_mkBin]
  simp only [BinOp.apply, ext, low]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, show i < 64 by omega, hi, decide_true, Bool.true_and]

theorem eval_sub64 (u v : Sym) : (mkBin .sub .W64 u v).eval env = u.eval env - v.eval env := by
  simp [BinOp.apply]

theorem setWidth32_sub (u v : Sym) :
    ((mkBin .sub .W32 u v).eval env).setWidth 32 =
      (u.eval env).setWidth 32 - (v.eval env).setWidth 32 := by
  rw [eval_mkBin]
  simp only [BinOp.apply, ext, low]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, show i < 64 by omega, hi, decide_true, Bool.true_and]

/-- `VPSUB`'s lanes, of qwords or dwords. -/
theorem vecOk_subLanes {w : AvxWidth} {n : Width} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : subLanes n (vlanes w) la lb = some r) (ha : VecOk env la a) (hb : VecOk env lb b)
    (h : n.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp n.toLaneWidth (· - ·) a b h) := by
  have hk := bits_eq_lanes w
  cases n <;> simp only [subLanes, Option.some.injEq, reduceCtorEq] at hF <;> subst hF
  · exact VecOk.ofDwords (vlanes w) hk fun k hk' => by
      rw [setWidth32_sub, ← ha.dw32 (by omega), ← hb.dw32 (by omega)]
      exact lane_packedBinOp .W32 _ a b h k (lt_dwords hk')
  · exact VecOk.zipL (vlanes w) hk _ (· - ·) eval_sub64
      (fun j hj => lane_packedBinOp .W64 _ a b h j (lt_lanes hj)) ha hb

theorem setWidth32_mul (u v : Sym) :
    ((mkBin .mul .W32 u v).eval env).setWidth 32 =
      (u.eval env).setWidth 32 * (v.eval env).setWidth 32 := by
  rw [eval_mkBin]
  simp only [BinOp.apply, ext, low]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, show i < 64 by omega, hi, decide_true, Bool.true_and]

/-- `VPMULLD`'s lanes. -/
theorem vecOk_mulLanes {w : AvxWidth} {n : Width} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : mulLanes n (vlanes w) la lb = some r) (ha : VecOk env la a) (hb : VecOk env lb b)
    (h : n.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp n.toLaneWidth (· * ·) a b h) := by
  have hk := bits_eq_lanes w
  cases n <;> simp only [mulLanes, Option.some.injEq, reduceCtorEq] at hF
  subst hF
  exact VecOk.ofDwords (vlanes w) hk fun k hk' => by
    rw [setWidth32_mul, ← ha.dw32 (by omega), ← hb.dw32 (by omega)]
    exact lane_packedBinOp .W32 _ a b h k (lt_dwords hk')

theorem eval_maxuDword (x y : Sym) :
    ((maxuDword x y).eval env).setWidth 32 =
      if ((x.eval env).setWidth 32).ult ((y.eval env).setWidth 32) then (y.eval env).setWidth 32
      else (x.eval env).setWidth 32 := by
  unfold maxuDword
  rw [eval_mkIte, eval_mkCmp]
  simp only [CmpOp.apply, low]
  by_cases hc : ((x.eval env).setWidth Width.W32.bits).ult ((y.eval env).setWidth Width.W32.bits)
  · simp [hc]
  · simp [hc]

/-- `VPMAXUD`'s lanes. -/
theorem vecOk_maxu32 {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : some (zip32 (vlanes w) maxuDword la lb) = some r) (ha : VecOk env la a)
    (hb : VecOk env lb b) (h : Width.W32.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp Width.W32.toLaneWidth
      (fun x y => if x.ult y then y else x) a b h) := by
  cases hF
  exact VecOk.ofDwords (vlanes w) (bits_eq_lanes w) fun k hk' => by
    rw [eval_maxuDword, ← ha.dw32 (by have := bits_eq_lanes w; omega),
      ← hb.dw32 (by have := bits_eq_lanes w; omega)]
    exact lane_packedBinOp .W32 _ a b h k (lt_dwords hk')

/-- `VPADD`'s and `PADD`'s lanes, of qwords or dwords. -/
theorem vecOk_addLanes {w : AvxWidth} {n : Width} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : addLanes n (vlanes w) la lb = some r) (ha : VecOk env la a) (hb : VecOk env lb b)
    (h : n.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp n.toLaneWidth (· + ·) a b h) := by
  have hk := bits_eq_lanes w
  cases n <;> simp only [addLanes, Option.some.injEq, reduceCtorEq] at hF <;> subst hF
  · exact VecOk.ofDwords (vlanes w) hk fun k hk' => by
      rw [setWidth32_add, ← ha.dw32 (by omega), ← hb.dw32 (by omega)]
      exact lane_packedBinOp .W32 _ a b h k (lt_dwords hk')
  · exact VecOk.zipL (vlanes w) hk _ (· + ·) eval_add64
      (fun j hj => lane_packedBinOp .W64 _ a b h j (lt_lanes hj)) ha hb

theorem eval_srlvLane (x c : Sym) : (srlvLane x c).eval env =
    if (c.eval env).toNat < 64 then x.eval env >>> (c.eval env).toNat else 0 := by
  unfold srlvLane
  rw [eval_mkIte, eval_mkCmp, eval_mkBin]
  have h63 : ∀ n : Nat, n &&& 63 = n % 64 := fun n => Nat.and_two_pow_sub_one_eq_mod n 6
  have hc : (c.eval env).toNat < 64 → shiftCount .W64 (c.eval env) = (c.eval env).toNat := by
    intro h
    simp only [shiftCount, toNat_low, Width.bits, shiftMask, h63]
    omega
  simp only [CmpOp.apply, BinOp.apply, Sym.eval, low_W64, ext_W64, BitVec.ult, decide_eq_true_eq]
  by_cases h : (c.eval env).toNat < 64
  · simp [h, hc h]
  · simp [h]

/-- `VPSRLVQ`'s lanes. -/
theorem vecOk_srlv {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : some (zipL (vlanes w) srlvLane la lb) = some r) (ha : VecOk env la a)
    (hb : VecOk env lb b) (h : Width.W64.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp Width.W64.toLaneWidth
      (fun x c => if c.toNat < Width.W64.bits then x >>> c.toNat else 0) a b h) := by
  cases hF
  exact VecOk.zipL (vlanes w) (bits_eq_lanes w) _
    (fun x c => if c.toNat < 64 then x >>> c.toNat else 0) eval_srlvLane
    (fun j hj => lane_packedBinOp .W64 _ a b h j (lt_lanes hj)) ha hb

theorem eval_muludqLane (x y : Sym) : (muludqLane x y).eval env =
    ((x.eval env).setWidth 32).setWidth 64 * ((y.eval env).setWidth 32).setWidth 64 := by
  unfold muludqLane
  simp only [eval_mkBin, BinOp.apply, Sym.eval, low_W64, ext_W64]
  have : ∀ z : BitVec 64, z &&& BitVec.ofNat 64 0xffffffff = (z.setWidth 32).setWidth 64 := by
    intro z
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Nat.reducePow]
    rw [Nat.mod_eq_of_lt (a := 0xffffffff) (by omega), show (0xffffffff : Nat) = 2 ^ 32 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [this, this]

/-- `VPMULUDQ`'s lanes. -/
theorem vecOk_muludq {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : some (zipL (vlanes w) muludqLane la lb) = some r) (ha : VecOk env la a)
    (hb : VecOk env lb b) (h : Width.W64.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp Width.W64.toLaneWidth
      (fun x y => (x.setWidth 32).setWidth _ * (y.setWidth 32).setWidth _) a b h) := by
  cases hF
  exact VecOk.zipL (vlanes w) (bits_eq_lanes w) _
    (fun x y => (x.setWidth 32).setWidth _ * (y.setWidth 32).setWidth _) eval_muludqLane
    (fun j hj => lane_packedBinOp .W64 _ a b h j (lt_lanes hj)) ha hb

theorem eval_sllvLane (x c : Sym) : (sllvLane x c).eval env =
    if (c.eval env).toNat < 64 then x.eval env <<< (c.eval env).toNat else 0 := by
  unfold sllvLane
  rw [eval_mkIte, eval_mkCmp, eval_mkBin]
  have h63 : ∀ n : Nat, n &&& 63 = n % 64 := fun n => Nat.and_two_pow_sub_one_eq_mod n 6
  have hc : (c.eval env).toNat < 64 → shiftCount .W64 (c.eval env) = (c.eval env).toNat := by
    intro h
    simp only [shiftCount, toNat_low, Width.bits, shiftMask, h63]
    omega
  simp only [CmpOp.apply, BinOp.apply, Sym.eval, low_W64, ext_W64, BitVec.ult, decide_eq_true_eq]
  by_cases h : (c.eval env).toNat < 64
  · simp [h, hc h]
  · simp [h]

/-- `VPSLLVQ`'s lanes. -/
theorem vecOk_sllv {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : some (zipL (vlanes w) sllvLane la lb) = some r) (ha : VecOk env la a)
    (hb : VecOk env lb b) (h : Width.W64.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp Width.W64.toLaneWidth
      (fun x c => if c.toNat < Width.W64.bits then x <<< c.toNat else 0) a b h) := by
  cases hF
  exact VecOk.zipL (vlanes w) (bits_eq_lanes w) _
    (fun x c => if c.toNat < 64 then x <<< c.toNat else 0) eval_sllvLane
    (fun j hj => lane_packedBinOp .W64 _ a b h j (lt_lanes hj)) ha hb

/-- The lanes of a map of each dword (`BitVec.mapLanes .W32`). -/
theorem vecOk_map32 {w : AvxWidth} (g : BitVec 32 → BitVec 32) (f : Sym → Sym)
    (hf : ∀ u, ((f u).eval env).setWidth 32 = g ((u.eval env).setWidth 32)) {la : List Sym}
    {a : BitVec w.bits} (ha : VecOk env la a) (h : LaneWidth.W32.bits < w.bits) :
    VecOk env (map32 (vlanes w) f la) (a.mapLanes .W32 g h) :=
  VecOk.ofDwords (vlanes w) (bits_eq_lanes w) fun k hk => by
    rw [dw32_eq_lane, lane_mapLanes .W32 g a h k (lt_dwords hk), hf, ← ha.dw32 (by
      have := bits_eq_lanes w; omega)]
    rfl

/-- The lanes of a map of each qword (`BitVec.mapLanes .W64`). -/
theorem vecOk_map64 {w : AvxWidth} (g : BitVec 64 → BitVec 64) (f : Sym → Sym)
    (hf : ∀ u, (f u).eval env = g (u.eval env)) {la : List Sym} {a : BitVec w.bits}
    (ha : VecOk env la a) (h : LaneWidth.W64.bits < w.bits) :
    VecOk env (mapL (vlanes w) f la) (a.mapLanes .W64 g h) :=
  VecOk.mapL (vlanes w) (bits_eq_lanes w) f g hf
    (fun j hj => lane_mapLanes .W64 g a h j (lt_lanes hj)) ha

/-- `VPROR`'s lanes, of qwords or dwords. -/
theorem vecOk_rorLanes {w : AvxWidth} {n : Width} {c : BitVec 8} {la r : List Sym}
    {a : BitVec w.bits} (hF : rorLanes n (vlanes w) c la = some r) (ha : VecOk env la a)
    (h : n.toLaneWidth.bits < w.bits) :
    VecOk env r (a.mapLanes n.toLaneWidth (·.rotateRight (c.toNat % n.bits)) h) := by
  cases n <;> simp only [rorLanes, Option.some.injEq, reduceCtorEq] at hF <;> subst hF
  · refine vecOk_map32 _ _ (fun u => ?_) ha h
    rw [eval_mkBin]
    simp only [BinOp.apply, ext, low]
    rw [show (Sym.lit (c.toNat % 32)).eval env = BitVec.ofNat 64 (c.toNat % 32) from rfl,
      shiftCount_lit .W32 _ (Nat.mod_lt _ (by decide))]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth, show j < 64 by omega, hj, decide_true, Bool.true_and]
  · refine vecOk_map64 _ _ (fun u => ?_) ha h
    simp only [eval_mkBin, BinOp.apply, low_W64, ext_W64]
    rw [show (Sym.lit (c.toNat % 64)).eval env = BitVec.ofNat 64 (c.toNat % 64) from rfl,
      shiftCount_lit .W64 _ (Nat.mod_lt _ (by decide))]

omit [Kraken.Labels] in
theorem ext32_setWidth (v : BitVec 32) : (ext .W32 v).setWidth 32 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [ext, hi]

/-- A lane shift by `c`, `0` from a count of the lane width (`VPSLL`, `VPSRL`, `PSLL`, `PSRL`). -/
@[expose] def shiftFn (left : Bool) (n : Width) (c : Nat) (x : BitVec n.toLaneWidth.bits) :
    BitVec n.toLaneWidth.bits :=
  if c < n.bits then cond left (x <<< c) (x >>> c) else 0

omit [Kraken.Labels] in
omit [Kraken.Labels] in
/-- The bits of the mask of 16-bit words that a shift right by `c` keeps (`wordMaskR`). -/
theorem wordMaskR_bit : ∀ c, c < 16 → ∀ i, i < 64 →
    (BitVec.ofNat 64 (wordMaskR c)).getLsbD i = decide (i % 16 + c < 16) := by
  decide +kernel

omit [Kraken.Labels] in
/-- The bits of the mask of 16-bit words that a shift left by `c` keeps (`wordMask`). -/
theorem wordMask_bit : ∀ c, c < 16 → ∀ i, i < 64 →
    (BitVec.ofNat 64 (wordMask c)).getLsbD i = decide (c ≤ i % 16) := by
  decide +kernel

omit [Kraken.Labels] in
/-- Bit `k` of a vector is bit `k mod 16` of its word `k / 16`. -/
theorem getLsbD_eq_lane16 {n : Nat} (x : BitVec n) (k : Nat) :
    x.getLsbD k = (decide (k < n) && (x.lane 16 (k / 16)).getLsbD (k % 16)) := by
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', Nat.mod_lt _ (show 16 > 0 by decide),
    decide_true, Bool.true_and]
  by_cases hk : k < n
  · simp [hk, Nat.div_add_mod]
  · simp [hk, BitVec.getLsbD_of_ge x k (by omega)]

/-- `VPSLLW`'s and `VPSRLW`'s lanes: a shift of each lane by `c`, the bits that cross a word cleared by `wordMask` or `wordMaskR`. -/
theorem vecOk_shiftLanes16 {w : AvxWidth} {left : Bool} {c : Nat} {la r : List Sym}
    {a : BitVec w.bits} (hF : shiftLanes left .W16 (vlanes w) c la = some r) (ha : VecOk env la a)
    (h : Width.W16.toLaneWidth.bits < w.bits) :
    VecOk env r (a.mapLanes Width.W16.toLaneWidth (shiftFn left .W16 c) h) := by
  have hk := bits_eq_lanes w
  simp only [shiftLanes, Option.some.injEq] at hF
  subst hF
  cases left
  · by_cases hc : c < 16
    · simp only [hc, ↓reduceIte]
      unfold mapL
      refine VecOk.mkLanes (vlanes w) hk fun j hj => ?_
      simp only [eval_mkBin, BinOp.apply, low_W64, ext_W64, Sym.eval, Bool.false_eq_true, ↓reduceIte]
      rw [shiftCount_lit .W64 c (by simp only [Width.bits]; omega), ← ha j (by omega)]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hl : (a.mapLanes Width.W16.toLaneWidth (shiftFn false .W16 c) h).lane 16
          ((64 * j + i) / 16) = shiftFn false .W16 c (a.lane 16 ((64 * j + i) / 16)) :=
        lane_mapLanes (laneW := .W16) _ a h _ (by simp only [LaneWidth.bits]; omega)
      rw [getLsbD_lane64, getLsbD_eq_lane16 _ (64 * j + i), hl]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        wordMaskR_bit c hc i hi, shiftFn, Width.bits, hc, ↓reduceIte, Bool.cond_false, BitVec.lane,
        BitVec.getLsbD_extractLsb']
      have hlt : 64 * j + i < w.bits := by omega
      simp only [AvxWidth.bits] at hlt
      have hr : (i % 16 + c < 16) → i + c < 64 := by omega
      have eu : ∀ x : BitVec 64, x.ushiftRight c = x >>> c := fun _ => rfl
      simp only [eu, BitVec.getLsbD_ushiftRight, getLsbD_lane64]
      by_cases hm : i % 16 + c < 16
      · have e1 : 16 * ((64 * j + i) / 16) + (c + (64 * j + i) % 16) = 64 * j + (c + i) := by omega
        simp [hm, e1, hlt, show c + i < 64 by omega, show c + (64 * j + i) % 16 < 16 by omega,
          show i < 64 by omega]
      · simp [hm, show ¬ c + (64 * j + i) % 16 < 16 by omega]
    · simp only [hc, ↓reduceIte]
      refine VecOk.mkLanes (vlanes w) hk fun j hj => ?_
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hl : (a.mapLanes Width.W16.toLaneWidth (shiftFn false .W16 c) h).lane 16
          ((64 * j + i) / 16) = shiftFn false .W16 c (a.lane 16 ((64 * j + i) / 16)) :=
        lane_mapLanes (laneW := .W16) _ a h _ (by simp only [LaneWidth.bits]; omega)
      rw [getLsbD_lane64, getLsbD_eq_lane16 _ (64 * j + i), hl]
      simp [shiftFn, Width.bits, hc, eval_lit_zero]
  · 
    by_cases hc : c < 16
    · simp only [hc, ↓reduceIte]
      unfold mapL
      refine VecOk.mkLanes (vlanes w) hk fun j hj => ?_
      simp only [eval_mkBin, BinOp.apply, low_W64, ext_W64, Sym.eval]
      rw [shiftCount_lit .W64 c (by simp only [Width.bits]; omega), ← ha j (by omega)]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hl : (a.mapLanes Width.W16.toLaneWidth (shiftFn true .W16 c) h).lane 16
          ((64 * j + i) / 16) = shiftFn true .W16 c (a.lane 16 ((64 * j + i) / 16)) :=
        lane_mapLanes (laneW := .W16) _ a h _ (by simp only [LaneWidth.bits]; omega)
      rw [getLsbD_lane64, getLsbD_eq_lane16 _ (64 * j + i), hl]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, getLsbD_lane64,
        wordMask_bit c hc i hi, shiftFn, Width.bits, hc, ↓reduceIte, Bool.cond_true, BitVec.lane,
        BitVec.getLsbD_extractLsb']
      have hlt : 64 * j + i < w.bits := by omega
      simp only [AvxWidth.bits] at hlt
      by_cases hcr : c ≤ i % 16
      · have e1 : 16 * ((64 * j + i) / 16) + (i % 16 - c) = 64 * j + (i - c) := by omega
        simp [hcr, e1, hlt, show (64 * j + i) % 16 = i % 16 by omega, show i % 16 < 16 by omega,
          show i % 16 - c < 16 by omega, show i - c < 64 by omega,
          show ¬ i % 16 < c by omega, show ¬ i < c by omega]
      · simp [hcr, show (64 * j + i) % 16 = i % 16 by omega, show i % 16 < c by omega]
    · simp only [hc, ↓reduceIte]
      refine VecOk.mkLanes (vlanes w) hk fun j hj => ?_
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hl : (a.mapLanes Width.W16.toLaneWidth (shiftFn true .W16 c) h).lane 16
          ((64 * j + i) / 16) = shiftFn true .W16 c (a.lane 16 ((64 * j + i) / 16)) :=
        lane_mapLanes (laneW := .W16) _ a h _ (by simp only [LaneWidth.bits]; omega)
      rw [getLsbD_lane64, getLsbD_eq_lane16 _ (64 * j + i), hl]
      simp [shiftFn, Width.bits, hc, eval_lit_zero]

/-- The shifts' lanes, of qwords or dwords. -/
theorem vecOk_shiftLanes {w : AvxWidth} {left : Bool} {n : Width} {c : Nat} {la r : List Sym}
    {a : BitVec w.bits} (hF : shiftLanes left n (vlanes w) c la = some r) (ha : VecOk env la a)
    (h : n.toLaneWidth.bits < w.bits) :
    VecOk env r (a.mapLanes n.toLaneWidth (shiftFn left n c) h) := by
  by_cases h16 : n = .W16
  · subst h16
    exact vecOk_shiftLanes16 hF ha h
  have hk := bits_eq_lanes w
  cases n <;>
    first
    | exact absurd rfl h16
    | (simp only [shiftLanes, Option.some.injEq, reduceCtorEq] at hF <;> subst hF)
  · split
    · rename_i hc
      refine vecOk_map32 _ _ (fun u => ?_) ha h
      have hs : shiftCount .W32 ((Sym.lit c).eval env) = c := shiftCount_lit .W32 c hc
      have hc' : c < Width.W32.bits := hc
      rw [eval_mkBin]
      cases left
      · simp only [Bool.false_eq_true, ↓reduceIte]
        show (ext .W32 ((low .W32 (u.eval env)).ushiftRight
          (shiftCount .W32 ((Sym.lit c).eval env)))).setWidth 32 = _
        rw [hs, ext32_setWidth, shiftFn, ite_pos hc']
        rfl
      · simp only [↓reduceIte]
        show (ext .W32 (low .W32 (u.eval env) <<< shiftCount .W32 ((Sym.lit c).eval env))).setWidth
          32 = _
        rw [hs, ext32_setWidth, shiftFn, ite_pos hc']
        rfl
    · rename_i hc
      refine VecOk.mkLanes (vlanes w) hk fun j hj => ?_
      rw [eval_lit_zero, lane64_eq_dw32, dw32_eq_lane, dw32_eq_lane,
        lane_mapLanes .W32 _ a h _ (lt_dwords (by omega)),
        lane_mapLanes .W32 _ a h _ (lt_dwords (by omega))]
      simp only [shiftFn, Width.bits, hc, ↓reduceIte]
      rfl
  · refine vecOk_map64 _ _ (fun u => ?_) ha h
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eval_shrLane]
      rfl
    · simp only [↓reduceIte]
      rw [eval_shlLane]
      rfl

/-- `PSHUFD`'s and `VPSHUFD`'s lanes. -/
theorem vecOk_shuffleDwords {w : AvxWidth} (imm : BitVec 8) {la : List Sym} {a : BitVec w.bits}
    (ha : VecOk env la a) :
    VecOk env (ofDwords (vlanes w) fun i =>
      dword la (4 * (i / 4) + (imm.toNat >>> (2 * (i % 4))) % 4)) (a.shuffleDwords imm) := by
  have hk := bits_eq_lanes w
  have hn : vlanes w % 2 = 0 := by cases w <;> rfl
  refine VecOk.ofDwords (vlanes w) hk fun k hk' => ?_
  unfold BitVec.shuffleDwords
  rw [dw32_ofLanes _ _ _ (lt_dwords hk')]
  exact ha.dw32 (by
    have := Nat.mod_lt (imm.toNat >>> (2 * (k % 4))) (show 0 < 4 by decide)
    omega)

/-- `VSHUFPS`'s lanes. -/
theorem vecOk_shufps {w : AvxWidth} (imm : BitVec 8) {la lb : List Sym} {a b : BitVec w.bits}
    (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (shufpsLanes (vlanes w) imm la lb) (BitVec.shufflePairs .W32 a b imm) := by
  have hk := bits_eq_lanes w
  have hn : vlanes w % 2 = 0 := by cases w <;> rfl
  refine VecOk.ofDwords (vlanes w) hk fun k hk' => ?_
  unfold BitVec.shufflePairs
  rw [dw32_ofLanes _ _ _ (lt_dwords hk')]
  dsimp only
  have hsel : (imm.toNat >>> (2 * k % 8)) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hmod : k % 4 < 4 := Nat.mod_lt _ (by decide)
  by_cases h : k % 4 < 2
  · simp only [LaneWidth.bits, Nat.reduceDiv, h, ↓reduceIte]
    exact ha.dw32 (by omega)
  · simp only [LaneWidth.bits, Nat.reduceDiv, h, ↓reduceIte]
    exact hb.dw32 (by omega)

/-- `VPBLENDD`'s lanes. -/
theorem vecOk_blendLanes {w : AvxWidth} {n : Width} {imm : BitVec 8} {la lb r : List Sym}
    {a b : BitVec w.bits} (hF : blendLanes n (vlanes w) imm la lb = some r) (ha : VecOk env la a)
    (hb : VecOk env lb b) (h : n.toLaneWidth.bits ≤ w.bits) :
    VecOk env r (BitVec.blend n.toLaneWidth a b imm h) := by
  have hk := bits_eq_lanes w
  cases n <;> simp only [blendLanes, Option.some.injEq, reduceCtorEq] at hF
  subst hF
  refine VecOk.ofDwords (vlanes w) hk fun k hk' => ?_
  unfold BitVec.blend
  rw [dw32_ofLanes _ _ _ (lt_dwords hk')]
  dsimp only
  split
  · exact hb.dw32 (by omega)
  · exact ha.dw32 (by omega)

omit [Kraken.Labels] in
/-- Qword `t` of block `i` of 128 bits is qword `2 i + t`. -/
theorem lane_lane_128 {k : Nat} (v : BitVec k) (i t : Nat) (ht : t < 2) :
    (v.lane 128 i).lane 64 t = v.lane 64 (2 * i + t) :=
  lane_lane v 64 2 i t ht

omit [Kraken.Labels] in
theorem lane64_lane128 {k : Nat} (v : BitVec k) (j : Nat) :
    lane64 v j = (v.lane 128 (j / 2)).lane 64 (j % 2) := by
  rw [lane_lane_128 v (j / 2) (j % 2) (Nat.mod_lt _ (by decide)), lane64_eq_lane]
  congr 1
  omega

omit [Kraken.Labels] in
theorem toBitVec64x2_eq (v : BitVec 128) : v.toBitVec64x2 = (v.lane 64 0, v.lane 64 1) := rfl

omit [Kraken.Labels] in
theorem clmul_lo (x y : BitVec 64) :
    (BitVec.clmul x y).lane 64 0 = (BinOp.apply .clmul .W64 x y) := by
  simp only [BinOp.apply, ext]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.lane, hi]

omit [Kraken.Labels] in
theorem clmul_hi (x y : BitVec 64) :
    (BitVec.clmul x y).lane 64 1 = (BinOp.apply .clmulhi .W64 x y) := by
  simp only [BinOp.apply, ext]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.lane, hi, Nat.add_comm]

/-- **`PCLMULQDQ`'s and `VPCLMULQDQ`'s lanes**: in each 128-bit block, the low and high halves of
the carry-less product of the qwords the immediate picks. -/
theorem vecOk_clmulQwords {w : AvxWidth} (imm : BitVec 8) {la lb : List Sym} {a b : BitVec w.bits}
    (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (mkLanes (vlanes w) (clmulLane la lb imm)) (a.clmulQwords b imm) := by
  have hk := bits_eq_lanes w
  have hn : vlanes w % 2 = 0 := by cases w <;> rfl
  refine VecOk.mkLanes (vlanes w) hk fun j hj => ?_
  rw [lane64_lane128, BitVec.clmulQwords, lane_ofLanes w .W128 _ _ (j / 2) (by
    simp only [LaneWidth.bits]; omega)]
  simp only [toBitVec64x2_eq]
  have hp : ∀ (v : BitVec w.bits) (lv : List Sym), VecOk env lv v → ∀ bit : Bool,
      (if bit = true then (v.lane 128 (j / 2)).lane 64 1 else (v.lane 128 (j / 2)).lane 64 0) =
        (vlaneAt lv (2 * (j / 2) + if bit then 1 else 0)).eval env := by
    intro v lv hv bit
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [lane_lane_128 v _ _ (by decide), ← lane64_eq_lane] <;> exact hv _ (by omega)
  rw [hp a la ha, hp b lb hb, clmulLane]
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · simp only [h0, ↓reduceIte]
    rw [clmul_lo]
    rfl
  · simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [clmul_hi]
    rfl

omit [Kraken.Labels] in
/-- Byte `p` of an unpack of words is the byte `unpackWByte` picks. -/
theorem lane8_unpackW16 {w : AvxWidth} (high : Bool) (a b : BitVec w.bits)
    (h : Width.W16.toLaneWidth.bits ≤ w.bits) {p : Nat} (hp : 8 * p + 8 ≤ w.bits) :
    (BitVec.unpack Width.W16.toLaneWidth high a b h).lane 8 p =
      (if (p / 2) % 2 = 0 then a else b).lane 8
        (16 * (p / 16) + (if high then 8 else 0) + 2 * (p % 16 / 4) + p % 2) := by
  have hw128 : w.bits % 128 = 0 := by cases w <;> rfl
  have key : (BitVec.unpack Width.W16.toLaneWidth high a b h).lane 16 (p / 2) =
      (if (p / 2) % 2 = 0 then a else b).lane 16
        (8 * (p / 2 / 8) + (if high then 4 else 0) + (p / 2) % 8 / 2) := by
    rw [BitVec.unpack, lane_ofLanes w .W16 _ h (p / 2) (by simp only [LaneWidth.bits]; omega)]
    simp only [LaneWidth.bits, beq_iff_eq, Nat.reduceDiv, Nat.reduceMul]
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hb := getLsbD_eq_lane16 (BitVec.unpack Width.W16.toLaneWidth high a b h) (8 * p + t)
  rw [decide_eq_true (by omega : 8 * p + t < w.bits), Bool.true_and,
    show (8 * p + t) / 16 = p / 2 by omega, key] at hb
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', ht, decide_true, Bool.true_and] at hb ⊢
  rw [hb]
  have hb16 : (8 * p + t) % 16 < 16 := Nat.mod_lt _ (by decide)
  simp only [hb16, decide_true, Bool.true_and]
  split
  · cases high <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
      congr 1 <;> omega
  · cases high <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
      congr 1 <;> omega

/-- `VPUNPCKLWD`'s and `VPUNPCKHWD`'s lanes. -/
theorem vecOk_unpackW16 {w : AvxWidth} {high : Bool} {la lb r : List Sym}
    {a b : BitVec w.bits} (hF : unpackLanes high .W16 (vlanes w) la lb = some r)
    (ha : VecOk env la a) (hb : VecOk env lb b) (h : Width.W16.toLaneWidth.bits ≤ w.bits) :
    VecOk env r (BitVec.unpack Width.W16.toLaneWidth high a b h) := by
  simp only [unpackLanes, Option.some.injEq] at hF
  subst hF
  refine vecOk_assemble fun p hp => ?_
  rw [lane8_unpackW16 high a b h hp, unpackWByte]
  have hw128 : w.bits % 128 = 0 := by cases w <;> rfl
  have hs : 8 * (16 * (p / 16) + (if high then 8 else 0) + 2 * (p % 16 / 4) + p % 2) + 8 ≤ w.bits := by
    cases high <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  split
  · exact eval_laneByte ha hs
  · exact eval_laneByte hb hs

/-- `VPUNPCKLBW`'s and `VPUNPCKHBW`'s lanes. -/
theorem vecOk_unpackW8 {w : AvxWidth} {high : Bool} {la lb r : List Sym}
    {a b : BitVec w.bits} (hF : unpackLanes high .W8 (vlanes w) la lb = some r)
    (ha : VecOk env la a) (hb : VecOk env lb b) (h : Width.W8.toLaneWidth.bits ≤ w.bits) :
    VecOk env r (BitVec.unpack Width.W8.toLaneWidth high a b h) := by
  simp only [unpackLanes, Option.some.injEq] at hF
  subst hF
  have hw128 : w.bits % 128 = 0 := by cases w <;> rfl
  refine vecOk_assemble fun p hp => ?_
  rw [BitVec.unpack, lane_ofLanes w .W8 _ h p (by simp only [LaneWidth.bits]; omega), unpackBByte]
  simp only [LaneWidth.bits, beq_iff_eq, Nat.reduceDiv, Nat.reduceMul]
  have hs : 8 * (16 * (p / 16) + (if high then 8 else 0) + p % 16 / 2) + 8 ≤ w.bits := by
    cases high <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  by_cases h2 : p % 2 = 0
  · simp only [h2, ↓reduceIte]
    rw [eval_laneByte ha hs]
  · simp only [h2, ↓reduceIte]
    rw [eval_laneByte hb hs]

/-- `VPUNPCKLDQ`'s and `VPUNPCKHDQ`'s lanes. -/
theorem vecOk_unpackW32 {w : AvxWidth} {high : Bool} {la lb r : List Sym}
    {a b : BitVec w.bits} (hF : unpackLanes high .W32 (vlanes w) la lb = some r)
    (ha : VecOk env la a) (hb : VecOk env lb b) (h : Width.W32.toLaneWidth.bits ≤ w.bits) :
    VecOk env r (BitVec.unpack Width.W32.toLaneWidth high a b h) := by
  simp only [unpackLanes, Option.some.injEq] at hF
  subst hF
  have hw128 : w.bits % 128 = 0 := by cases w <;> rfl
  have hk := bits_eq_lanes w
  refine VecOk.ofDwords (vlanes w) hk fun i hi => ?_
  rw [dw32_eq_lane, BitVec.unpack, lane_ofLanes w .W32 _ h i (by simp only [LaneWidth.bits]; omega),
    unpackDWord]
  simp only [LaneWidth.bits, beq_iff_eq, Nat.reduceDiv, Nat.reduceMul]
  have hs : 32 * (4 * (i / 4) + (if high then 2 else 0) + i % 4 / 2) + 32 ≤ w.bits := by
    cases high <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  by_cases h2 : i % 2 = 0
  · simp only [h2, ↓reduceIte]
    rw [← ha.dw32 hs] 
    cases high <;> rfl
  · simp only [h2, ↓reduceIte]
    rw [← hb.dw32 hs]
    cases high <;> rfl

/-- `VPUNPCKLQDQ`'s and `VPUNPCKHQDQ`'s lanes. -/
theorem vecOk_unpackLanes {w : AvxWidth} {high : Bool} {n : Width} {la lb r : List Sym}
    {a b : BitVec w.bits} (hF : unpackLanes high n (vlanes w) la lb = some r)
    (ha : VecOk env la a) (hb : VecOk env lb b) (h : n.toLaneWidth.bits ≤ w.bits) :
    VecOk env r (BitVec.unpack n.toLaneWidth high a b h) := by
  have hk := bits_eq_lanes w
  have hn : vlanes w % 2 = 0 := by cases w <;> rfl
  by_cases h16 : n = .W16
  · subst h16
    exact vecOk_unpackW16 hF ha hb h
  by_cases h8 : n = .W8
  · subst h8
    exact vecOk_unpackW8 hF ha hb h
  by_cases h32 : n = .W32
  · subst h32
    exact vecOk_unpackW32 hF ha hb h
  cases n <;> first | exact absurd rfl h16 | exact absurd rfl h8 | exact absurd rfl h32 | skip
  all_goals simp only [unpackLanes, Option.some.injEq] at hF
  subst hF
  refine VecOk.mkLanes (vlanes w) hk fun i hi => ?_
  rw [lane64_eq_lane, BitVec.unpack, lane_ofLanes w .W64 _ _ i (lt_lanes hi)]
  simp only [LaneWidth.bits, beq_iff_eq, show 64 / 64 = 1 from rfl, Nat.mul_one,
    show i % 2 / 2 = 0 by omega, Nat.add_zero, unpackLane]
  have hb' : 64 * (2 * (i / 2) + if high = true then 1 else 0) < w.bits := by
    split <;> omega
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · simp only [h0, ↓reduceIte]
    rw [← lane64_eq_lane]
    exact ha _ hb'
  · simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [← lane64_eq_lane]
    exact hb _ hb'

/-- `VPERMQ`'s lanes. -/
theorem vecOk_permuteQwords {w : AvxWidth} (imm : BitVec 8) {la : List Sym} {a : BitVec w.bits}
    (ha : VecOk env la a) :
    VecOk env (mkLanes (vlanes w) (permqLane (vlanes w) la imm)) (a.permuteQwords imm) := by
  refine VecOk.mkLanes (vlanes w) (bits_eq_lanes w) fun i hi => ?_
  rw [lane64_eq_lane, BitVec.permuteQwords, lane_ofLanes w .W64 _ _ i (lt_lanes hi), permqLane]
  exact ha.lane_fit _

/-- `VPBROADCASTQ`'s lanes. -/
theorem vecOk_bcast {w : AvxWidth} (u : Sym) (y : BitVec 64) (hy : u.eval env = y)
    (h : Width.W64.toLaneWidth.bits ≤ w.bits) :
    VecOk env (mkLanes (vlanes w) fun _ => u)
      (BitVec.ofLanes w Width.W64.toLaneWidth (fun _ => y.cast (by rfl)) h) :=
  VecOk.mkLanes (vlanes w) (bits_eq_lanes w) fun j hj => by
    rw [lane64_eq_lane, lane_ofLanes w .W64 _ _ j (lt_lanes hj), hy]
    rfl

/-- `VINSERTI128`'s lanes. -/
theorem vecOk_insert128 {w : AvxWidth} (imm : BitVec 8) {la lb : List Sym} {a : BitVec w.bits}
    {b : BitVec 128} (ha : VecOk env la a) (hb : VecOk env lb b)
    (h : LaneWidth.W128.bits ≤ w.bits) :
    VecOk env (mkLanes (vlanes w) (insLane la lb imm))
      (BitVec.ofLanes w .W128 (fun ⟨i, _⟩ => if (i == imm.toNat % 2) = true then b
        else a.lane 128 i) h) := by
  have hk := bits_eq_lanes w
  have hn : vlanes w % 2 = 0 := by cases w <;> rfl
  refine VecOk.mkLanes (vlanes w) hk fun j hj => ?_
  rw [lane64_lane128, lane_ofLanes w .W128 _ _ (j / 2) (by simp only [LaneWidth.bits]; omega),
    insLane]
  dsimp only
  by_cases hh : j / 2 = imm.toNat % 2
  · simp only [beq_iff_eq, hh, ↓reduceIte]
    rw [← lane64_eq_lane]
    exact hb _ (by have := Nat.mod_lt j (show 0 < 2 by decide); omega)
  · simp only [beq_iff_eq, hh, ↓reduceIte]
    rw [lane_lane_128 a _ _ (Nat.mod_lt _ (by decide)), show 2 * (j / 2) + j % 2 = j by omega,
      ← lane64_eq_lane]
    exact ha _ (by omega)

/-- `VEXTRACTI128`'s lanes. -/
theorem vecOk_extract128 {w : AvxWidth} (half : Nat) {la : List Sym} {a : BitVec w.bits}
    (ha : VecOk env la a) :
    VecOk env (mkLanes 2 fun i => vlaneAt (mkLanes (vlanes w) (vlaneAt la)) (2 * half + i))
      (a.lane 128 half) := by
  refine VecOk.mkLanes 2 rfl fun j hj => ?_
  rw [lane64_eq_lane, lane_lane_128 a half j hj, ← lane64_eq_lane]
  exact ha.lane_fit _

/-! ## Shapes with an immediate -/

/-- `vex2_ok` for lanes that depend on an immediate. -/
theorem vex2i_ok {w : AvxWidth} (f : BitVec 8 → w.type → w.type → w.type)
    {F : BitVec 8 → List Sym → List Sym → Option (List Sym)}
    (hF : ∀ k (la lb r : List Sym) (a b : w.type), F k la lb = some r → VecOk env la a →
      VecOk env lb b → VecOk env r (f k a b))
    {imm : ConstExpr} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w} {S S' : SState} {x : Exit}
    {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.vex2 (fun a b => withImm imm fun k => F k a b) dst src1 src2 S = some (S', x))
    (p : Std.Rco Int64) :
    (src2.interp m p (fun b s => src1.interp s p (fun a s =>
      s.setAvx dst (f ((imm.interp! p).toBitVec.take 8) a b) p
        (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.vex2, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨lb, hb, la, ha, r, hr, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, hr⟩ := withImm_spec hr
  exact hm.readV hwf hb p fun b hb' => hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (hF _ la lb r a b hr ha' hb') p fun _ hm' => done_fall hm'

/-- `vex1_ok` for lanes that depend on an immediate. -/
theorem vex1i_ok {w : AvxWidth} (f : BitVec 8 → w.type → w.type)
    {F : BitVec 8 → List Sym → Option (List Sym)}
    (hF : ∀ k (la r : List Sym) (a : w.type), F k la = some r → VecOk env la a →
      VecOk env r (f k a))
    {imm : ConstExpr} {dst : AvxDst w} {src : AvxRegOrMem w} {S S' : SState} {x : Exit}
    {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.vex1 (fun a => withImm imm fun k => F k a) dst src S = some (S', x))
    (p : Std.Rco Int64) :
    (src.interp m p (fun a s => s.setAvx dst (f ((imm.interp! p).toBitVec.take 8) a) p
      (fun m' => .done ⟨m', p.upper⟩))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.vex1, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨la, ha, r, hr, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, hr⟩ := withImm_spec hr
  exact hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (hF _ la r a hr ha') p fun _ hm' => done_fall hm'

/-- `leg2_ok` for lanes that depend on an immediate. -/
theorem leg2i_ok {w : AvxWidth} (f : BitVec 8 → w.type → w.type → w.type)
    {F : BitVec 8 → List Sym → List Sym → Option (List Sym)}
    (hF : ∀ k (lb la r : List Sym) (b a : w.type), F k lb la = some r → VecOk env lb b →
      VecOk env la a → VecOk env r (f k b a))
    {imm : ConstExpr} {dst : AvxDst w} {src : AvxRegOrMem w} {S S' : SState} {x : Exit}
    {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.leg2 (fun b a => withImm imm fun k => F k b a) dst src S = some (S', x))
    (p : Std.Rco Int64) :
    (src.interp m p (checkAlign := true) (fun a s => dst.interp s p (fun b s =>
      s.setAvxLegacy dst (f ((imm.interp! p).toBitVec.take 8) b a) p
        (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.leg2, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨la, ha, lb, hb, r, hr, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, hr⟩ := withImm_spec hr
  exact hm.readV hwf ha p fun a ha' => hm.readV hwf hb p fun b hb' =>
    hm.writeLegacy hwf hS (hF _ lb la r b a hr hb' ha') p fun _ hm' => done_fall hm'

/-- `leg1_ok` for lanes that depend on an immediate. -/
theorem leg1i_ok {w : AvxWidth} (f : BitVec 8 → w.type → w.type)
    {F : BitVec 8 → List Sym → Option (List Sym)}
    (hF : ∀ k (la r : List Sym) (a : w.type), F k la = some r → VecOk env la a →
      VecOk env r (f k a))
    {imm : ConstExpr} {dst : AvxDst w} {src : AvxRegOrMem w} {S S' : SState} {x : Exit}
    {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.leg1 (fun a => withImm imm fun k => F k a) dst src S = some (S', x))
    (p : Std.Rco Int64) :
    (src.interp m p (checkAlign := true) (fun a s =>
      s.setAvxLegacy dst (f ((imm.interp! p).toBitVec.take 8) a) p
        (fun m' => .done ⟨m', p.upper⟩))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.leg1, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨la, ha, r, hr, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, hr⟩ := withImm_spec hr
  exact hm.readV hwf ha p fun a ha' =>
    hm.writeLegacy hwf hS (hF _ la r a hr ha') p fun _ hm' => done_fall hm'

/-! ## Moves, shifts, shuffles, broadcasts, inserts and extracts -/

theorem ok_vmov {w : AvxWidth} (ca : Bool) {dst : AvxDst w} {src : AvxRegOrMem w} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.mov ca dst src S = some (S', x)) (p : Std.Rco Int64) :
    (src.interp m p (fun val s => s.setAvx dst val p (fun m' => .done ⟨m', p.upper⟩) ca) ca).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.mov, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf hv p fun a ha => hm.writeV hwf hS ha p fun _ hm' => done_fall hm'

theorem ok_vmovL {w : AvxWidth} (ca : Bool) {dst : AvxDst w} {src : AvxRegOrMem w}
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.movL ca dst src S = some (S', x)) (p : Std.Rco Int64) :
    (src.interp m p (fun val s => s.setAvxLegacy dst val p (fun m' => .done ⟨m', p.upper⟩) ca)
      ca).AllEnv env (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movL, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf hv p fun a ha => hm.writeLegacy hwf hS ha p fun _ hm' => done_fall hm'

/-- The lanes of a value of at most 64 bits zero-extended into a vector. -/
theorem vecOk_single {k N : Nat} (hk : k ≤ 64) (hN : 64 ≤ N) (y : BitVec k) (v : Sym)
    (hv : v.eval env = y.zeroExtend 64) : VecOk env [v] (y.zeroExtend N) := by
  intro j hj
  cases j with
  | zero =>
    show _ = v.eval env
    rw [hv]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLsbD_lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, Nat.mul_zero, Nat.zero_add]
    rw [decide_eq_true (show i < N by omega), Bool.true_and]
  | succ j =>
    rw [vlaneAt_of_length_le (by simp), eval_lit_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLsbD_lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge y _ (by omega), Bool.and_false]

omit [Kraken.Labels] in
theorem bits_ge_64 (w : AvxWidth) : 64 ≤ w.bits := by cases w <;> decide

omit [Kraken.Labels] in
theorem one_le_lanes (w : AvxWidth) : 1 ≤ vlanes w := by cases w <;> decide

theorem ok_vmovIn {w : AvxWidth} (n : Width) {dst : AvxReg w} {src : RegOrMem n} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.movIn n dst src S = some (S', x)) (p : Std.Rco Int64) :
    (src.interp m p (fun v s => .done ⟨s.setAvxReg dst (v.zeroExtend _), p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movIn, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨v, hv, rfl, rfl⟩ := h
  refine hm.readRM hwf hv p ?_
  exact done_fall (hm.setAvxReg dst
    (vecOk_single (bits_le n) (bits_ge_64 w) _ _ (by rw [eval_truncTo]; rfl))
    (by rw [List.length_singleton]; exact one_le_lanes w))

theorem ok_vmovInL {w : AvxWidth} (n : Width) {dst : AvxReg w} {src : RegOrMem n}
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.movInL n dst src S = some (S', x)) (p : Std.Rco Int64) :
    (src.interp m p (fun v s => .done ⟨s.setAvxLegacyReg dst (v.zeroExtend _), p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movInL, Option.bind_eq_bind, Option.bind_eq_some_iff, fall,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v, hv, old, hold, rfl, rfl⟩ := h
  refine hm.readRM hwf hv p ?_
  exact done_fall (hm.setAvxLegacyReg dst
    (vecOk_single (bits_le n) (bits_ge_64 w) _ _ (by rw [eval_truncTo]; rfl)) hold)

theorem ok_vmovOut {w : AvxWidth} (n : Width) {dst : Dst n} {src : AvxReg w} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.movOut n dst src S = some (S', x)) (p : Std.Rco Int64) :
    (m.set dst ((m.zmms.get src).take n.bits) p (fun m' => .done ⟨m', p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movOut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ls, hls, S₁, hS, h⟩ := h
  cases h
  have h0 := hm.getV hls 0 (by have := bits_ge_64 w; omega)
  refine hm.writeDst hwf hS ?_ p fun _ hm' => done_fall hm'
  rw [eval_truncTo, ← h0]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := bits_le n
  simp only [low, getLsbD_lane64, BitVec.getLsbD_setWidth, BitVec.take,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
    show i < 64 by omega]

theorem ok_pextrq {dst : Dst .W64} {src : AvxReg .W128} {imm : ConstExpr} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.pextrq dst src imm S = some (S', x)) (p : Std.Rco Int64) :
    (m.set dst (((m.zmms.get src).lane 64
        (((imm.interp! p).toBitVec.take 8).toNat % (128 / Width.W64.bits))).zeroExtend _) p
      (fun m' => .done ⟨m', p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.pextrq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ls, hls, k, hk, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
  have hi : ((i : ConstExpr).interp! p) = i := rfl
  have h0 := hm.getV hls ((i.toBitVec.take 8).toNat % 2)
    (by have : (i.toBitVec.take 8).toNat % 2 < 2 := Nat.mod_lt _ (by decide)
        simp only [AvxWidth.bits]; omega)
  refine hm.writeDst hwf hS ?_ p fun _ hm' => done_fall hm'
  rw [hi, ← lane64_eq_lane]
  show _ = ext .W64 (BitVec.zeroExtend 64 _)
  simp only [ext_W64, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  exact h0.symm

/-- A dword, as the executor reads it, is zero-extended. -/
theorem eval_dword_ext (env : Env) (ls : List Sym) (k : Nat) :
    (dword ls k).eval env = ext .W32 (((dword ls k).eval env).setWidth 32) := by
  unfold dword
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h, eval_halfLane0, ext32_setWidth]
  · rw [h, eval_halfLane1]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [ext, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · simp [h32, show 32 + i ≥ 64 by omega, BitVec.getLsbD_of_ge, hi]

theorem ok_pextrd {dst : Dst .W32} {src : AvxReg .W128} {imm : ConstExpr} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.pextrd dst src imm S = some (S', x)) (p : Std.Rco Int64) :
    (m.set dst (((m.zmms.get src).lane 32
        (((imm.interp! p).toBitVec.take 8).toNat % (128 / Width.W32.bits))).zeroExtend _) p
      (fun m' => .done ⟨m', p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.pextrd, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ls, hls, k, hk, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
  have hi : ((i : ConstExpr).interp! p) = i := rfl
  have ha := hm.getV hls
  refine hm.writeDst hwf hS ?_ p fun _ hm' => done_fall hm'
  rw [hi]
  simp only [Width.bits, Nat.reduceDiv, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  rw [← dw32_eq_lane, ha.dw32 (by
    have : (i.toBitVec.take 8).toNat % 4 < 4 := Nat.mod_lt _ (by decide)
    show 32 * ((i.toBitVec.take 8).toNat % 4) + 32 ≤ 128; omega)]
  exact eval_dword_ext env _ _

omit [Kraken.Labels] in
/-- A dword of a vector whose qword `j` is the literal `c`. -/
theorem lane32_toNat {N : Nat} (a : BitVec N) (j c r : Nat) (hr : r < 2)
    (hj : lane64 a j = BitVec.ofNat 64 c) :
    (a.lane 32 (2 * j + r)).toNat = c / 2 ^ (32 * r) % 2 ^ 32 := by
  have h1 := congrArg BitVec.toNat hj
  simp only [lane64, BitVec.lane, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat] at h1 ⊢
  have e : 2 ^ (32 * (2 * j + r)) = 2 ^ (64 * j) * 2 ^ (32 * r) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul]
  generalize a.toNat / 2 ^ (64 * j) = X at h1 ⊢
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp at h1 ⊢ <;> omega

/-- **`VPERMD`'s lanes** by an index of literal lanes. -/
theorem vecOk_permd {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : permdLanes (vlanes w) la lb = some r) (ha : VecOk env la a) (hb : VecOk env lb b)
    (h : 32 ≤ w.bits) :
    VecOk env r (BitVec.ofLanes w .W32 (fun i => b.lane 32 ((a.lane 32 i).toNat % (w.bits / 32))) h) := by
  simp only [permdLanes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hF
  obtain ⟨ms, hms, rfl⟩ := hF
  have hk := bits_eq_lanes w
  refine VecOk.ofDwords (vlanes w) hk fun i hi => ?_
  have hlane : lane64 a (i / 2) = BitVec.ofNat 64 (ms.getD (i / 2) 0) := by
    have := litLanes_spec hms (i / 2)
    rw [vlaneAt_mkLanes, ite_pos (by omega)] at this
    rw [ha (i / 2) (by omega), this]
    rfl
  have hn : w.bits / 32 = 2 * vlanes w := by omega
  have hb' := hb.dw32 (k := permIdx ms (vlanes w) i) (by
    have := Nat.mod_lt (ms.getD (i / 2) 0 / 2 ^ (32 * (i % 2)) % 2 ^ 32) (show 0 < 2 * vlanes w by omega)
    unfold permIdx; omega)
  rw [dw32_eq_lane] at hb'
  rw [dw32_eq_lane, lane_ofLanes w .W32 _ h i (by show i < w.bits / 32; omega), ← hb']
  have hX := lane32_toNat a (i / 2) (ms.getD (i / 2) 0) (i % 2) (by omega) hlane
  rw [show 2 * (i / 2) + i % 2 = i by omega] at hX
  show b.lane 32 ((a.lane 32 i).toNat % (w.bits / 32)) = _
  rw [hX, hn]
  rfl

/-- `VPSRAD`'s lanes. -/
theorem vecOk_sra32 {w : AvxWidth} (c : Nat) {la : List Sym} {a : BitVec w.bits} (ha : VecOk env la a)
    (h : Width.W32.toLaneWidth.bits < w.bits) :
    VecOk env (map32 (vlanes w) (fun x => mkBin .sar .W32 x (.lit (min c 31))) la)
      (a.mapLanes Width.W32.toLaneWidth (·.sshiftRight (min c (Width.W32.bits - 1))) h) := by
  refine vecOk_map32 _ _ (fun u => ?_) ha h
  have hs : shiftCount .W32 ((Sym.lit (min c 31)).eval env) = min c 31 :=
    shiftCount_lit .W32 _ (by show min c 31 < 32; omega)
  rw [eval_mkBin]
  show (ext .W32 ((low .W32 (u.eval env)).sshiftRight
    (shiftCount .W32 ((Sym.lit (min c 31)).eval env)))).setWidth 32 = _
  rw [hs, ext32_setWidth]
  rfl

theorem ok_vsrad {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {count : AvxShiftCount}
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.vsrad dst src count S = some (S', x)) (p : Std.Rco Int64)
    (hl : Width.W32.toLaneWidth.bits < w.bits) :
    (count.interp m p (fun c s => src.interp s p (fun a s =>
      s.setAvx dst (a.mapLanes Width.W32.toLaneWidth
        (·.sshiftRight (min c (Width.W32.bits - 1))) hl) p
        (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.vsrad, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, la, ha, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, rfl⟩ := countImm_spec hc
  dsimp only [AvxShiftCount.interp, ConstExpr.interp!]
  exact hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (vecOk_sra32 _ ha' hl) p fun _ hm' => done_fall hm'

omit [Kraken.Labels] in
/-- A dword of the low `M` bits of a vector is the vector's, if it is within them. -/
theorem lane32_setWidth {N : Nat} (x : BitVec N) (M j : Nat) (h : 32 * j + 32 ≤ M) :
    (x.setWidth M).lane 32 j = x.lane 32 j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, show 32 * j + i < M by omega]

theorem ok_pmovsxdq {w : AvxWidth} {sw : AvxWidth} {dst : AvxReg w} {src : AvxRegOrMem sw}
    {S S' : SState} {x : Exit} {m : MachineData} (hm : Match env S m)
    (h : VStep.pmovsxdq dst src S = some (S', x)) (p : Std.Rco Int64) :
    (src.interpLowBytes (w.bits / Width.W64.bits * Width.W32.bytes) m p (fun y s =>
      .done ⟨s.setAvxReg dst (BitVec.extendLanes (simdW := w) .W32 .W64 true y), p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  cases src with
  | mem a => cases h
  | avx r =>
    simp only [VStep.pmovsxdq] at h
    split at h
    · rename_i hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨ls, hls, rfl, rfl⟩ := h
      have ha := hm.getV hls
      show (Kraken.Effects.done ⟨m.setAvxReg dst (BitVec.extendLanes (simdW := w) .W32 .W64 true
        ((m.zmms.get r).setWidth _)), p.upper⟩).AllEnv env _
      refine done_fall (hm.setAvxReg dst (ls := mkLanes (vlanes w) fun j =>
          mkUn (.sext .W32) .W64 (dword ls j)) ?_ (by rw [length_mkLanes]; exact Nat.le_refl _))
      refine VecOk.mkLanes (vlanes w) (bits_eq_lanes w) fun j hj => ?_
      have hj4 : 32 * j + 32 ≤ w.bits / Width.W64.bits * Width.W32.bytes * 8 := by
        have := bits_eq_lanes w
        simp only [Width.bits, Width.bytes]
        omega
      have hsw : 32 * j + 32 ≤ sw.bits := by
        have := bits_eq_lanes w
        cases sw <;> cases w <;> simp only [AvxWidth.bits, vlanes] at * <;> omega
      rw [lane64_eq_lane, BitVec.extendLanes, Lanes.toBitVec,
        lane_ofLanes w .W64 _ _ j (lt_lanes hj), lanes_get_ofFn]
      simp only [Width.toLaneWidth, Width.bits]
      rw [ite_pos trivial, lane32_setWidth _ _ _ (by
        have := bits_eq_lanes w
        simp only [Width.bytes] at *
        omega)]
      have e := ha.dw32 hsw
      rw [dw32_eq_lane] at e
      rw [e, eval_mkUn]
      simp only [UnOp.apply, ext, low]
      rfl
    · cases h

omit [Kraken.Labels] in
/-- Byte `p` of `BitVec.alignBytes`. -/
theorem lane8_alignBytes {w : AvxWidth} (hi lo : BitVec w.bits) (imm : BitVec 8) {p : Nat}
    (hp : 8 * p + 8 ≤ w.bits) :
    (BitVec.alignBytes hi lo imm).lane 8 p =
      if p % 16 + imm.toNat < 16 then lo.lane 8 (16 * (p / 16) + (p % 16 + imm.toNat))
      else if p % 16 + imm.toNat < 32 then hi.lane 8 (16 * (p / 16) + (p % 16 + imm.toNat) - 16)
      else 0#8 := by
  rw [BitVec.alignBytes, lane_ofLanes w .W8 _ (by cases w <;> decide) p
    (by simp only [LaneWidth.bits]; omega)]

omit [Kraken.Labels] in
/-- Qword `j` of `BitVec.alignBytes` by whole qwords. -/
theorem lane64_alignBytes {w : AvxWidth} (hi lo : BitVec w.bits) (imm : BitVec 8) (h8 : imm.toNat % 8 = 0)
    {j : Nat} (hj : 64 * j + 64 ≤ w.bits) :
    lane64 (BitVec.alignBytes hi lo imm) j =
      if j % 2 + imm.toNat / 8 < 2 then lane64 lo (2 * (j / 2) + (j % 2 + imm.toNat / 8))
      else if j % 2 + imm.toNat / 8 < 4 then
        lane64 hi (2 * (j / 2) + (j % 2 + imm.toNat / 8) - 2)
      else 0 := by
  have hw128 : w.bits % 128 = 0 := by cases w <;> rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have hb := lane8_alignBytes hi lo imm (p := 8 * j + i / 8) (by omega)
  have hbit := congrArg (fun z => z.getLsbD (i % 8)) hb
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true,
    Bool.true_and] at hbit
  rw [getLsbD_lane64, decide_eq_true hi', Bool.true_and,
    show 64 * j + i = 8 * (8 * j + i / 8) + i % 8 by omega, hbit]
  have e1 : (8 * j + i / 8) % 16 = 8 * (j % 2) + i / 8 := by omega
  have e2 : (8 * j + i / 8) / 16 = j / 2 := by omega
  rw [e1, e2]
  by_cases h1 : j % 2 + imm.toNat / 8 < 2
  · have h1' : 8 * (j % 2) + i / 8 + imm.toNat < 16 := by omega
    simp only [h1, h1', ↓reduceIte, getLsbD_lane64, decide_eq_true hi', Bool.true_and]
    rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega
  · by_cases h2 : j % 2 + imm.toNat / 8 < 4
    · have h1' : ¬ 8 * (j % 2) + i / 8 + imm.toNat < 16 := by omega
      have h2' : 8 * (j % 2) + i / 8 + imm.toNat < 32 := by omega
      simp only [h1, h2, h1', h2', ↓reduceIte, getLsbD_lane64, decide_eq_true hi', Bool.true_and]
      rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
      congr 1
      omega
    · have h1' : ¬ 8 * (j % 2) + i / 8 + imm.toNat < 16 := by omega
      have h2' : ¬ 8 * (j % 2) + i / 8 + imm.toNat < 32 := by omega
      simp only [h1, h2, h1', h2', ↓reduceIte]
      simp

/-- `VPALIGNR`'s and `VPSRLDQ`'s lanes. -/
theorem vecOk_alignB {w : AvxWidth} {lh ll : List Sym} {hi lo : BitVec w.bits}
    (hh : VecOk env lh hi) (hl : VecOk env ll lo) (imm : BitVec 8) :
    VecOk env (alignBLanes (vlanes w) lh ll imm.toNat) (BitVec.alignBytes hi lo imm) := by
  have hb := bits_eq_lanes w
  have hw128 : w.bits % 128 = 0 := by cases w <;> rfl
  unfold alignBLanes
  by_cases h8 : imm.toNat % 8 = 0
  · simp only [h8, ↓reduceIte]
    refine VecOk.mkLanes (vlanes w) hb fun j hj => ?_
    rw [lane64_alignBytes hi lo imm h8 (by omega), alignQLane]
    by_cases h1 : j % 2 + imm.toNat / 8 < 2
    · simp only [h1, ↓reduceIte]
      exact (hl (2 * (j / 2) + (j % 2 + imm.toNat / 8)) (by omega))
    · by_cases h2 : j % 2 + imm.toNat / 8 < 4
      · simp only [h1, h2, ↓reduceIte]
        exact (hh (2 * (j / 2) + (j % 2 + imm.toNat / 8) - 2) (by omega))
      · simp only [h1, h2, ↓reduceIte]
        rfl
  simp only [h8, ↓reduceIte]
  refine vecOk_assemble fun p hp => ?_
  rw [lane8_alignBytes hi lo imm hp, alignByteSym]
  by_cases h1 : p % 16 + imm.toNat < 16
  · simp only [h1, ↓reduceIte]
    exact eval_laneByte hl (by omega)
  · by_cases h2 : p % 16 + imm.toNat < 32
    · simp only [h1, h2, ↓reduceIte]
      exact eval_laneByte hh (by omega)
    · simp only [h1, h2, ↓reduceIte]
      rfl

theorem ok_vsrldq {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {imm : ConstExpr}
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.vsrldq dst src imm S = some (S', x)) (p : Std.Rco Int64) :
    (src.interp m p (fun a s =>
      s.setAvx dst ((0#w.bits).alignBytes a ((imm.interp! p).toBitVec.take 8)) p
        (fun m' => .done ⟨m', p.upper⟩))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.vsrldq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨la, ha, k, hk, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
  exact hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (vecOk_alignB (hi := 0#w.bits) (lh := []) (fun j hj => by
      simp [vlaneAt, lane64, Sym.eval]) ha' _) p fun _ hm' => done_fall hm'

theorem ok_vmovq {w : AvxWidth} {dst src : AvxReg w} {S S' : SState} {x : Exit} {m : MachineData}
    (p : Std.Rco Int64) (hm : Match env S m) (h : VStep.movq dst src S = some (S', x)) :
    (Kraken.Effects.done ⟨m.setAvxReg dst (((m.zmms.get src).take 64).zeroExtend _),
      p.upper⟩).AllEnv env (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movq, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨ls, hls, rfl, rfl⟩ := h
  have h0 := hm.getV hls 0 (by have := bits_ge_64 w; omega)
  refine done_fall (hm.setAvxReg dst
    (vecOk_single (Nat.le_refl 64) (bits_ge_64 w) _ _ ?_)
    (by rw [List.length_singleton]; exact one_le_lanes w))
  rw [← h0]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.take,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]

theorem ok_vshift {w : AvxWidth} (left : Bool) (n : Width) {dst : AvxDst w} {src : AvxRegOrMem w}
    {count : AvxShiftCount} {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo)
    (hm : Match env S m) (h : VStep.vshift left n dst src count S = some (S', x))
    (p : Std.Rco Int64) (hl : n.toLaneWidth.bits < w.bits) :
    (count.interp m p (fun c s => src.interp s p (fun a s =>
      s.setAvx dst (a.mapLanes n.toLaneWidth (shiftFn left n c) hl) p
        (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.vshift, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, la, ha, r, hr, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, rfl⟩ := countImm_spec hc
  dsimp only [AvxShiftCount.interp, ConstExpr.interp!]
  exact hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (vecOk_shiftLanes hr ha' hl) p fun _ hm' => done_fall hm'

theorem ok_lshift {w : AvxWidth} (left : Bool) (n : Width) {dst : AvxDst w}
    {count : AvxShiftCount} {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo)
    (hm : Match env S m) (h : VStep.lshift left n dst count S = some (S', x))
    (p : Std.Rco Int64) (hl : n.toLaneWidth.bits < w.bits) :
    (count.interp m p (checkAlign := true) (fun c s => dst.interp s p (fun a s =>
      s.setAvxLegacy dst (a.mapLanes n.toLaneWidth (shiftFn left n c) hl) p
        (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.lshift, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, la, ha, r, hr, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, rfl⟩ := countImm_spec hc
  dsimp only [AvxShiftCount.interp, ConstExpr.interp!]
  exact hm.readV hwf ha p fun a ha' =>
    hm.writeLegacy hwf hS (vecOk_shiftLanes hr ha' hl) p fun _ hm' => done_fall hm'

theorem ok_pshufb {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.pshufb dst src S = some (S', x)) (p : Std.Rco Int64) :
    (src.interp m p (checkAlign := true) (fun mk s => dst.interp s p (fun a s =>
      s.setAvxLegacy dst (a.shuffleBytes mk) p (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.pshufb, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨lm, hmk, la, ha, ms, hms, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf hmk p fun mk hmk' => hm.readV hwf ha p fun a ha' =>
    hm.writeLegacy hwf hS (vecOk_shuffleBytes ha' hmk' hms) p fun _ hm' => done_fall hm'

theorem ok_ternlog {w : AvxWidth} {dst : AvxDst w} {src2 src3 : AvxRegOrMem w} {imm : ConstExpr}
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.ternlog dst src2 src3 imm S = some (S', x)) (p : Std.Rco Int64) :
    (src3.interp m p (fun c s => src2.interp s p (fun b s => dst.interp s p (fun a s =>
      s.setAvx dst (BitVec.ternaryLogic a b c ((imm.interp! p).toBitVec.take 8)) p
        (fun m' => .done ⟨m', p.upper⟩))))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.ternlog, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨lc, hc, lb, hb, la, ha, k, hk, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
  exact hm.readV hwf hc p fun c hc' => hm.readV hwf hb p fun b hb' => hm.readV hwf ha p
    fun a ha' => hm.writeV hwf hS (VecOk.zip3L (vlanes w) (bits_eq_lanes w) (ternSym _)
      (fun a b c => BitVec.ternaryLogic a b c (i.toBitVec.take 8)) (eval_ternSym _)
      (fun j hj => lane64_ternaryLogic a b c _ (by have := bits_eq_lanes w; omega))
      ha' hb' hc') p fun _ hm' => done_fall hm'

/-- **The low qword of a vector operand is Kraken's** (`AvxRegOrMem.interpLow .W64`). -/
theorem Match.readLow64 (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {o : AvxRegOrMem w}
    {u : Sym} (h : S.readLow64 o = some u) (p : Std.Rco Int64)
    {ret : Width.W64.type → MachineData → Effects} {post : MachineState → Prop}
    (hret : (ret (u.eval env) m).AllEnv env post) : (o.interpLow .W64 m p ret).AllEnv env post := by
  cases o with
  | avx r =>
    simp only [SState.readLow64, Option.map_eq_some_iff] at h
    obtain ⟨ls, hls, rfl⟩ := h
    show (ret ((m.zmms.get r).take 64) m).AllEnv env post
    rw [show (m.zmms.get r).take 64 = lane64 (m.zmms.get r) 0 from rfl,
      hm.getV hls 0 (by have := bits_ge_64 w; omega)]
    exact hret
  | mem a =>
    simp only [SState.readLow64, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hv⟩ := h
    exact load_All (w := .W64) hm hwf (hm.addr hxa p).symm hv fun _ => by rw [low_W64]; exact hret

theorem ok_bcastq {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem .W128} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.bcastq dst src S = some (S', x)) (p : Std.Rco Int64)
    (hl : Width.W64.toLaneWidth.bits ≤ w.bits) :
    (src.interpLow .W64 m p (fun y s =>
      s.setAvx dst (BitVec.ofLanes w Width.W64.toLaneWidth (fun _ => y.cast (by rfl)) hl) p
        (fun m' => .done ⟨m', p.upper⟩))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.bcastq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, S₁, hS, h⟩ := h
  cases h
  exact hm.readLow64 hwf hu p
    (hm.writeV hwf hS (vecOk_bcast u _ rfl hl) p fun _ hm' => done_fall hm')

theorem ok_ins128 {w : AvxWidth} {dst : AvxDst w} {src1 : AvxRegOrMem w}
    {src2 : AvxRegOrMem .W128} {imm : ConstExpr} {S S' : SState} {x : Exit} {m : MachineData}
    (hwf : env.WFRo) (hm : Match env S m) (h : VStep.ins128 dst src1 src2 imm S = some (S', x))
    (p : Std.Rco Int64) (hl : LaneWidth.W128.bits ≤ w.bits) :
    (src2.interp m p (fun b s => src1.interp s p (fun a s =>
      s.setAvx dst (BitVec.ofLanes w .W128 (fun ⟨i, _⟩ =>
        if (i == ((imm.interp! p).toBitVec.take 8).toNat % 2) = true then b else a.lane 128 i) hl)
        p (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.ins128, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨lb, hb, la, ha, k, hk, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
  exact hm.readV hwf hb p fun b hb' => hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (vecOk_insert128 _ ha' hb' hl) p fun _ hm' => done_fall hm'

theorem ok_ext128 {w : AvxWidth} {dst : AvxDst .W128} {src : AvxRegOrMem w} {imm : ConstExpr}
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.ext128 dst src imm S = some (S', x)) (p : Std.Rco Int64) :
    (src.interp m p (fun a s =>
      s.setAvx dst (a.lane 128 (((imm.interp! p).toBitVec.take 8).toNat % 2)) p
        (fun m' => .done ⟨m', p.upper⟩))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.ext128, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨la, ha, k, hk, S₁, hS, h⟩ := h
  cases h
  obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
  exact hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (vecOk_extract128 _ ha') p fun _ hm' => done_fall hm'

theorem ok_pinsrq {dst src1 : AvxReg .W128} {src2 : RegOrMem .W64} {imm : ConstExpr}
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.pinsrq dst src1 src2 imm S = some (S', x)) (p : Std.Rco Int64) :
    (src2.interp m p (fun v s => .done ⟨s.setAvxReg dst
      (BitVec.ofLanes .W128 .W64 fun ⟨i, _⟩ =>
        if i == ((imm.interp! p).toBitVec.take 8).toNat % (128 / Width.W64.bits) then v.zeroExtend _
        else (s.zmms.get src1).lane _ i), p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.pinsrq, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨v, hv, ls, hls, k, hk, rfl, rfl⟩ := h
  obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
  refine hm.readRM hwf hv p (done_fall (hm.setAvxReg dst (ls := mkLanes 2 _) ?_ (by
    rw [length_mkLanes]; exact Nat.le_refl _)))
  have ha := hm.getV hls
  refine VecOk.mkLanes 2 rfl fun j hj => ?_
  rw [lane64_eq_lane, lane_ofLanes .W128 .W64 _ _ j (by simp only [LaneWidth.bits]; omega)]
  have hi : ((i : ConstExpr).interp! p) = i := rfl
  have hl := ha j (by show 64 * j < 128; omega)
  rw [lane64_eq_lane] at hl
  simp only [hi, Width.bits, Nat.reduceDiv, low_W64, BitVec.setWidth_eq, LaneWidth.bits]
  by_cases hh : j = (i.toBitVec.take 8).toNat % 2
  · simp [hh]
  · simp [hh, hl]

theorem ok_pinsrd {dst src1 : AvxReg .W128} {src2 : RegOrMem .W32} {imm : ConstExpr}
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.pinsrd dst src1 src2 imm S = some (S', x)) (p : Std.Rco Int64) :
    (src2.interp m p (fun v s => .done ⟨s.setAvxReg dst
      (BitVec.ofLanes .W128 .W32 fun ⟨i, _⟩ =>
        if i == ((imm.interp! p).toBitVec.take 8).toNat % (128 / Width.W32.bits) then v.zeroExtend _
        else (s.zmms.get src1).lane _ i), p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.pinsrd, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨v, hv, ls, hls, k, hk, rfl, rfl⟩ := h
  obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
  refine hm.readRM hwf hv p (done_fall (hm.setAvxReg dst (ls := ofDwords 2 _) ?_ (by
    simp only [ofDwords, length_mkLanes]; exact Nat.le_refl _)))
  have ha := hm.getV hls
  refine VecOk.ofDwords 2 rfl fun j hj => ?_
  rw [dw32_eq_lane, lane_ofLanes .W128 .W32 _ _ j (by show j < 128 / 32; omega)]
  have hi : ((i : ConstExpr).interp! p) = i := rfl
  simp only [hi, Width.bits, Nat.reduceDiv, LaneWidth.bits]
  by_cases hh : j = (i.toBitVec.take 8).toNat % 4
  · simp [hh]
    rfl
  · simp only [hh, beq_iff_eq, ↓reduceIte]
    rw [← dw32_eq_lane, ha.dw32 (by show 32 * j + 32 ≤ 128; omega)]

omit [Kraken.Labels] in
/-- Adding a qword at lane `i`, which is clear, to a vector. -/
theorem lane64_or_shift {W : Nat} (v : BitVec W) (y : BitVec 64) {i : Nat} (hi : 64 * i + 64 ≤ W)
    (hv : lane64 v i = 0) (j : Nat) :
    lane64 (v ||| y.setWidth W <<< (64 * i)) j = lane64 v j ||| if j = i then y else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_lane64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hj : j = i
  · subst hj
    have h2 : ¬ 64 * j + k < 64 * j := by omega
    have h3 : k < W := by omega
    have h4 : 64 * j + k < W := by omega
    simp [hk, h2, h3, h4]
  · rcases Nat.lt_or_gt_of_ne hj with h | h
    · have h1 : 64 * j + k < 64 * i := by omega
      simp [hj, hk, h1]
    · have h1 : ¬ 64 * j + k < 64 * i := by omega
      have hy := BitVec.getLsbD_of_ge y (64 * j + k - 64 * i) (by omega)
      simp [hj, hk, h1, hy]

/-- Where `c` holds, the guarded address has the address's value. -/
theorem eval_guardIdx (c : SBool) (hc : c.eval env = true) :
    ∀ a : Sym, (SState.guardIdx c a).eval env = a.eval env
  | .bin op w x y => by
    unfold SState.guardIdx
    split
    · simp only [Sym.eval, BinOp.apply, eval_guardIdx c hc x, eval_guardIdx c hc y]
    · simp only [Sym.eval, hc, ite_true]
    · simp only [Sym.eval, hc, ite_true]
    · simp only [Sym.eval, hc, ite_true]
  | .lit n => rfl
  | .ptr r o => rfl
  | .reg _ | .var _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr | .vreg _ _ | .un _ _ _
  | .tern _ _ _ _ _ | .ite _ _ _ => by simp only [SState.guardIdx, Sym.eval, hc, ite_true]

/-- Kraken's masked load of qwords, folded over lanes `i`, ..., `i + n - 1` that the executor's
lanes `T` give. -/
theorem loadMasked_fold {w : AvxWidth} (hm : Match env S m) (hwf : env.WFRo) {A : BitVec 64}
    {a : Sym} (hA : a.eval env = A) {mask : BitVec w.bits} {ms : List Sym}
    (hmk : VecOk env ms mask) (T : Nat → Sym)
    (hT : ∀ j < vlanes w, S.maskLane a ms j = some (T j)) {ret : w.type → MachineData → Effects}
    {post : MachineState → Prop}
    (hret : ∀ v : BitVec w.bits, (∀ j < vlanes w, lane64 v j = (T j).eval env) → (ret v m).AllEnv env post) :
    ∀ (n i : Nat) (v : BitVec w.bits), i + n = vlanes w →
      (∀ j < vlanes w, lane64 v j = if j < i then (T j).eval env else 0) →
      ((List.range' i n).foldr
        (fun i k v s =>
          if (mask.lane 64 i).msb then
            s.load (A + BitVec.ofNat 64 (Width.W64.bytes * i)) Width.W64
              (fun x s => k (v ||| x.setWidth w.bits <<< (64 * i)) s)
          else k v s) ret v m).AllEnv env post := by
  intro n
  induction n with
  | zero =>
    intro i v hi hv
    refine hret v fun j hj => ?_
    have : j < i := by omega
    simp [hv j hj, this]
  | succ n ih =>
    intro i v hi hv
    rw [List.range'_succ, List.foldr_cons]
    have hlt : i < vlanes w := by omega
    have hmi := hmk i (by have := bits_eq_lanes w; omega)
    have hTi := hT i hlt
    simp only [SState.maskLane] at hTi
    have hvi : lane64 v i = 0 := by simp [hv i hlt]
    have hmsb : (mask.lane 64 i).msb = ((vlaneAt ms i).eval env).msb := by
      rw [← lane64_eq_lane, hmi]
    have key : ((mask.lane 64 i).msb = true →
          ∃ a2 v, S.loadAt a2 8 = some v ∧ a2.eval env = (mkAdd64 a (.lit (8 * i))).eval env ∧
            (T i).eval env = v.eval env) ∧
        ((mask.lane 64 i).msb = false → (T i).eval env = 0) := by
      cases hl : (vlaneAt ms i).asLit with
      | none =>
        simp only [hl] at hTi
        have hcz : ∀ (v : Sym), (mkIte (mkMsb .W64 (vlaneAt ms i)) v (.lit 0)).eval env =
            if (mask.lane 64 i).msb = true then v.eval env else 0 := by
          intro v
          rw [eval_mkIte, eval_mkMsb, low_W64, ← hmsb]
          split <;> rfl
        refine ⟨fun hb => ?_, fun hb => ?_⟩
        · cases hp : S.loadAt (mkAdd64 a (.lit (8 * i))) 8 with
          | some v =>
            simp only [hp, Option.some.injEq] at hTi
            exact ⟨_, v, hp, rfl, by rw [← hTi, hcz, ite_pos hb]⟩
          | none =>
            simp only [hp, Option.map_eq_some_iff] at hTi
            obtain ⟨v, hv, hT'⟩ := hTi
            refine ⟨_, v, hv, ?_, by rw [← hT', hcz, ite_pos hb]⟩
            apply eval_guardIdx
            rw [eval_mkMsb, low_W64, ← hmsb]
            exact hb
        · have : (T i).eval env = (mkIte (mkMsb .W64 (vlaneAt ms i)) (Sym.lit 0) (.lit 0)).eval env ∨ True :=
            Or.inr trivial
          cases hp : S.loadAt (mkAdd64 a (.lit (8 * i))) 8 with
          | some v =>
            simp only [hp, Option.some.injEq] at hTi
            rw [← hTi, hcz, ite_neg (by simp [hb])]
          | none =>
            simp only [hp, Option.map_eq_some_iff] at hTi
            obtain ⟨v, hv, hT'⟩ := hTi
            rw [← hT', hcz, ite_neg (by simp [hb])]
      | some x =>
        have hev : (vlaneAt ms i).eval env = BitVec.ofNat 64 x := by
          cases hl' : vlaneAt ms i <;> simp [Sym.asLit, hl'] at hl
          subst hl
          rfl
        have hmsb' : (mask.lane 64 i).msb = (BitVec.ofNat 64 x).msb := by rw [hmsb, hev]
        simp only [hl] at hTi
        by_cases hb : (BitVec.ofNat 64 x).msb = true
        · simp only [hb, ↓reduceIte] at hTi
          exact ⟨fun _ => ⟨_, T i, hTi, rfl, rfl⟩, fun h => by rw [hmsb'] at h; simp [hb] at h⟩
        · have hb' : (BitVec.ofNat 64 x).msb = false := by simpa using hb
          simp only [hb', Bool.false_eq_true, ↓reduceIte] at hTi
          exact ⟨fun h => by rw [hmsb'] at h; simp [hb'] at h,
            fun _ => by rw [← Option.some.inj hTi]; rfl⟩
    have hv64 : 64 * i + 64 ≤ w.bits := by have := bits_eq_lanes w; omega
    have hnext : ∀ y : BitVec 64, y = (T i).eval env →
        ∀ j < vlanes w, lane64 (v ||| y.setWidth w.bits <<< (64 * i)) j =
          if j < i + 1 then (T j).eval env else 0 := by
      intro y hy j hj
      rw [lane64_or_shift v y hv64 hvi, hv j hj]
      by_cases h1 : j = i
      · subst h1; simp [hy]
      · by_cases h2 : j < i
        · simp [h1, h2, show j < i + 1 by omega]
        · simp [h1, h2, show ¬ j < i + 1 by omega]
    by_cases hb : (mask.lane 64 i).msb = true
    · obtain ⟨a2, v', hv', hA2, hTv⟩ := key.1 hb
      simp only [hb, ↓reduceIte]
      have hA' := eval_mkAdd64 (env := env) a (.lit (8 * i))
      refine load_All hm hwf (w := Width.W64) (a := a2) (by
        rw [hA2, hA', hA]; rfl) hv' fun _ => ?_
      refine ih (i + 1) _ (by omega) (hnext _ ?_)
      rw [low_W64, hTv]
    · have hb' : (mask.lane 64 i).msb = false := by simpa using hb
      have hz := key.2 hb'
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      refine ih (i + 1) v (by omega) fun j hj => ?_
      rw [hv j hj]
      by_cases h1 : j = i
      · subst h1; simp [hz]
      · by_cases h2 : j < i
        · simp [h2, show j < i + 1 by omega]
        · simp [h2, show ¬ j < i + 1 by omega]

theorem ok_maskLoad {w : AvxWidth} {dst mask : AvxReg w} {src : AddrExpr} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.maskLoad dst mask src S = some (S', x)) (p : Std.Rco Int64) :
    (m.loadMasked ((src.interp m.regs p).zeroExtend _) Width.W64 (m.zmms.get mask)
      (fun v s => .done ⟨s.setAvxReg dst v, p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.maskLoad, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, ms, hms, h⟩ := h
  split at h
  · rename_i hall
    simp only [fall, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hT : ∀ j < vlanes w, S.maskLane a ms j = some ((S.maskLane a ms j).getD (.lit 0)) := by
      intro j hj
      have := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
      cases hh : S.maskLane a ms j with
      | none => rw [hh] at this; cases this
      | some v => rfl
    unfold MachineData.loadMasked
    rw [show w.bits / Width.W64.bits = vlanes w by rw [bits_eq_lanes]; simp [Width.bits],
      List.range_eq_range']
    refine loadMasked_fold hm hwf (hm.addr ha p).symm (hm.getV hms) _ hT ?_ (vlanes w) 0 0
      (by omega) ?_
    · intro v hv
      exact done_fall (hm.setAvxReg dst (VecOk.mkLanes (vlanes w) (bits_eq_lanes w) hv)
        (by rw [length_mkLanes]; exact Nat.le_refl _))
    · intro j hj
      simp only [Nat.not_lt_zero, ite_false]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp [getLsbD_lane64]
  · cases h

/-! ## Permutations of 128-bit halves, word broadcasts, moves of a scalar, dword comparisons -/

/-- The 16-bit word `y` in each of the four words of a lane (`rep16`'s value). -/
def rep16bv (y : BitVec 16) : BitVec 64 :=
  let z := y.setWidth 64
  let v := z ||| z <<< 16
  v ||| v <<< 32

omit [Kraken.Labels] in
set_option linter.unusedSimpArgs false in
theorem getLsbD_rep16bv (y : BitVec 16) (i : Nat) (hi : i < 64) :
    (rep16bv y).getLsbD i = y.getLsbD (i % 16) := by
  simp only [rep16bv, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  rcases (by omega : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 64)) with
    h | h | h | h
  · simp (disch := omega) [BitVec.getLsbD_of_ge, Nat.mod_eq_of_lt h, hi, h,
      show i < 32 by omega, show i < 48 by omega]
  · simp (disch := omega) [BitVec.getLsbD_of_ge, show i % 16 = i - 16 by omega, hi, h.1, h.2,
      show ¬ i < 16 by omega, show i - 16 < 64 by omega, show i < 48 by omega]
  · simp (disch := omega) [BitVec.getLsbD_of_ge, show i % 16 = i - 32 by omega, hi, h.1, h.2,
      show ¬ i < 16 by omega, show ¬ i < 32 by omega, show i - 32 < 64 by omega,
      show i - 32 < 16 by omega, show i - 16 < 64 by omega]
  · simp (disch := omega) [BitVec.getLsbD_of_ge, show i % 16 = i - 48 by omega, hi, h.1, h.2,
      show ¬ i < 16 by omega, show ¬ i < 32 by omega, show ¬ i < 48 by omega,
      show i - 32 < 64 by omega, show ¬ i - 32 < 16 by omega, show i - 16 < 64 by omega,
      show i - 32 - 16 = i - 48 by omega, show i - 48 < 64 by omega]

theorem eval_rep16 (u : Sym) :
    (rep16 (mkUn .trunc .W16 u)).eval env = rep16bv (low .W16 (u.eval env)) := by
  simp only [rep16, eval_mkBin, eval_mkUn, BinOp.apply, UnOp.apply, low_W64, ext_W64, Sym.eval]
  rw [shiftCount_lit .W64 16 (by decide), shiftCount_lit .W64 32 (by decide)]
  rfl

omit [Kraken.Labels] in
/-- Bit `k` of a vector of copies of the word `y`. -/
theorem getLsbD_ofLanes16 (w : AvxWidth) (y : BitVec 16) (h : LaneWidth.W16.bits ≤ w.bits)
    (k : Nat) (hk : k < w.bits) :
    (BitVec.ofLanes w LaneWidth.W16 (fun _ => y) h).getLsbD k = y.getLsbD (k % 16) := by
  have hl := lane_ofLanes w .W16 (fun _ => y) h (k / 16)
    (by have := bits_eq_lanes w; simp only [LaneWidth.bits]; omega)
  have := congrArg (fun z => z.getLsbD (k % 16)) hl
  simp only [LaneWidth.bits, BitVec.lane, BitVec.getLsbD_extractLsb'] at this
  rw [← this]
  simp [Nat.mod_lt, show 16 * (k / 16) + k % 16 = k by omega]

/-- `VPBROADCASTW`'s lanes. -/
theorem vecOk_bcastw {w : AvxWidth} (u : Sym) (y : BitVec 16) (hy : low .W16 (u.eval env) = y)
    (h : Width.W16.toLaneWidth.bits ≤ w.bits) :
    VecOk env (mkLanes (vlanes w) fun _ => rep16 (mkUn .trunc .W16 u))
      (BitVec.ofLanes w Width.W16.toLaneWidth (fun _ => y.cast (by rfl)) h) :=
  VecOk.mkLanes (vlanes w) (bits_eq_lanes w) fun j hj => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_lane64, eval_rep16, hy, getLsbD_rep16bv y i hi,
      show (BitVec.ofLanes w Width.W16.toLaneWidth (fun _ => y.cast (by rfl)) h) =
        BitVec.ofLanes w LaneWidth.W16 (fun _ => y) h from rfl,
      getLsbD_ofLanes16 w y h _ (by have := bits_eq_lanes w; omega)]
    simp [hi, show (64 * j + i) % 16 = i % 16 by omega]

/-- **The low word of a vector operand is Kraken's** (`AvxRegOrMem.interpLow .W16`). -/
theorem Match.readLow16 (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {o : AvxRegOrMem w}
    {u : Sym} (h : S.readLow16 o = some u) (p : Std.Rco Int64)
    {ret : Width.W16.type → MachineData → Effects} {post : MachineState → Prop}
    (hret : (ret (low .W16 (u.eval env)) m).AllEnv env post) : (o.interpLow .W16 m p ret).AllEnv env post := by
  cases o with
  | avx r =>
    simp only [SState.readLow16, Option.map_eq_some_iff] at h
    obtain ⟨ls, hls, rfl⟩ := h
    show (ret ((m.zmms.get r).take 16) m).AllEnv env post
    have h0 := hm.getV hls 0 (by have := bits_ge_64 w; omega)
    rw [show (m.zmms.get r).take 16 = low .W16 (lane64 (m.zmms.get r) 0) by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [low, getLsbD_lane64, BitVec.getLsbD_setWidth, BitVec.take,
        BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
        show i < 64 by omega], h0]
    exact hret
  | mem a =>
    simp only [SState.readLow16, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hv⟩ := h
    exact load_All (w := .W16) hm hwf (hm.addr hxa p).symm hv fun _ => hret

theorem ok_bcastw {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem .W128} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.bcastw dst src S = some (S', x)) (p : Std.Rco Int64)
    (hl : Width.W16.toLaneWidth.bits ≤ w.bits) :
    (src.interpLow .W16 m p (fun y s =>
      s.setAvx dst (BitVec.ofLanes w Width.W16.toLaneWidth (fun _ => y.cast (by rfl)) hl) p
        (fun m' => .done ⟨m', p.upper⟩))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.bcastw, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, S₁, hS, h⟩ := h
  cases h
  exact hm.readLow16 hwf hu p
    (hm.writeV hwf hS (vecOk_bcastw u _ rfl hl) p fun _ hm' => done_fall hm')

/-- **The low dword of a vector operand is Kraken's** (`AvxRegOrMem.interpLow .W32`). -/
theorem Match.readLow32 (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {o : AvxRegOrMem w}
    {u : Sym} (h : S.readLow32 o = some u) (p : Std.Rco Int64)
    {ret : Width.W32.type → MachineData → Effects} {post : MachineState → Prop}
    (hret : (ret (low .W32 (u.eval env)) m).AllEnv env post) : (o.interpLow .W32 m p ret).AllEnv env post := by
  cases o with
  | avx r =>
    simp only [SState.readLow32, Option.map_eq_some_iff] at h
    obtain ⟨ls, hls, rfl⟩ := h
    show (ret ((m.zmms.get r).take 32) m).AllEnv env post
    have h0 := hm.getV hls 0 (by have := bits_ge_64 w; omega)
    rw [show (m.zmms.get r).take 32 = low .W32 (lane64 (m.zmms.get r) 0) by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [low, getLsbD_lane64, BitVec.getLsbD_setWidth, BitVec.take,
        BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
        show i < 64 by omega], h0]
    exact hret
  | mem a =>
    simp only [SState.readLow32, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hv⟩ := h
    exact load_All (w := .W32) hm hwf (hm.addr hxa p).symm hv fun _ => hret

/-- `VPBROADCASTD`'s lanes. -/
theorem vecOk_bcastd {w : AvxWidth} (u : Sym) (y : BitVec 32) (hy : low .W32 (u.eval env) = y)
    (h : Width.W32.toLaneWidth.bits ≤ w.bits) :
    VecOk env (ofDwords (vlanes w) fun _ => u)
      (BitVec.ofLanes w Width.W32.toLaneWidth (fun _ => y.cast (by rfl)) h) :=
  VecOk.ofDwords (vlanes w) (bits_eq_lanes w) fun k hk => by
    rw [dw32_ofLanes w _ h (by have := bits_eq_lanes w; omega)]
    simpa [low] using hy.symm

theorem ok_bcastd {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem .W128} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.bcastd dst src S = some (S', x)) (p : Std.Rco Int64)
    (hl : Width.W32.toLaneWidth.bits ≤ w.bits) :
    (src.interpLow .W32 m p (fun y s =>
      s.setAvx dst (BitVec.ofLanes w Width.W32.toLaneWidth (fun _ => y.cast (by rfl)) hl) p
        (fun m' => .done ⟨m', p.upper⟩))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.bcastd, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, S₁, hS, h⟩ := h
  cases h
  exact hm.readLow32 hwf hu p
    (hm.writeV hwf hS (vecOk_bcastd u _ rfl hl) p fun _ hm' => done_fall hm')

/-- `VMOVSD`'s lanes between registers: the low qword of the second source, the rest of the first. -/
theorem vecOk_merge64 {w : AvxWidth} {l1 l2 : List Sym} {a b : BitVec w.bits}
    (h1 : VecOk env l1 a) (h2 : VecOk env l2 b) :
    VecOk env (mkLanes (vlanes w) fun j => if j = 0 then vlaneAt l2 0 else vlaneAt l1 j)
      (a.replaceLow (b.take 64)) := by
  have hb := bits_eq_lanes w
  have h64 := bits_ge_64 w
  refine VecOk.mkLanes (vlanes w) hb fun j hj => ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : j = 0
  · subst h0
    simp only [ite_true]
    rw [← h2 0 (by omega)]
    simp only [getLsbD_lane64, BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, show 64 * 0 + i < w.bits by omega]
    rw [show ∀ {n m} (x : BitVec n) (y : BitVec m), BitVec.append x y = x ++ y from fun _ _ => rfl,
      BitVec.getLsbD_append, ite_pos (by omega)]
    simp [BitVec.take, hi]
  · simp only [h0, ite_false]
    rw [← h1 j (by omega)]
    simp only [getLsbD_lane64, BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, show 64 * j + i < w.bits by omega]
    rw [show ∀ {n m} (x : BitVec n) (y : BitVec m), BitVec.append x y = x ++ y from fun _ _ => rfl,
      BitVec.getLsbD_append, ite_neg (by omega), BitVec.drop, BitVec.getLsbD_extractLsb',
      decide_eq_true (show 64 * j + i - 64 < w.bits - 64 by omega), Bool.true_and,
      show 64 + (64 * j + i - 64) = 64 * j + i by omega]

theorem ok_movsMerge {w : AvxWidth} {dst src1 src2 : AvxReg w} {S S' : SState} {x : Exit}
    {m : MachineData} (p : Std.Rco Int64) (hm : Match env S m)
    (h : VStep.movsMerge dst src1 src2 S = some (S', x)) :
    (Kraken.Effects.done ⟨m.setAvxReg dst
      ((m.zmms.get src1).replaceLow ((m.zmms.get src2).take 64)), p.upper⟩).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movsMerge, Option.bind_eq_bind, Option.bind_eq_some_iff, fall,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨l1, h1, l2, h2, rfl, rfl⟩ := h
  exact done_fall (hm.setAvxReg dst (vecOk_merge64 (hm.getV h1) (hm.getV h2))
    (by rw [length_mkLanes]; exact Nat.le_refl _))

/-- `VPCMPEQD`'s dword lanes. -/
theorem eval_cmpeqDword (x y : Sym) :
    ((cmpeqDword x y).eval env).setWidth 32 =
      if (x.eval env).setWidth 32 == (y.eval env).setWidth 32 then BitVec.allOnes 32 else 0 := by
  unfold cmpeqDword
  rw [eval_mkIte, eval_mkCmp]
  simp only [CmpOp.apply, low, Sym.eval, Width.bits]
  by_cases hh : ((x.eval env).setWidth 32 == (y.eval env).setWidth 32) = true
  · simp only [hh, ↓reduceIte]; decide
  · simp only [hh]; decide

theorem vecOk_cmpeq32 {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : some (zip32 (vlanes w) cmpeqDword la lb) = some r)
    (ha : VecOk env la a) (hb : VecOk env lb b) (h : Width.W32.toLaneWidth.bits < w.bits) :
    VecOk env r
      (BitVec.packedBinOp Width.W32.toLaneWidth
        (fun x y => if x == y then BitVec.allOnes _ else 0) a b h) := by
  cases hF
  exact VecOk.ofDwords (vlanes w) (bits_eq_lanes w) fun k hk' => by
    rw [eval_cmpeqDword, ← ha.dw32 (by have := bits_eq_lanes w; omega),
      ← hb.dw32 (by have := bits_eq_lanes w; omega)]
    exact lane_packedBinOp .W32 _ a b h k (lt_dwords hk')

omit [Kraken.Labels] in
theorem perm2_ctl (imm : BitVec 8) (h : Nat) (hh : h < 2) :
    (imm.extractLsb' (4 * h) 4).getLsbD 3 = decide ((imm.toNat >>> (4 * h)) % 16 / 8 % 2 = 1) ∧
    ((imm.extractLsb' (4 * h) 4).extractLsb' 0 2).toNat = (imm.toNat >>> (4 * h)) % 16 % 4 := by
  have : ∀ n, n < 256 → ∀ h, h < 2 →
      ((BitVec.ofNat 8 n).extractLsb' (4 * h) 4).getLsbD 3 =
        decide (((BitVec.ofNat 8 n).toNat >>> (4 * h)) % 16 / 8 % 2 = 1) ∧
      (((BitVec.ofNat 8 n).extractLsb' (4 * h) 4).extractLsb' 0 2).toNat =
        ((BitVec.ofNat 8 n).toNat >>> (4 * h)) % 16 % 4 := by decide +kernel
  have := this imm.toNat imm.isLt h hh
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- `VPERM2I128`'s and `VPERM2F128`'s lanes. -/
theorem vecOk_perm2 (imm : BitVec 8) {la lb : List Sym} {a b : BitVec 256}
    (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (mkLanes 4 (perm2Lane la lb imm)) (a.permute2Halves b imm) := by
  refine VecOk.mkLanes 4 rfl fun i hi => ?_
  have key : ∀ h, h < 2 → (a.permute2Halves b imm).lane 128 h =
      (if (imm.extractLsb' (4 * h) 4).getLsbD 3 then 0#128 else
        match ((imm.extractLsb' (4 * h) 4).extractLsb' 0 2).toNat with
        | 0 => a.lane 128 0 | 1 => a.lane 128 1 | 2 => b.lane 128 0 | _ => b.lane 128 1) := by
    intro h hh
    unfold BitVec.permute2Halves BitVec.ofBitVec128x2
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · exact lane_ofLanes .W256 .W128 _ _ 0 (by decide)
    · exact lane_ofLanes .W256 .W128 _ _ 1 (by decide)
  rw [lane64_lane128, key (i / 2) (by omega), perm2Lane]
  obtain ⟨c1, c2⟩ := perm2_ctl imm (i / 2) (by omega)
  simp only [c1, c2]
  have hl : ∀ {l : List Sym} {x : BitVec 256}, VecOk env l x → ∀ k t, k < 2 → t < 2 →
      (x.lane 128 k).lane 64 t = (vlaneAt l (2 * k + t)).eval env := by
    intro l x hx k t hk ht
    rw [lane_lane_128 x k t ht, ← lane64_eq_lane]
    exact hx _ (by omega)
  have hi2 : i % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize imm.toNat >>> (4 * (i / 2)) % 16 = n
  by_cases h8 : n / 8 % 2 = 1
  · simp [h8, BitVec.lane, Sym.eval]
  · simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
    · have e1 : n / 2 % 2 = 0 := by omega
      have e2 : n % 2 = 0 := by omega
      rw [h]
      simpa [e1, e2] using hl ha 0 (i % 2) (by decide) hi2
    · have e1 : n / 2 % 2 = 0 := by omega
      have e2 : n % 2 = 1 := by omega
      rw [h]
      simpa [e1, e2] using hl ha 1 (i % 2) (by decide) hi2
    · have e1 : n / 2 % 2 = 1 := by omega
      have e2 : n % 2 = 0 := by omega
      rw [h]
      simpa [e1, e2] using hl hb 0 (i % 2) (by decide) hi2
    · have e1 : n / 2 % 2 = 1 := by omega
      have e2 : n % 2 = 1 := by omega
      rw [h]
      simpa [e1, e2] using hl hb 1 (i % 2) (by decide) hi2

/-! ## Byte comparisons, byte broadcasts, byte masks -/

/-- The byte `y` in each of the eight bytes of a lane (`rep8`'s value). -/
def rep8bv (y : BitVec 8) : BitVec 64 :=
  let z := y.setWidth 64
  let u := z ||| z <<< 8
  let v := u ||| u <<< 16
  v ||| v <<< 32

omit [Kraken.Labels] in
/-- Doubling a pattern of period 8 that fills the low `t` bits: it fills the low `2 t`. -/
theorem rep_step (y : BitVec 8) (t : Nat) (z : BitVec 64) (ht : t % 8 = 0) (ht2 : 2 * t ≤ 64)
    (h1 : ∀ i, i < t → z.getLsbD i = y.getLsbD (i % 8))
    (h2 : ∀ i, t ≤ i → z.getLsbD i = false) :
    (∀ i, i < 2 * t → (z ||| z <<< t).getLsbD i = y.getLsbD (i % 8)) ∧
    (∀ i, 2 * t ≤ i → (z ||| z <<< t).getLsbD i = false) := by
  have hb : ∀ i, (z ||| z <<< t).getLsbD i = (z.getLsbD i || (decide (i < 64) && !decide (i < t) &&
      z.getLsbD (i - t))) := fun i => by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [hb]
    by_cases h : i < t
    · simp [h1 i h, h]
    · have e : (i - t) % 8 = i % 8 := by omega
      rw [h2 i (by omega)]
      simp [h, h1 (i - t) (by omega), e, show i < 64 by omega]
  · rw [hb, h2 i (by omega), h2 (i - t) (by omega)]
    simp

omit [Kraken.Labels] in
theorem getLsbD_rep8bv (y : BitVec 8) (i : Nat) (hi : i < 64) :
    (rep8bv y).getLsbD i = y.getLsbD (i % 8) := by
  have z0 : ∀ i, i < 8 → (y.setWidth 64).getLsbD i = y.getLsbD (i % 8) := fun i hi => by
    simp [Nat.mod_eq_of_lt hi, hi, show i < 64 by omega]
  have z1 : ∀ i, 8 ≤ i → (y.setWidth 64).getLsbD i = false := fun i hi => by
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge y i hi]
  obtain ⟨a1, a2⟩ := rep_step y 8 _ (by omega) (by omega) z0 z1
  obtain ⟨b1, b2⟩ := rep_step y 16 _ (by omega) (by omega) a1 a2
  obtain ⟨c1, c2⟩ := rep_step y 32 _ (by omega) (by omega) b1 b2
  exact c1 i (by omega)

theorem eval_rep8 (u : Sym) :
    (rep8 (mkUn .trunc .W8 u)).eval env = rep8bv (low .W8 (u.eval env)) := by
  simp only [rep8, eval_mkBin, eval_mkUn, BinOp.apply, UnOp.apply, low_W64, ext_W64, Sym.eval]
  rw [shiftCount_lit .W64 8 (by decide), shiftCount_lit .W64 16 (by decide),
    shiftCount_lit .W64 32 (by decide)]
  rfl

omit [Kraken.Labels] in
/-- Bit `k` of a vector of copies of the byte `y`. -/
theorem getLsbD_ofLanes8 (w : AvxWidth) (y : BitVec 8) (h : LaneWidth.W8.bits ≤ w.bits)
    (k : Nat) (hk : k < w.bits) :
    (BitVec.ofLanes w LaneWidth.W8 (fun _ => y) h).getLsbD k = y.getLsbD (k % 8) := by
  have hl := lane_ofLanes w .W8 (fun _ => y) h (k / 8)
    (by have := bits_eq_lanes w; simp only [LaneWidth.bits]; omega)
  have := congrArg (fun z => z.getLsbD (k % 8)) hl
  simp only [LaneWidth.bits, BitVec.lane, BitVec.getLsbD_extractLsb'] at this
  rw [← this]
  simp [Nat.mod_lt, show 8 * (k / 8) + k % 8 = k by omega]

/-- `VPBROADCASTB`'s lanes. -/
theorem vecOk_bcastb {w : AvxWidth} (u : Sym) (y : BitVec 8) (hy : low .W8 (u.eval env) = y)
    (h : Width.W8.toLaneWidth.bits ≤ w.bits) :
    VecOk env (mkLanes (vlanes w) fun _ => rep8 (mkUn .trunc .W8 u))
      (BitVec.ofLanes w Width.W8.toLaneWidth (fun _ => y.cast (by rfl)) h) :=
  VecOk.mkLanes (vlanes w) (bits_eq_lanes w) fun j hj => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_lane64, eval_rep8, hy, getLsbD_rep8bv y i hi,
      show (BitVec.ofLanes w Width.W8.toLaneWidth (fun _ => y.cast (by rfl)) h) =
        BitVec.ofLanes w LaneWidth.W8 (fun _ => y) h from rfl,
      getLsbD_ofLanes8 w y h _ (by have := bits_eq_lanes w; omega)]
    simp [hi, show (64 * j + i) % 8 = i % 8 by omega]

/-- **The low byte of a vector operand is Kraken's** (`AvxRegOrMem.interpLow .W8`). -/
theorem Match.readLow8 (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {o : AvxRegOrMem w}
    {u : Sym} (h : S.readLow8 o = some u) (p : Std.Rco Int64)
    {ret : Width.W8.type → MachineData → Effects} {post : MachineState → Prop}
    (hret : (ret (low .W8 (u.eval env)) m).AllEnv env post) : (o.interpLow .W8 m p ret).AllEnv env post := by
  cases o with
  | avx r =>
    simp only [SState.readLow8, Option.map_eq_some_iff] at h
    obtain ⟨ls, hls, rfl⟩ := h
    show (ret ((m.zmms.get r).take 8) m).AllEnv env post
    have h0 := hm.getV hls 0 (by have := bits_ge_64 w; omega)
    rw [show (m.zmms.get r).take 8 = low .W8 (lane64 (m.zmms.get r) 0) by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [low, getLsbD_lane64, BitVec.getLsbD_setWidth, BitVec.take,
        BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
        show i < 64 by omega], h0]
    exact hret
  | mem a =>
    simp only [SState.readLow8, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hv⟩ := h
    exact load_All (w := .W8) hm hwf (hm.addr hxa p).symm hv fun _ => hret

theorem ok_bcastb {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem .W128} {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.bcastb dst src S = some (S', x)) (p : Std.Rco Int64)
    (hl : Width.W8.toLaneWidth.bits ≤ w.bits) :
    (src.interpLow .W8 m p (fun y s =>
      s.setAvx dst (BitVec.ofLanes w Width.W8.toLaneWidth (fun _ => y.cast (by rfl)) hl) p
        (fun m' => .done ⟨m', p.upper⟩))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.bcastb, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, S₁, hS, h⟩ := h
  cases h
  exact hm.readLow8 hwf hu p
    (hm.writeV hwf hS (vecOk_bcastb u _ rfl hl) p fun _ hm' => done_fall hm')

/-- `VPCMPEQB`'s byte `p`: `0xff` where the bytes are equal. -/
theorem eval_cmpeqByteSym {w : AvxWidth} {la lb : List Sym} {a b : BitVec w.bits}
    (ha : VecOk env la a) (hb : VecOk env lb b) (h : Width.W8.toLaneWidth.bits < w.bits) {p : Nat}
    (hp : 8 * p + 8 ≤ w.bits) :
    (cmpeqByteSym la lb p).eval env = ((BitVec.packedBinOp Width.W8.toLaneWidth
      (fun x y => if x == y then BitVec.allOnes _ else 0) a b h).lane 8 p).setWidth 64 := by
  have hl := lane_packedBinOp (simdW := w) .W8
    (fun x y => if x == y then BitVec.allOnes _ else 0) a b h p
    (by have := bits_eq_lanes w; simp only [LaneWidth.bits]; omega)
  unfold cmpeqByteSym
  rw [eval_mkIte, eval_mkCmp]
  simp only [LaneWidth.bits] at hl
  rw [hl, eval_laneByte ha hp, eval_laneByte hb hp]
  simp only [CmpOp.apply, low_W64]
  by_cases hh : a.lane 8 p = b.lane 8 p
  · simp [hh]
    rfl
  · have : ¬ ((a.lane 8 p).setWidth 64 = (b.lane 8 p).setWidth 64) := by
      intro h'
      apply hh
      have := congrArg (·.setWidth 8) h'
      simpa using this
    simp [hh, this]
    rfl

/-- `VPCMPEQB`'s lanes. -/
theorem vecOk_cmpeqB {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : some (cmpeqBLanes (vlanes w) la lb) = some r) (ha : VecOk env la a)
    (hb : VecOk env lb b) (h : Width.W8.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp Width.W8.toLaneWidth
      (fun x y => if x == y then BitVec.allOnes _ else 0) a b h) := by
  cases hF
  exact vecOk_assemble fun _ hp => eval_cmpeqByteSym ha hb h hp

omit [Kraken.Labels] in
/-- The signed order of bytes is the unsigned order with the top bit flipped. -/
theorem slt8_eq (x y : BitVec 8) : y.slt x = (y ^^^ 0x80#8).ult (x ^^^ 0x80#8) := by
  simp only [BitVec.slt, BitVec.ult, BitVec.toInt_eq_toNat_cond, BitVec.toNat_xor, decide_eq_decide]
  have hx := x.isLt
  have hy := y.isLt
  have e : ∀ z : Nat, z < 256 → z ^^^ 128 = if z < 128 then z + 128 else z - 128 := by decide +kernel
  have h128 : (128#8).toNat = 128 := rfl
  rw [h128, e _ hx, e _ hy]
  by_cases h1 : x.toNat < 128 <;> by_cases h2 : y.toNat < 128 <;>
    simp only [h1, h2, ↓reduceIte, show 2 * x.toNat < 2 ^ 8 ↔ x.toNat < 128 by omega,
      show 2 * y.toNat < 2 ^ 8 ↔ y.toNat < 128 by omega] <;> omega

/-- `VPCMPGTB`'s byte `p`: `0xff` where the signed byte of `a` is greater than that of `b`. -/
theorem eval_cmpgtByteSym {w : AvxWidth} {la lb : List Sym} {a b : BitVec w.bits}
    (ha : VecOk env la a) (hb : VecOk env lb b) (h : Width.W8.toLaneWidth.bits < w.bits) {p : Nat}
    (hp : 8 * p + 8 ≤ w.bits) :
    (cmpgtByteSym la lb p).eval env = ((BitVec.packedBinOp Width.W8.toLaneWidth
      (fun x y => if y.slt x then BitVec.allOnes _ else 0) a b h).lane 8 p).setWidth 64 := by
  have hl := lane_packedBinOp (simdW := w) .W8
    (fun x y => if y.slt x then BitVec.allOnes _ else 0) a b h p
    (by have := bits_eq_lanes w; simp only [LaneWidth.bits]; omega)
  unfold cmpgtByteSym
  rw [eval_mkIte, eval_mkCmp]
  simp only [LaneWidth.bits] at hl
  rw [hl, eval_mkBin, eval_mkBin, eval_laneByte ha hp, eval_laneByte hb hp]
  have e : (Sym.lit 0x80).eval env = BitVec.ofNat 64 0x80 := rfl
  have hx : ∀ z : BitVec 8, low .W8 (BinOp.xor.apply .W64 (z.setWidth 64) (BitVec.ofNat 64 0x80)) =
      z ^^^ 0x80#8 := by
    intro z
    revert z; decide +kernel
  rw [e]
  simp only [CmpOp.apply, hx, slt8_eq]
  by_cases hc : ((BitVec.lane 8 p b) ^^^ 0x80#8).ult ((BitVec.lane 8 p a) ^^^ 0x80#8) = true
  · simp only [hc, ↓reduceIte]; rfl
  · simp only [hc]; rfl

/-- `VPCMPGTB`'s lanes. -/
theorem vecOk_cmpgtB {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : some (cmpgtBLanes (vlanes w) la lb) = some r) (ha : VecOk env la a)
    (hb : VecOk env lb b) (h : Width.W8.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp Width.W8.toLaneWidth
      (fun x y => if y.slt x then BitVec.allOnes _ else 0) a b h) := by
  cases hF
  exact vecOk_assemble fun _ hp => eval_cmpgtByteSym ha hb h hp

omit [Kraken.Labels] in
set_option linter.unusedSimpArgs false in
/-- The mask of top bits of lanes of `c` bits, Kraken's fold. -/
theorem signBits_bit {n c : Nat} (x : BitVec n) :
    ∀ (m : Nat) (i : Nat), m ≤ 32 → i < 32 →
      ((List.range m).foldl
        (fun acc i => acc ||| (BitVec.ofBool (x.lane c i).msb).setWidth 32 <<< i) 0#32).getLsbD i =
      (decide (i < m) && (x.lane c i).msb) := by
  intro m
  induction m with
  | zero => intro i _ _; simp
  | succ m ih =>
    intro i hm hi
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      ih i (by omega) hi]
    by_cases h1 : i < m
    · simp [h1, show ¬ i = m by omega, show i < m + 1 by omega]
    · by_cases h2 : i = m
      · subst h2; simp [BitVec.getLsbD_ofBool, hi]
      · simp [h1, h2, show ¬ i < m + 1 by omega]
        intro hle
        have : i - m ≠ 0 := by omega
        simp [BitVec.getLsbD_ofBool, this]

set_option linter.unusedSimpArgs false in
/-- The mask of top bits, the executor's fold. -/
theorem movmskB_bit {w : AvxWidth} {ls : List Sym} {x : BitVec w.bits} (hx : VecOk env ls x) :
    ∀ (m : Nat) (i : Nat), m ≤ 8 * vlanes w → i < 64 →
      (((List.range m).foldl
        (fun acc p => mkBin .or .W64 acc (mkBin .shl .W64 (mkBin .shr .W64 (laneByte ls p) (.lit 7))
          (.lit p))) (.lit 0)).eval env).getLsbD i =
      (decide (i < m) && (x.lane 8 i).msb) := by
  intro m
  induction m with
  | zero => intro i _ _; simp [Sym.eval]
  | succ m ih =>
    intro i hm hi
    have hw := bits_eq_lanes w
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [eval_mkBin, eval_mkBin, eval_mkBin]
    have hb := eval_laneByte hx (k := m) (by omega)
    have hm63 : m < 64 := by cases w <;> simp only [vlanes] at hm <;> omega
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hb, Sym.eval, ih i (by omega) hi]
    rw [shiftCount_lit .W64 7 (by decide), shiftCount_lit .W64 m (by show m < 64; omega)]
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.lane,
      BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last]
    by_cases h1 : i < m
    · simp [h1, show i < m + 1 by omega, show ¬ m ≤ i by omega]
    · by_cases h2 : i = m
      · subst h2
        simp [hi]
      · simp [h1, h2, show ¬ i < m + 1 by omega]
        intro _ _ h
        omega

theorem ok_movmskb {w : AvxWidth} {dst : Reg .W32} {src : AvxReg w} {S S' : SState} {x : Exit}
    {m : MachineData} (p : Std.Rco Int64) (hm : Match env S m)
    (h : VStep.movmskb dst src S = some (S', x)) (hn : 8 * vlanes w ≤ 32) :
    (Kraken.Effects.done ⟨m.setReg dst ((m.zmms.get src).signBits Width.W8.bits), p.upper⟩).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movmskb, Option.bind_eq_bind, Option.bind_eq_some_iff, fall,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨ls, hls, S₁, hS, rfl, rfl⟩ := h
  refine done_fall (hm.setR hS ?_)
  have hx := hm.getV hls
  have hw := bits_eq_lanes w
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold movmskB
  rw [movmskB_bit hx _ i (Nat.le_refl _) hi]
  simp only [ext, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.signBits,
    Width.bits]
  symm
  by_cases h32 : i < 32
  · rw [signBits_bit (m.zmms.get src) _ i (by rw [show w.bits / 8 = 8 * vlanes w by omega]; omega) h32,
      show w.bits / 8 = 8 * vlanes w by omega]
  · have : ¬ i < 8 * vlanes w := by omega
    simp [this]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

set_option linter.unusedSimpArgs false in
/-- The mask of top bits of qwords, the executor's fold. -/
theorem movmskQ_bit {w : AvxWidth} {ls : List Sym} {x : BitVec w.bits} (hx : VecOk env ls x) :
    ∀ (m : Nat) (i : Nat), m ≤ vlanes w → i < 64 →
      ((movmskQ m ls).eval env).getLsbD i = (decide (i < m) && (x.lane 64 i).msb) := by
  intro m
  induction m with
  | zero => intro i _ _; simp [movmskQ, Sym.eval]
  | succ m ih =>
    intro i hm hi
    have hw := bits_eq_lanes w
    have ih' := ih i (by omega) hi
    unfold movmskQ at ih' ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [eval_mkBin, eval_mkBin, eval_mkBin]
    have hb : (vlaneAt ls m).eval env = lane64 x m := (hx m (by omega)).symm
    have hm63 : m < 64 := by cases w <;> simp only [vlanes] at hm <;> omega
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hb, Sym.eval, ih']
    rw [shiftCount_lit .W64 63 (by decide), shiftCount_lit .W64 m (by show m < 64; omega)]
    simp only [BitVec.getLsbD_ushiftRight, getLsbD_lane64, BitVec.lane,
      BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last]
    by_cases h1 : i < m
    · simp [h1, show i < m + 1 by omega, show ¬ m ≤ i by omega]
    · by_cases h2 : i = m
      · subst h2
        simp [hi, lane64]
      · have h3 : ¬ 63 + (i - m) < 64 := by omega
        simp [h1, h2, show ¬ i < m + 1 by omega, lane64, h3]

theorem ok_movmskq {w : AvxWidth} {dst : Reg .W32} {src : AvxReg w} {S S' : SState} {x : Exit}
    {m : MachineData} (p : Std.Rco Int64) (hm : Match env S m)
    (h : VStep.movmskq dst src S = some (S', x)) (hn : vlanes w ≤ 32) :
    (Kraken.Effects.done ⟨m.setReg dst ((m.zmms.get src).signBits Width.W64.bits), p.upper⟩).AllEnv
      env (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movmskq, Option.bind_eq_bind, Option.bind_eq_some_iff, fall,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨ls, hls, S₁, hS, rfl, rfl⟩ := h
  refine done_fall (hm.setR hS ?_)
  have hx := hm.getV hls
  have hw := bits_eq_lanes w
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [movmskQ_bit hx _ i (Nat.le_refl _) hi]
  simp only [ext, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.signBits,
    Width.bits]
  symm
  by_cases h32 : i < 32
  · rw [signBits_bit (m.zmms.get src) _ i (by omega) h32, show w.bits / 64 = vlanes w by omega]
  · have : ¬ i < vlanes w := by omega
    simp [this]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- The executor's test that the first `m` lanes are zero is whether they are. -/
theorem eval_zeroLanes_aux {n : Nat} {ls : List Sym} {x : BitVec n} (hx : VecOk env ls x) :
    ∀ m, 64 * m ≤ n → (zeroLanes m ls).eval env = decide (∀ j < m, lane64 x j = 0) := by
  intro m
  induction m with
  | zero => intro _; simp [zeroLanes, SBool.eval]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    unfold zeroLanes at ih' ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, eval_mkAnd, ih',
      eval_mkCmp, ← hx m (by omega)]
    simp only [CmpOp.apply, low_W64, Sym.eval, Nat.forall_lt_succ_right, Bool.decide_and]
    rfl

/-- **`VPTEST`'s zero test**: the executor's test of the lanes is whether the vector is zero. -/
theorem eval_zeroLanes {n k : Nat} (hk : n = 64 * k) {ls : List Sym} {x : BitVec n}
    (hx : VecOk env ls x) : (zeroLanes k ls).eval env = (x == 0) := by
  rw [eval_zeroLanes_aux hx k (by omega)]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (·.getLsbD (i % 64)) (h (i / 64) (by omega))
    simp only [getLsbD_lane64, Nat.mod_lt _ (by omega : 64 > 0), decide_true, Bool.true_and] at this
    rw [show 64 * (i / 64) + i % 64 = i by omega] at this
    simpa using this
  · rintro rfl j _
    simp [lane64]

omit [Kraken.Labels] in
/-- Bit `k` of a vector is bit `k mod L` of its lane `k / L` of `L` bits. -/
theorem getLsbD_eq_lane {n : Nat} (x : BitVec n) (L k : Nat) (hL : 0 < L) :
    x.getLsbD k = (x.lane L (k / L)).getLsbD (k % L) := by
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', Nat.mod_lt _ hL, decide_true, Bool.true_and,
    show L * (k / L) + k % L = k from Nat.div_add_mod k L]

/-- `VPCMPEQ` of a register with itself: all ones. -/
theorem vecOk_ones {w : AvxWidth} {n : Width} (a : BitVec w.bits)
    (h : n.toLaneWidth.bits < w.bits) (hd : n.toLaneWidth.bits ∣ w.bits) :
    VecOk env (mkLanes (vlanes w) fun _ => .lit 18446744073709551615)
      (BitVec.packedBinOp n.toLaneWidth (fun x y => if x == y then BitVec.allOnes _ else 0) a a h) :=
  VecOk.mkLanes (vlanes w) (bits_eq_lanes w) fun j hj => by
    have hL := laneWidth_bits_pos n.toLaneWidth
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hk : 64 * j + i < w.bits := by have := bits_eq_lanes w; omega
    rw [getLsbD_lane64, decide_eq_true hi, Bool.true_and,
      getLsbD_eq_lane _ n.toLaneWidth.bits _ hL,
      lane_packedBinOp n.toLaneWidth _ a a h _ (Nat.div_lt_div_of_lt_of_dvd hd hk)]
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_allOnes,
      Nat.mod_lt _ hL, decide_true]
    show _ = (BitVec.ofNat 64 18446744073709551615).getLsbD i
    rw [BitVec.getLsbD_ofNat]
    simp [hi]
    rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [hi]

theorem onesSelf_ok {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.onesSelf dst src1 src2 S = some (S', x)) (p : Std.Rco Int64) :
    (src2.interp m p (fun b s => src1.interp s p (fun a s =>
      s.setAvx dst (BitVec.packedBinOp n.toLaneWidth
        (fun x y => if x == y then BitVec.allOnes _ else 0) a b (by cases n <;> cases w <;> decide))
        p (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  cases src1 with
  | mem _ => cases h
  | avx r1 =>
    cases src2 with
    | mem _ => cases h
    | avx r2 =>
      unfold VStep.onesSelf at h
      by_cases hr : r1 = r2
      · subst hr
        simp only [ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨S₁, hS, h⟩ := h
        cases h
        exact hm.writeV hwf hS (vecOk_ones _ (by cases n <;> cases w <;> decide)
          (by cases n <;> cases w <;> decide)) p fun _ hm' => done_fall hm'
      · simp only [hr, ite_false] at h
        cases h

/-- `VPCMPEQQ`'s lanes. -/
theorem vecOk_cmpeq64 {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : some (zipL (vlanes w) cmpeqQ la lb) = some r) (ha : VecOk env la a)
    (hb : VecOk env lb b) (h : Width.W64.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp Width.W64.toLaneWidth
      (fun x y => if x == y then BitVec.allOnes _ else 0) a b h) := by
  cases hF
  refine VecOk.zipL (vlanes w) (bits_eq_lanes w) _
    (fun x y => if x == y then BitVec.allOnes 64 else 0) (fun u v => ?_)
    (fun j hj => lane_packedBinOp .W64 _ a b h j (lt_lanes hj)) ha hb
  unfold cmpeqQ
  rw [eval_mkIte, eval_mkCmp]
  simp only [CmpOp.apply, low_W64]
  split <;> rfl

omit [Kraken.Labels] in
/-- Adding the top bit `2^n` flips it: it takes `2^n` from a value of top bit set and adds it to
one of top bit clear. -/
theorem toNat_add_twoPow {n : Nat} (y : BitVec (n + 1)) :
    (y + BitVec.twoPow (n + 1) n).toNat =
      if 2 ^ n ≤ y.toNat then y.toNat - 2 ^ n else y.toNat + 2 ^ n := by
  have hy := y.isLt
  have hp : (BitVec.twoPow (n + 1) n).toNat = 2 ^ n := by
    rw [BitVec.toNat_twoPow]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [BitVec.toNat_add, hp]
  rw [Nat.pow_succ] at hy ⊢
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

omit [Kraken.Labels] in
/-- The signed order is the unsigned order of the values plus the top bit `2^n`. -/
theorem slt_add_twoPow {n : Nat} (x y : BitVec (n + 1)) :
    y.slt x = (y + BitVec.twoPow (n + 1) n).ult (x + BitVec.twoPow (n + 1) n) := by
  rw [BitVec.slt, BitVec.ult, BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, toNat_add_twoPow,
    toNat_add_twoPow, BitVec.msb_eq_decide, BitVec.msb_eq_decide, Nat.add_sub_cancel, Nat.pow_succ]
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.pow_succ] at hx hy
  generalize 2 ^ n = c at *
  simp only [decide_eq_decide, decide_eq_true_eq]
  split <;> split <;> omega

omit [Kraken.Labels] in
theorem slt64_eq (x y : BitVec 64) :
    y.slt x = (y + BitVec.ofNat 64 0x8000000000000000).ult (x + BitVec.ofNat 64 0x8000000000000000) :=
  slt_add_twoPow (n := 63) x y

/-- `VPCMPGTQ`'s lanes. -/
theorem vecOk_cmpgt64 {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : some (zipL (vlanes w) cmpgtQ la lb) = some r) (ha : VecOk env la a)
    (hb : VecOk env lb b) (h : Width.W64.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp Width.W64.toLaneWidth
      (fun x y => if y.slt x then BitVec.allOnes _ else 0) a b h) := by
  cases hF
  refine VecOk.zipL (vlanes w) (bits_eq_lanes w) _
    (fun x y => if y.slt x then BitVec.allOnes 64 else 0) (fun u v => ?_)
    (fun j hj => lane_packedBinOp .W64 _ a b h j (lt_lanes hj)) ha hb
  unfold cmpgtQ
  rw [eval_mkIte, eval_mkCmp, eval_add64, eval_add64]
  simp only [CmpOp.apply, low_W64]
  rw [show (Sym.lit 0x8000000000000000).eval env = BitVec.ofNat 64 0x8000000000000000 from rfl,
    ← slt64_eq]
  split <;> rfl

omit [Kraken.Labels] in
/-- A value is below `2^(n - 1)` exactly where its top bit is clear. -/
theorem ult_top {n : Nat} (c t : BitVec n) (ht : t.toNat = 2 ^ (n - 1)) : c.ult t = !c.msb := by
  rw [BitVec.msb_eq_decide, BitVec.ult, ht]
  generalize 2 ^ (n - 1) = k
  by_cases h : c.toNat < k <;> simp [h] <;> omega

/-- `VBLENDVPD`'s qword lane: `b` where the mask lane's top bit is set. -/
theorem eval_blendvQ (a b c : Sym) :
    (blendvQ a b c).eval env = if (c.eval env).msb then b.eval env else a.eval env := by
  unfold blendvQ
  rw [eval_mkIte, eval_mkCmp]
  simp only [CmpOp.apply, low_W64]
  rw [ult_top _ ((Sym.lit 0x8000000000000000).eval env) rfl]
  by_cases hc : (c.eval env).msb <;> simp [hc]

/-- `VBLENDVPS`'s dword: `b` where the mask dword's top bit is set. -/
theorem eval_blendvD (a b c : Sym) :
    ((blendvD a b c).eval env).setWidth 32 = if ((c.eval env).setWidth 32).msb then
      (b.eval env).setWidth 32 else (a.eval env).setWidth 32 := by
  unfold blendvD
  have e : CmpOp.ult.apply .W32 (c.eval env) ((Sym.lit 0x80000000).eval env) =
      !((c.eval env).setWidth 32).msb := ult_top (n := 32) _ _ rfl
  rw [eval_mkIte, eval_mkCmp, e]
  by_cases hc : ((c.eval env).setWidth 32).msb <;> simp [hc]

omit [Kraken.Labels] in
/-- Lane `i` of `BitVec.blendVariable`: that of `b` where the mask lane's top bit is set. -/
theorem lane_blendVariable {w : AvxWidth} (laneW : LaneWidth) (a b mask : BitVec w.bits)
    (h : laneW.bits ≤ w.bits) (i : Nat) (hi : i < w.bits / laneW.bits) :
    (BitVec.blendVariable laneW a b mask h).lane laneW.bits i =
      if (mask.lane laneW.bits i).msb then b.lane laneW.bits i else a.lane laneW.bits i :=
  lane_ofLanes w laneW _ h i hi

/-- `VBLENDVPD`'s and `VBLENDVPS`'s lanes. -/
theorem vecOk_blendvLanes {w : AvxWidth} {n : Width} {la lb lc r : List Sym}
    {a b c : BitVec w.bits} (hF : blendvLanes n (vlanes w) la lb lc = some r) (ha : VecOk env la a)
    (hb : VecOk env lb b) (hc : VecOk env lc c) (h : n.toLaneWidth.bits ≤ w.bits) :
    VecOk env r (BitVec.blendVariable n.toLaneWidth a b c h) := by
  have hk := bits_eq_lanes w
  cases n <;> simp only [blendvLanes, Option.some.injEq, reduceCtorEq] at hF
  case W32 =>
    subst hF
    refine VecOk.ofDwords (vlanes w) hk fun k hk' => ?_
    rw [eval_blendvD, ← ha.dw32 (by omega), ← hb.dw32 (by omega), ← hc.dw32 (by omega)]
    exact lane_blendVariable .W32 a b c h k (lt_dwords hk')
  case W64 =>
    subst hF
    exact VecOk.zip3L (vlanes w) hk blendvQ (fun x y z => if z.msb then y else x) eval_blendvQ
      (fun j hj => lane_blendVariable .W64 a b c h j (lt_lanes hj)) ha hb hc

/-- **`VBLENDVPD` and `VBLENDVPS`** (`src2` read first, then `src1`, the mask a register) are sound
when the lanes they compute are those of their value `f a b mask`. -/
theorem blendv_ok {w : AvxWidth} (f : w.type → w.type → w.type → w.type)
    {F : List Sym → List Sym → List Sym → Option (List Sym)}
    (hF : ∀ (la lb lc r : List Sym) (a b c : w.type), F la lb lc = some r → VecOk env la a →
      VecOk env lb b → VecOk env lc c → VecOk env r (f a b c))
    {dst : AvxDst w} {src1 src2 : AvxRegOrMem w} {mask : AvxReg w} {S S' : SState} {x : Exit}
    {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.blendv F dst src1 src2 mask S = some (S', x)) (p : Std.Rco Int64) :
    (src2.interp m p (fun b s => src1.interp s p (fun a s =>
      s.setAvx dst (f a b (s.zmms.get mask)) p (fun m' => .done ⟨m', p.upper⟩)))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.blendv, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨lb, hb, la, ha, lc, hc, r, hr, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf hb p fun b hb' => hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (hF la lb lc r a b _ hr ha' hb' (hm.getV hc)) p fun _ hm' => done_fall hm'

/-! ## Every vector instruction -/

omit [Kraken.Labels] in
/-- A vector of `n` lanes is zero when each lane is. -/
theorem eq_zero_iff_lanes {n : Nat} (x : BitVec (64 * n)) :
    x = 0#(64 * n) ↔ ∀ j < n, lane64 x j = 0#64 := by
  constructor
  · rintro rfl j _
    simp [lane64]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hj : i / 64 < n := by omega
    have := congrArg (fun v => v.getLsbD (i % 64)) (h _ hj)
    simp only [getLsbD_lane64, show i % 64 < 64 by omega, decide_true, Bool.true_and,
      show 64 * (i / 64) + i % 64 = i by omega, BitVec.getLsbD_zero] at this
    simp [this]

/-- A conjunction's value is the conjuncts' `all`. -/
theorem eval_foldr_and (P : Nat → SBool) (l : List Nat) :
    (l.foldr (fun j acc => SBool.and (P j) acc) (.lit true)).eval env = l.all fun j => (P j).eval env := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.foldr_cons, SBool.eval, ih, List.all_cons]

/-- **`allZero` of a vector's lanes** is its zero test. -/
theorem eval_allZero {k : Nat} (n : Nat) (hk : k = 64 * n) {ls : List Sym} {x : BitVec k}
    (h : VecOk env ls x) : (allZero n ls).eval env = (x == 0#k) := by
  subst hk
  unfold allZero
  rw [eval_foldr_and, Bool.eq_iff_iff, List.all_eq_true, beq_iff_eq, eq_zero_iff_lanes]
  simp only [List.mem_range, SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [h j (by omega)]

/-- **`VPTEST`** is sound: its flags are Kraken's. -/
theorem ok_ptest {w : AvxWidth} {a b : AvxRegOrMem w} {S S' : SState} {x : Exit} {m : MachineData}
    (hwf : env.WFRo) (hm : Match env S m) (h : VStep.ptest a b S = some (S', x)) (p : Std.Rco Int64) :
    (b.interp m p (fun vb s => a.interp s p (fun va s =>
      (fun m' => Kraken.Effects.done ⟨m', p.upper⟩)
        { s with status := { cf := ~~~va &&& vb == 0, pf := false, af := false,
                             zf := va &&& vb == 0, sf := false, of := false } }))).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.ptest, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨lb, hb, la, ha, rfl, rfl⟩ := h
  have hk := bits_eq_lanes w
  exact hm.readV hwf hb p fun vb hvb => hm.readV hwf ha p fun va hva =>
    done_fall (hm.setFlags _ ⟨fun c hc => by
        cases hc; exact (eval_allZero _ hk (vecOk_andn _ hk hva hvb)).symm,
      fun c hc => by cases hc; exact (eval_allZero _ hk (vecOk_and _ hk hva hvb)).symm,
      fun c hc => by cases hc; rfl, fun c hc => by cases hc; rfl⟩)

/-- The bitwise operations' lanes, as the executor's shapes read them. -/
theorem vecOk_zip {w : AvxWidth} (f : Sym → Sym → Sym) (g : w.type → w.type → w.type)
    (hfg : ∀ (la lb : List Sym) (a b : w.type), VecOk env la a → VecOk env lb b →
      VecOk env (zipL (vlanes w) f la lb) (g a b)) :
    ∀ (la lb r : List Sym) (a b : w.type), some (zipL (vlanes w) f la lb) = some r →
      VecOk env la a → VecOk env lb b → VecOk env r (g a b) := by
  intro la lb r a b hr ha hb
  cases hr
  exact hfg la lb a b ha hb

/-- **Every vector instruction is sound.** -/
theorem stepAvx_ok {w : AvxWidth} (op : AvxOperation w) : AvxOk env op := by
  intro S S' x m p hwf hm h
  have hk := bits_eq_lanes w
  cases op with
  | vmovups dst src | vmovdqu dst src | vmovdqu32 dst src | vmovupd dst src =>
    exact ok_vmov false hwf hm h p
  | vmovaps dst src | vmovdqa dst src | vmovdqa32 dst src | vmovapd dst src
  | vmovntdq dst src => exact ok_vmov true hwf hm h p
  | movups dst src | movdqu dst src => exact ok_vmovL false hwf hm h p
  | movaps dst src | movdqa dst src => exact ok_vmovL true hwf hm h p
  | vmovIn n dst src => exact ok_vmovIn n hwf hm h p
  | movIn n dst src => exact ok_vmovInL n hwf hm h p
  | vmovOut n dst src | movOut n dst src => exact ok_vmovOut n hwf hm h p
  | vmovq dst src => exact ok_vmovq p hm h
  | @vpextr n dw dst src imm =>
    cases n <;> cases dw <;> first | exact ok_pextrq hwf hm h p | exact ok_pextrd hwf hm h p | cases h
  | vzeroupper =>
    cases h
    exact done_fall hm.zeroUpper
  | vpxor dst src1 src2 =>
    change (match VStep.xorSelf dst src1 src2 S with
      | some r => some r
      | none => VStep.vex2 _ dst src1 src2 S) = some (S', x) at h
    cases hx : VStep.xorSelf dst src1 src2 S with
    | some r =>
      rw [hx] at h
      cases h
      exact xorSelf_ok hwf hm hx p
    | none =>
      rw [hx] at h
      exact vex2_ok (· ^^^ ·) (vecOk_zip _ _ fun _ _ _ _ ha hb => vecOk_xor _ hk ha hb) hwf hm h p
  | vpand dst src1 src2 =>
    exact vex2_ok (· &&& ·) (vecOk_zip _ _ fun _ _ _ _ ha hb => vecOk_and _ hk ha hb) hwf hm h p
  | vpor dst src1 src2 =>
    exact vex2_ok (· ||| ·) (vecOk_zip _ _ fun _ _ _ _ ha hb => vecOk_or _ hk ha hb) hwf hm h p
  | vpandn dst src1 src2 =>
    exact vex2_ok (fun a b => ~~~a &&& b)
      (vecOk_zip _ _ fun _ _ _ _ ha hb => vecOk_andn _ hk ha hb) hwf hm h p
  | pxor dst src =>
    exact leg2_ok (· ^^^ ·) (vecOk_zip _ _ fun _ _ _ _ ha hb => vecOk_xor _ hk ha hb) hwf hm h p
  | pand dst src =>
    exact leg2_ok (· &&& ·) (vecOk_zip _ _ fun _ _ _ _ ha hb => vecOk_and _ hk ha hb) hwf hm h p
  | por dst src =>
    exact leg2_ok (· ||| ·) (vecOk_zip _ _ fun _ _ _ _ ha hb => vecOk_or _ hk ha hb) hwf hm h p
  | vxorp n dst src1 src2 =>
    change (match VStep.xorSelf dst src1 src2 S with
      | some r => some r
      | none => VStep.vex2 _ dst src1 src2 S) = some (S', x) at h
    cases hx : VStep.xorSelf dst src1 src2 S with
    | some r =>
      rw [hx] at h
      cases h
      exact xorSelf_ok hwf hm hx p
    | none =>
      rw [hx] at h
      exact vex2_ok (· ^^^ ·) (vecOk_zip _ _ fun _ _ _ _ ha hb => vecOk_xor _ hk ha hb) hwf hm h p
  | pandn dst src =>
    exact leg2_ok (fun b a => ~~~b &&& a)
      (vecOk_zip _ _ fun _ _ _ _ ha hb => vecOk_andn _ hk ha hb) hwf hm h p
  | vpermd dst src1 src2 =>
    exact vex2_ok (fun a b => BitVec.ofLanes w .W32
        (fun i => b.lane 32 ((a.lane 32 i).toNat % (w.bits / 32)))
        (by have := bits_ge_64 w; simp only [LaneWidth.bits]; omega))
      (fun _ _ _ _ _ hr ha hb => vecOk_permd hr ha hb _) hwf hm h p
  | vpsra n dst src count =>
    cases n with
    | W32 => exact ok_vsrad hwf hm h p _
    | _ => cases h
  | @vpmovsx n m sw dst src =>
    cases n <;> cases m <;> first | exact ok_pmovsxdq hm h p | cases h
  | vpalignr dst src1 src2 imm =>
    exact vex2i_ok (fun k a b => BitVec.alignBytes a b k)
      (fun k _ _ _ _ _ hr ha hb => by cases hr; exact vecOk_alignB ha hb k) hwf hm h p
  | vpsrldq dst src imm => exact ok_vsrldq hwf hm h p
  | vpmull n dst src1 src2 =>
    exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_mulLanes hr ha hb _) hwf hm h p
  | vpmaxu n dst src1 src2 =>
    cases n with
    | W32 => exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_maxu32 hr ha hb _) hwf hm h p
    | _ => cases h
  | vpsub n dst src1 src2 =>
    exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_subLanes hr ha hb _) hwf hm h p
  | vpcmpgt n dst src1 src2 =>
    cases n with
    | W8 => exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_cmpgtB hr ha hb _) hwf hm h p
    | W64 => exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_cmpgt64 hr ha hb _) hwf hm h p
    | _ => cases h
  | vblendvp n dst src1 src2 mask =>
    exact blendv_ok _ (fun _ _ _ _ _ _ _ hr ha hb hc => vecOk_blendvLanes hr ha hb hc _) hwf hm h p
  | vpadd n dst src1 src2 =>
    exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_addLanes hr ha hb _) hwf hm h p
  | padd n dst src =>
    exact leg2_ok _ (fun _ _ _ _ _ hr hb ha => vecOk_addLanes hr hb ha _) hwf hm h p
  | vpternlogd dst src2 src3 imm => exact ok_ternlog hwf hm h p
  | vpror n dst src imm =>
    exact vex1i_ok (fun k a => a.mapLanes n.toLaneWidth (·.rotateRight (k.toNat % n.bits)))
      (fun _ _ _ _ hr ha => vecOk_rorLanes hr ha _) hwf hm h p
  | vpsll n dst src count => exact ok_vshift true n hwf hm h p _
  | vpsrl n dst src count => exact ok_vshift false n hwf hm h p _
  | psll n dst count => exact ok_lshift true n hwf hm h p _
  | psrl n dst count => exact ok_lshift false n hwf hm h p _
  | vpshufb dst src1 src2 =>
    refine vex2_ok (fun a mk => a.shuffleBytes mk) (fun la lm r a mk hr ha hmk => ?_) hwf hm h p
    cases hr
    unfold shufLanes
    cases hl : litLanes (mkLanes (vlanes w) (vlaneAt lm)) with
    | some ms => exact vecOk_shuffleBytes ha hmk hl
    | none => exact vecOk_shuffleBytesSym ha hmk
  | pshufb dst src => exact ok_pshufb hwf hm h p
  | pshufd dst src imm =>
    exact leg1i_ok (fun k a => a.shuffleDwords k)
      (fun k _ _ _ hr ha => by cases hr; exact vecOk_shuffleDwords k ha) hwf hm h p
  | vpshufd dst src imm =>
    exact vex1i_ok (fun k a => a.shuffleDwords k)
      (fun k _ _ _ hr ha => by cases hr; exact vecOk_shuffleDwords k ha) hwf hm h p
  | vpclmulqdq dst src1 src2 imm =>
    exact vex2i_ok (fun k a b => a.clmulQwords b k)
      (fun k _ _ _ _ _ hr ha hb => by cases hr; exact vecOk_clmulQwords k ha hb) hwf hm h p
  | pclmulqdq dst src imm =>
    exact leg2i_ok (fun k a b => a.clmulQwords b k)
      (fun k _ _ _ _ _ hr ha hb => by cases hr; exact vecOk_clmulQwords k ha hb) hwf hm h p
  | vpunpckl n dst src1 src2 =>
    exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_unpackLanes hr ha hb _) hwf hm h p
  | vpunpckh n dst src1 src2 =>
    exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_unpackLanes hr ha hb _) hwf hm h p
  | vpermq dst src imm | vpermpd dst src imm =>
    exact vex1i_ok (fun k a => a.permuteQwords k)
      (fun k _ _ _ hr ha => by cases hr; exact vecOk_permuteQwords k ha) hwf hm h p
  | vshufp n dst src1 src2 imm =>
    cases n with
    | W32 =>
      exact vex2i_ok (fun k a b => BitVec.shufflePairs .W32 a b k)
        (fun k _ _ _ _ _ hr ha hb => by cases hr; exact vecOk_shufps k ha hb) hwf hm h p
    | _ => cases h
  | vpblend n dst src1 src2 imm =>
    exact vex2i_ok (fun k a b => BitVec.blend n.toLaneWidth a b k)
      (fun _ _ _ _ _ _ hr ha hb => vecOk_blendLanes hr ha hb _) hwf hm h p
  | vpbroadcast n dst src =>
    cases n with
    | W64 => exact ok_bcastq hwf hm h p _
    | W32 => exact ok_bcastd hwf hm h p _
    | W16 => exact ok_bcastw hwf hm h p _
    | W8 => exact ok_bcastb hwf hm h p _
  | vpcmpeq n dst src1 src2 =>
    unfold stepAvx at h
    simp only [] at h
    cases hx : VStep.onesSelf dst src1 src2 S with
    | some r =>
      rw [hx] at h
      cases h
      exact onesSelf_ok (n := n) hwf hm hx p
    | none =>
      rw [hx] at h
      cases n with
      | W8 => exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_cmpeqB hr ha hb _) hwf hm h p
      | W32 => exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_cmpeq32 hr ha hb _) hwf hm h p
      | W64 => exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_cmpeq64 hr ha hb _) hwf hm h p
      | _ => cases h
  | vinsertf128 dst src1 src2 imm => exact ok_ins128 hwf hm h p _
  | vmovmsk n dst src =>
    cases n with
    | W8 =>
      cases w with
      | W128 => exact ok_movmskb p hm h (by decide)
      | W256 => exact ok_movmskb p hm h (by decide)
      | W512 => cases h
    | W64 => cases w <;> exact ok_movmskq p hm h (by decide)
    | _ => cases h
  | vperm2i128 dst src1 src2 imm =>
    exact vex2i_ok (fun k a b => a.permute2Halves b k)
      (fun k _ _ _ _ _ hr ha hb => by cases hr; exact vecOk_perm2 k ha hb) hwf hm h p
  | vperm2f128 dst src1 src2 imm =>
    exact vex2i_ok (fun k a b => a.permute2Halves b k)
      (fun k _ _ _ _ _ hr ha hb => by cases hr; exact vecOk_perm2 k ha hb) hwf hm h p
  | vunpcklp n dst src1 src2 =>
    exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_unpackLanes hr ha hb _) hwf hm h p
  | vunpckhp n dst src1 src2 =>
    exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_unpackLanes hr ha hb _) hwf hm h p
  | vblendp n dst src1 src2 imm =>
    exact vex2i_ok (fun k a b => BitVec.blend n.toLaneWidth a b k)
      (fun _ _ _ _ _ _ hr ha hb => vecOk_blendLanes hr ha hb _) hwf hm h p
  | vmovlhps dst src1 src2 =>
    exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_unpackLanes hr ha hb _) hwf hm h p
  | vmovsLoad n dst src => exact ok_vmovIn n (src := .mem src) hwf hm h p
  | vmovsStore n dst src => exact ok_vmovOut n (dst := .mem dst) hwf hm h p
  | vmovlpsStore dst src => exact ok_vmovOut .W64 (dst := .mem dst) hwf hm h p
  | vmovsMerge n dst src1 src2 =>
    cases n with
    | W64 => exact ok_movsMerge p hm h
    | _ => cases h
  | vpmuludq dst src1 src2 => exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_muludq hr ha hb _) hwf hm h p
  | vpsllv n dst src counts =>
    cases n with
    | W64 => exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_sllv hr ha hb _) hwf hm h p
    | _ => cases h
  | vpsrlv n dst src counts =>
    cases n with
    | W64 => exact vex2_ok _ (fun _ _ _ _ _ hr ha hb => vecOk_srlv hr ha hb _) hwf hm h p
    | _ => cases h
  | vpmaskmovLoad n dst mask src =>
    cases n with
    | W64 => exact ok_maskLoad hwf hm h p
    | _ => cases h
  | vbroadcastsd dst src => exact ok_bcastq hwf hm h p _
  | vmovddup dst src => exact ok_bcastq hwf hm h p _
  | @vpinsr n sw dst src1 src2 imm =>
    cases n <;> cases sw <;> first | exact ok_pinsrq hwf hm h p | exact ok_pinsrd hwf hm h p | cases h
  | vinserti128 dst src1 src2 imm => exact ok_ins128 hwf hm h p _
  | vextracti128 dst src imm | vextractf128 dst src imm => exact ok_ext128 hwf hm h p
  | vptest a b => exact ok_ptest hwf hm h p
  | _ => cases h

end

end NativeRustcX64.Sym
