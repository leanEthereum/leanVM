module

public import ProverX64V3Clmul.Shim.DecodeOp.Cuts
public import ProverX64V3Clmul.Shim.DecodeOp.Spec
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# `decode_op`: its precondition, its end, and what a leaf reads

- `Pre`: the stack (`88` bytes below RSP for the pushes and the red zone), the 48-byte result at
  RDI, the 96-byte record at RSI, the jump table `.LJTI20_0` placed (`TableAt`), the four apart
  but the two read-only ones;
- `Final`: the return with RSP past the return address, the callee-saved registers, memory changed
  only in the result, the frame and memory that was not data memory, and `StatusOpAt` of
  `decodeOp` on the record's words;
- `rec_load`: a load of the record at a cut is the entry's word; `exit_final`: a `ret` leaf is
  `Final`, given the result; `byte_find`, `u32_find`, `u64_find`: the result's bytes a leaf's
  writes give.
-/

namespace ProverX64V3Clmul.Shim.DecodeOp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.End
open ProverAsm.Runtime (wordOf WordAt wordAt_of_digits)
open ProverAsm.Runtime.LibcWitness (wordOf_eq_ofBytes wordOf_lt wordAt_of_byteOf)

@[expose] public section

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ ↦ False

/-- No heap part of the frame. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The cuts' regions. -/
def stdRs : List (Nat × Nat) :=
  [(17, frameSize + 8), (Reg64.rdi.idx, 48), (Reg64.rsi.idx, 96), (18, 24)]


section
variable [Host]

/-- The jump table's address. -/
def tab : BitVec 64 := (Kraken.label! tableLabel).toBitVec

/-- **The jump table** `.LJTI20_0` in `d`: data memory, not wrapping, its `j`th `i32` the offset of
arm `j`'s address (the code placed at `k`) from the table. -/
def TableAt (d : DataMem) (k : Nat) : Prop :=
  Mapped d tab 24 ∧ NoWrap tab 24 ∧ ∀ j (h : j < 6), ∃ v : BitVec 32,
    BytesAt d (tab + BitVec.ofNat 64 (4 * j))
      ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
    tab + v.signExtend 64 = (Host.addrOf (k + armAt[j])).toBitVec

/-- The frame's base: `88` below the entry's RSP. -/
def fbase (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 frameSize

/-- The result's address. -/
def out (m : MachineData) : BitVec 64 := m.regs.get64 .rdi

/-- The record's address. -/
def recA (m : MachineData) : BitVec 64 := m.regs.get64 .rsi

/-- **`decode_op(out, rec)`'s precondition** at the entry `m`, its code at `k`. -/
structure Pre (k : Nat) (m : MachineData) : Prop where
  stack : StackOk m frameSize
  outMap : Mapped m.dmem (out m) 48
  outNw : NoWrap (out m) 48
  recMap : Mapped m.dmem (recA m) 96
  recNw : NoWrap (recA m) 96
  table : TableAt m.dmem k
  frameOut : Apart (fbase m) (frameSize + 8) (out m) 48
  frameRec : Apart (fbase m) (frameSize + 8) (recA m) 96
  frameTab : Apart (fbase m) (frameSize + 8) tab 24
  outRec : Apart (out m) 48 (recA m) 96
  outTab : Apart (out m) 48 tab 24

/-- The record's words at the entry. -/
def w (m : MachineData) (j : Nat) : Nat := fieldOf m.dmem (recA m) j

/-- **`decode_op`'s end**: the return, RSP past the return address, the callee-saved registers and
data memory kept, memory changed only in the result, the frame and memory that was not data
memory, and the result `decodeOp`'s on the record's words. -/
def Final (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Saved m st.data ∧
    SameOutside m.dmem st.data.dmem (fun a ↦ InRange (out m) 48 a ∨
      InRange (fbase m) frameSize a ∨ Unm m a) ∧
    StatusOpAt st.data.dmem (out m) (ProverAsm.Model.Shim.decodeOp ((List.range 12).map (w m)))

variable {k : Nat} {m0 : MachineData}

theorem Pre.fbase_toNat (h : Pre k m0) : (fbase m0).toNat = (rspOf m0).toNat - frameSize := by
  have := h.stack.1
  unfold fbase
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## A cut's regions -/

variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {s : MachineState}

omit [Host] in
theorem regions_std (hrs : A.rs = stdRs) (hfx : Fixed m0 frameSize g) (d : MachineData)
    (ret : BitVec 64) :
    (A.env g d ret).regions = [(fbase m0, frameSize + 8), (out m0, 48), (recA m0, 96), (g 18, 24)] := by
  show A.regions g = _
  unfold Cut.regions
  rw [hrs]
  simp only [stdRs, List.map_cons, List.map_nil]
  rw [hfx.regs .rdi, hfx.regs .rsi, hfx.base_eq]
  rfl

omit [Host] in
theorem base1 (hrs : A.rs = stdRs) (hfx : Fixed m0 frameSize g) (d : MachineData) (ret : BitVec 64) :
    (A.env g d ret).regions[1]? = some (out m0, 48) := by
  rw [regions_std hrs hfx]
  rfl

/-- **A byte apart from the frame, data memory at the entry, at a cut is the entry's.** -/
theorem kept_of (h : Pre k m0) (hrs : A.rs = stdRs)
    (hdirty : A.dirty.all (· == (0, 0, frameSize)) = true)
    (hA : At2 k m0 frameSize NoOut NoH A P g s) {a : BitVec 64} {n : Nat}
    (hap : Apart (fbase m0) (frameSize + 8) a n) (hnw : NoWrap a n) (hmap : Mapped m0.dmem a n)
    {i : Nat} (hi : i < n) :
    s.data.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  refine hA.frame _ fun hq ↦ ?_
  rcases hq with hq | hq | hq | hq
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hq
    obtain rfl := beq_iff_eq.mp (List.all_eq_true.mp hdirty q hq)
    rw [show (A.envAt k g s.data).regions = _ from regions_std hrs hA.fixed s.data _] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have := h.fbase_toNat
    have := h.stack.2.1
    unfold Apart at hap
    unfold NoWrap at hnw
    simp only at h1 h2
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  · exact hq
  · exact hq
  · unfold Unm at hq
    have := hmap i hi
    rw [Option.isNone_iff_eq_none.mp hq] at this
    cases this

/-- **A record's byte at a cut is the entry's.** -/
theorem rec_kept (h : Pre k m0) (hrs : A.rs = stdRs)
    (hdirty : A.dirty.all (· == (0, 0, frameSize)) = true)
    (hA : At2 k m0 frameSize NoOut NoH A P g s) {i : Nat} (hi : i < 96) :
    s.data.dmem.get? (recA m0 + BitVec.ofNat 64 i) = m0.dmem.get? (recA m0 + BitVec.ofNat 64 i) :=
  kept_of h hrs hdirty hA h.frameRec h.recNw h.recMap hi

omit [Host] in
theorem load8' [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 8 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- **A load of the record's word `j` at a cut** is the entry's word. -/
theorem rec_load (h : Pre k m0) (hrs : A.rs = stdRs) (hdirty : A.dirty.all (· == (0, 0, frameSize)) = true)
    (hA : At2 k m0 frameSize NoOut NoH A P g s) {j : Nat} (hj : j < 12) :
    (Sym.load 2 (8 * j) 8).eval (A.envAt k g s.data) = BitVec.ofNat 64 (w m0 j) := by
  show (A.envAt k g s.data).load 2 (8 * j) 8 = _
  have hb : (A.envAt k g s.data).base 2 = recA m0 := by
    refine Env.base_eq (n := 96) ?_
    rw [show (A.envAt k g s.data).regions = _ from regions_std hrs hA.fixed s.data _]
    rfl
  rw [load8', hb]
  unfold w fieldOf
  congr 1
  exact ProverAsm.Runtime.wordOf_congr fun t ht ↦ by
    show s.data.dmem.get? _ = _
    rw [addr_add, rec_kept h hrs hdirty hA (by omega)]

omit [Host] in
theorem w_lt (m : MachineData) (j : Nat) : w m j < 2 ^ 64 := wordOf_lt _ _

/-! ## The end -/

/-- **A `ret` leaf is `decode_op`'s end**, given the result's bytes. -/
theorem exit_final (h : Pre k m0) (hrs : A.rs = stdRs) (hdirty : A.dirty.all (· == (0, 0, frameSize)) = true)
    (hA : At2 k m0 frameSize NoOut NoH A P g s) {S : SState} {st' : MachineState} {a : Sym}
    (hm : Match (A.envAt k g s.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g s.data)))
    (hok : exitOk frameSize A.toCut S a [(0, 0, frameSize), (1, 0, 48)] = true)
    (hpost : StatusOpAt st'.data.dmem (out m0)
      (ProverAsm.Model.Shim.decodeOp ((List.range 12).map (w m0)))) :
    Final m0 st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  refine ⟨h1, h2, h3, h4.mono fun q hq ↦ ?_, hpost⟩
  rcases hq with hq | hq | hq | hq
  · obtain ⟨c, hc, b, sz, hb, hlo, hhi⟩ := hq
    replace hc : c = (0, 0, frameSize) ∨ c = (0, 0, frameSize) ∨ c = (1, 0, 48) := by
      rcases List.mem_append.mp hc with hc | hc
      · exact .inl (beq_iff_eq.mp (List.all_eq_true.mp hdirty c hc))
      · simpa using hc
    rw [show (A.envAt k g s.data).regions = _ from regions_std hrs hA.fixed s.data _] at hb
    have := h.fbase_toNat
    have := h.stack.1
    have := h.stack.2.1
    have hnwo := h.outNw
    unfold NoWrap at hnwo
    rcases hc with rfl | rfl | rfl <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, -⟩ := hb <;> simp only at hlo hhi
    · exact .inr (.inl (by rw [inRange_iff (by omega)]; omega))
    · exact .inr (.inl (by rw [inRange_iff (by omega)]; omega))
    · exact .inl (by rw [inRange_iff (by omega)]; omega)
  · exact hq.elim
  · exact hq.elim
  · exact .inr (.inr hq)

/-! ## The result's bytes -/

omit [Host] in
theorem byte_find [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 48)) {o : Nat} (ho : o < 48) {v : Sym}
    {t : Nat} (hf : findWrite 1 o S.mem = some (v, t)) :
    d.dmem.get? (b + BitVec.ofNat 64 o) = some (byteOf (v.eval env) t) := by
  rw [hm.mem 1 b 48 hr o ho]
  unfold memByte
  rw [hf]

omit [Host] in
theorem byteAt_find [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 48)) {o : Nat} (ho : o < 48) {v : Sym}
    {t : Nat} (hf : findWrite 1 o S.mem = some (v, t)) :
    byteAt d.dmem b o = (byteOf (v.eval env) t).toNat := by
  unfold byteAt
  rw [byte_find hm hr ho hf]
  rfl

omit [Host] in
theorem digit_eq (x : Nat) (s i : Nat) (hi : i < 4) :
    (x / 2 ^ (8 * s) % 2 ^ 32) / 256 ^ i % 256 = x / 2 ^ (8 * (s + i)) % 256 := by
  have h32 : (2 : Nat) ^ 32 = 256 ^ i * (256 * 2 ^ (24 - 8 * i)) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [h32, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul,
    show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul],
    ← Nat.pow_add, Nat.mul_add]

omit [Host] in
/-- **A `u32` of the result** from a write of `v` covering it, at `v`'s byte `s`. -/
theorem u32_find [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 48)) {o : Nat} (ho : o + 4 ≤ 48) {v : Sym}
    {s : Nat} (hf : ∀ i < 4, findWrite 1 (o + i) S.mem = some (v, s + i)) :
    u32At d.dmem b o = (v.eval env).toNat / 2 ^ (8 * s) % 2 ^ 32 := by
  unfold u32At
  refine (wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_).2
  rw [addr_add, byte_find hm hr (by omega) (hf i hi)]
  congr 1
  unfold byteOf
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  exact (digit_eq _ _ _ hi).symm

omit [Host] in
/-- **A `u64` of the result** from an 8-byte write of `v`. -/
theorem u64_find [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 48)) {o : Nat} (ho : o + 8 ≤ 48) {v : Sym}
    (hf : ∀ i < 8, findWrite 1 (o + i) S.mem = some (v, i)) :
    u64At d.dmem b o = (v.eval env).toNat := by
  unfold u64At
  refine (wordAt_of_byteOf fun i hi ↦ ?_).2
  simp only [List.length_map, List.length_range] at hi
  rw [addr_add, byte_find hm hr (by omega) (hf i hi)]
  simp

omit [Host] in
/-- **An error leaf**: the tag `0xff` and the status `1`. -/
theorem err_post [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 48))
    (hf0 : findWrite 1 0 S.mem = some (.lit 255, 0))
    (hf4 : ∀ i < 4, findWrite 1 (4 + i) S.mem = some (.lit 1, 0 + i)) {r : Except Nat ProverAsm.Model.Execute.Op}
    (hr' : r = .error ProverAsm.Model.Shim.badInput) : StatusOpAt d.dmem b r := by
  subst hr'
  refine ⟨?_, ?_⟩
  · rw [byteAt_find hm hr (by decide) hf0]
    show (byteOf (BitVec.ofNat 64 255) 0).toNat = 255
    decide
  · rw [u32_find hm hr (by decide) hf4]
    show (BitVec.ofNat 64 1).toNat / 2 ^ (8 * 0) % 2 ^ 32 = 1
    decide


end

/-! ## The conditions and values a leaf has -/

theorem eval_not [Kraken.Labels] (env : Env) (b : SBool) : (SBool.not b).eval env = !b.eval env := rfl

theorem eval_and [Kraken.Labels] (env : Env) (b c : SBool) :
    (SBool.and b c).eval env = (b.eval env && c.eval env) := rfl

theorem eval_eq0 [Kraken.Labels] (env : Env) (a : Sym) :
    (SBool.cmp .eq .W64 a (.lit 0)).eval env = decide ((a.eval env).toNat = 0) := by
  show (low .W64 (a.eval env) == low .W64 (BitVec.ofNat 64 0)) = _
  rw [low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rfl

theorem eval_eqn [Kraken.Labels] (env : Env) (a : Sym) {n : Nat} (hn : n < 2 ^ 64) :
    (SBool.cmp .eq .W64 a (.lit n)).eval env = decide ((a.eval env).toNat = n) := by
  show (low .W64 (a.eval env) == low .W64 (BitVec.ofNat 64 n)) = _
  rw [low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem toNat_shr32 [Kraken.Labels] (env : Env) (a : Sym) :
    ((Sym.bin .shr .W64 a (.lit 32)).eval env).toNat = (a.eval env).toNat / 2 ^ 32 := by
  show (BinOp.apply .shr .W64 (a.eval env) (BitVec.ofNat 64 32)).toNat = _
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, ext_W64, low_W64, hs]
  show ((a.eval env) >>> 32).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem eval_or [Kraken.Labels] (env : Env) (a b : Sym) :
    ((Sym.bin .or .W64 a b).eval env).toNat = (a.eval env).toNat ||| (b.eval env).toNat := by
  show (BinOp.apply .or .W64 (a.eval env) (b.eval env)).toNat = _
  simp only [BinOp.apply, ext_W64, low_W64, BitVec.toNat_or]

theorem or_lt_iff {x y : Nat} : x ||| y < 2 ^ 32 ↔ x < 2 ^ 32 ∧ y < 2 ^ 32 :=
  ⟨fun h ↦ ⟨lt_of_le_of_lt Nat.left_le_or h, lt_of_le_of_lt Nat.right_le_or h⟩,
    fun h ↦ Nat.or_lt_two_pow h.1 h.2⟩

theorem or_shr_zero {x y : Nat} : (x ||| y) / 2 ^ 32 = 0 ↔ x / 2 ^ 32 = 0 ∧ y / 2 ^ 32 = 0 := by
  simp only [Nat.div_eq_zero_iff, show (2 : Nat) ^ 32 ≠ 0 by decide, false_or]
  exact or_lt_iff

theorem eval_ult [Kraken.Labels] (env : Env) (a : Sym) {n : Nat} (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 a (.lit n)).eval env = decide ((a.eval env).toNat < n) := by
  show ((low .W64 (a.eval env)).ult (low .W64 (BitVec.ofNat 64 n))) = _
  rw [low_W64, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem toNat_trunc32 [Kraken.Labels] (env : Env) (a : Sym) :
    ((Sym.un .trunc .W32 a).eval env).toNat = (a.eval env).toNat % 2 ^ 32 := by
  show (ext .W32 (low .W32 (a.eval env))).toNat = _
  simp only [ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem toNat_trunc8 [Kraken.Labels] (env : Env) (a : Sym) :
    ((Sym.un .trunc .W8 a).eval env).toNat = (a.eval env).toNat % 256 := by
  show (ext .W8 (low .W8 (a.eval env))).toNat = _
  simp only [ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem low8_replaceLow (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
  rw [BitVec.getLsbD_append]
  simp [hi8, show i < 64 by omega]

/-- A tag byte `movb $t, %r11b`. -/
theorem toNat_merge8 [Kraken.Labels] (env : Env) (x : Sym) {t : Nat} (ht : t < 256) :
    ((Sym.un .trunc .W8 (.bin .merge .W8 x (.lit t))).eval env).toNat % 256 = t := by
  show (ext .W8 (low .W8 ((x.eval env).replaceLow (low .W8 (BitVec.ofNat 64 t))))).toNat % 256 = t
  rw [low8_replaceLow]
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  show t % 2 ^ 64 % 2 ^ 8 % 2 ^ 64 % 256 = t
  omega

theorem byteOf0 (x : BitVec 64) : (byteOf x 0).toNat = x.toNat % 256 := by
  simp [byteOf, UInt8.toNat_ofNat']

/-- A word below `2 ^ 32` has no bit from `32` on. -/
theorem getLsbD_of_lt32 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) {j : Nat} (hj : 32 ≤ j) :
    x.getLsbD j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj))

/-- The low half of `trunc32 x | y << 32`. -/
theorem lohi_lo (x y : BitVec 64) :
    (BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x) (BinOp.apply .shl .W64 y (BitVec.ofNat 64 32))).toNat
      % 2 ^ 32 = x.toNat % 2 ^ 32 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  have h : ((x.setWidth 32).setWidth 64 ||| y <<< 32).setWidth 32 = x.setWidth 32 := by
    ext i hi
    simp
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  simpa only [BinOp.apply, UnOp.apply, ext_W64, low_W64, hs, ext, low, Width.bits,
    BitVec.setWidth_eq] using this

/-- The high half of `trunc32 x | y << 32`. -/
theorem lohi_hi (x y : BitVec 64) :
    (BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x) (BinOp.apply .shl .W64 y (BitVec.ofNat 64 32))).toNat
      / 2 ^ 32 % 2 ^ 32 = y.toNat % 2 ^ 32 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  have h : (((x.setWidth 32).setWidth 64 ||| y <<< 32) >>> 32).setWidth 32 = y.setWidth 32 := by
    ext i hi
    simp
    omega
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  simpa only [BinOp.apply, UnOp.apply, ext_W64, low_W64, hs, ext, low, Width.bits,
    BitVec.setWidth_eq] using this

/-- The halves of `x + (y << 32)` and `(y << 32) | x`, `x` below `2 ^ 32`. -/
theorem lohi2 (x y : BitVec 64) :
    (BinOp.apply .add .W64 x (BinOp.apply .shl .W64 y (BitVec.ofNat 64 32))).toNat % 2 ^ 32 =
      x.toNat % 2 ^ 32 ∧
    (BinOp.apply .or .W64 (BinOp.apply .shl .W64 y (BitVec.ofNat 64 32)) x).toNat % 2 ^ 32 =
      x.toNat % 2 ^ 32 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  have h1 : (x + y <<< 32).setWidth 32 = x.setWidth 32 := by
    rw [BitVec.setWidth_add _ _ (by decide)]
    ext i hi
    simp
  have h2 : (y <<< 32 ||| x).setWidth 32 = x.setWidth 32 := by
    ext i hi
    simp
  have e1 := congrArg BitVec.toNat h1
  have e2 := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_setWidth] at e1 e2
  simp only [BinOp.apply, ext_W64, low_W64, hs]
  exact ⟨e1, e2⟩

theorem lohi2_hi (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    (BinOp.apply .add .W64 x (BinOp.apply .shl .W64 y (BitVec.ofNat 64 32))).toNat / 2 ^ 32 % 2 ^ 32 =
      y.toNat % 2 ^ 32 ∧
    (BinOp.apply .or .W64 (BinOp.apply .shl .W64 y (BitVec.ofNat 64 32)) x).toNat / 2 ^ 32 % 2 ^ 32 =
      y.toNat % 2 ^ 32 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  have hx' : x < BitVec.ofNat 64 (2 ^ 32) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat]
    omega
  have h2 : ((y <<< 32 ||| x) >>> 32).setWidth 32 = y.setWidth 32 := by
    ext i hi
    simp [getLsbD_of_lt32 hx (j := 32 + i) (by omega)]
    omega
  have h1 : ((x + y <<< 32) >>> 32).setWidth 32 = y.setWidth 32 := by
    rw [BitVec.add_eq_or_of_and_eq_zero, BitVec.or_comm]
    · exact h2
    · ext i hi
      have := fun h ↦ (BitVec.getLsbD_eq_getElem hi).symm.trans (getLsbD_of_lt32 hx (j := i) h)
      by_cases h : i < 32
      · simp [h]
      · simp [h, this (by omega)]
  have e1 := congrArg BitVec.toNat h1
  have e2 := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e1 e2
  simp only [BinOp.apply, ext_W64, low_W64, hs]
  exact ⟨e1, e2⟩

/-- `trunc32 x | (x >> 32) << 32` is `x`. -/
theorem split_join (x : BitVec 64) :
    BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x)
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = x := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, UnOp.apply, hs, ext, low, Width.bits, BitVec.setWidth_eq]
  ext i hi
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, Nat.add_sub_cancel' (Nat.le_of_not_lt h)]

/-- `(x >> 32) << 32 | trunc32 x` is `x`. -/
theorem split_join' (x : BitVec 64) :
    BinOp.apply .or .W64
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32))
      (UnOp.apply .trunc .W32 x) = x := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, UnOp.apply, hs, ext, low, Width.bits, BitVec.setWidth_eq]
  ext i hi
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, Nat.add_sub_cancel' (Nat.le_of_not_lt h)]

theorem eval_lohi_lo [Kraken.Labels] (env : Env) (a b : Sym) :
    ((Sym.bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 b (.lit 32))).eval env).toNat % 2 ^ 32 =
      (a.eval env).toNat % 2 ^ 32 :=
  lohi_lo _ _

theorem eval_lohi_hi [Kraken.Labels] (env : Env) (a b : Sym) :
    ((Sym.bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 b (.lit 32))).eval env).toNat / 2 ^ 32
      % 2 ^ 32 = (b.eval env).toNat % 2 ^ 32 :=
  lohi_hi _ _

theorem eval_split_join [Kraken.Labels] (env : Env) (a : Sym) :
    (Sym.bin .or .W64 (.un .trunc .W32 a)
      (.bin .shl .W64 (.bin .shr .W64 a (.lit 32)) (.lit 32))).eval env = a.eval env :=
  split_join _

theorem eval_split_join' [Kraken.Labels] (env : Env) (a : Sym) :
    (Sym.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 a (.lit 32)) (.lit 32))
      (.un .trunc .W32 a)).eval env = a.eval env :=
  split_join' _

theorem eval_add_lo [Kraken.Labels] (env : Env) (a b : Sym) :
    ((Sym.bin .add .W64 a (.bin .shl .W64 b (.lit 32))).eval env).toNat % 2 ^ 32 =
      (a.eval env).toNat % 2 ^ 32 :=
  (lohi2 _ _).1

theorem eval_add_hi [Kraken.Labels] (env : Env) (a b : Sym) (ha : (a.eval env).toNat < 2 ^ 32) :
    ((Sym.bin .add .W64 a (.bin .shl .W64 b (.lit 32))).eval env).toNat / 2 ^ 32 % 2 ^ 32 =
      (b.eval env).toNat % 2 ^ 32 :=
  (lohi2_hi _ _ ha).1

theorem eval_orhl_lo [Kraken.Labels] (env : Env) (a b : Sym) :
    ((Sym.bin .or .W64 (.bin .shl .W64 b (.lit 32)) a).eval env).toNat % 2 ^ 32 =
      (a.eval env).toNat % 2 ^ 32 :=
  (lohi2 _ _).2

theorem eval_orhl_hi [Kraken.Labels] (env : Env) (a b : Sym) (ha : (a.eval env).toNat < 2 ^ 32) :
    ((Sym.bin .or .W64 (.bin .shl .W64 b (.lit 32)) a).eval env).toNat / 2 ^ 32 % 2 ^ 32 =
      (b.eval env).toNat % 2 ^ 32 :=
  (lohi2_hi _ _ ha).2

/-- **The tag byte a leaf writes**: a literal or a `movb $t` into a register's low byte. -/
def tagIs (S : SState) (t : Nat) : Bool :=
  match findWrite 1 0 S.mem with
  | some (.lit n, 0) => n == t
  | some (.un .trunc .W8 (.bin .merge .W8 _ (.lit n)), 0) => n == t
  | _ => false

theorem tag_find [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 48)) {t : Nat} (ht : t < 256)
    (h : tagIs S t = true) : byteAt d.dmem b 0 = t := by
  unfold tagIs at h
  split at h
  · rename_i n hf
    rw [byteAt_find hm hr (by decide) hf, byteOf0, beq_iff_eq.mp h]
    show (BitVec.ofNat 64 t).toNat % 256 = t
    rw [BitVec.toNat_ofNat]
    omega
  · rename_i x n hf
    rw [byteAt_find hm hr (by decide) hf, byteOf0, ← beq_iff_eq.mp h]
    exact toNat_merge8 env x (by rw [beq_iff_eq.mp h]; exact ht)
  · cases h


section
variable [Host] {k : Nat} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {s : MachineState}

/-- A load of the record's word at `o`, a multiple of `8`. -/
theorem rec_load' (h : Pre k m0) (hrs : A.rs = stdRs) (hdirty : A.dirty.all (· == (0, 0, frameSize)) = true)
    (hA : At2 k m0 frameSize NoOut NoH A P g s) {o : Nat} (ho : o % 8 = 0) (ho' : o < 96) :
    (Sym.load 2 o 8).eval (A.envAt k g s.data) = BitVec.ofNat 64 (w m0 (o / 8)) := by
  rw [← rec_load h hrs hdirty hA (j := o / 8) (by omega)]
  congr 2
  omega

theorem toNat_rec (h : Pre k m0) (hrs : A.rs = stdRs) (hdirty : A.dirty.all (· == (0, 0, frameSize)) = true)
    (hA : At2 k m0 frameSize NoOut NoH A P g s) {o : Nat} (ho : o % 8 = 0) (ho' : o < 96) :
    ((Sym.load 2 o 8).eval (A.envAt k g s.data)).toNat = w m0 (o / 8) := by
  rw [rec_load' h hrs hdirty hA ho ho', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w_lt _ _)]

end

end

end ProverX64V3Clmul.Shim.DecodeOp
