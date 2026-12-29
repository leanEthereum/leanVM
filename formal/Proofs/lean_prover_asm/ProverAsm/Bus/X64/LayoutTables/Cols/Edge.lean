module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Facts

/-!
# `cols`: the loads and the tests

At an outer head the column's `&str` (region 2) holds its pointer and length (`hdr_loads`); at an inner head the two
bytes (regions 2 and 3) are byte `k` of the column and of the name (`byte_loads`): the memory off the frame is as at
the entry (`keep_range`). Each test of the walks reads as a statement on numbers (`zero_min`, `found_O`, `found_I`,
`loop_t`, `cont_t`, `byte_t`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## Operations on 64-bit values -/

theorem addW (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply, low, ext, Width.bits]

theorem orW (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by simp [BinOp.apply, low, ext, Width.bits]

theorem xorW (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by simp [BinOp.apply, low, ext, Width.bits]

theorem shl4 (i : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mul_comm, Nat.mul_mod]

theorem ult64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

theorem eq8 (x y : UInt8) :
    CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 x.toNat)) (BitVec.ofNat 64 y.toNat) =
      (x == y) := by
  simp only [CmpOp.apply, UnOp.apply, low, ext, Width.bits]
  have hA : (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.zeroExtend 32
      (BitVec.setWidth 8 (BitVec.ofNat 64 x.toNat))))).toNat = x.toNat := by simp
  have hB : (BitVec.setWidth 8 (BitVec.ofNat 64 y.toNat)).toNat = y.toNat := by simp
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, hA, hB, UInt8.toNat_inj]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem add_one (i : Nat) : BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1) := by
  rw [← BitVec.ofNat_add]

/-! ## The tests -/

section
variable [Kraken.Labels] {env : Env}

/-- The shorter length, `cmovb` of the column's and the name's. -/
theorem minO_eval {lc ln : Nat} (h21 : env.load 2 8 8 = BitVec.ofNat 64 lc) (h29 : env.vars 29 = BitVec.ofNat 64 ln)
    (hlc : lc < 2 ^ 64) (hln : ln < 2 ^ 64) : minO.eval env = BitVec.ofNat 64 (min lc ln) := by
  show (if CmpOp.apply .ult .W64 (env.load 2 8 8) (env.vars 29) then env.load 2 8 8 else env.vars 29) = _
  rw [h21, h29, ult64 hlc hln]
  by_cases h : lc < ln
  · rw [decide_eq_true h, Nat.min_eq_left (by omega)]
    rfl
  · rw [decide_eq_false h, Nat.min_eq_right (by omega)]
    rfl

/-- **The shorter length zero**: `testq` with `je`. -/
theorem zero_min {m : Nat} {bb : Bool} (h : (SBool.cmp .eq .W64 (.bin .and .W64 minO minO) (.lit 0)).eval env = bb)
    (hv : minO.eval env = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) : bb = true ↔ m = 0 := by
  rw [zero_test minO h, hv]
  exact ofNat_inj hm (by decide)

/-- **The test after no compare** (the shorter length `0`): both lengths `0`. -/
theorem found_O {lc ln : Nat} {bb : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .or .W64 (.bin .xor .W64 (.lit 0) (.var 29)) (.load 2 8 8)) (.lit 0)).eval env = bb)
    (h21 : env.load 2 8 8 = BitVec.ofNat 64 lc) (h29 : env.vars 29 = BitVec.ofNat 64 ln) (hlc : lc < 2 ^ 64)
    (hln : ln < 2 ^ 64) : bb = true ↔ (0 = lc ∧ 0 = ln) := by
  rw [← h]
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .xor .W64 (BitVec.ofNat 64 0) (env.vars 29))
    (env.load 2 8 8)) (BitVec.ofNat 64 0) = true ↔ _
  rw [eq64, orW, xorW, h21, h29, beq_iff_eq, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.or_eq_zero_iff,
    BitVec.zero_xor, ← ofNat_inj (by decide) hlc, ← ofNat_inj (by decide) hln]
  exact ⟨fun ⟨a, b⟩ => ⟨b.symm, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a.symm⟩⟩

/-- **The test after a compare** of `r` bytes (`R`): `r` both lengths. -/
theorem found_I (R : Sym) {r lc ln : Nat} {bb : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .or .W64 (.bin .xor .W64 R (.var 29)) (.bin .xor .W64 (.var 21) R))
      (.lit 0)).eval env = bb)
    (hR : R.eval env = BitVec.ofNat 64 r) (h21 : env.vars 21 = BitVec.ofNat 64 lc)
    (h29 : env.vars 29 = BitVec.ofNat 64 ln) (hr : r < 2 ^ 64) (hlc : lc < 2 ^ 64) (hln : ln < 2 ^ 64) :
    bb = true ↔ (r = lc ∧ r = ln) := by
  rw [← h]
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .xor .W64 (R.eval env) (env.vars 29))
    (BinOp.apply .xor .W64 (env.vars 21) (R.eval env))) (BitVec.ofNat 64 0) = true ↔ _
  rw [eq64, orW, xorW, xorW, hR, h21, h29, beq_iff_eq, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff, ofNat_inj hr hln, ofNat_inj hlc hr]
  exact ⟨fun ⟨a, b⟩ => ⟨b.symm, a⟩, fun ⟨a, b⟩ => ⟨b, a.symm⟩⟩

/-- **The outer loop's test**: on to column `i + 1` unless it is the last. -/
theorem loop_t {i len : Nat} {cc : Bool}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.var 20) (.lit 1)) (.var 2))).eval env = cc)
    (h20 : env.vars 20 = BitVec.ofNat 64 i) (h2 : env.vars 2 = BitVec.ofNat 64 len) (hlen : len < 2 ^ 64)
    (hi : i < len) : cc = true ↔ i + 1 ≠ len := by
  rw [← h]
  show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.vars 20) (BitVec.ofNat 64 1)) (env.vars 2)) = true ↔ _
  rw [eq64, addW, h20, h2, add_one, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ofNat_inj (by omega) hlen]

/-- **The inner loop's test**: on to byte `k + 1` unless it is the shorter length. -/
theorem cont_t {k m : Nat} {cc : Bool}
    (h : (SBool.not (.cmp .eq .W64 (.var 24) (.bin .add .W64 (.var 23) (.lit 1)))).eval env = cc)
    (h24 : env.vars 24 = BitVec.ofNat 64 m) (h23 : env.vars 23 = BitVec.ofNat 64 k) (hm : m < 2 ^ 64)
    (hk : k < m) : cc = true ↔ m ≠ k + 1 := by
  rw [← h]
  show (!CmpOp.apply .eq .W64 (env.vars 24) (BinOp.apply .add .W64 (env.vars 23) (BitVec.ofNat 64 1))) = true ↔ _
  rw [eq64, addW, h23, h24, add_one, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ofNat_inj hm (by omega)]

/-- **The byte compare**: the bytes differ. -/
theorem byte_t {x y : UInt8} {bb : Bool}
    (h : (SBool.not (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 2 0 1)) (.load 3 0 1))).eval env = bb)
    (h2 : env.load 2 0 1 = BitVec.ofNat 64 x.toNat) (h3 : env.load 3 0 1 = BitVec.ofNat 64 y.toNat) :
    bb = true ↔ x ≠ y := by
  rw [← h]
  show (!CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 0 1)) (env.load 3 0 1)) = true ↔ _
  rw [h2, h3, eq8, Bool.not_eq_true', beq_eq_false_iff_ne]

end

/-! ## Loads at the cuts -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- A cut's 8-byte load of a `usize`. -/
theorem load_usize {r : Nat} {b : BitVec 64} {n o v : Nat} (hb : env.regions[r]? = some (b, n))
    (h : UsizeAt env.mem0 (off b o) v) : env.load r o 8 = BitVec.ofNat 64 v := by
  have hm : Mapped env.mem0 (env.base r + BitVec.ofNat 64 o) 8 := fun i hi => by
    rw [Env.base_eq hb, bytes_of_usizeAt h i hi]; rfl
  rw [load_word hm, Env.base_eq hb]
  exact word_of_usizeAt h

omit [Kraken.Labels] in
/-- A cut's 1-byte load. -/
theorem load_byte {r : Nat} {b : BitVec 64} {n o : Nat} {t : UInt8} (hb : env.regions[r]? = some (b, n))
    (h : BytesAt env.mem0 (off b o) [t]) : env.load r o 1 = BitVec.ofNat 64 t.toNat := by
  rw [Env.load_of_bytesAt (bs := [t]) (n := 1) rfl (by rw [Env.base_eq hb]; exact h)]
  simp [Int.ofBytes]

end

section
variable [Host] {k S fsz n : Nat} {m0 : MachineData} {cs ns : List String} {pc pn : List (BitVec 64)}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A range off the stack** of data memory at the entry is as at the entry, at a cut whose writes are the
frame's. -/
theorem keep_range (hA : At2 k m0 fsz NoOut NoH c P g st) (hd : c.dirty = [(0, 0, fsz)])
    (h0 : c.rs[0]? = some (17, fsz + 8)) (hst : StackOk m0 S) (hfs : fsz ≤ S) {b : BitVec 64} {nb : Nat}
    (ho : OffStack m0 S b nb) (hmap : Mapped m0.dmem b nb) :
    ∀ t < nb, st.data.dmem.get? (b + BitVec.ofNat 64 t) = m0.dmem.get? (b + BitVec.ofNat 64 t) := by
  intro t ht
  have hfnw : NoWrap (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) := by
    obtain ⟨hS0, hS1, -⟩ := hst
    unfold NoWrap
    rw [rsp_sub (by omega)]
    omega
  exact keep hA hd h0 hst hfs (hmap t ht) (not_frame (off_frame hst hfs ho) ho.1 hfnw ht)

theorem usize_keep (hA : At2 k m0 fsz NoOut NoH c P g st) (hd : c.dirty = [(0, 0, fsz)])
    (h0 : c.rs[0]? = some (17, fsz + 8)) (hst : StackOk m0 S) (hfs : fsz ≤ S) {a : BitVec 64} {v : Nat}
    (ho : OffStack m0 S a 8) (h : UsizeAt m0.dmem a v) : UsizeAt st.data.dmem a v :=
  UsizeAt.of_eq h (keep_range hA hd h0 hst hfs ho fun i hi => by rw [bytes_of_usizeAt h i hi]; rfl)

/-- **Column `i`'s `&str`** at an outer head: its pointer and its length. -/
theorem hdr_loads (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S) {pcO : Nat} {regs : List (Reg64 × Sym)}
    {w : List Write} {j i : Nat} (hA : At2 k m0 fsz NoOut NoH (oCut n fsz pcO regs w) (PO S cs ns pn m0 j i) g st) :
    ((oCut n fsz pcO regs w).envAt k g st.data).load 2 0 8 = pc.getD i 0 ∧
      ((oCut n fsz pcO regs w).envAt k g st.data).load 2 8 8 = BitVec.ofNat 64 (colAt cs i).utf8ByteSize := by
  obtain ⟨-, -, hi, -, h25, -⟩ := hA.p
  have hb : ((oCut n fsz pcO regs w).envAt k g st.data).regions[2]? = some (off (reg m0 .rdx) (16 * i), 16) := by
    show some (g 25, 16) = _
    rw [h25]
  obtain ⟨u0, u8, -⟩ := strs_at hpre.2.2.1 hi
  have ho := (pre_cs hpre).2
  have o0 : OffStack m0 S (off (reg m0 .rdx) (16 * i)) 8 := offStack_sub ho (by omega) (by decide)
  have o8 : OffStack m0 S (off (reg m0 .rdx) (16 * i + 8)) 8 := offStack_sub ho (by omega) (by decide)
  have k0 := usize_keep hA rfl rfl hpre.1 hfs o0 u0
  have k8 := usize_keep hA rfl rfl hpre.1 hfs o8 u8
  refine ⟨?_, ?_⟩
  · rw [load_usize (o := 0) hb (by rw [off, BitVec.add_zero]; exact k0), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact load_usize (o := 8) hb (by rw [off, addr_add]; exact k8)

/-- **Byte `k` of column `i` and of name `j`** at an inner head. -/
theorem byte_loads (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S) {pcI : Nat} {regs : List (Reg64 × Sym)}
    {w : List Write} {j i kk : Nat}
    (hA : At2 k m0 fsz NoOut NoH (iCut n fsz pcI regs w) (PI S cs ns pc pn m0 j i kk) g st) :
    ∃ x y, (bytes (colAt cs i))[kk]? = some x ∧ (bytes (nameAt ns j))[kk]? = some y ∧
      ((iCut n fsz pcI regs w).envAt k g st.data).load 2 0 1 = BitVec.ofNat 64 x.toNat ∧
      ((iCut n fsz pcI regs w).envAt k g st.data).load 3 0 1 = BitVec.ofNat 64 y.toNat := by
  obtain ⟨⟨-, hj, hi, -, -, -, -, ⟨h28, -⟩, -⟩, -, h22, h23, -, h26, h27, hk, -⟩ := hA.p
  have hlc : kk < (bytes (colAt cs i)).length := by rw [bytes_length]; omega
  have hln : kk < (bytes (nameAt ns j)).length := by rw [bytes_length]; omega
  obtain ⟨-, -, bc⟩ := strs_at hpre.2.2.1 hi
  obtain ⟨-, -, bn⟩ := strs_at hpre.2.1 hj
  refine ⟨_, _, List.getElem?_eq_getElem hlc, List.getElem?_eq_getElem hln, ?_, ?_⟩
  · have hb : ((iCut n fsz pcI regs w).envAt k g st.data).regions[2]? = some (pc.getD i 0 + BitVec.ofNat 64 kk, 1) := by
      show some (g 26, 1) = _
      rw [h26, h22, h23]
    have ho := offStack_sub (pre_col hpre hi).2 (o := kk) (l := 1) (by omega) (by decide)
    refine load_byte (o := 0) hb fun t ht => ?_
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    show st.data.dmem.get? _ = _
    rw [off, BitVec.add_zero,
      keep_range hA rfl rfl hpre.1 hfs ho (fun _ _ => by rw [addr_add, bc _ (by omega)]; rfl) 0 (by decide),
      addr_add, Nat.add_zero, bc _ hlc]
    rfl
  · have hb : ((iCut n fsz pcI regs w).envAt k g st.data).regions[3]? = some (pn.getD j 0 + BitVec.ofNat 64 kk, 1) := by
      show some (g 27, 1) = _
      rw [h27, h28, h23]
    have ho := offStack_sub (pre_name hpre hj).2 (o := kk) (l := 1) (by omega) (by decide)
    have hln' : kk < (bytes (colAt ns j)).length := hln
    refine load_byte (o := 0) hb fun t ht => ?_
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    show st.data.dmem.get? _ = _
    rw [off, BitVec.add_zero,
      keep_range hA rfl rfl hpre.1 hfs ho (fun _ _ => by rw [addr_add, bn _ (by omega)]; rfl) 0 (by decide),
      addr_add, Nat.add_zero, bn _ hln']
    rfl

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
