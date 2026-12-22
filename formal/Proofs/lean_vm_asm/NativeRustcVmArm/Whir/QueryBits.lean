module

public import Bridge.NativeRustcVmArm.Code.Vm.QueryBits.Names
public import NativeRustcVmArm.Whir.QueryBits.Exec
public import NativeRustcVmArm.Top.Frame
public import NativeVm.Model.Whir
public meta import Mathlib.Algebra.Group.Nat.Defs
public meta import NativeRustcVmArm.Whir.QueryBits.Exec

/-!
# `query_bits`

The shift selects one limb at `0` or `64`, two adjacent limbs strictly between those
boundaries, the last limb at `128` through `191`, and no limb otherwise. Every path then
masks off all but the requested low bits.
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model

@[expose] public section

/-- The 192-bit challenge is read from the pointer in X0. -/
def QueryBitsPre (m : MachineData) : Prop :=
  Mapped m.dmem m.regs.X0.toBitVec 24 ∧ NoWrap m.regs.X0.toBitVec 24

/-- The requested window is returned in X0; the function uses no stack and writes no memory. -/
def QueryBitsPost (m m' : MachineData) : Prop :=
  m'.regs.X0 = queryBits (NativeRustcVm.ewOf m.dmem m.regs.X0.toBitVec) m.regs.X1.toNat m.regs.X2.toNat ∧
    m'.dmem = m.dmem ∧ Saved m m'

end

end NativeRustcVmArm

namespace NativeRustcVmArm.Whir.QueryBits

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.QueryBits NativeVm.Model

public section

/-! ## Words -/

/-- The low `n` bits, as the code computes them. -/
theorem not_shl_eq (n : Nat) (h : n < 64) :
    ~~~(BitVec.ofNat 64 18446744073709551615 <<< n) = BitVec.ofNat 64 (2 ^ n - 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  by_cases hin : i < n
  · simp [hin]
  · have : (18446744073709551615 : Nat).testBit (i - n) = true := by
      rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simp; omega
    simp [hin, this]
    omega

/-- The model's mask. -/
theorem mask_toBitVec (n : Nat) (h : n < 64) :
    ((1 : UInt64) <<< n.toUInt64 - 1).toBitVec = BitVec.ofNat 64 (2 ^ n - 1) := by
  have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by native_decide) h
  have hp1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  apply BitVec.eq_of_toNat_eq
  have hn : (n.toUInt64.toBitVec % 64).toNat = n := by
    rw [BitVec.toNat_umod]; simp; omega
  rw [UInt64.toBitVec_sub, UInt64.toBitVec_shiftLeft, BitVec.toNat_sub, BitVec.shiftLeft_eq', hn,
    BitVec.toNat_shiftLeft]
  simp only [UInt64.toBitVec_one, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  generalize 2 ^ n = P at hp hp1 ⊢
  omega

/-- The code's mask for the depth `d`: all ones above `63`, else `!(-1 << d)`. -/
def maskB (d : BitVec 64) : BitVec 64 :=
  if (!d.ult 63#64 && !d == 63#64) = true then 18446744073709551615#64
  else ~~~(18446744073709551615#64 <<< (d.toNat % 64))

/-- **The mask**: the code's `v & mask` is the model's. -/
theorem and_maskB (v d : UInt64) :
    v.toBitVec &&& maskB d.toBitVec =
      (if 64 ≤ d.toNat then v else v &&& ((1 : UInt64) <<< d.toNat.toUInt64 - 1)).toBitVec := by
  unfold maskB
  by_cases h : 64 ≤ d.toNat
  · have hc : (!d.toBitVec.ult 63#64 && !d.toBitVec == 63#64) = true := by
      have hne : d.toBitVec ≠ 63#64 := fun he ↦ by
        have := congrArg BitVec.toNat he
        simp at this; omega
      simp [BitVec.ult, hne]; omega
    simp only [hc, h, ↓reduceIte,
      show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 by native_decide, BitVec.and_allOnes]
  · have hc : (!d.toBitVec.ult 63#64 && !d.toBitVec == 63#64) = false := by
      by_cases h63 : d.toNat = 63
      · have : d.toBitVec = 63#64 := BitVec.eq_of_toNat_eq (by simp [h63])
        simp [this]
      · simp [BitVec.ult]; omega
    simp only [hc, h, Bool.false_eq_true, ↓reduceIte]
    rw [UInt64.toBitVec_and, mask_toBitVec _ (by omega),
      Nat.mod_eq_of_lt (show d.toBitVec.toNat < 64 by simpa using (by omega : d.toNat < 64)),
      UInt64.toNat_toBitVec, not_shl_eq _ (by omega)]

/-- `lsl x, #1`. -/
theorem evalUBFM_lsl1 (x : BitVec 64) : (evalUBFM (w := .W64) x 63 62 : BitVec 64) = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalUBFM, BitVec.toNat_shiftLeft, BitVec.take]
  simp only [show RegWidth.W64.bits = 64 from rfl]
  simp
  omega

/-- `mvn w9, w2` as `lsl`'s amount: `63 - s`. -/
theorem mvn_amount (s : BitVec 64) (h : s.toNat < 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 0#64 |||
      ~~~BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s)))).toNat % 64 =
      63 - s.toNat := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_not, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.zero_or]
  omega

/-- A path's X0: the code's value `e` masked, `e` the model's unmasked value `v`. -/
theorem fin_eq {x v d : UInt64} {e : BitVec 64} (h0 : x.toBitVec = e &&& maskB d.toBitVec)
    (he : e = v.toBitVec) :
    x = if 64 ≤ d.toNat then v else v &&& ((1 : UInt64) <<< d.toNat.toUInt64 - 1) :=
  UInt64.toBitVec_inj.mp (by rw [h0, he, and_maskB])

/-! ## The contract -/

private theorem beq_ofNat (x : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    (x == BitVec.ofNat 64 n) = decide (x.toNat = n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem sub_ult (x : BitVec 64) (n : Nat) (hn : n + 63 < 2 ^ 64) :
    ((x - BitVec.ofNat 64 n).ult 63#64) = decide (n ≤ x.toNat ∧ x.toNat < n + 63) := by
  have hx := x.isLt
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  omega

private theorem clearLow (x : BitVec 64) :
    x &&& 18446744073709551552#64 = (x >>> 6) <<< 6 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have hm : (18446744073709551552#64 : BitVec 64).getLsbD i = decide (6 ≤ i) := by
    rw [show (18446744073709551552#64 : BitVec 64) = ~~~(63#64) by native_decide]
    rw [BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 by native_decide, Nat.testBit_two_pow_sub_one]
    simp only [hi, decide_true, Bool.true_and]
    rw [← decide_not]
    simp only [Nat.not_lt]
  rw [hm]
  by_cases h : 6 ≤ i
  · simp [h, hi]
  · simp [h]

private theorem beq_high (x : BitVec 64) :
    (x &&& 18446744073709551552#64 == 128#64) = decide (128 ≤ x.toNat ∧ x.toNat < 192) := by
  rw [clearLow, beq_ofNat _ 128 (by native_decide), Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
    BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have hm : x.toNat / 64 * 64 < 2 ^ 64 := by omega
  rw [show 2 ^ 6 = 64 by native_decide, Nat.mod_eq_of_lt hm]
  omega

private theorem pair_window (lo hi : UInt64) (s : BitVec 64) (hs : 0 < s.toNat)
    (h64 : s.toNat < 64) :
    ((evalUBFM (w := .W64) hi.toBitVec 63 62 : BitVec 64) <<<
        ((BitVec.setWidth 64 (BitVec.setWidth 32 0#64 ||| ~~~BitVec.setWidth 32
          (BitVec.setWidth 64 (BitVec.setWidth 32 s)))).toNat % 64)) |||
      (lo.toBitVec >>> (s.toNat % 64)) = (queryPair lo hi s.toNat).toBitVec := by
  unfold queryPair
  simp only [show s.toNat ≠ 0 by omega, ↓reduceIte]
  rw [evalUBFM_lsl1, mvn_amount _ h64, ← BitVec.shiftLeft_add, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq']
  have hhi : ((64 - s.toNat).toUInt64.toBitVec % 64).toNat = 64 - s.toNat := by
    rw [BitVec.toNat_umod]
    simp; omega
  have hlo : (s.toNat.toUInt64.toBitVec % 64).toNat = s.toNat := by
    rw [BitVec.toNat_umod]
    simp; omega
  rw [hhi, hlo, Nat.mod_eq_of_lt h64, show 1 + (63 - s.toNat) = 64 - s.toNat by omega,
    BitVec.or_comm]

variable {k : Nat}

private abbrev envOf (m : MachineData) : Env := Env.ofMachine m [(m.regs.X0.toBitVec, 24)]

private theorem initMatch [Labels] (m : MachineData) : Match (envOf m) entryS m :=
  match_ofMachine ⟨rfl, by simp, trivial⟩ rfl ⟨by
    change m.regs.X0.toBitVec = m.regs.X0.toBitVec + 0#64
    simp, trivial⟩ trivial trivial trivial

private theorem envWf {m : MachineData} (h : QueryBitsPre m) : (envOf m).WF :=
  Env.wf_of ⟨h, trivial⟩ (by simp)

private theorem loadLimb [Labels] {m : MachineData} (h : QueryBitsPre m) (o : Nat) (ho : o + 8 ≤ 24) :
    (envOf m).load 0 o 8 =
      (NativeRustcVm.wordOf m.dmem (m.regs.X0.toBitVec + BitVec.ofNat 64 o)).toBitVec :=
  Top.load_wordAt (Top.wordAt_wordOf (NativeRustcVm.Mapped.sub h.1 ho))

/-- A return path reads from the original argument, writes nothing and preserves saved registers. -/
private theorem finish [Host] {m : MachineData} {S' : SState} {st : MachineState}
    (hwf : (envOf m).WF) (hm' : Match (envOf m) S' st.data) {nx : Int64}
    (hpc : PcOk (envOf m) .ret nx st) (hmem : S'.mem = []) (hk : keeps entryS S' = true)
    (h30 : S'.reg .X30 = some (.reg .X30))
    (hx0 : st.data.regs.X0 = queryBits (NativeRustcVm.ewOf m.dmem m.regs.X0.toBitVec)
      m.regs.X1.toNat m.regs.X2.toNat) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ QueryBitsPost m st.data) st := by
  have hm := initMatch m
  have h30' : st.data.regs.X30 = m.regs.X30 := Match.reg_eq (r := .X30) hm hm' rfl h30
  refine .done _ ⟨?_, hx0, hm'.dmem_eq hwf hmem, Match.saved hm hm' hwf rfl hk⟩
  simpa only [PcOk, retOf, h30'] using hpc

/-- **`query_bits`'s contract.** -/
theorem queryBits_spec [Host] (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmArm.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost := by
  intro m h
  have hentry : Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
    hp.label (j := entryOffset) entry_at
  rw [hentry]
  have hwf := envWf h
  have hm := initMatch m
  have h0 := loadLimb h 0 (by native_decide)
  have h1 := loadLimb h 8 (by native_decide)
  have h2 := loadLimb h 16 (by native_decide)
  let c := NativeRustcVm.ewOf m.dmem m.regs.X0.toBitVec
  let s := m.regs.X1.toBitVec
  let d := m.regs.X2
  have lc0 : (envOf m).load 0 0 8 = c.c0.toBitVec := by simpa [c, NativeRustcVm.ewOf] using h0
  have lc1 : (envOf m).load 0 8 8 = c.c1.toBitVec := h1
  have lc2 : (envOf m).load 0 16 8 = c.c2.toBitVec := h2
  have inf : ∀ {b : List Directive} {j : Nat}, b.IsInfixAt code j → b ≠ [] →
      b.IsInfixAt Host.prog (k + j) := fun hb hne ↦ hb.trans hp.1 hne
  refine exec_then (inf b0_in_code (by simp [b0])) run_b0 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have e0 : k + b0Offset + b0.length = k + b1Offset := by rw [Nat.add_assoc, b0_next]
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  change st1.pc = (if (s == 0#64) = true then Labels.label ".LQueryBits_3" else _) at hpc1
  rw [beq_ofNat s 0 (by native_decide)] at hpc1
  by_cases hs0 : s.toNat = 0
  · simp only [hs0, decide_true, ↓reduceIte, hp.label label_3_at] at hpc1
    refine exec_at (inf b3_in_code (by simp [b3])) (exec_after run_b0 run_b3) hwf hpc1 hm1
      fun st hm' hpc ↦ finish hwf hm' hpc rfl (by native_decide) rfl ?_
    have hv := hm'.regs .X0 _ rfl
    sym_simp at hv
    change st.data.regs.X0.toBitVec = (envOf m).load 0 0 8 &&& maskB d.toBitVec at hv
    change st.data.regs.X0 = queryBits c s.toNat d.toNat
    rw [lc0] at hv
    simp only [queryBits, hs0, show (0 : Nat) < 64 by native_decide, queryPair, ↓reduceIte]
    exact fin_eq (d := d) hv rfl
  simp only [hs0, decide_false, Bool.false_eq_true, ↓reduceIte, e0] at hpc1
  refine exec_at (inf b1_in_code (by simp [b1])) (exec_after run_b0 run_b1) hwf hpc1 hm1
    fun st2 hm2 hpc2 ↦ ?_
  have e1 : k + b1Offset + b1.length = k + b2Offset := by rw [Nat.add_assoc, b1_next]
  simp only [PcOk] at hpc2
  sym_simp at hpc2
  change st2.pc = (if !(s == 64#64) = true then Labels.label ".LQueryBits_4" else _) at hpc2
  rw [beq_ofNat s 64 (by native_decide)] at hpc2
  by_cases hs64 : s.toNat = 64
  · simp only [hs64, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, e1] at hpc2
    refine exec_at (inf b2_in_code (by simp [b2])) (exec_after run_b1 run_b2) hwf hpc2 hm2
      fun st hm' hpc ↦ finish hwf hm' hpc rfl (by native_decide) rfl ?_
    have hv := hm'.regs .X0 _ rfl
    sym_simp at hv
    change st.data.regs.X0.toBitVec = (envOf m).load 0 8 8 &&& maskB d.toBitVec at hv
    change st.data.regs.X0 = queryBits c s.toNat d.toNat
    rw [lc1] at hv
    simp only [queryBits, hs64, Nat.lt_irrefl, show (64 : Nat) < 128 by native_decide,
      Nat.sub_self, queryPair, ↓reduceIte]
    exact fin_eq (d := d) hv rfl
  simp only [hs64, decide_false, hp.label label_4_at] at hpc2
  refine exec_at (inf b4_in_code (by simp [b4])) (exec_after run_b1 run_b4) hwf hpc2 hm2
    fun st4 hm4 hpc4 ↦ ?_
  have e4 : k + b4Offset + b4.length = k + b5Offset := by rw [Nat.add_assoc, b4_next]
  simp only [PcOk] at hpc4
  sym_simp at hpc4
  change st4.pc = (if !((s - 1#64).ult 63#64) = true then Labels.label ".LQueryBits_6" else _) at hpc4
  rw [sub_ult s 1 (by native_decide)] at hpc4
  by_cases h64 : s.toNat < 64
  · simp only [show 1 ≤ s.toNat ∧ s.toNat < 1 + 63 by omega, e4] at hpc4
    refine exec_at (inf b5_in_code (by simp [b5])) (exec_after run_b4 run_b5) hwf hpc4 hm4
      fun st5 hm5 hpc5 ↦ ?_
    have hj : st5.pc = Host.addrOf (k + b8Offset) := hpc5.trans (hp.label label_8_at)
    refine exec_at (inf b8_in_code (by simp [b8])) (exec_after run_b5 run_b8a) hwf hj hm5
      fun st hm' hpc ↦ finish hwf hm' hpc rfl (by native_decide) rfl ?_
    have hv := hm'.regs .X0 _ rfl
    sym_simp at hv
    change st.data.regs.X0 = queryBits c s.toNat d.toNat
    simp only [queryBits, h64, ↓reduceIte]
    refine fin_eq (d := d) hv ?_
    rw [lc0, lc1]
    exact pair_window c.c0 c.c1 s (by omega) h64
  simp only [show ¬(1 ≤ s.toNat ∧ s.toNat < 1 + 63) by omega, decide_false,
    hp.label label_6_at] at hpc4
  refine exec_at (inf b6_in_code (by simp [b6])) (exec_after run_b4 run_b6) hwf hpc4 hm4
    fun st6 hm6 hpc6 ↦ ?_
  have e6 : k + b6Offset + b6.length = k + b7Offset := by rw [Nat.add_assoc, b6_next]
  simp only [PcOk] at hpc6
  sym_simp at hpc6
  change st6.pc = (if !((s - 65#64).ult 63#64) = true then Labels.label ".LQueryBits_9" else _) at hpc6
  rw [sub_ult s 65 (by native_decide)] at hpc6
  by_cases h128 : s.toNat < 128
  · simp only [show 65 ≤ s.toNat ∧ s.toNat < 65 + 63 by omega, e6] at hpc6
    refine exec_at (inf b7_in_code (by simp [b7])) (exec_after run_b6 run_b7) hwf hpc6 hm6
      fun st7 hm7 hpc7 ↦ ?_
    have e7 : k + b7Offset + b7.length = k + b8Offset := by rw [Nat.add_assoc, b7_next]
    change st7.pc = Host.addrOf _ at hpc7
    rw [e7] at hpc7
    refine exec_at (inf b8_in_code (by simp [b8])) (exec_after run_b7 run_b8b) hwf hpc7 hm7
      fun st hm' hpc ↦ finish hwf hm' hpc rfl (by native_decide) rfl ?_
    have hv := hm'.regs .X0 _ rfl
    sym_simp at hv
    change st.data.regs.X0 = queryBits c s.toNat d.toNat
    simp only [queryBits, h64, h128, ↓reduceIte]
    refine fin_eq (d := d) hv ?_
    rw [lc1, lc2]
    let b := BitVec.setWidth 32 s - 64#32
    let a := BitVec.setWidth 64 b
    have ha : a.toNat = s.toNat - 64 := by
      simp only [a, b, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
      omega
    rw [← ha]
    have ht : BitVec.setWidth 32 a = b := by
      apply BitVec.eq_of_toNat_eq
      have hb := b.isLt
      simp only [a, BitVec.toNat_setWidth]
      omega
    change (evalUBFM (w := .W64) c.c2.toBitVec 63 62 <<<
        ((BitVec.setWidth 64 (BitVec.setWidth 32 0#64 ||| ~~~BitVec.setWidth 32 a)).toNat % 64)) |||
      (c.c1.toBitVec >>> (a.toNat % 64)) = (queryPair c.c1 c.c2 a.toNat).toBitVec
    have he := pair_window c.c1 c.c2 a (by omega) (by omega)
    rw [ht]
    rwa [ht, show BitVec.setWidth 32 (BitVec.setWidth 64 b) = b from ht] at he
  simp only [show ¬(65 ≤ s.toNat ∧ s.toNat < 65 + 63) by omega, decide_false,
    hp.label label_9_at] at hpc6
  refine exec_at (inf b9_in_code (by simp [b9])) (exec_after run_b6 run_b9) hwf hpc6 hm6
    fun st9 hm9 hpc9 ↦ ?_
  have e9 : k + b9Offset + b9.length = k + b10Offset := by rw [Nat.add_assoc, b9_next]
  simp only [PcOk] at hpc9
  sym_simp at hpc9
  change st9.pc =
    (if !(s &&& 18446744073709551552#64 == 128#64) = true then Labels.label ".LQueryBits_11" else _) at hpc9
  rw [beq_high] at hpc9
  by_cases h192 : s.toNat < 192
  · simp only [show 128 ≤ s.toNat ∧ s.toNat < 192 by omega, e9] at hpc9
    refine exec_at (inf b10_in_code (by simp [b10])) (exec_after run_b9 run_b10) hwf hpc9 hm9
      fun st hm' hpc ↦ finish hwf hm' hpc rfl (by native_decide) rfl ?_
    have hv := hm'.regs .X0 _ rfl
    sym_simp at hv
    change st.data.regs.X0 = queryBits c s.toNat d.toNat
    simp only [queryBits, h64, h128, h192, ↓reduceIte]
    refine fin_eq (d := d) hv ?_
    rw [lc2, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']
    have hmod : ((s.toNat - 128).toUInt64.toBitVec % 64).toNat = s.toNat % 64 := by
      rw [BitVec.toNat_umod]
      simp
      omega
    rw [hmod]
    rfl
  simp only [show ¬(128 ≤ s.toNat ∧ s.toNat < 192) by omega, decide_false,
    hp.label label_11_at] at hpc9
  refine exec_at (inf b11_in_code (by simp [b11])) (exec_after run_b9 run_b11) hwf hpc9 hm9
    fun st hm' hpc ↦ finish hwf hm' hpc rfl (by native_decide) rfl ?_
  have hv := hm'.regs .X0 _ rfl
  sym_simp at hv
  change st.data.regs.X0 = queryBits c s.toNat d.toNat
  simp only [queryBits, h64, h128, h192, ↓reduceIte]
  exact fin_eq (d := d) hv rfl

end

end NativeRustcVmArm.Whir.QueryBits
