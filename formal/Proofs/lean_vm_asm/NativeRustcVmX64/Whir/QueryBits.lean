module

public import NativeRustcVmX64.Whir.QueryBits.Exec
public import NativeRustcVmX64.Whir.QueryBits.Spec

/-!
# `query_bits` on x86-64

The shift selects one of six paths. The two middle windows use `shrd` to
cross from a limb into the next one. All paths share the depth mask in `b9`.
-/

namespace NativeRustcVmX64.Whir.QueryBits

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.QueryBits NativeVm.Model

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

/-- A shift count read from ECX: the count modulo `64`. -/
theorem shiftCount_trunc (x : BitVec 64) :
    shiftCount .W64 (UnOp.apply .trunc .W32 x) = x.toNat % 64 := by
  simp only [shiftCount, shiftMask, UnOp.apply, toNat_low, toNat_ext, Width.bits]
  show x.toNat % 2 ^ 32 % 2 ^ 8 &&& (2 ^ 6 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem toNat_umod64 {n : Nat} (h : n < 64) : (n.toUInt64.toBitVec % 64).toNat = n := by
  rw [BitVec.toNat_umod]; simp; omega

/-- `shrd lo, hi, s`: the low 64 bits of `hi : lo` shifted right by `0 < s < 64`. -/
theorem shrd_eq (lo hi z : BitVec 64) {s : Nat} (hc : shiftCount .W64 z = s) (h0 : 0 < s)
    (hs : s < 64) : TernOp.apply .shrd .W64 lo hi z = lo >>> s ||| hi <<< (64 - s) := by
  simp only [TernOp.apply, hc, low_W64, ext_W64, show (s == 0) = false by simp; omega,
    Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [Width.bits, BitVec.take, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi', decide_true,
    Bool.true_and, Nat.zero_add]
  rw [show hi.append lo = hi ++ lo from rfl, BitVec.getLsbD_append]
  by_cases h1 : s + i < 64
  · simp only [h1, ↓reduceIte]
    simp [show i < 64 - s by omega]
  · simp only [h1, ↓reduceIte]
    rw [BitVec.getLsbD_of_ge lo (s + i) (by omega), Bool.false_or,
      show s + i - 64 = i - (64 - s) by omega]
    simp [show ¬ i < 64 - s by omega]

private def qv (c : EW) (s : Nat) : UInt64 :=
  if s < 64 then queryPair c.c0 c.c1 s
  else if s < 128 then queryPair c.c1 c.c2 (s - 64)
  else if s < 192 then c.c2 >>> (s - 128).toUInt64
  else 0

private theorem queryBits_eq (c : EW) (s d : Nat) :
    queryBits c s d = if 64 ≤ d then qv c s else qv c s &&& ((1 : UInt64) <<< d.toUInt64 - 1) :=
  rfl

private theorem pair_toBitVec (lo hi : UInt64) {s : Nat} (h0 : 0 < s) (hs : s < 64) :
    (queryPair lo hi s).toBitVec = lo.toBitVec >>> s ||| hi.toBitVec <<< (64 - s) := by
  rw [queryPair, ite_eq_right (by omega), UInt64.toBitVec_or, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_shiftLeft, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq',
    toNat_umod64 hs, toNat_umod64 (by omega)]

private theorem mid_shift (x : BitVec 64) (hx : 64 ≤ x.toNat) :
    shiftCount .W64
      (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 x (BinOp.apply .add .W8 18446744073709551552#64 x))) =
        (x.toNat - 64) % 64 := by
  rw [shiftCount_trunc]
  have hlo : (low .W8 x).toNat = x.toNat % 256 := by
    rw [toNat_low]
    rfl
  have hmerge : ∀ (y : BitVec 8), (x.replaceLow y).toNat % 64 = y.toNat % 64 := by
    intro y
    change (x.replaceLow y).toNat % 2 ^ 6 = y.toNat % 2 ^ 6
    rw [← BitVec.toNat_setWidth, ← BitVec.toNat_setWidth]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.replaceLow, show BitVec.append (x.drop 8) y = x.drop 8 ++ y from rfl,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, show i < 64 by omega,
      show i < 8 by omega, decide_true, Bool.true_and, ↓reduceIte]
  change ((x.replaceLow (low .W8 (ext .W8 (low .W8 18446744073709551552#64 +
    low .W8 x)))).toNat % 64) = _
  rw [hmerge]
  rw [toNat_low, toNat_ext, BitVec.toNat_add, hlo]
  change (((192 + x.toNat % 256) % 256) % 256) % 64 = _
  omega

private theorem band (x : BitVec 64) :
    (x &&& 18446744073709551552#64) = 128#64 ↔ 128 ≤ x.toNat ∧ x.toNat < 192 := by
  have hm : (x &&& 18446744073709551552#64) = (x >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
    rw [show (18446744073709551552 : Nat) = (2 ^ 58 - 1) <<< 6 by native_decide,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h : i < 6
    · simp [h]
    · simp [h, hi, Nat.le_of_not_gt h, show i - 6 < 58 by omega, show 6 + (i - 6) = i by omega]
  rw [hm, BitVec.toNat_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change (x.toNat / 64 * 64) % 2 ^ 64 = 128 ↔ _
  rw [Nat.mod_eq_of_lt ((Nat.div_mul_le_self x.toNat 64).trans_lt x.isLt)]
  omega

private theorem offset_lt (x : BitVec 64) (b : Nat) (hb : 0 < b) (hb' : b ≤ 65) :
    (x + BitVec.ofNat 64 (2 ^ 64 - b)).ult 63#64 = decide (b ≤ x.toNat ∧ x.toNat < b + 63) := by
  have hx := x.isLt
  have hbmod : (2 ^ 64 - b) % 2 ^ 64 = 2 ^ 64 - b := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.ult_eq_decide, BitVec.toNat_add, BitVec.toNat_ofNat, hbmod]
  change decide ((x.toNat + (2 ^ 64 - b)) % 2 ^ 64 < 63) = _
  by_cases h : b ≤ x.toNat
  · rw [show x.toNat + (2 ^ 64 - b) = 2 ^ 64 + (x.toNat - b) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    simp only [h, true_and, show x.toNat - b < 63 ↔ x.toNat < b + 63 by omega]
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [h, false_and, decide_false, decide_eq_false_iff_not]
    omega

private theorem minus1_lt (x : BitVec 64) :
    (x + 18446744073709551615#64).ult 63#64 = decide (0 < x.toNat ∧ x.toNat < 64) := by
  simpa only [show BitVec.ofNat 64 (2 ^ 64 - 1) = 18446744073709551615#64 from rfl,
    show 1 + 63 = 64 from rfl, Nat.succ_le_iff] using offset_lt x 1 (by native_decide) (by native_decide)

private theorem minus65_lt (x : BitVec 64) :
    (x + 18446744073709551551#64).ult 63#64 = decide (64 < x.toNat ∧ x.toNat < 128) := by
  simpa only [show BitVec.ofNat 64 (2 ^ 64 - 65) = 18446744073709551551#64 from rfl,
    show 65 + 63 = 128 from rfl, Nat.succ_le_iff] using offset_lt x 65 (by native_decide) (by native_decide)

private abbrev envOf (m : MachineData) : Env :=
  Env.ofMachine m [(rspOf m, 8), (reg m .rdi, 24)]

private abbrev challenge (m : MachineData) : EW := NativeRustcVm.ewOf m.dmem (reg m .rdi)

private theorem env_wf {m : MachineData} (h : QueryBitsPre m) : (envOf m).WF := by
  have hr : stackBelow m 0 = rspOf m := BitVec.sub_zero _
  apply Env.wf_of
  · refine ⟨?_, ⟨⟨h.2.1, h.2.2.1⟩, trivial⟩⟩
    rw [← hr]
    exact ⟨mapped_stackBelow h.1, noWrap_stackBelow h.1⟩
  · refine .cons (fun _ hz ↦ ?_) (List.pairwise_singleton _ _)
    rw [List.mem_singleton] at hz
    subst hz
    exact h.2.2.2

private theorem match_entry [Labels] (m : MachineData) : Match (envOf m) entryS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨(BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial

private theorem le_bytes : ∀ bs : List UInt8, Nat.ofBytes bs = NativeRustcVm.leNat bs
  | [] => rfl
  | b :: bs => by
    change Nat.ofBytes bs * 256 + b.toNat = b.toNat + 256 * NativeRustcVm.leNat bs
    rw [le_bytes bs]
    omega

private theorem load_challenge (m : MachineData) (o : Nat) :
    (envOf m).load 1 o 8 =
      (NativeRustcVm.wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 o)).toBitVec := by
  unfold Env.load NativeRustcVm.wordOf NativeRustcVm.bytesFrom
  rw [ofBytes_natCast, BitVec.ofInt_natCast, le_bytes]
  change BitVec.ofNat 64 _ = BitVec.ofNat 64 _
  congr 2
  apply List.map_congr_left
  intro i _
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

private theorem load_rip {m : MachineData} (h : QueryBitsPre m) :
    Int64.ofBitVec ((envOf m).load 0 0 8) = retOf m := by
  have hm : Mapped m.dmem (rspOf m) 8 := by
    have hstack := mapped_stackBelow (show StackOk m 0 from h.1)
    rw [show stackBelow m 0 = rspOf m from BitVec.sub_zero _] at hstack
    exact hstack
  have hr i (hi : i < 8) : m.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      some ((m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).getD 0) := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  rw [retOf, loadInt_of_get? _ _ _ _ hr]
  rfl

private theorem eval_reg [Labels] (m : MachineData) (r : Reg64) : (envOf m).regs r = reg m r := rfl

private theorem eval_lo [Labels] (m : MachineData) (h0 : 0 < (reg m .rsi).toNat)
    (h64 : (reg m .rsi).toNat < 64) :
    crossLo.eval (envOf m) = (qv (challenge m) (reg m .rsi).toNat).toBitVec := by
  simp only [crossLo, shS, Sym.eval, eval_reg, load_challenge, qv, h64, ↓reduceIte]
  rw [shrd_eq _ _ _ ((shiftCount_trunc _).trans (Nat.mod_eq_of_lt h64)) h0 h64,
    pair_toBitVec _ _ h0 h64]
  simp only [challenge, NativeRustcVm.ewOf, BitVec.add_zero]

private theorem eval_hi [Labels] (m : MachineData) (h64 : 64 < (reg m .rsi).toNat)
    (h128 : (reg m .rsi).toNat < 128) :
    crossHi.eval (envOf m) = (qv (challenge m) (reg m .rsi).toNat).toBitVec := by
  have hs : (reg m .rsi).toNat - 64 < 64 := by omega
  have h0 : 0 < (reg m .rsi).toNat - 64 := by omega
  simp only [crossHi, midShS, Sym.eval, eval_reg, load_challenge, qv,
    show ¬ (reg m .rsi).toNat < 64 by omega, h128, ↓reduceIte]
  rw [shrd_eq _ _ _ ((mid_shift _ (by omega)).trans (Nat.mod_eq_of_lt hs)) h0 hs,
    pair_toBitVec _ _ h0 hs]
  rfl

private theorem eval_top [Labels] (m : MachineData) (h128 : 128 ≤ (reg m .rsi).toNat)
    (h192 : (reg m .rsi).toNat < 192) :
    top.eval (envOf m) = (qv (challenge m) (reg m .rsi).toNat).toBitVec := by
  simp only [top, shS, Sym.eval, eval_reg, load_challenge, qv, BinOp.apply, low_W64, ext_W64,
    show ¬ (reg m .rsi).toNat < 64 by omega, Nat.not_lt.mpr h128, h192, ↓reduceIte]
  rw [shiftCount_trunc, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', toNat_umod64 (by omega),
    show (reg m .rsi).toNat % 64 = (reg m .rsi).toNat - 128 by omega]
  rfl

section
variable [Labels]

/-- **RAX at the return**: the value masked to its low `depth` bits below `64`. -/
private theorem eval_retS (env : Env) (v : Sym) :
    (retS v).eval env = if 64 ≤ (env.regs .rdx).toNat then v.eval env
      else v.eval env &&& BitVec.ofNat 64 (2 ^ (env.regs .rdx).toNat - 1) := by
  simp only [retS, maskS, Sym.eval, SBool.eval, BinOp.apply, UnOp.apply, CmpOp.apply, low_W64,
    ext_W64]
  by_cases h : 64 ≤ (env.regs .rdx).toNat
  · have hu : (env.regs .rdx).ult 64#64 = false := by simp [BitVec.ult_eq_decide, Nat.not_lt.mpr h]
    simp only [hu, Bool.not_false, ↓reduceIte, h]
    rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 by native_decide,
      BitVec.allOnes_and]
  · have hu : (env.regs .rdx).ult 64#64 = true := by
      simp [BitVec.ult_eq_decide, Nat.lt_of_not_ge h]
    simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h]
    rw [show shiftCount .W64 (ext .W32 (low .W32 (env.regs .rdx))) = (env.regs .rdx).toNat from
      (shiftCount_trunc _).trans (Nat.mod_eq_of_lt (by omega)),
      not_shl_eq _ (by omega), BitVec.and_comm]
end

variable [Host] {k : Nat}

private abbrev Done (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ QueryBitsPost m st.data

private theorem finish {m : MachineData} (hpre : QueryBitsPre m) {S : SState} {v : Sym}
    {st : MachineState} (hm : Match (envOf m) S st.data)
    {nx : Int64} (hpc : PcOk (envOf m) (.ret (.load 0 0 8)) nx st) (hf : finOk S v = true)
    (hv : v.eval (envOf m) = (qv (challenge m) (reg m .rsi).toNat).toBitVec) :
    Eventually (step1 Host.exe) (Done m) st := by
  simp only [finOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hf
  obtain ⟨⟨⟨hax, hk⟩, hmem⟩, hsp⟩ := hf
  have hwf := env_wf hpre
  refine .done _ ⟨hpc.trans (load_rip hpre), hm.regs .rsp _ hsp, ?_,
    hm.dmem_eq hwf hmem, (match_entry m).saved hm hwf rfl hk⟩
  show st.data.regs.get64 .rax = _
  rw [hm.regs .rax _ hax, eval_retS, eval_reg, hv, queryBits_eq]
  split
  · rfl
  · rw [UInt64.toBitVec_and, mask_toBitVec _ (by omega)]

private theorem inf (hp : Placed code k) {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j)
    (hne : b ≠ []) : b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

private theorem flow (hp : Placed code k) {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j)
    {S S' : SState} {x : Exit} (hx : exec b S = some (S', x))
    {m : MachineData} (hwf : (envOf m).WF) {st : MachineState} (hpc : st.pc = Host.addrOf (k + j))
    (hm : Match (envOf m) S st.data)
    (cont : ∀ st', Match (envOf m) (after b S) st'.data →
      PcOk (envOf m) x (Host.addrOf (k + j + b.length)) st' →
        Eventually (step1 Host.exe) (Done m) st')
    (hne : b ≠ [] := by native_decide)
    (hc : ∀ l, x ≠ .call l := by intro l h; cases h) :
    Eventually (step1 Host.exe) (Done m) st :=
  exec_at (inf hp hb hne) hx hwf (fun l h ↦ False.elim (hc l h)) hpc hm
    (fun st' hm' hc' ↦ cont st' (after_eq hx ▸ hm') hc')

omit [Host] in
private theorem next_pc {a j n : Nat} (h : j + n = a) : k + j + n = k + a := by
  rw [Nat.add_assoc, h]

/-- **`query_bits`'s contract.** -/
theorem queryBits_spec (hp : Placed code k) :
    Spec (Labels.label entryLabel) QueryBitsPre QueryBitsPost := by
  intro m hpre
  rw [hp.label entry_at]
  have hwf := env_wf hpre
  refine flow hp b0_in_code run_b0 hwf rfl (match_entry m) fun st0 hm0 pc0 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self, eval_reg] at pc0
  by_cases hzero : (reg m .rsi) = 0#64
  · simp only [hzero, beq_self_eq_true, ↓reduceIte, hp.label label_6_at] at pc0
    refine flow hp b3_in_code run_b3 hwf pc0 hm0 fun st3 hm3 pc3 ↦ ?_
    simp only [PcOk, hp.label label_8_at] at pc3
    refine flow hp b9_in_code run_b9zero hwf pc3 hm3 fun _ hm hp ↦ finish hpre hm hp fin_zero ?_
    simp only [Sym.eval, load_challenge, hzero, BitVec.toNat_zero, qv, queryPair,
      Nat.zero_lt_succ, ↓reduceIte, challenge, NativeRustcVm.ewOf, BitVec.add_zero]
  have hx0 : 0 < (reg m .rsi).toNat := by
    have hn : (reg m .rsi).toNat ≠ 0 := fun h ↦ hzero (BitVec.eq_of_toNat_eq h)
    omega
  simp only [beq_eq_false_iff_ne.mpr hzero, Bool.false_eq_true, ↓reduceIte, next_pc b0_next] at pc0
  refine flow hp b1_in_code run_b1 hwf pc0 hm0 fun st1 hm1 pc1 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, eval_reg] at pc1
  by_cases hword : (reg m .rsi) = 64#64
  · simp only [hword, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      next_pc b1_next] at pc1
    refine flow hp b2_in_code run_b2 hwf pc1 hm1 fun st2 hm2 pc2 ↦ ?_
    simp only [PcOk, hp.label label_8_at] at pc2
    refine flow hp b9_in_code run_b9word hwf pc2 hm2 fun _ hm hp ↦ finish hpre hm hp fin_word ?_
    simp only [Sym.eval, load_challenge, hword, qv, queryPair]
    rfl
  have hx64 : (reg m .rsi).toNat ≠ 64 := fun h ↦ hword (BitVec.eq_of_toNat_eq h)
  simp only [beq_eq_false_iff_ne.mpr hword, Bool.not_false, ↓reduceIte, hp.label label_2_at] at pc1
  refine flow hp b4_in_code run_b4 hwf pc1 hm1 fun st4 hm4 pc4 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, eval_reg,
    minus1_lt, hx0, true_and] at pc4
  by_cases hlo : (reg m .rsi).toNat < 64
  · simp only [hlo, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      next_pc b4_next] at pc4
    refine flow hp b5_in_code run_b5 hwf pc4 hm4 fun st5 hm5 pc5 ↦ ?_
    simp only [PcOk, hp.label label_10_at] at pc5
    refine flow hp b8_in_code run_b8lo hwf pc5 hm5 fun st8 hm8 pc8 ↦ ?_
    simp only [PcOk, next_pc b8_next] at pc8
    exact flow hp b9_in_code run_b9lo hwf pc8 hm8 fun _ hm hp ↦ finish hpre hm hp fin_lo (eval_lo m hx0 hlo)
  have hx64' : 64 < (reg m .rsi).toNat := by omega
  simp only [hlo, decide_false, Bool.not_false, ↓reduceIte, hp.label label_3_at] at pc4
  refine flow hp b6_in_code run_b6 hwf pc4 hm4 fun st6 hm6 pc6 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, eval_reg,
    minus65_lt, hx64', true_and] at pc6
  by_cases hhi : (reg m .rsi).toNat < 128
  · simp only [hhi, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      next_pc b6_next] at pc6
    refine flow hp b7_in_code run_b7 hwf pc6 hm6 fun st7 hm7 pc7 ↦ ?_
    simp only [PcOk, next_pc b7_next] at pc7
    refine flow hp b8_in_code run_b8hi hwf pc7 hm7 fun st8 hm8 pc8 ↦ ?_
    simp only [PcOk, next_pc b8_next] at pc8
    exact flow hp b9_in_code run_b9hi hwf pc8 hm8 fun _ hm hp ↦ finish hpre hm hp fin_hi (eval_hi m hx64' hhi)
  simp only [hhi, decide_false, Bool.not_false, ↓reduceIte, hp.label label_4_at] at pc6
  refine flow hp b10_in_code run_b10 hwf pc6 hm6 fun st10 hm10 pc10 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, eval_reg] at pc10
  by_cases htop : (reg m .rsi).toNat < 192
  · have hband := band (reg m .rsi) |>.mpr ⟨Nat.le_of_not_gt hhi, htop⟩
    simp only [hband, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      next_pc b10_next] at pc10
    refine flow hp b11_in_code run_b11 hwf pc10 hm10 fun st11 hm11 pc11 ↦ ?_
    simp only [PcOk, hp.label label_8_at] at pc11
    exact flow hp b9_in_code run_b9top hwf pc11 hm11 fun _ hm hp ↦
      finish hpre hm hp fin_top (eval_top m (Nat.le_of_not_gt hhi) htop)
  have hband : ((reg m .rsi) &&& 18446744073709551552#64) ≠ 128#64 :=
    fun h ↦ htop ((band _).mp h).2
  simp only [beq_eq_false_iff_ne.mpr hband, Bool.not_false, ↓reduceIte, hp.label label_5_at] at pc10
  refine flow hp b12_in_code run_b12 hwf pc10 hm10 fun st12 hm12 pc12 ↦ ?_
  simp only [PcOk, hp.label label_8_at] at pc12
  refine flow hp b9_in_code run_b9end hwf pc12 hm12 fun _ hm hp ↦ finish hpre hm hp fin_end ?_
  simp [qv, hlo, hhi, htop, Sym.eval]

end

end NativeRustcVmX64.Whir.QueryBits
