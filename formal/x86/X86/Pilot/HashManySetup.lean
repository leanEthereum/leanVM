module

public import X86.Pilot.HashManyKit

/-!
# Pilot: `hash_many_from_state_uninit`, the setup

The pushes and the alignment (`wE`, to `P10`), then the asserts and the frame's words (`wP`): the block count by
`hash_from_state`'s magic multiplication (`HashFromState.blkS_eval`), the tail's word count, partial length and padding
byte from it; to the first group's head or past the groups.
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit
open X86.Pilot.HashFromState (hiS blkS hiS_eval blkS_eval div136)
open X86.Pilot.KeccakF (tbl)

@[expose] public section

/-! ## Arithmetic of the setup's words -/

theorem ofNat_sub' (a b : Nat) (h : b ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `x` with the bits from `k` to `B` kept. -/
theorem maskN {x B k : Nat} (hx : x < 2 ^ B) (hk : k ≤ B) (hB : B ≤ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 ((2 ^ B - 1) ^^^ (2 ^ k - 1)) = BitVec.ofNat 64 (2 ^ k * (x / 2 ^ k)) := by
  have hpB : 2 ^ B ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hB
  have hpk : 2 ^ k ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hk
  have hM : (2 ^ B - 1) ^^^ (2 ^ k - 1) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (by omega) (by omega)) hpB
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_div_le x (2 ^ k)) (by omega))]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    show 2 ^ k * (x / 2 ^ k) = (x >>> k) <<< k by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm],
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hik : i < k
  · simp [hik, show i < B by omega, show ¬(k ≤ i) by omega]
  · by_cases hiB : i < B
    · simp only [hik, hiB, decide_true, decide_false, Bool.xor_false, Bool.and_true, ge_iff_le,
        show k ≤ i by omega, Bool.true_and]
      congr 1; omega
    · simp only [hik, hiB, decide_false, Bool.xor_false, Bool.and_false, ge_iff_le, show k ≤ i by omega,
        decide_true, Bool.true_and]
      rw [show k + (i - k) = i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem trunc32 (x : BitVec 64) (h : x.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem and32 (x : BitVec 64) (c : Nat) (hx : x.toNat < 2 ^ 32) (hc : c < 2 ^ 32) :
    BinOp.apply .and .W32 x (BitVec.ofNat 64 c) = BitVec.ofNat 64 (x.toNat &&& c) := by
  have hx' : x.toNat < 4294967296 := hx
  have hc' : c < 4294967296 := hc
  have hand : x.toNat &&& c < 4294967296 := Nat.lt_of_le_of_lt Nat.and_le_left hx'
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt (show c < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt (show x.toNat &&& c < 18446744073709551616 by omega)]

theorem and7 : ∀ t < 136, t &&& 7 = t % 8 := by decide
theorem and248 : ∀ t < 136, t &&& 248 = 8 * (t / 8) := by decide
theorem and992 : ∀ t < 136, 4 * t &&& 992 = 32 * (t / 8) := by decide

section
variable [Labels]

/-- The tail's length. -/
theorem tlS_eval (E : Env) : tlS.eval E = BitVec.ofNat 64 ((E.regs .rdx).toNat % 136) := by
  have hx := (E.regs .rdx).isLt
  show BinOp.apply .sub .W64 (E.regs .rdx) (blkS.eval E) = _
  rw [blkS_eval]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

theorem tl_toNat (E : Env) : (tlS.eval E).toNat = (E.regs .rdx).toNat % 136 := by
  rw [tlS_eval, BitVec.toNat_ofNat]; omega

theorem ptS_eval (E : Env) : ptS.eval E = BitVec.ofNat 64 ((E.regs .rdx).toNat % 136 % 8) := by
  show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (tlS.eval E)) (BitVec.ofNat 64 7) = _
  have h := tl_toNat E
  rw [trunc32 _ (by omega), and32 _ _ (by omega) (by decide), h, and7 _ (by omega)]

theorem w8S_eval (E : Env) : w8S.eval E = BitVec.ofNat 64 (8 * ((E.regs .rdx).toNat % 136 / 8)) := by
  show BinOp.apply .and .W32 (tlS.eval E) (BitVec.ofNat 64 248) = _
  have h := tl_toNat E
  rw [and32 _ _ (by omega) (by decide), h, and248 _ (by omega)]

theorem w32S_eval (E : Env) : w32S.eval E = BitVec.ofNat 64 (32 * ((E.regs .rdx).toNat % 136 / 8)) := by
  show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (tlS.eval E) (BitVec.ofNat 64 4)))
    (BitVec.ofNat 64 992) = _
  have h := tl_toNat E
  have hm : (BinOp.apply .mul .W64 (tlS.eval E) (BitVec.ofNat 64 4)).toNat = 4 * ((E.regs .rdx).toNat % 136) := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, h, BitVec.toNat_ofNat]; omega
  rw [trunc32 _ (by omega), and32 _ _ (by omega) (by decide), hm, and992 _ (by omega)]

omit [Labels] in
theorem pad8 : ∀ p < 8, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (8 * p)) =
    BitVec.ofNat 64 (2 ^ (8 * p)) := by decide

theorem padS_eval (E : Env) : padS.eval E = BitVec.ofNat 64 (2 ^ (8 * ((E.regs .rdx).toNat % 136 % 8))) := by
  show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (ptS.eval E)
    (BitVec.ofNat 64 8))) = _
  have hp : BinOp.apply .mul .W64 (ptS.eval E) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 * ((E.regs .rdx).toNat % 136 % 8)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, ptS_eval, BitVec.toNat_ofNat]; omega
  rw [hp, trunc32 _ (by rw [BitVec.toNat_ofNat]; omega), pad8 _ (by omega)]

omit [Labels] in
theorem shrN (x : BitVec 64) {k : Nat} (hk : k < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (x.toNat / 2 ^ k) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
    simp only [shiftCount, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, shiftMask]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  show (x >>> k).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

theorem l5S_eval (E : Env) : l5S.eval E = BitVec.ofNat 64 (5 * (E.regs .rdx).toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [l5S, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem nb_eval (E : Env) : (Sym.bin .shr .W64 hiS (.lit 7)).eval E = BitVec.ofNat 64 ((E.regs .rdx).toNat / 136) := by
  show BinOp.apply .shr .W64 (hiS.eval E) (BitVec.ofNat 64 7) = _
  rw [shrN _ (by decide), hiS_eval, Nat.div_div_eq_div_mul, ← div136 _ (E.regs .rdx).isLt, Nat.div_div_eq_div_mul]

end

/-! ## The pushes and the alignment -/

section
variable [Host]

/-- After the alignment. -/
structure P10 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 10)
  cf : CallFrame m (SA m) (ws m) st.data
  rsp : rspOf st.data = F m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  regs : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9], st.data.regs.get64 q = m.regs.get64 q
  frame : SameOutside m.dmem st.data.dmem (InRange (SA m) 48)

theorem entryE {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (P10 k m) ⟨m, Host.addrOf k⟩ := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hmS, hnS⟩ := mapSA hpre (Kept.refl m.dmem)
  let E := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m := match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa_add m)).symm, trivial⟩
    trivial trivial trivial
  ok_split wE_ok with hsp hbp hkp h0 h8 h16 h24 h32 h40 hww hr
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hnS.mono (by omega))
      (by decide)
    simpa only [BitVec.add_zero, Nat.sub_zero, E, Env.ofMachine_mem0] using h
  have hW : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (SA m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 56) (by rw [hr]; rfl) rfl ho
  have hreg : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9] ++ [.rbx, .r12, .r13, .r14, .r15],
      st1.data.regs.get64 q = m.regs.get64 q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  refine ⟨hpc1, ⟨fun p hp => ?_, hm1.df, hm1.kept hwf⟩, (hm1.regs .rsp _ hsp).trans ?_,
    (hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40), fun q hq => hreg q (List.mem_append_left _ hq), hf1⟩
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hW 0 (by decide), h0]; rfl
    · rw [hW 8 (by decide), h8]; rfl
    · rw [hW 16 (by decide), h16]; rfl
    · rw [hW 24 (by decide), h24]; rfl
    · rw [hW 32 (by decide), h32]; rfl
    · rw [hW 40 (by decide), h40]; rfl
    · refine (hf1.word fun t ht => ?_).trans (by rw [sa_add])
      unfold NoWrap at hnS
      range_omega
  · show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E)
      (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 1920) = F m
    rw [ptr0 rfl]
    rfl

omit [Host] in
theorem al32 (x : BitVec 64) (h : x.toNat % 32 = 0) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 31)) (BitVec.ofNat 64 0) = true := by
  simp only [CmpOp.apply, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow, Nat.reduceMod, Nat.zero_mod]
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [Host] in
theorem mask63 (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    BitVec.ofNat 64 9223372036854775680 &&& x = BitVec.ofNat 64 (128 * (x.toNat / 128)) := by
  rw [BitVec.and_comm, ← maskN (x := x.toNat) (B := 63) (k := 7) h (by decide) (by decide), BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  rfl

omit [Host] in
theorem toNat_bv (x y : BitVec 64) (h : x.toNat = y.toNat) : x = y := BitVec.eq_of_toNat_eq h

/-- **The setup**: the asserts, the frame's words; to the first group's head, or past the groups. -/
theorem entryP {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (h : P10 k m st) :
    Eventually (step1 Host.exe) (fun st => H72 k m 0 st ∨ R304 k m st) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hk : Kept m.dmem st.data.dmem := h.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have eN := hpre.eNw
  have eK := hpre.eK
  unfold NoWrap at eN
  unfold Apart at eK
  have hEb : BytesAt st.data.dmem (tbl endL) endBytes := hpre.eAt.of_sameOutside h.frame fun j hj hin => by
    rw [inRange_iff (by omega)] at hin
    have hj' : j < 8 := hj
    rw [toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have hmE : Mapped st.data.dmem (tbl endL) 8 := X86.Mapped.of_bytesAt hEb
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56), (tbl endL, 8)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hm : Match E SP st.data := by
    have h0 : Match E (init [2112, 56, 8] [(.rsp, .ptr 0 1024)] [(endL, 2)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨h.rsp.trans (by rw [fg]; exact (eval_ptr rfl 1024).symm), trivial⟩
        ⟨Env.base_eq rfl, trivial⟩ trivial trivial
    exact (h0.withAlign (r := 0) (k := 5) (by align_omega)).withKnownTable (r := 2)
      (by rw [Env.base_eq (b := tbl endL) (n := 8) rfl]; exact hEb) endW_ok
  have hreg : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9], E.regs q = m.regs.get64 q := h.regs
  have hrdi := hreg .rdi (by simp)
  have hrsi := hreg .rsi (by simp)
  have hrdx := hreg .rdx (by simp)
  have hrcx := hreg .rcx (by simp)
  have hr8 := hreg .r8 (by simp)
  have hr9 := hreg .r9 (by simp)
  have hol := hpre.oAl
  have holt := hpre.oLt
  have hdl := P.dl
  unfold olenOf at hol holt
  unfold dlenOf nOf olenOf lenOf at hdl
  have hmask : maskS.eval E = BitVec.ofNat 64 (128 * ngOf m) := by
    show BitVec.ofNat 64 9223372036854775680 &&& E.regs .r9 = _
    rw [hr9, mask63 _ holt]
    unfold ngOf nOf olenOf
    rw [Nat.div_div_eq_div_mul]
  have hng : 128 * ngOf m < 2 ^ 64 := by unfold ngOf nOf olenOf; omega
  have hframe : ∀ (S : SState) (st' : MachineState), Match E S st'.data →
      writesWithin S [(0, 1048, 1312)] = true →
      SameOutside m.dmem st'.data.dmem (Wr m 0) ∧ CallFrame m (SA m) (ws m) st'.data := fun S st' hm' hww => by
    have hf := hm'.sameOutside_range hwf hww (r := 0) (sz := 2112) (lo := 1048) (hi := 1312) rfl
      (hnG.mono (by omega)) (by decide)
    refine ⟨(h.frame.trans hf).mono fun q hq => .inr (hq.elim (saT hpre) (gT hpre (by omega))),
      h.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap)⟩
  refine walk_then hp wP hwf (by walk_ret) h.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · exfalso
    have hc1 : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r9) (.lit 31)) (.lit 0))).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, hr9, al32 _ hol, Bool.not_true] at hc1
    exact Bool.false_ne_true hc1
  · exfalso
    have hc1 : (SBool.not (SBool.cmp .eq .W64 (.reg .rsi) (.bin .mul .W64 (.bin .shr .W64 (.reg .r9) (.lit 5))
      (.reg .rdx)))).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hr9, hrsi, hrdx, shrN _ (show 5 < 64 by decide),
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc1
    apply hc1
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have := (m.regs.get64 .rsi).isLt
    rw [Nat.mod_eq_of_lt (show (m.regs.get64 .r9).toNat / 2 ^ 5 < 2 ^ 64 by omega), ← hdl, Nat.mod_eq_of_lt this]
  · -- Past the groups.
    ok_split wP_2 with hsp h12 h15 hsi hkp hw96 hw104 hw112 hw120 hw128 hww hr
    have hc1 : (SBool.cmp .eq .W64 maskS (.lit 0)).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hmask, beq_iff_eq] at hc1
    have hng0 : ngOf m = 0 := by
      have := congrArg BitVec.toNat hc1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hng] at this
      omega
    obtain ⟨hfr, hcf⟩ := hframe _ st' hm' (by
      refine List.all_eq_true.mpr fun w hw => ?_
      have := List.all_eq_true.mp hww w hw
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at this ⊢
      omega)
    have hW : ∀ o, o + 8 ≤ 2112 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S2.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc', hcf, ⟨fun p hp => ?_, hm'.df.trans h.cf.df, h.cf.kept.trans (hm'.kept hwf)⟩,
      (hm'.regs .rsp _ hsp).trans (by rw [fg]; exact eval_ptr rfl 1024), (hkq .rbp (by simp)).trans h.rbp,
      (hm'.regs .r12 _ h12).trans hrdx, (hm'.regs .r15 _ h15).trans hrcx, (hm'.regs .rsi _ hsi).trans hrsi,
      fun i hi => absurd hi (by omega), by rw [hng0]; exact hfr⟩
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [hW 1096 (by decide), hw96]; exact hr9
    · rw [hW 1104 (by decide), hw104]
      show BinOp.apply .shr .W64 (E.regs .r9) (BitVec.ofNat 64 5) = _
      rw [hr9, shrN _ (by decide)]; rfl
    · rw [hW 1112 (by decide), hw112]; exact hrsi
    · rw [hW 1120 (by decide), hw120]; exact hrdi
    · rw [hW 1128 (by decide), hw128]; exact hr8
  · -- The first group.
    ok_split wP_3 with hsp hdx hdi hbx h12 h13 h15 hsi hkp hsl hww hr
    have hc1 : (SBool.cmp .eq .W64 maskS (.lit 0)).eval E = false := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hmask, beq_eq_false_iff_ne, ne_eq] at hc1
    have hng1 : 1 ≤ ngOf m := by
      rcases Nat.eq_zero_or_pos (ngOf m) with h0 | h0
      · exact absurd (by rw [h0]) hc1
      · exact h0
    obtain ⟨hfr, hcf⟩ := hframe _ st' hm' hww
    have hW : ∀ o, o + 8 ≤ 2112 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S3.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
    simp only [slotsP, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hsl
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22,
      s23⟩ := hsl
    have hL := (m.regs.get64 .rdx).isLt
    have hcc : WordsAt st'.data.dmem (G m) (cs m ++ gw m 0) := by
      intro p hp
      simp only [cs, gw, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hW 1048 (by decide), s1, ptS_eval, hrdx]; rfl
      · rw [hW 1088 (by decide), s2]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 1088) (BinOp.apply .add .W64 ((Sym.ptr 0 1024).eval E)
          (w32S.eval E)) = _
        rw [show (Sym.ptr 0 1024).eval E = G m + BitVec.ofNat 64 1024 from eval_ptr rfl 1024, w32S_eval, hrdx]
        show _ = F m + _
        rw [fo]
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold wOf lenOf
        omega
      · rw [hW 1096 (by decide), s3]; exact hr9
      · rw [hW 1104 (by decide), s4]
        show BinOp.apply .shr .W64 (E.regs .r9) (BitVec.ofNat 64 5) = _
        rw [hr9, shrN _ (by decide)]; rfl
      · rw [hW 1112 (by decide), s5]; exact hrsi
      · rw [hW 1120 (by decide), s6]; exact hrdi
      · rw [hW 1128 (by decide), s7]; exact hr8
      · rw [hW 1144 (by decide), s8]
        show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (l5S.eval E) (w8S.eval E)) (blkS.eval E) = _
        rw [l5S_eval, w8S_eval, blkS_eval, hrdx]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [ofNat_sub' _ _ (by omega), ofNat_sub' _ _ (by omega)]; rfl
      · rw [hW 1152 (by decide), s9]
        show BinOp.apply .add .W64 (blkS.eval E) (w8S.eval E) = _
        rw [w8S_eval, blkS_eval, hrdx]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_add]; rfl
      · rw [hW 1160 (by decide), s10]
        show BinOp.apply .sub .W64 (l5S.eval E) (blkS.eval E) = _
        rw [l5S_eval, blkS_eval, hrdx]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [ofNat_sub' _ _ (by omega)]; rfl
      · rw [hW 1168 (by decide), s11, blkS_eval, hrdx]; rfl
      · rw [hW 1176 (by decide), s12, w32S_eval, hrdx]; rfl
      · rw [hW 1208 (by decide), s13, nb_eval, hrdx]; rfl
      · rw [hW 1248 (by decide), s14]; rfl
      · rw [hW 1256 (by decide), s15]; rfl
      · rw [hW 1264 (by decide), s16]; rfl
      · rw [hW 1272 (by decide), s17]; rfl
      · rw [hW 1280 (by decide), s18, padS_eval, hrdx]; rfl
      · rw [hW 1288 (by decide), s19, padS_eval, hrdx]; rfl
      · rw [hW 1296 (by decide), s20, padS_eval, hrdx]; rfl
      · rw [hW 1304 (by decide), s21, padS_eval, hrdx]; rfl
      · rw [hW 1064 (by decide), s22]
        show E.regs .rdi = inp m (4 * 0)
        rw [hrdi]; simp [inp, datOf]
      · rw [hW 1080 (by decide), s23]
        show BinOp.apply .add .W64 (E.regs .rdi) (blkS.eval E) = _
        rw [hrdi, blkS_eval, hrdx]
        simp [inp, datOf, nbOf, lenOf, BinOp.apply, low_W64, ext_W64]
    have hkq : ∀ q ∈ [Reg64.rbp], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc', ⟨by unfold ngOf at hng1; omega, hcf,
      ⟨hcc, hm'.df.trans h.cf.df, h.cf.kept.trans (hm'.kept hwf)⟩,
      (hm'.regs .rsp _ hsp).trans (by rw [fg]; exact eval_ptr rfl 1024), (hkq .rbp (by simp)).trans h.rbp,
      (hm'.regs .r12 _ h12).trans hrdx, (hm'.regs .r13 _ h13).trans ?_, (hm'.regs .rbx _ hbx).trans ?_,
      fun i hi => absurd hi (by omega), by simpa only [Nat.mul_zero] using hfr⟩,
      (hm'.regs .rdx _ hdx).trans rfl, (hm'.regs .rsi _ hsi).trans hrsi,
      (hm'.regs .rdi _ hdi).trans (by rw [hmask]; rfl), (hm'.regs .r15 _ h15).trans hrcx⟩
    · show BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 4) = _
      rw [hrdx]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
      unfold lenOf
      omega
    · show E.regs .r8 = _
      rw [hr8]; simp [outOf]

end

end

end X86.Pilot.HashMany
