module

public import X86.Pilot.HashManyEnd
public meta import X86.Code.F.Lanes_hash_many_from_state_uninit
public meta import X86.Sym
public meta import X86.Pilot.HashManyWalks

/-!
# Pilot: `hash_many_from_state_uninit`, the remaining inputs

Past the groups (`wR`): the remaining inputs' index, digest offset and data offsets, or the epilogue when `n % 4 = 0`
(`rstep`). A remaining input (`wQ`, its bounds checks refuted) through `hash_from_state` (`qstep`), its digest at 288.
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

theorem and127 (x : BitVec 64) : BinOp.apply .and .W32 x (BitVec.ofNat 64 127) = BitVec.ofNat 64 (x.toNat % 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow, Nat.reduceMod]
  rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem mulN (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]

/-- The remaining inputs' data offset, `rsi + (1 - a) len`, as the binary computes it. -/
theorem r14_eq {n a L : Nat} (h : a ≤ n) :
    BitVec.ofNat 64 (n * L) + (BitVec.ofNat 64 1 - BitVec.ofNat 64 a) * BitVec.ofNat 64 L =
      BitVec.ofNat 64 ((n - a + 1) * L) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = a + r := ⟨n - a, by omega⟩
  rw [show a + r - a + 1 = r + 1 by omega, BitVec.mul_comm, BitVec.mul_sub, BitVec.mul_one, Nat.add_mul, Nat.add_mul,
    Nat.one_mul, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul a L, BitVec.mul_comm (BitVec.ofNat 64 a)]
  generalize BitVec.ofNat 64 L * BitVec.ofNat 64 a = Y
  rw [show Y + BitVec.ofNat 64 (r * L) + (BitVec.ofNat 64 L - Y) =
    BitVec.ofNat 64 (r * L) + (BitVec.ofNat 64 L - Y + Y) by ac_rfl, BitVec.sub_add_cancel]

theorem nm_eval [Labels] {E : Env} {n : Nat} (h : E.load 0 1104 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 58) :
    nmS.eval E = BitVec.ofNat 64 (4 * (n / 4)) := by
  simp only [nmS, Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  rw [BitVec.and_comm, show BitVec.ofNat 64 288230376151711740 = BitVec.ofNat 64 ((2 ^ 58 - 1) ^^^ (2 ^ 2 - 1)) by
    rfl, maskN hn (by decide) (by decide)]

-- `wR` again, so that its leaf's regions decide here.
sym_walk wRj := run code jumps [356, 324] 304 SF

theorem wRj_0 : (wRj.S0.reg .rsp == some (.ptr 0 1024) && keepR wRj.S0 [.rbp] &&
    writesWithin wRj.S0 [(0, 1056, 1064)]) = true := by decide +kernel

theorem wRj_1 : (wRj.S1.reg .rsp == some (.ptr 0 1024) && keepR wRj.S1 [.rbp, .r12] &&
    wRj.S1.reg .rcx == some nmS && wRj.S1.reg .rbx == some (.bin .and .W32 (.load 0 1096 8) (.lit 127)) &&
    wRj.S1.reg .r13 == some (.bin .shl .W64 (.bin .mul .W64 (.bin .shr .W64 (.load 0 1096 8) (.lit 7)) (.reg .r12))
      (.lit 2)) &&
    wRj.S1.reg .r14 == some (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.bin .sub .W64 (.lit 1) nmS) (.reg .r12))) &&
    wRj.S1.reg .r15 == some (.bin .and .W64 (.load 0 1096 8) (.lit 18446744073709551488)) &&
    wRj.S1.reg .rsi == some (.reg .rsi) && loadSym wRj.S1.mem 0 1056 8 == .reg .r15 &&
    writesWithin wRj.S1 [(0, 1056, 1064)] && wRj.S1.regions == [2112, 56]) = true := by decide +kernel

theorem and_m128v (x : BitVec 64) :
    x &&& BitVec.ofNat 64 18446744073709551488 = BitVec.ofNat 64 (x.toNat / 128 * 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [HashFromState.and_mask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

section
variable [Host]

/-- **Past the groups**: to the remaining inputs, or to the epilogue when the groups took every input. -/
theorem rstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hR : R304 k m st) : Eventually (step1 Host.exe) (fun st' => X356 k m st' ∨ Q324 k m (4 * ngOf m) st') st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hk : Kept m.dmem st.data.dmem := hR.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hR.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have h1104 : E.load 0 1104 8 = BitVec.ofNat 64 (nOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hR.rw.word_at (by simp [rs]))
  have h1096 : E.load 0 1096 8 = BitVec.ofNat 64 (olenOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans ((hR.rw.word_at (by simp [rs])).trans (toN _))
  have olt := P.olt
  have ol := P.ol
  have hnl : nOf m < 2 ^ 58 := by omega
  have h4 : 4 * ngOf m ≤ nOf m := by unfold ngOf; omega
  have hnm : nmS.eval E = BitVec.ofNat 64 (4 * ngOf m) := nm_eval h1104 hnl
  have hcond : (SBool.cmp .eq .W64 nmS (.load 0 1104 8)).eval E = decide (4 * ngOf m = nOf m) := by
    show CmpOp.apply .eq .W64 (nmS.eval E) (E.load 0 1104 8) = _
    rw [hnm, h1104, eqN (by omega) (by omega)]
  refine walk_then hp wRj hwf (by walk_ret) hR.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hc1 : (SBool.cmp .eq .W64 nmS (.load 0 1104 8)).eval E = true := hc.1
    rw [hcond] at hc1
    have he : 4 * ngOf m = nOf m := of_decide_eq_true hc1
    ok_split wRj_0 with hsp hkp hww
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    refine ⟨hpc', hR.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap),
      (hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .rbp (by simp)))).trans hR.rbp, ?_, ?_⟩
    · rw [← he]; exact doneK hpre hR.done h4 hf (fun p h => gT0 hpre (by decide) h)
    · rw [← he]; exact wrK hR.frame hf (fun p h => gT0 hpre (by decide) h)
  · have hc1 : (SBool.cmp .eq .W64 nmS (.load 0 1104 8)).eval E = false := hc.1
    rw [hcond] at hc1
    have hlt : 4 * ngOf m < nOf m := by have := of_decide_eq_false hc1; omega
    ok_split wRj_1 with hsp hkp hcx hbx h13 h14 h15 hsi h56 hww hr
    have hkq : ∀ q ∈ [Reg64.rbp, .r12], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    have h12 : E.regs .r12 = BitVec.ofNat 64 (lenOf m) := hR.r12.trans (toN _)
    have hdl := P.dl
    have d1 := P.d1
    have hmul : (4 * ngOf m) * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ h4
    rw [Nat.mul_assoc] at hmul
    have hsiv : E.regs .rsi = BitVec.ofNat 64 (nOf m * lenOf m) := by
      rw [show E.regs .rsi = _ from hR.rsi, toN (m.regs.get64 .rsi)]
      exact congrArg _ P.dl
    refine ⟨hpc', ⟨Nat.le_refl _, hR.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap),
      hR.rw.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap),
      (hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024), (hkq .rbp (by simp)).trans hR.rbp,
      (hkq .r12 (by simp)).trans hR.r12, ?_, doneK hpre hR.done h4 hf (fun p h => gT0 hpre (by decide) h),
      wrK hR.frame hf (fun p h => gT0 hpre (by decide) h)⟩, hlt, (hm'.regs .rcx _ hcx).trans hnm,
      (hm'.regs .rsi _ hsi).trans hR.rsi, (hm'.regs .r15 _ h15).trans ?_, (hm'.regs .rbx _ hbx).trans ?_,
      (hm'.regs .r13 _ h13).trans ?_, (hm'.regs .r14 _ h14).trans ?_⟩
    · rw [hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl (by decide), h56]
      exact hR.r15
    · show BinOp.apply .and .W64 (E.load 0 1096 8) (BitVec.ofNat 64 18446744073709551488) = _
      rw [h1096]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [and_m128v, BitVec.toNat_ofNat]
      exact congrArg (BitVec.ofNat 64) (by unfold ngOf nOf at *; omega)
    · show BinOp.apply .and .W32 (E.load 0 1096 8) (BitVec.ofNat 64 127) = _
      rw [h1096, and127, BitVec.toNat_ofNat]
      congr 1
      unfold ngOf nOf at *
      omega
    · show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (E.load 0 1096 8)
        (BitVec.ofNat 64 7)) (E.regs .r12)) (BitVec.ofNat 64 2) = _
      rw [h1096, shrN _ (by decide), h12, BitVec.toNat_ofNat,
        show olenOf m % 2 ^ 64 / 2 ^ 7 = ngOf m by unfold ngOf nOf at *; omega, mulN, shlN _ (by decide),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ngOf m * lenOf m < 2 ^ 64 by omega)]
      congr 1
      rw [Nat.mul_comm, Nat.mul_assoc]
    · show BinOp.apply .add .W64 (E.regs .rsi) (BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 1)
        (nmS.eval E)) (E.regs .r12)) = _
      rw [hsiv, hnm, h12]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact r14_eq (Nat.le_of_lt hlt)

/-! ## A remaining input -/

/-- What a remaining input's call keeps of the frame: the remaining inputs' words, the state's address, the digest's
slot and the next index. -/
def qw (m : MachineData) (i : Nat) : List (Nat × BitVec 64) :=
  rs m ++ [(1056, stOf m), (1040, outOf m + BitVec.ofNat 64 (32 * i)), (1048, BitVec.ofNat 64 (i + 1))]

/-- A remaining input's walk's environment. -/
def EQ (k : Nat) (m d : MachineData) : Env :=
  Env.ofMachine d [(G m, 2112), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 349)).toBitVec

/-- At `hash_from_state`'s call. -/
structure QAt (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  ge : 4 * ngOf m ≤ i
  lt : i < nOf m
  cf : CallFrame m (SA m) (ws m) st.data
  cq : CallFrame m (G m) (qw m i) st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 1016
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (olenOf m - 32 * i - 32)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 ((i + 1) * lenOf m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((nOf m - i) * lenOf m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (32 * i + 32)
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1312
  rsi : st.data.regs.get64 .rsi = inp m i
  rdx : st.data.regs.get64 .rdx = m.regs.get64 .rdx
  rcx : st.data.regs.get64 .rcx = stOf m
  done : Done m st.data.dmem i
  frame : SameOutside m.dmem st.data.dmem (Wr m i)

theorem eq_wf {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hQ : Q324 k m i st) :
    (EQ k m st.data).WF := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hmG, hnG⟩ := mapG hpre hQ.rc.cf.kept (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hQ.rc.cf.kept
  simp only [EQ]
  env_wf

/-- A remaining input's walk, to the call. -/
theorem q_walk {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st st1 : MachineState} (hQ : Q324 k m i st)
    (hm1 : Match (EQ k m st.data) wQ.S4 st1.data) : QAt m i st1 := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hc := hQ.rc
  have hlt := hQ.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hc.cf.kept (n := 2112) (by decide)
  have hwf := eq_wf hpre hQ
  have olt := P.olt
  have ol := P.ol
  ok_split wQ_4 with hdi hsi hdx hcx hsp hkp hbx h13 h14 h15 h48 h40 hww hr
  have hkq : ∀ q ∈ [Reg64.rbp, .r12], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 2112) := frameW hm1 hwf hww (by decide)
  have hW : ∀ o, o + 8 ≤ 2112 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wQ.S4.mem 0 o 8).eval (EQ k m st.data) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
  have h1120 : (EQ k m st.data).load 0 1120 8 = datOf m :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hc.rw.word_at (by simp [rs]))
  have h1128 : (EQ k m st.data).load 0 1128 8 = outOf m :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hc.rw.word_at (by simp [rs]))
  have h1056 : (EQ k m st.data).load 0 1056 8 = stOf m := (load_eq (r := 0) rfl hmG (by decide)).trans hc.w32
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (lenOf m) := hc.r12.trans (toN _)
  have c0 : CallFrame m (G m) (rs m ++ [(1056, stOf m)]) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hc.rw.words p) fun hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact hc.w32, hc.cf.df, hc.cf.kept⟩
  have c1 := c0.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  refine ⟨hc.ge, hlt, hc.cf.walk hm1 hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap),
    ⟨fun p hp => ?_, c1.df, c1.kept⟩, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 1016),
    (hkq .rbp (by simp)).trans hc.rbp, (hkq .r12 (by simp)).trans hc.r12, (hm1.regs .rbx _ hbx).trans ?_,
    (hm1.regs .r13 _ h13).trans ?_, (hm1.regs .r14 _ h14).trans ?_, (hm1.regs .r15 _ h15).trans ?_,
    (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1312), (hm1.regs .rsi _ hsi).trans ?_,
    (hm1.regs .rdx _ hdx).trans hc.r12, (hm1.regs .rcx _ hcx).trans h1056,
    doneK hpre hc.done (by omega) hf (fun p h => gT0 hpre (by decide) h),
    wrK hc.frame hf (fun p h => gT0 hpre (by decide) h)⟩
  · simp only [qw, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl | rfl
    · exact c1.words p (List.mem_append_left _ hp)
    · exact c1.words _ (by simp)
    · rw [hW 1040 (by decide), h40]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) ((EQ k m st.data).load 0 1128 8) = _
      rw [hQ.r15, h1128]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · rw [hW 1048 (by decide), h48]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
      rw [hQ.rcx, bvAdd]
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (st.data.regs.get64 .rbx) = _
    rw [hQ.rbx]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .r13) = _
    rw [h12, hQ.r13, bvAdd, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  · show BinOp.apply .sub .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r12) = _
    rw [hQ.r14, h12, Nat.add_mul, Nat.one_mul, bvSub (by omega), Nat.add_sub_cancel]
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .r15) = _
    rw [hQ.r15, bvAdd, Nat.add_comm]
  · show BinOp.apply .add .W64 ((EQ k m st.data).load 0 1120 8) (st.data.regs.get64 .r13) = _
    rw [h1120, hQ.r13]
    simp only [BinOp.apply, low_W64, ext_W64, inp]

omit [Host] in
/-- `hash_from_state`'s stack, 832 below its entry RSP. -/
theorem q_F {m : MachineData} {d : MachineData} (h : rspOf d = G m + BitVec.ofNat 64 1016) :
    HashFromState.F d = G m + BitVec.ofNat 64 184 := by
  unfold HashFromState.F
  rw [h, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 184 + BitVec.ofNat 64 832 by decide, ← BitVec.add_assoc,
    BitVec.add_sub_cancel]

/-- `hash_from_state`'s precondition at the call. -/
theorem q_pre {m : MachineData} (hpre : Pre m) {i : Nat} {st1 : MachineState} (hq : QAt m i st1) :
    HashFromState.Pre st1.data := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hk1 := hq.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1 (n := 2944) (by decide)
  have g0 := hnG
  unfold NoWrap at g0
  have hlt := hq.lt
  have d1 := P.d1; have dT := P.dT; have s1 := P.s1; have sT := P.sT; have hdl := P.dl
  have hle : (i + 1) * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hle
  have ei := inp_nat hpre (Nat.le_of_lt hlt)
  have rN := hpre.rcNw
  have rK := hpre.rcK
  unfold NoWrap at rN
  unfold Apart at rK
  have hdat : HashFromState.dataOf st1.data = inp m i := hq.rsi
  have hlen : HashFromState.lenOf st1.data = lenOf m := by
    unfold HashFromState.lenOf lenOf; rw [hq.rdx]
  have hst : HashFromState.stOf st1.data = stOf m := hq.rcx
  have hout : HashFromState.outOf st1.data = G m + BitVec.ofNat 64 1312 := hq.rdi
  have hF := q_F hq.rsp
  obtain ⟨hmI, hnI⟩ := mapIn hpre hk1 (i := i) (o := 0) (n := lenOf m) hlt (by omega)
  rw [BitVec.add_zero] at hmI hnI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_⟩ <;>
    try simp only [hdat, hlen, hst, hout, hF, hq.rsp]
  · exact hmI
  · exact hnI
  · rw [ei]; omega
  · exact hpre.sMap.of_kept hk1
  · exact hpre.sNw
  · exact hmG.shift (by omega)
  · exact hnG.shift (by omega) (by omega)
  · rw [toNat_add_ofNat _ _ (by omega)]; omega
  · exact hmG.shift (by omega)
  · exact hnG.shift (by omega) (by omega)
  · rw [toNat_add_ofNat _ _ (by omega)]; omega
  · exact hq.cf.df.trans hpre.df
  · unfold Apart; rw [ei, toNat_add_ofNat _ _ (by omega)]; omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact tblK hpre hq.frame (by omega) hpre.rcAt (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcNw)
      (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcK)
      (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcO)
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega

/-- **A remaining input's `hash_from_state`**: its digest at 288. -/
theorem q_call (hhf : Spec (Labels.label hfsL) HashFromState.Pre HashFromState.Post) {k : Nat} {env : Env}
    {m : MachineData} (hpre : Pre m) {i : Nat} {st1 : MachineState} (hq : QAt m i st1)
    (hpc1 : Stop.Ok env k st1 (.call hfsL 349)) : Eventually (step1 Host.exe) (Q349 k m i) st1 := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hmG, hnG⟩ := mapG hpre hq.cf.kept (n := 2112) (by decide)
  have g0 := hnG
  unfold NoWrap at g0
  have hout : HashFromState.outOf st1.data = G m + BitVec.ofNat 64 1312 := hq.rdi
  have hF := q_F hq.rsp
  refine CallFrame.step hq.cf hpc1 hhf (q_pre hpre hq)
    (X := fun p => InRange (G m + BitVec.ofNat 64 1312) 32 p ∨ InRange (G m + BitVec.ofNat 64 184) 832 p)
    (fun d' h => by obtain ⟨-, hf, hsv⟩ := h; rw [hout, hF] at hf; exact ⟨hf, hsv⟩)
    (fun p hp j hj hin => hin.elim (saNot hpre (by omega) p hp j hj) (saNot hpre (by omega) p hp j hj))
    fun st2 hpc2 hsp2 hQ hcf2 hcs2 => .done _ ?_
  obtain ⟨hdg, hf2, hsv2⟩ := hQ
  rw [hout, hF] at hf2
  have cq2 := hq.cq.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl)
  have hX : ∀ p, (InRange (G m + BitVec.ofNat 64 1312) 32 p ∨ InRange (G m + BitVec.ofNat 64 184) 832 p) →
      InRange (T m) 3024 p := fun p h => h.elim (gT hpre (by decide)) (gT hpre (by decide))
  refine ⟨hpc2, ⟨hq.ge, hcf2, ⟨fun p hp => cq2.words p (List.mem_append_left _ hp), cq2.df, cq2.kept⟩,
    by rw [rsp_back hq.rsp hsp2, fG], (hcs2 .rbp rfl).trans hq.rbp, (hcs2 .r12 rfl).trans hq.r12,
    cq2.word_at (by simp [qw]), doneK hpre hq.done (by have := hq.lt; omega) hf2 hX, wrK hq.frame hf2 hX⟩,
    hq.lt, (hcs2 .r15 rfl).trans hq.r15, (hcs2 .rbx rfl).trans hq.rbx, (hcs2 .r13 rfl).trans hq.r13,
    (hcs2 .r14 rfl).trans hq.r14, cq2.word_at (by simp [qw]), cq2.word_at (by simp [qw]), fun j hj => ?_⟩
  have hlen : HashFromState.lenOf st1.data = lenOf m := by
    unfold HashFromState.lenOf lenOf; rw [hq.rdx]
  rw [add_ofNat_add, ← hout, hdg j hj, final_eq,
    show HashFromState.stOf st1.data = stOf m from hq.rcx, show HashFromState.dataOf st1.data = inp m i from hq.rsi,
    hlen, fin_congr hpre hq.frame (Nat.le_of_lt hq.lt) hq.lt]

/-- **A remaining input**: its bounds checks, then `hash_from_state`. -/
theorem qstep {k : Nat} (hp : Placed code k) (hhf : Spec (Labels.label hfsL) HashFromState.Pre HashFromState.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hQ : Q324 k m i st) :
    Eventually (step1 Host.exe) (Q349 k m i) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hc := hQ.rc
  have hlt := hQ.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hc.cf.kept (n := 2112) (by decide)
  have olt := P.olt; have ol := P.ol; have hdl := P.dl; have d1 := P.d1
  let E := EQ k m st.data
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have h1096 : E.load 0 1096 8 = BitVec.ofNat 64 (olenOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans ((hc.rw.word_at (by simp [rs])).trans (toN _))
  have h12 : (Sym.reg .r12).eval E = BitVec.ofNat 64 (lenOf m) := hc.r12.trans (toN _)
  have hsiv : (Sym.reg .rsi).eval E = BitVec.ofNat 64 (nOf m * lenOf m) := by
    show st.data.regs.get64 .rsi = _
    rw [hQ.rsi, toN (m.regs.get64 .rsi)]
    exact congrArg _ P.dl
  have hn1 : nOf m * lenOf m < 2 ^ 64 := by omega
  have hni : (nOf m - i) * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hil : i * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
  have hL : lenOf m ≤ (nOf m - i) * lenOf m := Nat.le_mul_of_pos_left _ (by omega)
  have t0 : (SBool.cmp .ult .W64 (.load 0 1096 8) (.reg .r15)).eval E = false := by
    show CmpOp.apply .ult .W64 (E.load 0 1096 8) (st.data.regs.get64 .r15) = false
    rw [h1096, hQ.r15, ultN (by omega) (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  have t1 : (SBool.or (SBool.cmp .ult .W64 (.reg .rbx) (.lit 31)) (SBool.cmp .eq .W64 (.reg .rbx) (.lit 31))).eval E =
      false := by
    show (CmpOp.apply .ult .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 31) ||
      CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 31)) = false
    rw [hQ.rbx, ultN (by omega) (by omega), eqN (by omega) (by omega)]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hsub : (Sym.bin .sub .W64 (.reg .r14) (.reg .r12)).eval E = BitVec.ofNat 64 ((nOf m - i) * lenOf m) := by
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r14) ((Sym.reg .r12).eval E) = _
    rw [hQ.r14, h12, Nat.add_mul, Nat.one_mul, bvSub (by omega), Nat.add_sub_cancel]
  have t2 := gtFalse (X := .reg .r13) (Y := .reg .rsi)
    (show (Sym.reg .r13).eval E = BitVec.ofNat 64 (i * lenOf m) from hQ.r13) hsiv (by omega) hn1 hil
  have t3 := gtFalse (X := .reg .r12) (Y := .bin .sub .W64 (.reg .r14) (.reg .r12)) h12 hsub (by omega) (by omega) hL
  refine walk_then hp wQ (eq_wf hpre hQ) (by walk_ret) hQ.pc hm
    ⟨fun _ ⟨_, hc', _⟩ => absurd (t0.symm.trans hc'.1) Bool.false_ne_true,
    fun _ ⟨_, hc', _⟩ => absurd (t1.symm.trans hc'.1) Bool.false_ne_true,
    fun _ ⟨_, hc', _⟩ => absurd (t2.symm.trans hc'.1) Bool.false_ne_true,
    fun _ ⟨_, hc', _⟩ => absurd (t3.symm.trans hc'.1) Bool.false_ne_true,
    fun st1 ⟨hm1, _, hpc1⟩ => q_call hhf hpre (q_walk hpre hQ hm1) hpc1, trivial⟩

end

end

end X86.Pilot.HashMany
