module

public import ProverX64V3Clmul.KeccakGkr.Prove.Steps
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksPoint
public import ProverX64V3Clmul.KeccakGkr.Prove.TailAt267

/-!
# `Witness::prove`'s point (x86-64)

From the point's buffer (`c104`) to the point written (`c144`): the instance's `n_log - 4` last
variables copied in (`c104` to `c125`, `memcpy` returning at `c124`), then the segment
(`c125` to `c144`, `memcpy` returning at `c143`). `do_reserve_and_handle`'s blocks (`2137`,
`2147`) are not reached: the buffer's capacity is the point's length.

- `PG`: the ghosts' facts from the point's buffer on;
- `P124`, `P143`: the buffer with the instance's part, with the point;
- `memcpyPre_mk`: `memcpy`'s precondition from its ranges' bytes;
- `RunAt.rdByte`, `RunAt.blockByte`: a read byte, a byte of a block of the run;
- `c104_step`, `c124_step`, `c125_step`, `c143_step`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (ElemsAt SliceAt F192At)

@[expose] public section

variable [Kraken.Labels]

/-- The point's buffer's block and the segment's. -/
def ptBl (c : Call) (g : Nat → BitVec 64) : List Region := (g 38, 24 * ptLen c) :: segBl c g

/-- **The ghosts' facts from the point's buffer on**: its capacity and length `L` (`39`, `40`),
`output.instance`'s buffer (`41`), the buffer (`38`) nonzero and `8`-aligned. -/
structure PG (c : Call) (g : Nat → BitVec 64) : Prop where
  g39 : g 39 = BitVec.ofNat 64 (ptLen c)
  g40 : g 40 = BitVec.ofNat 64 (ptLen c)
  inst : SliceAt 24 8 (F192At c.Rd) c.m0.dmem (g 41).toNat c.output.instance
  ne : g 38 ≠ 0
  al : (g 38).toNat % 8 = 0

/-- **The instance's part copied** (`c124`, `c125`): its `n_log - 4` last variables in the
buffer. -/
def P124 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PG c g ∧ PV c (ptBl c g) [((g 38).toNat, c.output.instance.drop 4)] g d

/-- **The point written** (`c143`, `c144`). -/
def P143 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PG c g ∧ PV c (ptBl c g) [((g 38).toNat, pointM c)] g d

end

/-! ## Values and conditions -/

public section

variable [Kraken.Labels] {c : Call}

theorem nl4_eval {env : Env} {a : Nat} (h31 : env.vars 31 = BitVec.ofNat 64 a) (h4 : 4 ≤ a) :
    nl4.eval env = BitVec.ofNat 64 (a - 4) := by
  simp only [nl4, Sym.eval, BinOp.apply, low_W64, ext_W64, h31]
  rw [BitVec.add_comm]
  exact ofNat_sub4 h4

/-- `x > y`, as the code tests it (`ja`): neither below nor equal. -/
theorem gt_cond {env : Env} {x y : Sym} {a b : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval env =
      decide (b < a) := by
  simp only [SBool.eval, CmpOp.apply, hx, hy, low_W64]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_ge b a with h | h
    · exact h
    · exfalso
      rcases Nat.lt_or_eq_of_le h with h | h
      · exact h1 (by omega)
      · exact h2 (by rw [h])
  · intro h
    refine ⟨by omega, fun he ↦ ?_⟩
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    omega

/-- `x & x = 0`, as the code tests it (`test`). -/
theorem zero_cond {env : Env} {x : Sym} {a : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = decide (a = 0) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hx,
    BitVec.and_self]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
    simpa using this
  · intro h; subst h; rfl

/-! ## `memcpy`'s precondition -/

omit [Kraken.Labels] in
/-- **`memcpy`'s precondition** from its ranges: data memory not wrapping around, the source's and
the return address's bytes none of the destination's, `n > 0`. -/
theorem memcpyPre_mk {m : MachineData} {S : Nat} (hst : StackOk m S)
    (hdm : Mapped m.dmem (reg m .rdi) (reg m .rdx).toNat)
    (hsm : Mapped m.dmem (reg m .rsi) (reg m .rdx).toNat)
    (hdw : NoWrap (reg m .rdi) (reg m .rdx).toNat) (hsw : NoWrap (reg m .rsi) (reg m .rdx).toNat)
    (hn0 : 0 < (reg m .rdx).toNat)
    (hsd : ∀ i < (reg m .rdx).toNat,
      ¬InRange (reg m .rdi) (reg m .rdx).toNat (reg m .rsi + BitVec.ofNat 64 i))
    (hrd : ∀ i < 8, ¬InRange (reg m .rdi) (reg m .rdx).toNat (rspOf m + BitVec.ofNat 64 i)) :
    MemcpyPre m :=
  ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst (Nat.zero_le _), hdm, hsm, hdw, hsw,
    apart_of_bytes hn0 hn0 hsd, apart_of_bytes hn0 (by decide) hrd⟩

/-! ## Bytes along the run -/

/-- **A read byte** of a slice of the entry's: data memory along the run, and none of a block of
the run's. -/
theorem RunAt.rdByte (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : Sponge} {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d) {p : BitVec 64}
    (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) :
    (d.dmem.get? p).isSome ∧ ∀ b ∈ bl, ¬InRange b.1 b.2 p := by
  obtain ⟨ho, -, -, -, -⟩ := he.rd p hp
  refine ⟨h.frame.1 p (fun h' ↦ h'.elim ho fun h' ↦ (he.oldLine_off h').2.2.1 hp) hm, fun b hb hin ↦ ?_⟩
  rcases (h.blocks b hb).2 p hin with h' | h' | h'
  · exact ho h'
  · exact not_unm_of_isSome hm h'
  · exact (he.rdX p hp).1 (ProvePre.oldLine_shared h')

/-- **A byte on the call's stack** is none of a block of the run's. -/
theorem RunAt.stackByte (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : Sponge} {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d) {p : BitVec 64}
    (hp : scratchRet c.m0 c.n p) : ∀ b ∈ bl, ¬InRange b.1 b.2 p :=
  fun _ hb hin ↦ he.block_not_stack h hb hin hp

/-- The return address's bytes of a call from the frame are on the call's stack. -/
theorem retByte (he : Entry c) {d : MachineData}
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {i : Nat} (hi : i < 8) :
    scratchRet c.m0 c.n (rspOf d + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  rw [he.stack_iff, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Kraken.Labels] in
/-- A byte of a range within a block is the block's. -/
theorem inRange_sub {a b p : BitVec 64} {n m o : Nat} (hb : b.toNat + o = a.toNat)
    (hnw : b.toNat + m ≤ 2 ^ 64) (hle : o + n ≤ m) (hp : InRange a n p) : InRange b m p := by
  have ha : a.toNat + n ≤ 2 ^ 64 := by omega
  rw [inRange_iff ha] at hp
  rw [inRange_iff hnw]
  omega

omit [Kraken.Labels] in
/-- The point's length bounds the instance's part. -/
theorem nl4_le : c.w.shape.nLog - 4 ≤ ptLen c := by
  unfold ptLen; omega

theorem inst_len (he : Entry c) : c.output.instance.length = c.w.shape.nLog := he.inst

/-- The point's length. -/
theorem pointM_length (he : Entry c) : (pointM c).length = ptLen c := by
  unfold pointM ptLen
  rw [List.length_append, List.length_drop, inst_len he]

/-- A block of the run does not wrap around. -/
theorem RunAt.blockNw {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge}
    {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d) {b : Region} (hb : b ∈ bl) :
    NoWrap b.1 b.2 :=
  (h.frame.2.2.1.2.2 b (h.blocks b hb).1).2.1

/-- Two blocks of the run, the first before the second in a list of blocks pairwise apart, share
no byte. -/
theorem RunAt.headApart {lines : Nat → BitVec 64 × Nat} {b0 : Region} {bl : List Region}
    {sp : Sponge} {σc : RtState} {d : MachineData} (h : RunAt c lines (b0 :: bl) sp σc d)
    (hd : (b0 :: bl).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {b : Region} (hb : b ∈ bl)
    {p : BitVec 64} (hp : InRange b0.1 b0.2 p) : ¬InRange b.1 b.2 p :=
  ProverX64V3Clmul.Runtime.not_inRange_of_apart (Apart.symm' ((List.pairwise_cons.mp hd).1 b hb))
    (h.blockNw (List.mem_cons_of_mem _ hb)) (h.blockNw List.mem_cons_self) hp

omit [Kraken.Labels] in
theorem addr_toNat (x : BitVec 64) (o i : Nat) :
    BitVec.ofNat 64 x.toNat + BitVec.ofNat 64 (o + i) = x + BitVec.ofNat 64 o + BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, add_add_ofNat]

omit [Kraken.Labels] in
theorem toNat_ofNat_lt {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Kraken.Labels] in
theorem ofNat_sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt ha, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem seg_dst_eval {env : Env} {a : Nat} (h31 : env.vars 31 = BitVec.ofNat 64 a) (h4 : 4 ≤ a) :
    (Sym.bin .add .W64 (.var 38)
      (.bin .mul .W64 (.bin .add .W64 nl4 (.bin .mul .W64 nl4 (.lit 2))) (.lit 8))).eval env =
      env.vars 38 + BitVec.ofNat 64 (24 * (a - 4)) := by
  have hn := nl4_eval h31 h4
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at hn ⊢
  rw [hn, show (BitVec.ofNat 64 8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul,
    ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 2
  omega

end

/-! ## The instance's part -/

public section

variable [Host] {k : Nat} {c : Call}

/-- `P104`'s facts as `PG` and `PV`. -/
theorem P104.pv (he : Entry c) {g : Nat → BitVec 64} {d : MachineData} (h : P104 c g d) :
    PG c g ∧ PV c (ptBl c g) [] g d := by
  obtain ⟨hL5, hL64⟩ := ptLen_bounds he
  refine ⟨⟨h.g39, h.g40, h.inst, h.ne, h.al⟩, h.pk, fun b hb ↦ ?_, fun v hv ↦ (by cases hv),
    fun p ⟨v, hv, _⟩ ↦ (by cases hv)⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · show 0 < 24 * ptLen c; omega
  · unfold segBl at hb
    split at hb
    · exact absurd hb List.not_mem_nil
    · rename_i hn0
      rw [List.mem_singleton] at hb
      subst hb
      have hc := h.pk.cap.1
      have : (segment c).length = segN c := length_sampledN _ _
      show 0 < 24 * (g 35).toNat
      omega


/-- **From `c104`**: the instance's part copied, at `c124` after `memcpy`, or at `c125` with
nothing to copy (`n_log = 4`). -/
theorem c104_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c104 (P104 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c124 (P124 c) g' st' (rtRel (RelC c))) ∨
        ∃ g', At2 k c.m0 2008 (Out c) NoH c125 (P124 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hG, hV⟩ := hA.p.pv he
  have h31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog := hA.p.pk.g31
  have h9 := he.shape.nLog_ge
  have h59 := he.nLog59
  obtain ⟨hL5, hL64⟩ := ptLen_bounds he
  have hle := nl4_le (c := c)
  have hil := inst_len he
  let env := c104.envAt k g st.data
  have hnl : nl4.eval env = BitVec.ofNat 64 (c.w.shape.nLog - 4) := nl4_eval h31 (by omega)
  have h39 : (Sym.var 39).eval env = BitVec.ofNat 64 (ptLen c) := hG.g39
  have hsg : ∀ b ∈ segBl c g, b ∈ ptBl c g := fun b hb ↦ List.mem_cons_of_mem _ hb
  refine At2.walk hp hA w104 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `2137`: the instance's part longer than the capacity, impossible.
    exfalso
    have := hc.1
    simp only at this
    rw [gt_cond (x := .bin .add .W64 (.var 31) (.lit 18446744073709551612)) hnl h39 (by omega)
      (by omega)] at this
    simp only [decide_eq_true_eq] at this
    omega
  · -- `125`: nothing to copy.
    have h0 := hc.1
    simp only at h0
    rw [zero_cond (x := .bin .add .W64 (.var 31) (.lit 18446744073709551612)) hnl (by omega)] at h0
    simp only [decide_eq_true_eq] at h0
    have hd : c.output.instance.drop 4 = [] := List.drop_eq_nil_of_le (by omega)
    refine .done _ (.inr ⟨_, edge_step (B := c125) he hA rfl hm hpc w104_ok e125a e125a_cov
      (fun q hq ↦ by cases hq) rfl (by decide) rfl rfl fun hk hs hdf ↦ ?_⟩)
    have hV' := hV.write he hsg hk hs (fun p hp ↦ hp) hdf
    refine ⟨hG, hV'.pk, hV'.pos, fun v hv ↦ ?_, fun q ⟨v, hv, i, hi, _⟩ ↦ ?_⟩
    · rw [List.mem_singleton] at hv
      subst hv
      rw [hd]
      exact ⟨by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact (g 38).isLt.le,
        fun i hi ↦ absurd hi (by simp)⟩
    · rw [List.mem_singleton] at hv
      subst hv
      simp only [hd, List.length_nil, Nat.mul_zero] at hi
      omega
  · -- the `memcpy` of the instance's part.
    have h0 := hc.1
    simp only at h0
    rw [zero_cond (x := .bin .add .W64 (.var 31) (.lit 18446744073709551612)) hnl (by omega)] at h0
    simp only [decide_eq_false_iff_not] at h0
    obtain ⟨c1, c2, c3, c4, cW⟩ := w104_call
    have hb0 := region0 hA (A := c104) rfl
    have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ c1]
      show env.base 0 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq hb0]
      exact sub_add_8 _
    have hV1 : PV c (ptBl c g) [] g st1.data :=
      hV.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf cW)
        (fun p hp ↦ lim0_stack he hb0 hp) hm.df
    obtain ⟨lines, σc, hrun1⟩ := hV1.pk.run
    have rdi : reg st1.data .rdi = g 38 := hm.regs .rdi _ c2
    have rsi : reg st1.data .rsi = g 41 + BitVec.ofNat 64 96 := hm.regs .rsi _ c3
    have rdx : reg st1.data .rdx = BitVec.ofNat 64 (24 * (c.w.shape.nLog - 4)) :=
      (hm.regs .rdx _ c4).trans (times24_eval hnl)
    have hn : (reg st1.data .rdx).toNat = 24 * (c.w.shape.nLog - 4) := by
      rw [rdx, toNat_ofNat_lt (by omega)]
    have hbl : (g 38, 24 * ptLen c) ∈ ptBl c g := List.mem_cons_self
    have hnwB := hrun1.blockNw hbl
    have hnw41 := hG.inst.2.2.1
    rw [hil] at hnw41
    unfold NoWrap at hnwB
    simp only at hnwB
    have h41 : (g 41 + BitVec.ofNat 64 96).toNat = (g 41).toNat + 96 :=
      toNat_add_ofNat _ _ (by omega)
    -- the instance's bytes from `96`: read bytes
    have hsrc : ∀ i < 24 * (c.w.shape.nLog - 4),
        (st1.data.dmem.get? (g 41 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i)).isSome ∧
          (∀ b ∈ ptBl c g, ¬InRange b.1 b.2 (g 41 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i)) ∧
          st1.data.dmem.get? (g 41 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i) =
            c.m0.dmem.get? (g 41 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i) := fun i hi ↦ by
      have hb := sliceE_byte hG.inst (i := 96 + i) (by omega)
      rw [addr_toNat] at hb
      obtain ⟨h1, h2⟩ := hrun1.rdByte he hb.2 hb.1
      exact ⟨h1, h2, hrun1.rd_get he hb.2 hb.1⟩
    have hdst : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
        InRange (g 38) (24 * ptLen c) p := fun p hp ↦ by
      rw [rdi, hn] at hp
      exact inRange_sub (o := 0) (by omega) hnwB (by omega) hp
    refine memcpy_step (B := c124) he hmc hA rfl hV hsg hm hpc cW c1 (List.mem_singleton_self _)
      (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) e124 e124_cov rfl (by decide) rfl rfl ?_ (fun p hp ↦ .inr ⟨⟨_, hbl, hdst p hp⟩,
        fun b hb ↦ hrun1.headApart hV1.pk.disj hb (hdst p hp), fun ⟨v, hv, _⟩ ↦ by cases hv⟩)
      (fun d hVd hcopy hsame ↦ ⟨hG, hVd.pk, hVd.pos, fun v hv ↦ ?_, fun q ⟨v, hv, i, hi, hq⟩ ↦ ?_⟩)
      |>.mono fun _ h ↦ .inl ⟨_, h⟩
    · -- the precondition
      refine memcpyPre_mk (hrun1.rtPre he hr1).1 (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_ ?_
        (by rw [hn]; omega) (fun i hi hin ↦ ?_) (fun i hi hin ↦ ?_)
      · exact (hrun1.block_off hbl (hdst _ (inRange_of_lt _ hi))).2
      · rw [rsi]; rw [hn] at hi; exact (hsrc i hi).1
      · rw [rdi, hn]; unfold NoWrap; omega
      · rw [rsi, hn]; unfold NoWrap; omega
      · rw [rsi] at hin; rw [hn] at hi
        exact (hsrc i hi).2.1 _ hbl (hdst _ hin)
      · exact hrun1.stackByte he (retByte he hr1 hi) _ hbl (hdst _ hin)
    · -- the copy: the instance's part
      rw [List.mem_singleton] at hv
      subst hv
      have hsl := elemsAt_drop hG.inst.2.2 (k := 4) (by omega)
      refine elemsE_copy hsl (by rw [List.length_drop, hil]; omega) fun i hi ↦ ?_
      rw [List.length_drop, hil] at hi
      have := hcopy i (by rw [hn]; exact hi)
      rw [rdi, rsi] at this
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, this, (hsrc i hi).2.2,
        show (g 41).toNat + 24 * 4 = (g 41).toNat + 96 + 0 from rfl, ← addr_toNat, Nat.add_zero]
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [BitVec.add_assoc]
    · rw [List.mem_singleton] at hv
      subst hv
      simp only [List.length_drop, hil] at hi
      subst hq
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact ⟨_, hbl, inRange_of_lt _ (by omega)⟩

/-- **From `c124`**: to `c125`. -/
theorem c124_step (he : Entry c) {g : Nat → BitVec 64} {st : MachineState} (hp : Placed WitnessProve.code k)
    (hA : At2 k c.m0 2008 (Out c) NoH c124 (P124 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c125 (P124 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hG, hV⟩ := hA.p
  refine At2.walk hp hA w124 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact .done _ ⟨_, edge_step (B := c125) he hA rfl hm hpc w124_ok e125b e125b_cov
    (fun q hq ↦ by cases hq) rfl (by decide) rfl rfl fun hk hs hdf ↦
      ⟨hG, hV.write he (fun b hb ↦ List.mem_cons_of_mem _ hb) hk hs (fun p hp ↦ hp) hdf⟩⟩


/-- **From `c125`**: the point written, at `c143` after `memcpy`, or at `c144` with no segment. -/
theorem c125_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c125 (P124 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c143 (P143 c) g' st' (rtRel (RelC c))) ∨
        ∃ g', At2 k c.m0 2008 (Out c) NoH c144 (P143 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hG, hV⟩ := hA.p
  have h31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog := hV.pk.g31
  have h37 : g 37 = BitVec.ofNat 64 (segment c).length := hV.pk.len
  have h9 := he.shape.nLog_ge
  have h59 := he.nLog59
  obtain ⟨hL5, hL64⟩ := ptLen_bounds he
  have hil := inst_len he
  have hpl := pointM_length he
  have hsl : (segment c).length = ptLen c - (c.w.shape.nLog - 4) := by unfold ptLen; omega
  let env := c125.envAt k g st.data
  have hnl : nl4.eval env = BitVec.ofNat 64 (c.w.shape.nLog - 4) := nl4_eval h31 (by omega)
  have h37e : (Sym.var 37).eval env = BitVec.ofNat 64 (segment c).length := h37
  have hrest : (Sym.bin .sub .W64 (.var 39) nl4).eval env =
      BitVec.ofNat 64 (segment c).length := by
    show BinOp.apply .sub .W64 (g 39) (nl4.eval env) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hnl, hG.g39, ofNat_sub_ofNat (by unfold ptLen; omega) (by omega), hsl]
  have hsg : ∀ b ∈ segBl c g, b ∈ ptBl c g := fun b hb ↦ List.mem_cons_of_mem _ hb
  have hpt : pointM c = c.output.instance.drop 4 ++ segment c := rfl
  refine At2.walk hp hA w125 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `2147`: the segment longer than the room left, impossible.
    exfalso
    have := hc.1
    simp only at this
    rw [gt_cond (x := .var 37) (y := .bin .sub .W64 (.var 39)
      (.bin .add .W64 (.var 31) (.lit 18446744073709551612))) h37e hrest (by omega)
      (by omega)] at this
    simp only [decide_eq_true_eq] at this
    omega
  · -- `144`: no segment.
    have h0 := hc.1
    simp only at h0
    rw [zero_cond (x := .var 37) h37e (by omega)] at h0
    simp only [decide_eq_true_eq] at h0
    have hseg0 : segment c = [] := List.eq_nil_of_length_eq_zero h0
    refine .done _ (.inr ⟨_, edge_step (B := c144) he hA rfl hm hpc w125_ok e144a e144a_cov
      (fun q hq ↦ by cases hq) rfl (by decide) rfl rfl fun hk hs hdf ↦ ?_⟩)
    have hV' := hV.write he hsg hk hs (fun p hp ↦ hp) hdf
    refine ⟨hG, hV'.pk, hV'.pos, fun v hv ↦ ?_, fun q hq ↦ hV'.inBl q ?_⟩
    · rw [List.mem_singleton] at hv
      subst hv
      rw [hpt, hseg0, List.append_nil]
      exact hV'.vals _ List.mem_cons_self
    · obtain ⟨v, hv, i, hi, rfl⟩ := hq
      rw [List.mem_singleton] at hv
      subst hv
      rw [hpt, hseg0, List.append_nil] at hi
      exact ⟨_, List.mem_cons_self, i, hi, rfl⟩
  · -- the `memcpy` of the segment.
    have h0 := hc.1
    simp only at h0
    rw [zero_cond (x := .var 37) h37e (by omega)] at h0
    simp only [decide_eq_false_iff_not] at h0
    obtain ⟨c1, c2, c3, c4, cW⟩ := w125_call
    have hb0 := region0 hA (A := c125) rfl
    have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ c1]
      show env.base 0 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq hb0]
      exact sub_add_8 _
    have hV1 : PV c (ptBl c g) [((g 38).toNat, c.output.instance.drop 4)] g st1.data :=
      hV.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf cW)
        (fun p hp ↦ lim0_stack he hb0 hp) hm.df
    obtain ⟨lines, σc, hrun1⟩ := hV1.pk.run
    set o := 24 * (c.w.shape.nLog - 4) with ho
    have hpL : ptLen c = c.w.shape.nLog - 4 + (segment c).length := rfl
    have rdi : reg st1.data .rdi = g 38 + BitVec.ofNat 64 o :=
      (hm.regs .rdi _ c2).trans (seg_dst_eval h31 (by omega))
    have rsi : reg st1.data .rsi = g 36 := hm.regs .rsi _ c3
    have rdx : reg st1.data .rdx = BitVec.ofNat 64 (24 * (segment c).length) :=
      (hm.regs .rdx _ c4).trans (times24_eval h37e)
    have hn : (reg st1.data .rdx).toNat = 24 * (segment c).length := by
      rw [rdx, toNat_ofNat_lt (by omega)]
    have hbl : (g 38, 24 * ptLen c) ∈ ptBl c g := List.mem_cons_self
    have hnwB := hrun1.blockNw hbl
    unfold NoWrap at hnwB
    simp only at hnwB
    have h38o : (g 38 + BitVec.ofNat 64 o).toNat = (g 38).toNat + o :=
      toNat_add_ofNat _ _ (by rw [hpL] at hnwB; omega)
    have hdst : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
        InRange (g 38) (24 * ptLen c) p := fun p hp ↦ by
      rw [rdi, hn] at hp
      exact inRange_sub (n := 24 * (segment c).length) (m := 24 * ptLen c) (o := o) h38o.symm hnwB
        (by rw [hpL, ho, Nat.mul_add]) hp
    -- the segment's bytes: in its block
    have hsrc : ∀ i < 24 * (segment c).length, ∃ b ∈ segBl c g,
        InRange b.1 b.2 (g 36 + BitVec.ofNat 64 i) := fun i hi ↦ by
      have := seg_bytes hV1.pk hi
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    refine memcpy_step (B := c143) he hmc hA rfl hV hsg hm hpc cW c1
      (List.mem_singleton_self _) (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) e143 e143_cov rfl (by decide) rfl rfl ?_
      (fun p hp ↦ .inr ⟨⟨_, hbl, hdst p hp⟩,
        fun b hb ↦ hrun1.headApart hV1.pk.disj hb (hdst p hp), fun hv ↦ ?_⟩)
      (fun d hVd hcopy hsame ↦ ⟨hG, hVd.pk, hVd.pos, fun v hv ↦ ?_, fun q hq ↦ ?_⟩)
      |>.mono fun _ h ↦ .inl ⟨_, h⟩
    · -- the precondition
      refine memcpyPre_mk (hrun1.rtPre he hr1).1 (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_ ?_
        (by rw [hn]; omega) (fun i hi hin ↦ ?_) (fun i hi hin ↦ ?_)
      · exact (hrun1.block_off hbl (hdst _ (inRange_of_lt _ hi))).2
      · rw [rsi]; rw [hn] at hi
        obtain ⟨b, hb, hin⟩ := hsrc i hi
        exact (hrun1.block_off (hsg b hb) hin).2
      · rw [rdi, hn]; unfold NoWrap; rw [h38o]; rw [hpL] at hnwB; omega
      · rw [rsi, hn]
        have := hV1.pk.seg.2.2.1
        unfold NoWrap; omega
      · rw [rsi] at hin; rw [hn] at hi
        obtain ⟨b, hb, hb'⟩ := hsrc i hi
        exact hrun1.headApart hV1.pk.disj hb (hdst _ hin) hb'
      · exact hrun1.stackByte he (retByte he hr1 hi) _ hbl (hdst _ hin)
    · -- the destination is past the instance's part
      obtain ⟨v, hv, i, hi, rfl⟩ := hv
      rw [List.mem_singleton] at hv
      subst hv
      rw [rdi, hn] at hp
      simp only [List.length_drop, hil] at hi
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, inRange_iff (by rw [h38o]; rw [hpL] at hnwB; omega),
        h38o, toNat_add_ofNat _ _ (by omega)] at hp
      omega
    · -- the copy: the point
      rw [List.mem_singleton] at hv
      subst hv
      rw [hpt]
      refine elemsAt_append (hVd.vals _ List.mem_cons_self) ?_
      rw [List.length_drop, hil]
      have hsl1 := hV1.pk.seg.2.2
      refine elemsE_copy hsl1 (by rw [hpL] at hnwB; simp only; omega) fun i hi ↦ ?_
      have := hcopy i (by rw [hn]; exact hi)
      rw [rdi, rsi] at this
      show d.dmem.get? (BitVec.ofNat 64 ((g 38).toNat + o) + BitVec.ofNat 64 i) = _
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      exact this
    · obtain ⟨v, hv, i, hi, rfl⟩ := hq
      rw [List.mem_singleton] at hv
      subst hv
      rw [hpl] at hi
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact ⟨_, hbl, inRange_of_lt _ hi⟩

/-- **From `c143`**: to `c144`. -/
theorem c143_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c143 (P143 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c144 (P143 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hG, hV⟩ := hA.p
  refine At2.walk hp hA w143 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact .done _ ⟨_, edge_step (B := c144) he hA rfl hm hpc w143_ok e144b e144b_cov
    (fun q hq ↦ by cases hq) rfl (by decide) rfl rfl fun hk hs hdf ↦
      ⟨hG, hV.write he (fun b hb ↦ List.mem_cons_of_mem _ hb) hk hs (fun p hp ↦ hp) hdf⟩⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
