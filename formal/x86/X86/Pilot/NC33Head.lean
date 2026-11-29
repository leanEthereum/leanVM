module

public import X86.Pilot.NC33Model

/-!
# `Lanes::fold`'s pool task: a chunk's head

The head of chunk `i`: `(m, c) = (8 i / stride, 8 i % stride)` (the walk stops at the `DIV`, `div_ok` takes it past),
then `self`'s variant picks the arm, whose first `row` call gives lane `2 m` (`P47` over `F128`, `P169` over `F64`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks

@[expose] public section

section
variable [Host]

/-- At an arm's start: the pair and coefficient in R15, R13, `self` at R8. -/
structure D36 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 36)
  bs : Bs m i st
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 128
  r8 : st.data.regs.get64 .r8 = lnP m
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (mI m i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (cI m i)
  tag : stk m = false

structure D158 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 158)
  bs : Bs m i st
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 128
  r8 : st.data.regs.get64 .r8 = lnP m
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (mI m i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (cI m i)
  tag : stk m = true

/-- Back from the `F128` arm's first `row`: lane `2 m` in RAX:RDX, `row`'s arguments in the frame. -/
structure P47 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 47)
  bs : Bs m i st
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 128
  nstk : stk m = false
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (cI m i)
  rax : st.data.regs.get64 .rax = (fl m i).1
  rdx : st.data.regs.get64 .rdx = (fl m i).2
  w136 : word st.data.dmem (Fb m + BitVec.ofNat 64 136) = lw m 16
  w144 : word st.data.dmem (Fb m + BitVec.ofNat 64 144) = lw m 8
  w152 : word st.data.dmem (Fb m + BitVec.ofNat 64 152) = BitVec.ofNat 64 (2 * mI m i)
  w216 : word st.data.dmem (Fb m + BitVec.ofNat 64 216) = lw m 32

/-- Back from the `F64` arm's first `row`. -/
structure P169 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 169)
  bs : Bs m i st
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 128
  isStk : stk m = true
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (cI m i)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (2 * mI m i)
  rax : st.data.regs.get64 .rax = (fl8 m i).1
  rdx : st.data.regs.get64 .rdx = (fl8 m i).2
  w136 : word st.data.dmem (Fb m + BitVec.ofNat 64 136) = lw m 32
  w144 : word st.data.dmem (Fb m + BitVec.ofNat 64 144) = lw m 24
  w152 : word st.data.dmem (Fb m + BitVec.ofNat 64 152) = lw m 16

/-- A word of a region the task only reads: the caller's. -/
theorem roW {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m i)) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (ho : Apart a n (oA m) (oN m))
    (hk : Apart a n (T m) 1376) {o : Nat} (hon : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  refine hf.word fun j hj h => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  rcases h with h | h
  · exact not_inRange_of_apart (ho.mono (Nat.le_refl _) (by unfold oN; omega)) hnw
      (hpre.oNw.mono (by unfold oN; omega)) (by omega) h
  · exact not_inRange_of_apart (hk.mono (Nat.le_refl _) (by omega)) hnw (hpre.kNw.mono (by omega)) (by omega) h

theorem roW0 {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m i)) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (ho : Apart a n (oA m) (oN m))
    (hk : Apart a n (T m) 1376) (hn : 8 ≤ n) : word d a = word m.dmem a := by
  have h := roW hpre hi hf hnw ho hk (o := 0) hn
  rwa [BitVec.add_zero] at h

omit [Host] in
theorem q_eval {i S : Nat} (hi : 8 * i < 2 ^ 64) (hS : S < 2 ^ 64) :
    BinOp.apply .udiv .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 S) =
      BitVec.ofNat 64 (8 * i / S) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := S) hS, Nat.mod_eq_of_lt (a := 8) (by omega),
    Nat.mul_comm i 8, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)]

omit [Host] in
theorem r_eval {i S : Nat} (hi : 8 * i < 2 ^ 64) (hS : S < 2 ^ 64) :
    BinOp.apply .umod .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 S) =
      BitVec.ofNat 64 (8 * i % S) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := S) hS, Nat.mod_eq_of_lt (a := 8) (by omega),
    Nat.mul_comm i 8, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi)]

omit [Host] in
theorem add_self_ofNat (q : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 q) = BitVec.ofNat 64 (2 * q) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add, Nat.two_mul]

omit [Host] in
/-- `row`'s range test, as `bad`. -/
theorem whirBad (d : MachineData) :
    WhirRow.bad d = bad (d.regs.get64 .rsi) (d.regs.get64 .rdx) (d.regs.get64 .rcx) := rfl
omit [Host] in
theorem whir8Bad (d : MachineData) :
    WhirRow8.bad d = bad (d.regs.get64 .rsi) (d.regs.get64 .rdx) (d.regs.get64 .rcx) := rfl

/-- What every point of chunk `i` keeps, from its parts, through a step that writes the frame outside the constants
and `i`'s word, which it leaves `i`. -/
theorem bs_mk {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hge : sOf m ≤ i) (hlt : i < eOf m)
    (hF : Fix m st) (hC : Cst m st) (hD : Done m st.data.dmem i) (hW : SameOutside m.dmem st.data.dmem (Wr m i))
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → FR m 0 160 p ∨ FR m 184 192 p ∨ FR m 216 1280 p)
    (h184 : word st'.data.dmem (Fb m + BitVec.ofNat 64 184) = BitVec.ofNat 64 i)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Bs m i st' := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) =
      word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]
      rcases hX p hp with h | h | h <;> unfold FR at h <;> omega
  have hc : ∀ o, 160 ≤ o → o + 8 ≤ 216 → (o + 8 ≤ 184 ∨ 192 ≤ o) →
      word st'.data.dmem (Fb m + BitVec.ofNat 64 o) = word st.data.dmem (Fb m + BitVec.ofNat 64 o) :=
    fun o h1' h2' h3' => keepF hpre hf (by omega) fun p hp => by
      rcases hX p hp with h | h | h <;> unfold FR at h <;> omega
  have hfr : SameOutside m.dmem st'.data.dmem (Wr m i) := (hW.trans hf).mono fun p h => h.elim id fun h => by
    refine .inr ?_
    unfold InRange
    have hp := hX p h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; rcases hp with h | h | h <;> unfold FR at h <;> omega)]
    rcases hp with h | h | h <;> unfold FR at h <;> omega
  have hd : Done m st'.data.dmem i := fun i' h1' h2' e he c hc' => by
    have o0 := hpre.oNw
    have oK := hpre.oK
    unfold NoWrap at o0
    unfold Apart at oK
    unfold oN at o0 oK
    have hoe := outE_nat (m := m) h1' (e := e) (c := c)
    have hn : (outE m i' + BitVec.ofNat 64 (16 * e + 8 * c)).toNat =
        (oA m).toNat + (128 * (i' - sOf m) + 16 * e + 8 * c) := by
      rw [hoe, toNat_add_ofNat _ _ (by omega)]
    rw [keepW hf (by omega) fun p hp => by
      rw [hn]; rcases hX p hp with h | h | h <;> unfold FR at h <;> omega]
    exact hD i' h1' h2' e he c hc'
  exact ⟨hge, hlt, ⟨hrbp.trans hF.rbp, fun j hj => (hw _ (by omega)).trans (hF.sv j hj),
    (hw 48 (by decide)).trans hF.ret, hdf.trans hF.df, hF.kept.trans hk⟩,
    ⟨(hc 160 (by decide) (by decide) (by decide)).trans hC.c160,
      (hc 168 (by decide) (by decide) (by decide)).trans hC.c168,
      (hc 176 (by decide) (by decide) (by decide)).trans hC.c176,
      (hc 192 (by decide) (by decide) (by decide)).trans hC.c192,
      (hc 200 (by decide) (by decide) (by decide)).trans hC.c200,
      (hc 208 (by decide) (by decide) (by decide)).trans hC.c208⟩, h184, hd, hfr⟩

/-- The head's environment: the frame, `stride`, `self`. -/
abbrev EH (m d : MachineData) : Env := Env.ofMachine d [(Fb m, 1280), (spP m, 8), (lnP m, 40)] (fun _ => 0) 0

/-- **A chunk's head**: the pair and coefficient, the variant. -/
theorem head {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : H23 k m i st) : Eventually (step1 Host.exe) (fun st' => D36 k m i st' ∨ D158 k m i st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hk := hH.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hie : i ≤ eOf m := Nat.le_of_lt hH.lt
  have hS : word st.data.dmem (spP m) = Sw m := roW0 hpre hie hH.frame hpre.pNw hpre.oP.symm hpre.pK (by decide)
  have pK := hpre.pK
  have lK := hpre.lK
  have pL := hpre.pL
  unfold Apart at pK lK pL
  have a1 : Apart (Fb m) 1280 (spP m) 8 := by unfold Apart; omega
  have a2 : Apart (Fb m) 1280 (lnP m) 40 := by unfold Apart; omega
  have a3 : Apart (spP m) 8 (lnP m) 40 := by unfold Apart; omega
  have hwf : (EH m st.data).WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.pMap.of_kept hk, hpre.pNw⟩,
    ⟨hpre.lMap.of_kept hk, hpre.lNw⟩, trivial⟩ (by simp [a1, a2, a3])
  have hl0 : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval (EH m st.data) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hmF ho
  have hl1 : (EH m st.data).load 1 0 8 = Sw m := by
    rw [load_eq (r := 1) rfl (hpre.pMap.of_kept hk) (by decide), BitVec.add_zero, hS]
  have hl2 : (EH m st.data).load 2 0 8 = lw m 0 := by
    rw [load_eq (r := 2) rfl (hpre.lMap.of_kept hk) (by decide),
      roW hpre hie hH.frame hpre.lNw hpre.oL.symm hpre.lK (o := 0) (by decide)]
    rfl
  have hm : Match (EH m st.data) SH st.data := by
    have h0 : Match (EH m st.data) (init [1280, 8, 40] [(.rsp, .ptr 0 128)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial
        trivial
    have h1 := h0.withAlias (x := .load 0 200 8) (r := 1) (o := 0) (by
      rw [hl0 200 (by decide), hH.cst.c200, Env.base_eq (b := spP m) (n := 8) rfl]
      simp)
    have h2 := h1.withAlias (x := .reg .r8) (r := 2) (o := 0) (by
      rw [show (Sym.reg .r8).eval (EH m st.data) = st.data.regs.get64 .r8 from rfl, hH.r8,
        Env.base_eq (b := lnP m) (n := 40) rfl]
      simp)
    exact h2.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; omega)
  ok_split wH_1 with hsp1 hkp1 hcx1 hdx1 hax1 h184 hww1 hrg1
  have hlt8 : 8 * i < 2 ^ 64 := by have := hpre.eB; omega
  have hq : qS.eval (EH m st.data) = BitVec.ofNat 64 (mI m i) := by
    show BinOp.apply .udiv .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 8))
      ((EH m st.data).load 1 0 8) = _
    rw [hH.rsi, hl1, toN (Sw m)]
    exact q_eval hlt8 (Sw m).isLt
  have hr : rS.eval (EH m st.data) = BitVec.ofNat 64 (cI m i) := by
    show BinOp.apply .umod .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 8))
      ((EH m st.data).load 1 0 8) = _
    rw [hH.rsi, hl1, toN (Sw m)]
    exact r_eval hlt8 (Sw m).isLt
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- A zero stride: excluded.
    exfalso
    have h := hc1.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
    rw [hl1] at h
    exact hpre.sNz (by have := congrArg BitVec.toNat (beq_iff_eq.mp h); simpa [Sn] using this)
  · -- The division, then the variant.
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hS' : divState .W64 .rcx wH.S1 = some SD := by
      unfold SD
      rw [lH1]
      cases h : divState .W64 .rcx wH.S1 with
      | none => exact absurd (h ▸ wH_d) (by decide)
      | some S => rfl
    have hdp : (divD .W64 .rcx :: b3.drop 4).IsInfixAt Host.prog (k + 31) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans
        (show (divD .W64 .rcx :: b3.drop 4).IsInfixAt b3 3 from ⟨[], rfl⟩) b3_in_code (List.cons_ne_nil _ _)) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR hdx1]
      rfl
    · rw [get_low, hm1.regs .rcx _ hcx1, low_W64, show (Sym.load 1 0 8).eval (EH m st.data) = _ from hl1]
      exact hpre.sNz
    ok_split wD_0 with hsp3 hkp3 hr15 hr13 h184' hww3 hrg3
    have arm : ∀ st3 : MachineState, Match (EH m st.data) wD.S0 st3.data →
        Bs m i st3 ∧ rspOf st3.data = Fb m + BitVec.ofNat 64 128 ∧ st3.data.regs.get64 .r8 = lnP m ∧
          st3.data.regs.get64 .r15 = BitVec.ofNat 64 (mI m i) ∧
          st3.data.regs.get64 .r13 = BitVec.ofNat 64 (cI m i) := by
      intro st3 hm3
      have hkr : ∀ q ∈ [Reg64.rbp, .r8], st3.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
        hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp3 q hq))
      have hf3 := frR hm3 hwf hww3 (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
      refine ⟨bs_mk hpre hH.ge hH.lt hH.fix hH.cst hH.done hH.frame hf3 (fun p ⟨q, hq, h1, h2⟩ => ?_) ?_
        (hkr .rbp (by simp)) hm3.df (hm3.kept hwf), (hm3.regs .rsp _ hsp3).trans (eval_ptr rfl 128),
        (hkr .r8 (by simp)).trans hH.r8, (hm3.regs .r15 _ hr15).trans hq, (hm3.regs .r13 _ hr13).trans hr⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        simp only at h1 h2
        unfold FR
        omega
      · rw [hm3.word hwf (r := 0) (o := 184) (sz := 1280) (by rw [hrg3]; rfl) rfl (by decide), h184']
        exact hH.rsi
    have htag : ∀ b : Bool, tagC.eval (EH m st.data) = b → stk m = b := by
      intro b h
      simp only [tagC, SBool.eval, CmpOp.apply, Sym.eval, low_W64] at h
      rw [hl2] at h
      exact h
    refine walk_then hp wD hwf (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ (.inr ?_),
      fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ (.inl ?_), trivial⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := arm st3 hm3
      exact ⟨hpc3, h1, h2, h3, h4, h5, htag _ hc3.1⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := arm st3 hm3
      exact ⟨hpc3, h1, h2, h3, h4, h5, htag _ hc3.1⟩

/-- An arm's environment: the frame, `self`, the call's return address. -/
abbrev EA (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(Fb m, 1280), (lnP m, 40)] (fun _ => 0) ret

theorem ea_wf {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (EA m d ret).WF := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have lK := hpre.lK
  unfold Apart at lK
  have a2 : Apart (Fb m) 1280 (lnP m) 40 := by unfold Apart; omega
  exact Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.lMap.of_kept hk, hpre.lNw⟩, trivial⟩ (by simp [a2])

theorem ea_match {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hsp : rspOf st.data = Fb m + BitVec.ofNat 64 128) (h8 : st.data.regs.get64 .r8 = lnP m) (ret : BitVec 64) :
    Match (EA m st.data ret) S36 st.data := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have h0 : Match (EA m st.data ret) (init [1280, 40] [(.rsp, .ptr 0 128)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial trivial
  have h1 := h0.withAlias (x := .reg .r8) (r := 1) (o := 0) (by
    rw [show (Sym.reg .r8).eval (EA m st.data ret) = st.data.regs.get64 .r8 from rfl, h8,
      Env.base_eq (b := lnP m) (n := 40) rfl]
    simp)
  exact h1.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; omega)

theorem ea_lw {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hB : Bs m i st) (ret : BitVec 64)
    {o : Nat} (ho : o + 8 ≤ 40) : (Sym.load 1 o 8).eval (EA m st.data ret) = lw m o := by
  show (EA m st.data ret).load 1 o 8 = _
  rw [load_eq (r := 1) rfl (hpre.lMap.of_kept hB.fix.kept) ho,
    roW hpre (Nat.le_of_lt hB.lt) hB.frame hpre.lNw hpre.oL.symm hpre.lK ho]
  rfl

/-- **The `F128` arm**: `row`'s arguments from `self`, lane `2 m`. -/
theorem armF {k : Nat} (hp : Placed code k) (hrow : Spec (Labels.label rowL) WhirRow.Pre WhirRow.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hD : D36 k m i st) :
    Eventually (step1 Host.exe) (P47 k m i) st := by
  have hk := hD.bs.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := EA m st.data (Host.addrOf (k + 47)).toBitVec
  have hwf : E.WF := ea_wf hpre hk _
  have hl : ∀ {o : Nat}, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = lw m o := fun ho => ea_lw hpre hD.bs _ ho
  ok_split wF4_ok with hsp hkp hdi hsi hdx hcx h136 h144 h152 h216 hww hrg
  have h2m : r2S.eval E = BitVec.ofNat 64 (2 * mI m i) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15) = _
    rw [hD.r15, add_self_ofNat]
  refine walk_then hp wF4 hwf (by walk_ret) hD.pc (ea_match hpre hD.rsp hD.r8 _)
    ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st3.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hsp3 : rspOf st3.data = Fb m + BitVec.ofNat 64 120 := (hm3.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hw3 : ∀ o, o + 8 ≤ 1280 → word st3.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wF4.S0.mem 0 o 8).eval E :=
    fun o ho => hm3.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  have hf3 := frR hm3 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
  have hB3 : Bs m i st3 := bs_keep hpre hD.bs hf3 (fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp only at h1 h2 <;> unfold FR <;> omega)
    (hkr .rbp (by simp)) hm3.df hk3
  have hdi3 : st3.data.regs.get64 .rdi = lw m 8 := (hm3.regs .rdi _ hdi).trans (hl (by decide))
  have hsi3 : st3.data.regs.get64 .rsi = lw m 16 := (hm3.regs .rsi _ hsi).trans (hl (by decide))
  have hdx3 : st3.data.regs.get64 .rdx = lw m 32 := (hm3.regs .rdx _ hdx).trans (hl (by decide))
  have hcx3 : st3.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i) := (hm3.regs .rcx _ hcx).trans h2m
  have hP : WhirRow.Pre st3.data := by
    rw [WhirRow.Pre, hsp3]
    exact frame_part hmF hnF hk3 (o := 120) (n := 8) (by decide) (by decide)
  refine call_leaf hpc3 hrow hP fun st4 hpc4 hsp4 hq4 => .done _ ?_
  obtain ⟨hax4, hdx4, hd4, hsv4⟩ := hq4
  have hB4 : Bs m i st4 := bs_keep hpre hB3 (X := fun _ => False) (SameOutside.of_eq hd4 _) (fun p h => h.elim)
    (hsv4.1 .rbp rfl) hsv4.2.2 hsv4.2.1
  refine ⟨hpc4, hB4, rsp_back hsp3 hsp4, hD.tag, (hsv4.1 .r13 rfl).trans ((hkr .r13 (by simp)).trans hD.r13),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hax4, whirBad, hsi3, hdx3, hcx3, hdi3]
    unfold fl rowA
    split <;> rfl
  · rw [hdx4, whirBad, hsi3, hdx3, hcx3]
    unfold fl rowA
    split <;> rfl
  · rw [hd4, hw3 136 (by decide), h136]; exact hl (by decide)
  · rw [hd4, hw3 144 (by decide), h144]; exact hl (by decide)
  · rw [hd4, hw3 152 (by decide), h152]; exact h2m
  · rw [hd4, hw3 216 (by decide), h216]; exact hl (by decide)

/-- **The `F64` arm**: `row`'s arguments from `self`, lane `2 m`. -/
theorem armS {k : Nat} (hp : Placed code k) (hrow8 : Spec (Labels.label row8L) WhirRow8.Pre WhirRow8.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hD : D158 k m i st) :
    Eventually (step1 Host.exe) (P169 k m i) st := by
  have hk := hD.bs.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := EA m st.data (Host.addrOf (k + 169)).toBitVec
  have hwf : E.WF := ea_wf hpre hk _
  have hl : ∀ {o : Nat}, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = lw m o := fun ho => ea_lw hpre hD.bs _ ho
  ok_split wS23_ok with hsp hkp hdi hsi hdx hcx hr15 h136 h144 h152 hww hrg
  have h2m : r2S.eval E = BitVec.ofNat 64 (2 * mI m i) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15) = _
    rw [hD.r15, add_self_ofNat]
  refine walk_then hp wS23 hwf (by walk_ret) hD.pc (ea_match hpre hD.rsp hD.r8 _)
    ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st3.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hsp3 : rspOf st3.data = Fb m + BitVec.ofNat 64 120 := (hm3.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hw3 : ∀ o, o + 8 ≤ 1280 → word st3.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wS23.S0.mem 0 o 8).eval E :=
    fun o ho => hm3.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  have hf3 := frR hm3 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
  have hB3 : Bs m i st3 := bs_keep hpre hD.bs hf3 (fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at h1 h2 <;> unfold FR <;> omega)
    (hkr .rbp (by simp)) hm3.df hk3
  have hdi3 : st3.data.regs.get64 .rdi = lw m 16 := (hm3.regs .rdi _ hdi).trans (hl (by decide))
  have hsi3 : st3.data.regs.get64 .rsi = lw m 24 := (hm3.regs .rsi _ hsi).trans (hl (by decide))
  have hdx3 : st3.data.regs.get64 .rdx = lw m 32 := (hm3.regs .rdx _ hdx).trans (hl (by decide))
  have hcx3 : st3.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i) := (hm3.regs .rcx _ hcx).trans h2m
  have hP : WhirRow8.Pre st3.data := by
    rw [WhirRow8.Pre, hsp3]
    exact frame_part hmF hnF hk3 (o := 120) (n := 8) (by decide) (by decide)
  refine call_leaf hpc3 hrow8 hP fun st4 hpc4 hsp4 hq4 => .done _ ?_
  obtain ⟨hax4, hdx4, hd4, hsv4⟩ := hq4
  have hB4 : Bs m i st4 := bs_keep hpre hB3 (X := fun _ => False) (SameOutside.of_eq hd4 _) (fun p h => h.elim)
    (hsv4.1 .rbp rfl) hsv4.2.2 hsv4.2.1
  refine ⟨hpc4, hB4, rsp_back hsp3 hsp4, hD.tag, (hsv4.1 .r13 rfl).trans ((hkr .r13 (by simp)).trans hD.r13),
    (hsv4.1 .r15 rfl).trans ((hm3.regs .r15 _ hr15).trans h2m), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hax4, whir8Bad, hsi3, hdx3, hcx3, hdi3]
    unfold fl8 row8A
    split <;> rfl
  · rw [hdx4, whir8Bad, hsi3, hdx3, hcx3]
    unfold fl8 row8A
    split <;> rfl
  · rw [hd4, hw3 136 (by decide), h136]; exact hl (by decide)
  · rw [hd4, hw3 144 (by decide), h144]; exact hl (by decide)
  · rw [hd4, hw3 152 (by decide), h152]; exact hl (by decide)

end

end

end X86.Pilot.NC33Model
