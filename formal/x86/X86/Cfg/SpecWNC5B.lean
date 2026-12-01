module

public import X86.Cfg.SpecWNC5Kit
public import X86.Cfg.SpecWTac

/-!
# `keccak_gkr::open::slices`' pool task, every step's writes confined: the loops' walks

The pilot's `s83`, `s96`, `s90`, `s30`, `s37`, `entry`, `s130`, `sR`, `exit` over `wstep (Wt m)`: the walks write the
frame (`covF`), a row also its output's row (`covRow`).
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_a0181791 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **A fold chunk's head**: its index, words and fold saved, instance 0. -/
theorem s83W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c : Nat} (st : MachineState)
    (hP : P83 k m j c st) : Eventually (wstep (Wt m)) (P96 k m j c 0) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hP.cf.kept
  unfold NoWrap at hnF
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, by unfold NoWrap; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w83_ok with hkp hbp hsp h112 h96 h104 hww hrg
  refine walk_thenW hp w83 hwf (by walk_ret)
    (allWithin_box w83 w83_w (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frN (Match.sameOutside_lim hm1 hwf hww (r := 0) (b := Fb m) (sz := 1256) rfl (by unfold NoWrap; omega)
    rfl) (by omega) (by simp)
  simp only [List.mem_singleton, exists_eq_left] at hf1
  obtain ⟨hD, hW, hC⟩ := stk_after hpre hP.ge hP.lt hf1 fun p hp => by omega
  have hcfJ : CallFrame m (Fb m) (wsJ m j) st1.data := CallFrame.walk1 hP.cf hm1 hwf hww (r := 0) rfl rfl rfl
  have hwd : ∀ o, o + 8 ≤ 1256 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) = (loadSym w83.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 1256) (by rw [hrg]; rfl) rfl ho
  have hcf : CallFrame m (Fb m) (wsC m j c) st1.data :=
    ⟨wa_cons ((hwd 104 (by decide)).trans (by rw [h104]; exact hP.r13))
      (wa_cons ((hwd 96 (by decide)).trans (by rw [h96]; exact hP.r15))
        (wa_cons ((hwd 112 (by decide)).trans (by rw [h112]; exact hP.r14)) hcfJ.words)), hcfJ.df, hcfJ.kept⟩
  have h88 : word st.data.dmem (Fb m + BitVec.ofNat 64 88) = oS m j :=
    hP.cf.word_at (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8), ⟨(hkr .rbx (by simp)).trans hP.rbx, hP.ge, hP.lt, hP.hc,
    by decide, hcf, ?_, ?_, ?_, hD hP.done, hW _ hP.frame⟩, hC _ _ _ hP.cur⟩
  · rw [hm1.regs .rbp _ hbp, Nat.mul_zero, BitVec.add_zero]
    show E.load 0 88 8 = _
    rw [load_eq (r := 0) rfl hmF (by decide), h88]
  · rw [(hkr .r13 (by simp)).trans hP.r13, Nat.add_zero]
  · rw [(hkr .r15 (by simp)).trans hP.r15, show 8 * (1024 * c + 0) = 8192 * c by omega]

/-- **An instance's head**: word 0's head. -/
theorem s96W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState)
    (hP : P96 k m j c i st) : Eventually (wstep (Wt m)) (P111 k m j c i 0) st := by
  have hI := hP.inn
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w96_ok with hkp hax hcx hdx hsp hmem hrg
  refine walk_thenW hp w96 hwf (by walk_ret)
    (allWithin_box w96 w96_w (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
  have hcf : CallFrame m (Fb m) (wsC m j c) st1.data := hI.cf.keep (SameOutside.of_eq hd (fun _ => False))
    (fun _ _ _ _ h => h) hm1.df (hm1.kept hwf)
  obtain ⟨hI1, hC1⟩ := In.after hpre hI hcf (hkr .rbx (by simp)) (hkr .rbp (by simp)) (hkr .r13 (by simp))
    (hkr .r15 (by simp)) (SameOutside.of_eq hd (fun _ => False)) fun p hp => hp.elim
  refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, by decide, hm1.regs .rdx _ hdx,
    ?_, ?_, fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩
  · rw [hm1.regs .rax _ hax, Nat.mul_zero, Nat.add_zero]
    exact hI.r13
  · rw [hm1.regs .rcx _ hcx, Nat.mul_zero, Nat.add_zero]
    exact hI.r15

/-- **An instance's latch**: the next instance, else the next fold chunk, else the slot's latch. -/
theorem s90W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState)
    (hP : P90 k m j c i st) :
    Eventually (wstep (Wt m)) (fun st' => P96 k m j c (i + 1) st' ∨ P83 k m j (c + 1) st' ∨ P30 k m j st') st := by
  have hI := hP.inn
  have hc := hI.hc
  have hi := hI.hi
  have fb := hpre.fB
  have hcN : 1024 * (c + 1) ≤ 1024 * (fN m + 1) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w90_ok with k0 sp0 r13a r14a r15a mem0 rg0 k1 sp1 rbp1 r13b r15b mem1 rg1
  have hw : ∀ o v, (o, v) ∈ wsC m j c → (Sym.load 0 o 8).eval E = v := fun o v hv => by
    have ho : o + 8 ≤ 1256 := by
      simp only [wsC, wsJ, wsS, wsK, wsX, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
      omega
    show E.load 0 o 8 = v
    rw [load_eq (r := 0) rfl hmF ho]
    exact hI.cf.word_at hv
  have h24 := hw 24 (oS m j + BitVec.ofNat 64 16384) (by simp [wsC, wsJ])
  have h80 := hw 80 (fEnd m) (by simp [wsC, wsJ])
  have h104 := hw 104 (BitVec.ofNat 64 (1024 * c)) (by simp [wsC])
  have h96 := hw 96 (wP m j + BitVec.ofNat 64 (8192 * c)) (by simp [wsC])
  have hrb : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 1024) (.reg .rbp)) (.load 0 24 8)).eval E =
      decide (1024 * i + 1024 = 16384) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, h24]
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 1024) (st.data.regs.get64 .rbp) == _) = _
    rw [hI.rbp, add_lit]
    exact addEq _ (by omega) (by omega)
  have hr14 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .r14)) (.load 0 80 8)).eval E =
      decide (24 * c + 24 = 24 * fN m) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, h80]
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r14) == _) = _
    rw [hP.r14, fS, add_lit, fEnd]
    exact addEq _ (by omega) (by omega)
  refine walk_thenW hp w90 hwf (by walk_ret)
    (allWithin_box w90 w90_w (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm ⟨fun st1 ⟨hm1, hcs,
        hpc1⟩ => .done _ (.inr (.inr ?_)),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr (.inl ?_)), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · -- Past the last instance and fold chunk.
    have hb1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 1024) (.reg .rbp)) (.load 0 24 8)).eval E = true := hcs.2.1
    have hb2 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .r14)) (.load 0 80 8)).eval E = true := hcs.1
    rw [hrb] at hb1
    rw [hr14] at hb2
    have e1 := of_decide_eq_true hb1
    have e2 := of_decide_eq_true hb2
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
    have hcf : CallFrame m (Fb m) (wsS m j) st1.data := CallFrame.sub (hI.cf.keep (SameOutside.of_eq hd
      (fun _ => False)) (fun _ _ _ _ h => h) hm1.df (hm1.kept hwf)) fun p hp => sJ_C p (sS_J p hp)
    refine ⟨hpc1, (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8),
      (hm1.regs .rbx _ (beq_iff_eq.mp (List.all_eq_true.mp k0 .rbx (by simp)))).trans hI.rbx, hI.ge, hI.lt, hcf,
      by rw [hd]; exact hI.cf.word_at (by simp [wsC, wsJ]), fun j' h1 h2 i' hi' z hz h hh => ?_, hd ▸ hI.frame⟩
    rw [hd]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
    · exact hI.done j' h1 h2 i' hi' z hz h hh
    · rw [hP.cur i' hi' z hz h hh]
      simp only [show (i' < i ∨ i' = i ∧ z < 64) = True from eq_true (by omega), ↓reduceIte]
      rw [show c + 1 = fN m by omega]
  · -- Past the last instance: the next fold chunk.
    have hb1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 1024) (.reg .rbp)) (.load 0 24 8)).eval E = true := hcs.2.1
    have hb2 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .r14)) (.load 0 80 8)).eval E = false := hcs.1
    rw [hrb] at hb1
    rw [hr14] at hb2
    have e1 := of_decide_eq_true hb1
    have e2 := of_decide_eq_false hb2
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
    have hcf : CallFrame m (Fb m) (wsJ m j) st1.data := CallFrame.sub (hI.cf.keep (SameOutside.of_eq hd
      (fun _ => False)) (fun _ _ _ _ h => h) hm1.df (hm1.kept hwf)) sJ_C
    refine ⟨hpc1, (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8),
      (hm1.regs .rbx _ (beq_iff_eq.mp (List.all_eq_true.mp k0 .rbx (by simp)))).trans hI.rbx, hI.ge, hI.lt,
      by omega, hcf, ?_, ?_, ?_, hd ▸ hI.done, hd ▸ hI.frame, fun i' hi' z hz h hh => ?_⟩
    · rw [hm1.regs .r13 _ r13a]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 1024) ((Sym.load 0 104 8).eval E) = _
      rw [h104]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, show 1024 + 1024 * c = 1024 * (c + 1) by omega]
    · rw [hm1.regs .r14 _ r14a]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r14) = _
      rw [hP.r14, fS, add_lit, fS, show 24 * c + 24 = 24 * (c + 1) by omega]
    · rw [hm1.regs .r15 _ r15a]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8192) ((Sym.load 0 96 8).eval E) = _
      rw [h96, add_lit, show 8192 * c + 8192 = 8192 * (c + 1) by omega]
    · rw [hd, hP.cur i' hi' z hz h hh]
      simp only [show (i' < i ∨ i' = i ∧ z < 64) = True from eq_true (by omega),
        show (i' < 0 ∨ i' = 0 ∧ z < 0) = False from eq_false (by omega), ↓reduceIte]
  · -- The next instance.
    have hb1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 1024) (.reg .rbp)) (.load 0 24 8)).eval E = false := hcs.1
    rw [hrb] at hb1
    have e1 := of_decide_eq_false hb1
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem1
    have hcf : CallFrame m (Fb m) (wsC m j c) st1.data := hI.cf.keep (SameOutside.of_eq hd (fun _ => False))
      (fun _ _ _ _ h => h) hm1.df (hm1.kept hwf)
    refine ⟨hpc1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8),
      ⟨(hm1.regs .rbx _ (beq_iff_eq.mp (List.all_eq_true.mp k1 .rbx (by simp)))).trans hI.rbx, hI.ge, hI.lt, hc,
        by omega, hcf, ?_, ?_, ?_, hd ▸ hI.done, hd ▸ hI.frame⟩, fun i' hi' z hz h hh => ?_⟩
    · rw [hm1.regs .rbp _ rbp1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 1024) (st.data.regs.get64 .rbp) = _
      rw [hI.rbp, add_lit, show 1024 * i + 1024 = 1024 * (i + 1) by omega]
    · rw [hm1.regs .r13 _ r13b]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
      rw [hI.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    · rw [hm1.regs .r15 _ r15b]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r15) = _
      rw [hI.r15, add_lit, show 8 * (1024 * c + i) + 8 = 8 * (1024 * c + (i + 1)) by omega]
    · rw [hd, hP.cur i' hi' z hz h hh]
      have hAB : (i' < i ∨ i' = i ∧ z < 64) = (i' < i + 1 ∨ i' = i + 1 ∧ z < 0) := propext (by omega)
      simp only [hAB]

/-- **The slot's latch**: the next slot's head, or past the last the exit. -/
theorem s30W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} (st : MachineState)
    (hP : P30 k m j st) : Eventually (wstep (Wt m)) (fun st' => H37 k m (j + 1) st' ∨ EX k m st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hP.cf.kept
  unfold NoWrap at hnF
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, by unfold NoWrap; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w30_ok with hsi hsp hkp h8 hww hrg
  have hl : ∀ o v, (o, v) ∈ wsS m j → (Sym.load 0 o 8).eval E = v := fun o v hv => by
    have ho : o + 8 ≤ 1256 := by
      simp only [wsS, wsK, wsX, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
      omega
    show E.load 0 o 8 = v
    rw [load_eq (r := 0) rfl hmF ho]
    exact hP.cf.word_at hv
  have h72 : (Sym.load 0 72 8).eval E = BitVec.ofNat 64 j := by
    show E.load 0 72 8 = _
    rw [load_eq (r := 0) rfl hmF (by decide)]
    exact hP.w72
  have h64 := hl 64 (m.regs.get64 .rdx) (by simp [wsS, wsK])
  have h8v := hl 8 (wP m j) (by simp [wsS])
  have hlt := hP.lt
  have hcE : (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 72 8) (.lit 1)) (.load 0 64 8)).eval E =
      decide (j + 1 = eOf m) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
    rw [show E.load 0 72 8 = BitVec.ofNat 64 j from h72, show E.load 0 64 8 = _ from h64, rdx_e,
      ← BitVec.ofNat_add]
    have heB : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    have := addEq 0 (u := j + 1) (v := eOf m) (by omega) heB
    simpa using this
  have hsi1 : ∀ st1 : MachineState, Match E w30.S0 st1.data → st1.data.regs.get64 .rsi = BitVec.ofNat 64 (j + 1) :=
    fun st1 hm1 => by
      rw [hm1.regs .rsi _ hsi]
      show BinOp.apply .add .W64 ((Sym.load 0 72 8).eval E) (BitVec.ofNat 64 1) = _
      rw [h72]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
  have o1 := hpre.oNw
  have o2 := hpre.oK
  have k1 := hpre.kNw
  unfold NoWrap at o1 k1
  unfold Apart at o2
  have hm16 : 16384 * (j + 1 - sOf m) ≤ 16384 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  have post : ∀ st1 : MachineState, Match E w30.S0 st1.data → DoneS m st1.data.dmem (j + 1) ∧
      SameOutside m.dmem st1.data.dmem (Wr m (j + 1)) ∧ CallFrame m (Fb m) (wsK m) st1.data := fun st1 hm1 => by
    have hf1 := frN (Match.sameOutside_lim hm1 hwf hww (r := 0) (b := Fb m) (sz := 1256) rfl
      (by unfold NoWrap; omega) rfl) (by omega) (by simp)
    simp only [List.mem_singleton, exists_eq_left] at hf1
    obtain ⟨-, hW, -⟩ := stk_after hpre hP.ge hP.lt hf1 fun p hp => by omega
    exact ⟨DoneS.keep hpre (by omega) hP.done hf1 fun p hp => by omega, hW _ hP.frame,
      CallFrame.walk1 (CallFrame.sub hP.cf sK_S) hm1 hwf hww (r := 0) rfl rfl rfl⟩
  refine walk_thenW hp w30 hwf (by walk_ret)
    (allWithin_box w30 w30_w (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm ⟨fun st1 ⟨hm1, hcs,
        hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have he : (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 72 8) (.lit 1)) (.load 0 64 8)).eval E = true := hcs.1
    rw [hcE] at he
    have e1 := of_decide_eq_true he
    obtain ⟨hD, hW, hcfK⟩ := post st1 hm1
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8), CallFrame.sub hcfK sK_X, ?_, ?_⟩
    · rw [← e1]; exact hD
    · rw [← e1]; exact hW
  · have he : (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 72 8) (.lit 1)) (.load 0 64 8)).eval E = false := hcs.1
    rw [hcE] at he
    have e1 := of_decide_eq_false he
    obtain ⟨hD, hW, hcfK⟩ := post st1 hm1
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8), hsi1 st1 hm1,
      (hm1.regs .rbx _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .rbx (by simp)))).trans hP.rbx, by
        have := hP.ge; omega, by omega, ⟨wa_cons ?_ hcfK.words, hcfK.df, hcfK.kept⟩, hD, hW⟩
    rw [hm1.word hwf (r := 0) (o := 8) (sz := 1256) (by rw [hrg]; rfl) rfl (by decide), h8]
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 8))
      ((Sym.load 0 8 8).eval E) = _
    rw [hP.rbx, h8v, wP_succ]

/-- **A slot's head**: fold chunk 0, or with no folds the slot's latch. -/
theorem s37W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} (st : MachineState)
    (hP : H37 k m j st) : Eventually (wstep (Wt m)) (fun st' => P83 k m j 0 st' ∨ P30 k m j st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hk := hP.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hge := hP.ge
  have hlt := hP.lt
  have h1 := hpre.hNw
  have h2 := hpre.hK
  unfold NoWrap at h1 hnF
  unfold Apart at h2
  have hmH : Mapped st.data.dmem (cw m 24) 24 := hpre.hMap.of_kept hk
  let E := Env.ofMachine st.data [(Fb m, 1256), (cw m 24, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hl : ∀ o v, (o, v) ∈ wsS m j → E.load 0 o 8 = v := fun o v hv => by
    have ho : o + 8 ≤ 1256 := by
      simp only [wsS, wsK, wsX, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
      omega
    rw [load_eq (r := 0) rfl hmF ho]
    exact hP.cf.word_at hv
  have h16 := hl 16 (cw m 24) (by simp [wsS, wsK])
  have h40 := hl 40 (cw m 8) (by simp [wsS, wsK])
  have h48 := hl 48 (cw m 48) (by simp [wsS, wsK])
  have h56 := (hl 56 (cw m 40) (by simp [wsS, wsK])).trans hpre.chunk
  have h32 := hl 32 (cw m 32) (by simp [wsS, wsK])
  have h8 := hl 8 (wP m j) (by simp [wsS])
  have hm : Match E S37 st.data := by
    have h0 : Match E (init [1256, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .load 0 16 8) (r := 1) (o := 0) (by
      show E.load 0 16 8 = _
      rw [h16, Env.base_eq (b := cw m 24) (n := 24) rfl]
      simp)
  have k1 := hpre.kNw
  have hjn : j * nN m + nN m ≤ eOf m * nN m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
  have hwl := hpre.wLen
  have hcl := (cw m 8).isLt
  have hh : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (cw m 24 + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl hmH ho]
    exact keepRd hpre (j := j) (by omega) hP.frame (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (Apart.part hpre.oH hpre.oNw hpre.hNw (o := o) (m := 8) ho (by
        have : 16384 * 1 ≤ 16384 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
        omega) (by omega)).symm
      (Apart.part hpre.hK.symm hpre.kNw hpre.hNw (o := o) (m := 8) ho (by decide) (by omega)).symm
  have heB : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hjn' : j * nN m < 2 ^ 64 := by omega
  have hrsi : E.regs .rsi = BitVec.ofNat 64 j := hP.rsi
  have hrbx : E.regs .rbx = word m.dmem (cw m 16) := hP.rbx
  have hmul : BitVec.ofNat 64 j * word m.dmem (cw m 16) = BitVec.ofNat 64 (j * nN m) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, nN]
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  have cA : (SBool.cmp .ult .W64 (.load 0 40 8) (.bin .mul .W64 (.reg .rsi) (.reg .rbx))).eval E = false := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hrsi, hrbx, hmul, h40, BitVec.ult,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjn', decide_eq_false_iff_not]
    omega
  have cB : (SBool.and (.not (.cmp .ult .W64 (.reg .rbx) (.bin .sub .W64 (.load 0 40 8)
      (.bin .mul .W64 (.reg .rsi) (.reg .rbx))))) (.not (.cmp .eq .W64 (.reg .rbx) (.bin .sub .W64 (.load 0 40 8)
      (.bin .mul .W64 (.reg .rsi) (.reg .rbx)))))).eval E = false := by
    have e : cw m 8 - BitVec.ofNat 64 (j * nN m) = BitVec.ofNat 64 ((cw m 8).toNat - j * nN m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hrsi, hrbx, hmul, h40, e]
    simp only [BitVec.ult, BitVec.toNat_ofNat, beq_iff_eq, ← BitVec.toNat_inj, Bool.and_eq_false_iff,
      Bool.not_eq_false', decide_eq_true_eq, Width.bits, Nat.reducePow,
      show (word m.dmem (cw m 16)).toNat = nN m from rfl]
    omega
  have h0b : ∀ x : BitVec 64, (x == BitVec.ofNat 64 0) = decide (x.toNat = 0) := fun x => by
    by_cases h : x.toNat = 0 <;> simp [h, ← BitVec.toNat_inj]
  have cC : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E =
      decide (fN m = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, hh 16 (by decide),
      h0b]
    rfl
  have hL : 1024 * (j + 1) ≤ (cw m 48).toNat := by
    have := hpre.oLen
    have : 1024 * (j + 1) ≤ 1024 * eOf m := Nat.mul_le_mul_left _ hlt
    omega
  have hob := obS_eval h56 h48 hrsi hL
  have cD : (SBool.cmp .eq .W64 obS (.lit 0)).eval E = false := by
    show CmpOp.apply .eq .W64 (obS.eval E) (BitVec.ofNat 64 0) = false
    rw [hob]
    rfl
  have hoS : NC5Walks.oS.eval E = oS m j := by
    simp only [NC5Walks.oS, Sym.eval, BinOp.apply, low_W64, ext_W64, hrsi, h32, h56, oS]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, shiftCount,
      shiftMask, low, BitVec.toNat_setWidth, Width.bits, Nat.reducePow, Nat.shiftLeft_eq, Nat.reduceMod,
      Nat.reduceAnd, show j % 18446744073709551616 = j from Nat.mod_eq_of_lt (by omega)]
    omega
  have hfE : fE.eval E = fEnd m := by
    simp only [fE, Sym.eval, BinOp.apply, low_W64, ext_W64, hh 8 (by decide), hh 16 (by decide), fEnd, fA, fN]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  refine walk_thenW hp w37 hwf (by walk_ret)
    (allWithin_box w37 w37_w (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm ⟨fun st1 ⟨_, hcs, _⟩
        => ?_, fun st1 ⟨_, hcs, _⟩ => ?_,
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), fun st1 ⟨_, hcs, _⟩ => ?_,
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have h : (SBool.cmp .ult .W64 (.load 0 40 8) (.bin .mul .W64 (.reg .rsi) (.reg .rbx))).eval E = true := hcs.1
    rw [cA] at h
    cases h
  · have h : (SBool.and (.not (.cmp .ult .W64 (.reg .rbx) (.bin .sub .W64 (.load 0 40 8)
        (.bin .mul .W64 (.reg .rsi) (.reg .rbx))))) (.not (.cmp .eq .W64 (.reg .rbx) (.bin .sub .W64 (.load 0 40 8)
        (.bin .mul .W64 (.reg .rsi) (.reg .rbx)))))).eval E = true := hcs.1
    rw [cB] at h
    cases h
  · -- No folds: the slot done as it was.
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = true := hcs.1
    rw [cC] at h
    have hz := of_decide_eq_true h
    ok_split w37_2 with hkp hsp h72 hww hrg
    have hf1 := frN (Match.sameOutside_lim hm1 hwf hww (r := 0) (b := Fb m) (sz := 1256) rfl
      (by unfold NoWrap; omega) rfl) (by omega) (by simp)
    simp only [List.mem_singleton, exists_eq_left] at hf1
    obtain ⟨hD, hW, -⟩ := stk_after hpre hge hlt hf1 fun p hp => by omega
    have hc0 := cur0 hpre hge hlt (hW j hP.frame)
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8),
      (hm1.regs .rbx _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .rbx (by simp)))).trans hP.rbx, hge, hlt,
      CallFrame.walk1 hP.cf hm1 hwf hww (r := 0) rfl rfl rfl, ?_, fun j' h1 h2 i hi z hz' h hh' => ?_,
      fun p hp' => (hW j hP.frame) p fun hx => hp' (Wr_mono (by omega) hx)⟩
    · rw [hm1.word hwf (r := 0) (o := 72) (sz := 1256) (by rw [hrg]; rfl) rfl (by decide), h72]
      exact hrsi
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
      · exact hD hP.done j' h1 h2 i hi z hz' h hh'
      · rw [hc0 i hi z hz' h hh', hz]
        simp
  · have h : (SBool.cmp .eq .W64 obS (.lit 0)).eval E = true := hcs.1
    rw [cD] at h
    cases h
  · -- Fold chunk 0.
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = false := hcs.2.1
    rw [cC] at h
    have hz := of_decide_eq_false h
    ok_split w37_4 with hkp hsp h13 h14 h15 h88 h80 h72 hww hrg
    have h24 := w37_24
    simp only [beq_iff_eq] at h24
    have hf1 := frN (Match.sameOutside_lim hm1 hwf hww (r := 0) (b := Fb m) (sz := 1256) rfl
      (by unfold NoWrap; omega) rfl) (by omega) (by simp)
    obtain ⟨hD, hW, -⟩ := stk_after hpre hge hlt hf1 fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at h1 h2 <;> omega
    have hcfS : CallFrame m (Fb m) (wsS m j) st1.data := CallFrame.walk1 hP.cf hm1 hwf hww (r := 0) rfl rfl rfl
    have hwd : ∀ o, o + 8 ≤ 1256 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym w37.S4.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 1256)
      (by rw [hrg]; rfl) rfl ho
    have hcf : CallFrame m (Fb m) (wsJ m j) st1.data :=
      ⟨wa_cons ((hwd 72 (by decide)).trans (by rw [h72]; exact hrsi))
        (wa_cons ((hwd 80 (by decide)).trans (by rw [h80]; exact hfE))
          (wa_cons ((hwd 88 (by decide)).trans (by rw [h88]; exact hoS))
            (wa_cons ((hwd 24 (by decide)).trans (by
              rw [h24]
              show BinOp.apply .add .W64 (NC5Walks.oS.eval E) (obS.eval E) = _
              rw [hoS, hob]
              simp only [BinOp.apply, low_W64, ext_W64])) hcfS.words))), hcfS.df, hcfS.kept⟩
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8),
      (hm1.regs .rbx _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .rbx (by simp)))).trans hP.rbx, hge, hlt, by omega,
      hcf, ?_, ?_, ?_, hD hP.done, fun p hp' => (hW j hP.frame) p fun hx => hp' (Wr_mono (by omega) hx),
      cur0 hpre hge hlt (hW j hP.frame)⟩
    · rw [hm1.regs .r13 _ h13]
      rfl
    · rw [hm1.regs .r14 _ h14]
      show E.load 1 8 8 = _
      rw [hh 8 (by decide)]
      simp [fS, fA]
    · rw [hm1.regs .r15 _ h15]
      show E.load 0 8 8 = _
      rw [h8]
      simp

/-- **The entry**: the first slot's head, or the exit. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => H37 k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have k1 := hpre.kNw
  have c1 := hpre.cNw
  have c2 := hpre.cK
  have n1 := hpre.nNw
  have n2 := hpre.nK
  have n3 := hpre.cN
  unfold NoWrap at k1 c1 n1
  unfold Apart at c2 n2 n3
  have hmF : Mapped m.dmem (Fb m) 1256 := mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)
  have hmC := hpre.cMap
  have hmN := hpre.nMap
  let E := Env.ofMachine m [(Fb m, 1256), (clOf m, 56), (cw m 16, 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hc : ∀ o, o + 8 ≤ 56 → E.load 1 o 8 = cw m o := fun o ho => load_eq (r := 1) rfl hmC ho
  have hm : Match E SE m := by
    have h0 : Match E (init [1256, 56, 8] [(.rsp, .ptr 0 1248)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr (env := E) (r := 0) (sz := 1256) rfl 1248).trans
        (below_add (rspOf m) 1248)).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias (x := .reg .rdi) (r := 1) (o := 0) ?_).withAlias (x := .load 1 16 8) (r := 2) (o := 0) ?_
    · show m.regs.get64 .rdi = _
      rw [Env.base_eq (b := clOf m) (n := 56) rfl]
      simp [clOf]
    · show E.load 1 16 8 = _
      rw [hc 16 (by decide), Env.base_eq (b := cw m 16) (n := 8) rfl]
      simp
  ok_split wE_ok with hcs0 hk0 hsp0 h64a hsv0 hww0 hrg0 hk1 hbx1 hsp1 h8 h16 h40 h48 h32 h56 h64b hsv1 hww1 hrg1
  have hsv : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → S.regions = [1256, 56, 8] →
      ([0, 1, 2, 3, 4, 5].all (fun i => loadSym S.mem 0 (1200 + 8 * i) 8 ==
        .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax))) = true →
      ∀ i < 6, word st1.data.dmem (Fb m + BitVec.ofNat 64 (1200 + 8 * i)) =
        m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun S st1 hm1 hrg h i hi => by
    rw [hm1.word hwf (r := 0) (o := 1200 + 8 * i) (sz := 1256) (by rw [hrg]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp h i (by simp; omega))]
    rfl
  have hret : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st1.data →
      writesWithin S lim = true → (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 1248) →
      word st1.data.dmem (Fb m + BitVec.ofNat 64 1248) = word m.dmem (rspOf m) := fun S st1 lim hm1 hww hl => by
    rw [show rspOf m = Fb m + BitVec.ofNat 64 1248 by unfold Fb; rw [below_add]]
    refine (hm1.sameOutside_within hwf hww).word fun b hb ⟨q, hq, bb, sz, hbb, h1, h2⟩ => ?_
    obtain ⟨hq0, hq2⟩ := hl q hq
    simp only [hq0] at hbb
    obtain ⟨rfl, -⟩ := hbb
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h2
    omega
  have hwX : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st1.data →
      S.regions = [1256, 56, 8] → writesWithin S lim = true → (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 1248) →
      ([0, 1, 2, 3, 4, 5].all (fun i => loadSym S.mem 0 (1200 + 8 * i) 8 ==
        .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax))) = true →
      WordsAt st1.data.dmem (Fb m) (wsX m) := fun S st1 lim hm1 hrg hww hl h p hp => by
    simp only [wsX, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv S st1 hm1 hrg h 0 (by decide)
    · exact hsv S st1 hm1 hrg h 1 (by decide)
    · exact hsv S st1 hm1 hrg h 2 (by decide)
    · exact hsv S st1 hm1 hrg h 3 (by decide)
    · exact hsv S st1 hm1 hrg h 4 (by decide)
    · exact hsv S st1 hm1 hrg h 5 (by decide)
    · exact hret S st1 lim hm1 hww hl
  have hfr : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st1.data →
      writesWithin S lim = true → (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 1248) → ∀ n,
      SameOutside m.dmem st1.data.dmem (Wr m n) := fun S st1 lim hm1 hww hl n =>
    (hm1.sameOutside_within hwf hww).mono fun p ⟨q, hq, bb, sz, hbb, h1, h2⟩ => by
      obtain ⟨hq0, hq2⟩ := hl q hq
      simp only [hq0] at hbb
      obtain ⟨rfl, -⟩ := hbb
      refine .inr ?_
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
  refine walk_thenW hp wE hwf (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) rfl hm ⟨fun st1 ⟨hm1, hcs,
        hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have h : (SBool.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = true := hcs.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
      at h
    have hse : eOf m ≤ sOf m := by unfold sOf eOf; exact Nat.le_of_not_lt h
    have hl : ∀ q ∈ [((0 : Nat), 64, 72), (0, 1200, 1248)], q.1 = 0 ∧ q.2.2 ≤ 1248 := by decide
    refine ⟨hpc1, (hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 8), ⟨hwX _ _ _ hm1 hrg0 hww0 hl hsv0, hm1.df,
      hm1.kept hwf⟩, fun j' h1 h2 => absurd (Nat.lt_of_lt_of_le h2 hse) (Nat.not_lt.mpr h1), hfr _ _ _ hm1 hww0 hl _⟩
  · have h : (SBool.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = false := hcs.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq]
      at h
    have hse : sOf m < eOf m := h
    have hl : ∀ q ∈ [((0 : Nat), 8, 24), (0, 32, 72), (0, 1200, 1248)], q.1 = 0 ∧ q.2.2 ≤ 1248 := by decide
    have hwd : ∀ o, o + 8 ≤ 1256 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym wE.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 1256)
      (by rw [hrg1]; rfl) rfl ho
    have hX := hwX _ _ _ hm1 hrg1 hww1 hl hsv1
    have hw8 : word st1.data.dmem (Fb m + BitVec.ofNat 64 8) = wP m (sOf m) := by
      rw [hwd 8 (by decide), h8]
      show BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (E.load 2 0 8)
        (m.regs.get64 .rsi)) (BitVec.ofNat 64 3)) = _
      rw [hc 0 (by decide), load_eq (r := 2) rfl hmN (by decide), BitVec.add_zero, rsi_s]
      simp only [BinOp.apply, low_W64, ext_W64, wP, nN]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, shiftCount, shiftMask, low,
        BitVec.toNat_setWidth, Width.bits, Nat.reducePow, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reduceAnd]
      have := (m.regs.get64 .rsi).isLt
      unfold sOf
      rw [Nat.mod_eq_of_lt (show (m.regs.get64 .rsi).toNat < 18446744073709551616 from this),
        Nat.mul_comm (word m.dmem (cw m 16)).toNat]
      omega
    refine ⟨hpc1, (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 8), (hm1.regs .rsi _ (beq_iff_eq.mp
      (List.all_eq_true.mp hk1 .rsi (by simp)))).trans (rsi_s m), (hm1.regs .rbx _ hbx1).trans
      (load_eq (r := 2) rfl hmN (by decide) |>.trans (by rw [BitVec.add_zero])), Nat.le_refl _, hse,
      ⟨wa_cons hw8 ?_, hm1.df, hm1.kept hwf⟩, fun j' h1 h2 => absurd h2 (Nat.not_lt.mpr h1), hfr _ _ _ hm1 hww1 hl _⟩
    refine wa_cons ((hwd 16 (by decide)).trans (by rw [h16]; exact hc 24 (by decide)))
      (wa_cons ((hwd 32 (by decide)).trans (by rw [h32]; exact hc 32 (by decide)))
      (wa_cons ((hwd 40 (by decide)).trans (by rw [h40]; exact hc 8 (by decide)))
      (wa_cons ((hwd 48 (by decide)).trans (by rw [h48]; exact hc 48 (by decide)))
      (wa_cons ((hwd 56 (by decide)).trans (by rw [h56]; exact hc 40 (by decide)))
      (wa_cons ((hwd 64 (by decide)).trans (by rw [h64b]; rfl)) hX)))))

/-- **The fold's tables**: row 0's head, eight lookups per row. -/
theorem s130W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState)
    (hP : P130 k m j c i st) : Eventually (wstep (Wt m)) (P143 k m j c i 0) st := by
  have hI := hP.inn
  have hk := hI.cf.kept
  have hc := hI.hc
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have k1 := hpre.kNw
  have a1 := hpre.aNw
  have a2 := hpre.aK
  unfold NoWrap at k1 hnF a1
  unfold Apart at a2
  have hfs : (fS m c).toNat = (fA m).toNat + 24 * c := toNat_add_ofNat _ _ (by omega)
  have hmS : Mapped st.data.dmem (fS m c) 24 := (mapped_sub hpre.aMap hpre.aNw (by omega) (by omega)).of_kept hk
  let E := Env.ofMachine st.data [(Fb m, 1256), (fS m c, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hw112 : (Sym.load 0 112 8).eval E = fS m c := by
    show E.load 0 112 8 = _
    rw [load_eq (r := 0) rfl hmF (by decide)]
    exact hI.cf.word_at (o := 112) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hm : Match E S130 st.data := by
    have h0 : Match E (init [1256, 24] [(.rsp, .ptr 0 8), (.r12, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.r12.trans (eval_ptr rfl 160).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .load 0 112 8) (r := 1) (o := 0) (by
      rw [hw112, Env.base_eq (b := fS m c) (n := 24) rfl]
      simp)
  have hld : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (fS m c + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl hmS ho, foldW hpre hc (j := j + 1) (by have := hI.lt; omega) hI.frame ho]
  have hcnt : (E.load 1 16 8).toNat = tN m c := by rw [hld 16 (by decide)]; rfl
  have h8 := hpre.tCnt c hc
  refine walk_thenW hp w130 hwf (by walk_ret)
    (allWithin_box w130 w130_w (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h := hc1.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
    have h' : E.load 1 16 8 = BitVec.ofNat 64 0 := beq_iff_eq.mp h
    rw [h'] at hcnt
    simp at hcnt
    omega
  · ok_split w130_1 with hkp hax hcx hdx hsi hsp h14 hww hrg
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf1 := frN (Match.sameOutside_lim hm1 hwf hww (r := 0) (b := Fb m) (sz := 1256) rfl
      (by unfold NoWrap; omega) rfl) (by omega) (by simp)
    simp only [List.mem_singleton, exists_eq_left] at hf1
    have hcf1 : CallFrame m (Fb m) (wsC m j c) st1.data := CallFrame.walk1 hI.cf hm1 hwf hww (r := 0) rfl rfl rfl
    obtain ⟨hI1, hC1⟩ := In.after hpre hI hcf1 (hkr .rbx (by simp)) (hkr .rbp (by simp)) (hkr .r13 (by simp))
      (hkr .r15 (by simp)) hf1 fun p hp => by omega
    refine .done _ ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, by decide, ?_,
      (hm1.regs .rcx _ hcx).trans (hld 8 (by decide)), hm1.regs .rsi _ hsi, hm1.regs .rdx _ hdx,
      (hm1.regs .r14 _ h14).trans hw112, fun z hz => ?_⟩
    · rw [hm1.regs .rax _ hax]
      have hlt : (CmpOp.apply .ult .W64 (E.load 1 16 8) (BitVec.ofNat 64 8)) = false := by
        simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, hcnt]
        simp
        omega
      show (if CmpOp.apply .ult .W64 (E.load 1 16 8) (BitVec.ofNat 64 8) then _ else _) = _
      rw [hlt]
      rfl
    · rw [hf1.word fun b hb hx => by rw [fw_nat (by omega) (by omega) hb] at hx; omega]
      exact hP.tr z hz

/-- **Row `r` of the fold**: output value `r` of the instance past fold chunk `c`; the next row, or the latch. -/
theorem sRW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i r : Nat} (st : MachineState)
    (hP : P143 k m j c i r st) :
    Eventually (wstep (Wt m)) (fun st' => P143 k m j c i (r + 1) st' ∨ P90 k m j c i st') st := by
  obtain ⟨lf, hw, hok⟩ := wR_some hP.hr
  unfold rLeaf at hok
  ok_split hok with hs hc0 hrg hsp hbp hcx hax hsi hdx hkp ho0 ho8 hww
  have hI := hP.inn
  have hk := hI.cf.kept
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hge := hI.ge
  have hlt := hI.lt
  have hii := hI.hi
  have hr64 := hP.hr
  have hoI := oS_nat hpre hge hlt (o := 1024 * i) (by omega)
  have hmO : Mapped st.data.dmem (oS m j + BitVec.ofNat 64 (1024 * i)) 1024 :=
    (mapped_sub hpre.oMap hpre.oNw (by omega) (by
      have : 16384 * (j - sOf m) + 16384 ≤ 16384 * (eOf m - sOf m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega)).of_kept hk
  have hmT : Mapped st.data.dmem (tA m c) 32768 := (hpre.tMap c hI.hc).of_kept hk
  have t1 := hpre.tNw c hI.hc
  have t2 := hpre.tK c hI.hc
  have t3 := hpre.tO c hI.hc
  have o1 := hpre.oNw
  have o2 := hpre.oK
  have k1 := hpre.kNw
  unfold NoWrap at t1 o1 k1
  unfold Apart at t2 t3 o2
  have hm16 : 16384 * (j - sOf m) + 16384 ≤ 16384 * (eOf m - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  let E := Env.ofMachine st.data [(Fb m, 1256), (oS m j + BitVec.ofNat 64 (1024 * i), 1024), (tA m c, 32768)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SR r) st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hI.rbp.trans (ptr0 rfl).symm, hP.rcx.trans (ptr0 rfl).symm, hP.rax,
      hP.rsi, hP.rdx, trivial⟩ trivial (ix_lt E r) trivial
  have hret : AllOf (fun lf : Leaf => lf.stop.RetOk E k) [lf] := by
    simp only [AllOf, hs, and_true]
    split <;> trivial
  refine walk_thenW hp hw hwf hret (allWithin_cov hw (wR_w r hP.hr) (covRow hpre hI.ge hI.lt hI.hi rfl rfl)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  -- The table's entries and the row.
  have hl : ∀ h < 9, ∀ k' < 8, ∀ b < 256, E.load 2 (4096 * k' + h + 16 * b) 8 = lk m c k' b h := by
    intro h hh k' hk' b hb
    rw [load_eq (r := 2) rfl hmT (by omega), keepRd hpre (j := j + 1) (by omega) hI.frame
      (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)]
    unfold lk
    rw [show 4096 * k' + h + 16 * b = 4096 * k' + 16 * b + h by omega]
  have hrow : (Sym.load 0 (160 + 8 * r) 8).eval E = trW m j c i r := by
    show E.load 0 _ 8 = _
    rw [load_eq (r := 0) rfl hmF (by have := hP.hr; omega), ← hP.tr r hP.hr]
  -- The output's words.
  have hw0 : ∀ h < 2, word st1.data.dmem (oS m j + BitVec.ofNat 64 (1024 * i + 16 * r + 8 * h)) =
      acc m j i r (8 * h) (c + 1) := by
    intro h hh
    have e : oS m j + BitVec.ofNat 64 (1024 * i + 16 * r + 8 * h) =
        oS m j + BitVec.ofNat 64 (1024 * i) + BitVec.ofNat 64 (16 * r + 8 * h) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    have hr := hP.hr
    rw [e, hm1.word hwf (r := 1) (o := 16 * r + 8 * h) (sz := 1024) (by rw [hrg]; rfl) rfl (by omega)]
    have hv : loadSym lf.S.mem 1 (16 * r + 8 * h) 8 = outT r (8 * h) := by
      rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
      · exact ho0
      · exact ho8
    rw [hv, outT, eval_mkBin, fold_eval fun k' hk' b hb => hl (8 * h) (by omega) k' hk' b hb, hrow]
    simp only [BinOp.apply, low_W64, ext_W64]
    show E.load 1 _ 8 ^^^ _ = _
    rw [load_eq (r := 1) rfl hmO (by omega), ← e, hP.cur i hI.hi r hP.hr h hh]
    simp only [Nat.lt_irrefl, false_or, ite_false, show ¬r < r from Nat.lt_irrefl r, and_false]
    rfl
  -- What the walk writes: the scratch word and output value `r`.
  have hX : ∀ p : BitVec 64, (∃ q ∈ [((0 : Nat), 120, 128), (1, 16 * r, 16 * r + 16)], ∃ b sz,
      E.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      ((Fb m).toNat + 120 ≤ p.toNat ∧ p.toNat < (Fb m).toNat + 128) ∨
      ((oS m (sOf m)).toNat + (16384 * (j - sOf m) + 1024 * i) + 16 * r ≤ p.toNat ∧
        p.toNat < (oS m (sOf m)).toNat + (16384 * (j - sOf m) + 1024 * i) + 16 * r + 16) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inl ⟨h1, h2⟩
    · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [hoI] at h1 h2
      exact .inr ⟨h1, h2⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem _ := (hm1.sameOutside_within hwf hww).mono hX
  have hkr : ∀ q ∈ [Reg64.rbx, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hcf : CallFrame m (Fb m) (wsC m j c) st1.data :=
    CallFrame.walkA hI.cf hm1 hwf hww (r := 0) rfl rfl ⟨.inl rfl, .inr (show Apart (oS m j + BitVec.ofNat 64 (1024 * i))
      (16 * r + 16) (Fb m) 1256 by unfold Apart; omega), trivial⟩
  have hfr : SameOutside m.dmem st1.data.dmem (Wr m (j + 1)) := by
    refine (hI.frame.trans hf1).mono fun p hp => hp.elim id fun hp => ?_
    unfold Wr InRange
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
    · left
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), show j + 1 - sOf m = j - sOf m + 1 by omega]
      omega
  have hdn : DoneS m st1.data.dmem j := DoneS.keep hpre (by omega) hI.done hf1 fun p hp => by omega
  have hcur : Cur m st1.data.dmem j c i (r + 1) := by
    intro i' hi' z hz h hh
    by_cases he : i' = i ∧ z = r
    · obtain ⟨rfl, rfl⟩ := he
      have hc' : i' < i' ∨ i' = i' ∧ z < z + 1 := .inr ⟨rfl, Nat.lt_succ_self z⟩
      rw [hw0 h hh]
      split
      · rfl
      · exact absurd hc' ‹_›
    · have ha := oS_nat hpre hge hlt (o := 1024 * i' + 16 * z + 8 * h) (by omega)
      rw [hf1.word fun b hb hx => by
        rw [toNat_add_ofNat _ _ (by omega), ha] at hx
        omega, hP.cur i' hi' z hz h hh]
      have hAB : (i' < i ∨ i' = i ∧ z < r) = (i' < i ∨ i' = i ∧ z < r + 1) := propext (by omega)
      simp only [hAB]
  have htr : ∀ z < 64, word st1.data.dmem (Fb m + BitVec.ofNat 64 (160 + 8 * z)) = trW m j c i z := fun z hz => by
    rw [hf1.word fun b hb hx => by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega]
    exact hP.tr z hz
  have hinn : In m j c i st1 := ⟨(hkr .rbx (by simp)).trans hI.rbx, hge, hlt, hI.hc, hii, hcf,
    (hm1.regs .rbp _ hbp).trans ((ptr0 rfl).trans rfl), (hkr .r13 (by simp)).trans hI.r13,
    (hkr .r15 (by simp)).trans hI.r15, hdn, hfr⟩
  have hsp1 : rspOf st1.data = Fb m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8)
  have h14 : st1.data.regs.get64 .r14 = fS m c := (hkr .r14 (by simp)).trans hP.r14
  by_cases h63 : r < 63
  · rw [hs] at hpc1
    simp only [h63, ↓reduceIte] at hpc1
    exact .done _ (.inl ⟨hpc1, hsp1, hinn, hcur, by omega, hm1.regs .rax _ hax,
      (hm1.regs .rcx _ hcx).trans (ptr0 rfl), hm1.regs .rsi _ hsi, hm1.regs .rdx _ hdx, h14, htr⟩)
  · rw [hs] at hpc1
    simp only [h63, ↓reduceIte] at hpc1
    obtain rfl : r = 63 := by have := hP.hr; omega
    exact .done _ (.inr ⟨hpc1, hsp1, hinn, hcur, h14⟩)

/-- **The exit**: the pops, the return. -/
theorem exitW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX k m st) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hX.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hsv hmem hrg
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_box wX wX_w (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hX.pc hm ⟨fun st' ⟨hm', _,
        hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) =
      m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi => by
    rw [hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))]
    show E.load 0 (1200 + 8 * i) 8 = _
    rw [load_eq (r := 0) rfl hmF (by omega)]
    apply hX.cf.word_at
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [wsX]
  refine ⟨exit_ret (r := 0) (o := 1248) rfl hmF (by decide) (hX.cf.word_at (by simp [wsX])) hpc',
    exit_rsp hm' (k := 1256) rfl hsp (by
      unfold Fb
      rw [show (1256 : Nat) = 1248 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, below_add]),
    hd ▸ hX.done, hd ▸ hX.frame, fun q hq => ?_, hd ▸ hX.cf.kept, hm'.df.trans hX.cf.df⟩
  have hc : q = .rbx ∨ q = .r12 ∨ q = .r13 ∨ q = .r14 ∨ q = .r15 ∨ q = .rbp := by
    cases q <;> simp_all [calleeSaved]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hreg 0 (by decide)
  · exact hreg 1 (by decide)
  · exact hreg 2 (by decide)
  · exact hreg 3 (by decide)
  · exact hreg 4 (by decide)
  · exact hreg 5 (by decide)

end

end

end X86.Pilot.NC5Model
