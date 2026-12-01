module

public import X86.Pilot.NC5Loop

/-!
# `keccak_gkr::open::slices`' pool task: the latches

`s90`: an instance's latch, to the next instance, the next fold chunk, or past the last the slot's latch; `s30`: the
slot's latch, to the next slot's head or the exit.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_a0181791 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

theorem addEq (a : BitVec 64) {u v : Nat} (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    (a + BitVec.ofNat 64 u == a + BitVec.ofNat 64 v) = decide (u = v) := by
  by_cases h : u = v
  · subst h; simp
  · have : a + BitVec.ofNat 64 u ≠ a + BitVec.ofNat 64 v := fun he => h (by
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      have := a.isLt
      omega)
    simp [this, h]

theorem add_lit (a : BitVec 64) (u v : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 v) (a + BitVec.ofNat 64 u) = a + BitVec.ofNat 64 (u + v) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [XHostV]

/-- **An instance's latch**: the next instance, else the next fold chunk, else the slot's latch. -/
theorem s90 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState)
    (hP : P90 k m j c i st) :
    Eventually (stepX) (fun st' => P96 k m j c (i + 1) st' ∨ P83 k m j (c + 1) st' ∨ P30 k m j st') st := by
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
  refine walk_then hp w90 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr (.inr ?_)),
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

end

end

end X86.Pilot.NC5Model
