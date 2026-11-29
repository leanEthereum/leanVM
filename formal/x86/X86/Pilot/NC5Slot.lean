module

public import X86.Pilot.NC5Latch

/-!
# `keccak_gkr::open::slices`' pool task: the slot loop

`s37`: a slot's head, its words' bounds checks (traps the precondition excludes), its output's bytes, to fold chunk 0
or, with no folds, the slot's latch; `s30`: the slot's latch, to the next slot's head or the exit.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

theorem sK_X {m : MachineData} : ∀ p ∈ wsX m, p ∈ wsK m := fun _ hp =>
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))))

theorem rdx_e (m : MachineData) : m.regs.get64 .rdx = BitVec.ofNat 64 (eOf m) := by
  unfold eOf
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The next slot's words. -/
theorem wP_succ (m : MachineData) (j : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (word m.dmem (cw m 16)) (BitVec.ofNat 64 8)) (wP m j) =
      wP m (j + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, wP, nN]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.add_mul, Nat.one_mul, Width.bits,
    Nat.reducePow]
  omega

section
variable [Host]

/-- Slot `j` untouched at its head: every value before any fold chunk. -/
theorem cur0 {m : MachineData} (hpre : Pre m) {j : Nat} (hge : sOf m ≤ j) (hlt : j < eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m j)) : Cur m d j 0 0 0 := by
  intro i hi z hz h hh
  simp only [Nat.not_lt_zero, and_false, or_false, ↓reduceIte, acc]
  have ha := oS_nat hpre hge hlt (o := 1024 * i + 16 * z + 8 * h) (by omega)
  have o1 := hpre.oNw
  unfold NoWrap at o1
  refine hf.word fun b hb hx => ?_
  unfold Wr at hx
  have hm : 16384 * (j - sOf m) + 16384 ≤ 16384 * (eOf m - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have k1 := hpre.kNw
  have o2 := hpre.oK
  unfold NoWrap at k1
  unfold Apart at o2
  rcases hx with hx | hx <;> revert hx <;>
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), ha] <;> omega

/-- **The slot's latch**: the next slot's head, or past the last the exit. -/
theorem s30 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} (st : MachineState)
    (hP : P30 k m j st) : Eventually (step1 Host.exe) (fun st' => H37 k m (j + 1) st' ∨ EX k m st') st := by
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
  refine walk_then hp w30 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_),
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

end

end

end X86.Pilot.NC5Model
