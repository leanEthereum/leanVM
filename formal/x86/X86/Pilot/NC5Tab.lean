module

public import X86.Pilot.NC5Trans

/-!
# `keccak_gkr::open::slices`' pool task: the fold's tables

`s130`: after the rows' copy, the fold's tables and their count (`min(count, 8)` lookups per row, eight since the
fold has eight tables or more), to row 0's head.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_a0181791 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- Fold `c`'s words: in the folds' buffer, never written. -/
theorem foldW {m : MachineData} (hpre : Pre m) {c : Nat} (hc : c < fN m) {d : DataMem} {j : Nat} (hj : j ≤ eOf m)
    (hf : SameOutside m.dmem d (Wr m j)) {o : Nat} (ho : o + 8 ≤ 24) :
    word d (fS m c + BitVec.ofNat 64 o) = word m.dmem (fS m c + BitVec.ofNat 64 o) := by
  have a1 := hpre.aNw
  unfold NoWrap at a1
  have hfs : (fS m c).toNat = (fA m).toNat + 24 * c := toNat_add_ofNat _ _ (by omega)
  have e : fS m c + BitVec.ofNat 64 o = fA m + BitVec.ofNat 64 (24 * c + o) := by
    unfold fS; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  refine hf.word fun b hb => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact notWr hpre hj hpre.aNw hpre.oA.symm hpre.aK (b := 24 * c + o + b) (by omega)

/-- **The fold's tables**: row 0's head, eight lookups per row. -/
theorem s130 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState)
    (hP : P130 k m j c i st) : Eventually (stepX) (P143 k m j c i 0) st := by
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
  refine walk_then hp w130 hwf (by walk_ret) hP.pc hm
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

end

end

end X86.Pilot.NC5Model
