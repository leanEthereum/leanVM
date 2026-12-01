module

public import X86.Pilot.NC15Steps11

/-!
# `combine_rows`' fold block task: past the store

The store of `out[b]`, then the next block's head or the pops and the return (`ostep`).
-/

namespace X86.Pilot.NC15Steps12

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Pilot.NC15Steps7 X86.Pilot.NC15Steps11
open X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The store of `out[b]`**: the next block's head, or the return. -/
theorem ostep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64}
    (st : MachineState) (hO : O107 k m b p st) :
    Eventually (stepX) (fun st' => H25 k m (b + 1) st' ∨ Ret m st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hBk := hO.bk
  have hs := hBk.ge
  have hb := hBk.lt
  have hB := hBk.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have o0 := hpre.oNw
  have oK := hpre.oK
  have k0 := hpre.kNw
  unfold NoWrap at o0 k0
  unfold Apart at oK
  simp only [← Nat.add_assoc] at oK k0
  have hO0 := out_nat hpre hs hb (o := 0) (by decide)
  rw [BitVec.add_zero] at hO0
  have hie : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  have hmO : Mapped st.data.dmem (outE m b) 24 :=
    (mapped_sub hpre.oMap hpre.oNw (b := outE m b) (n' := 24) (by omega) (by omega)).of_kept hB.cf.kept
  have hnO : NoWrap (outE m b) 24 := by unfold NoWrap; omega
  have aGO : Apart (G m) 240 (outE m b) 24 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 240), (outE m b, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmO, hnO⟩, trivial⟩ (List.pairwise_pair.mpr aGO)
  have hld : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hb64 : b < 2 ^ 64 := by omega
  have hm : Match E S107 st.data := by
    have h0 : Match E (init [240, 24] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hBk.rg.r13.trans (eval_ptr rfl 160).symm,
        hBk.rg.r14.trans (eval_ptr rfl 112).symm, hBk.rg.r15.trans (eval_ptr rfl 128).symm,
        hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := outE m b) (n := 24) rfl]
    show BinOp.apply .add .W64 (E.load 0 24 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 0 64 8)
      (BinOp.apply .mul .W64 (E.load 0 64 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [hld 24 (by decide), hld 64 (by decide), hB.cf.word_at (o := 24) (v := outP m) (by simp [ws]), hBk.w64,
      oA_val, ofNat_toNat_lt hb64]
    simp [outE]
  have hcond : ∀ c : Bool,
      (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 64 8) (.lit 1)) (.load 0 56 8))).eval E = c →
      (c = true ↔ b + 1 ≠ eOf m) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hc
    rw [← hc, hld 64 (by decide), hld 56 (by decide), hBk.w64,
      hB.cf.word_at (o := 56) (v := m.regs.get64 .rdx) (by simp [ws]), ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h']; exact (toN _).symm)
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rwa [ofNat_toNat_lt (by omega)] at this
  have after : ∀ (S : SState) (st1 : MachineState), Match E S st1.data →
      writesWithin S [(0, 128, 152), (1, 0, 24)] = true → S.regions = [240, 24] →
      memIs S 1 [(0, .load 0 88 8), (8, .load 0 96 8), (16, .load 0 104 8)] = true → Bs m (b + 1) st1.data := by
    intro S st1 hm1 hww hrr hmi
    have hf : SameOutside st.data.dmem st1.data.dmem (fun q => FrL m [(128, 152)] q ∨ InRange (outE m b) 24 q) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨w, hw', b', sz', hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ⟨(128, 152), by simp, h1, h2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          refine .inr ?_
          rw [inRange_iff hnO]
          simp only at h1 h2
          omega
    have hw1 : ∀ o v, o + 8 ≤ 24 → (o, v) ∈ [(0, Sym.load 0 88 8), (8, .load 0 96 8), (16, .load 0 104 8)] →
        word st1.data.dmem (outE m b + BitVec.ofNat 64 o) = v.eval E := fun o v ho hov => by
      rw [hm1.word hwf (r := 1) (o := o) (sz := 24) (by rw [hrr]; rfl) rfl ho, mem_of hmi hov]
    refine bs_store hpre hBk hO.vals hf ?_ ?_ ?_ hm1.df (hm1.kept hwf)
    · have := hw1 0 (.load 0 88 8) (by decide) (by simp)
      rw [BitVec.add_zero] at this
      rw [this]
      exact (hld 88 (by decide)).trans hBk.acc.cap
    · rw [hw1 8 (.load 0 96 8) (by decide) (by simp)]
      exact (hld 96 (by decide)).trans hBk.acc.ptr
    · rw [hw1 16 (.load 0 104 8) (by decide) (by simp)]
      exact (hld 104 (by decide)).trans hBk.acc.len
  refine walk_then hp w107 hwf (by walk_ret) hO.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split w107_0 with hpt hkp hrg hmi hww hrr
    have hne := (hcond _ hc.1).mp rfl
    refine ⟨hpc1, by omega, by omega, after _ st1 hm1 hww hrr hmi, rg_of hm1 rfl hpt, ?_⟩
    rw [hm1.regs .rbx _ (regs_of hrg (s := .bin .add .W64 (.load 0 64 8) (.lit 1)) (by simp))]
    show BinOp.apply .add .W64 (E.load 0 64 8) (BitVec.ofNat 64 1) = _
    rw [hld 64 (by decide), hBk.w64, add_eq, ← BitVec.ofNat_add]
  · ok_split w107_1 with hsp1 hpop hmi1 hww1 hrr1
    have he : b + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hBs := after _ st1 hm1 hww1 hrr1 hmi1
    rw [he] at hBs
    refine ⟨exit_ret (r := 0) rfl hmG (o := 232) (by decide)
      (hB.cf.word_at (o := 232) (v := word m.dmem (rspOf m)) (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 240) (by rw [← g_add m, BitVec.add_assoc]; rfl), hBs.done, hBs.frame, hBs.lv,
      exit_saved hm1 rfl hmG hpop (fun q hq => ?_) (fun q hq hn => ?_), hBs.cf.kept, hBs.cf.df⟩
    · simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pushL]) hn

end

end X86.Pilot.NC15Steps12
