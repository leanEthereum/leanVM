module

public import X86.Cfg.SpecWCommitStates

/-!
# `commit_states`' pool task, every step's writes confined: back from `memcpy`, the contract
-/

namespace X86.Pilot.CommitStatesTask

open X86.Sym X86.Code.F.New_call_32d0c18a

@[expose] public section

section
variable [XHostV]

/-- **Back from `memcpy`**: the next block, or the column done: the return, or the next slot's head. -/
theorem backW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t g : Nat} (st : MachineState)
    (hH : At72 k m t g st) :
    Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ IHead k m t (g + 1) st' ∨ OHead k m (t + 1) st') st := by
  obtain ⟨hg, h512, hc1, hc5, hend, hst⟩ := blk_facts hpre hH.ge hH.lt hH.blk
  have hlt := hH.lt
  have hge := hH.ge
  have hc := hpre.cols t hge hlt
  have hcol : colOf m t ≤ lN m - t * nN m := Nat.min_le_right _ _
  have hcoln : colOf m t ≤ nN m := Nat.min_le_left _ _
  have hlN : lN m < 2 ^ 64 := (lenOf m).isLt
  have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcnt : cntOf m t g = min 512 (colOf m t - 512 * g) := rfl
  have hkd := hH.fix.kept
  let E := Env.ofMachine st.data [(F m, 160)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
  have hl0 : ∀ o, o + 8 ≤ 160 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) ho
  have hz : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0))).eval E = b →
      (b = true ↔ colOf m t - 512 * g - cntOf m t g ≠ 0) := by
    intro b hb
    rw [← hb]
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .r12) (E.regs .r12)) (BitVec.ofNat 64 0))) = true ↔ _
    rw [show E.regs .r12 = _ from hH.r12]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq]
    constructor
    · intro h h'
      exact h (by rw [h'])
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
  have he : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 56 8) (.lit 1)) (.load 0 96 8)).eval E = b →
      (b = true ↔ t + 1 = eOf m) := by
    intro b hb
    rw [← hb]
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (E.load 0 56 8) (BitVec.ofNat 64 1)) (E.load 0 96 8) = true ↔ _
    rw [hl0 56 (by decide), hl0 96 (by decide), hH.t56, hH.fix.s96]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add, beq_iff_eq]
    unfold eOf
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold eOf at hlt; omega)] at this
      exact this
    · intro h
      rw [h]
      exact (toNat_bv rfl).symm
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, h15⟩, h12⟩, h14⟩, hbx⟩, hbp⟩, hsp0⟩, hm0⟩, hpush⟩, hsp1⟩, hm1⟩, hsi2⟩, hsp2⟩, hm2⟩ := hok
  -- The column done.
  have hdone : ∀ (d : DataMem), Prog m d t (512 * g + cntOf m t g) → colOf m t - 512 * g - cntOf m t g = 0 →
      ∀ t', sOf m ≤ t' → t' ≤ t → ∀ j < colOf m t', word d (baseOf m + BitVec.ofNat 64 (8 * (t' * nN m + j))) =
        valOf m t' j := by
    intro d hP h0 t' h1 h2 j hj
    rcases Nat.lt_or_ge t' t with h | h
    · exact hP.full t' j h1 h hj
    · obtain rfl : t' = t := by omega
      exact hP.part j (by unfold cntOf at h0 ⊢; omega)
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 152) wB wB_w rfl (by decide) (covF hpre)) hH.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · -- The next block.
    have hr := (hz _ hc.1).mp rfl
    have h512 : cntOf m t g = 512 := by unfold cntOf at hr ⊢; omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    have hP := hH.prog
    rw [h512, show 512 * g + 512 = 512 * (g + 1) by omega] at hP
    refine ⟨hpc', hge, hlt, by unfold cntOf at hr; omega, ?_, ?_, (hm'.regs .rbp _ hbp).trans hH.rbp,
      (hm'.regs .rbx _ hbx).trans hH.rbx, (hm'.regs .r14 _ h14).trans hH.r14, ?_,
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 48), by rw [hd]; exact hH.t56, fix_congr hH.fix hd hm'.df,
      by rw [hd]; exact hP⟩
    · rw [hm'.regs .rdi _ hdi, show (Sym.reg .r13).eval E = _ from hH.r13, h512,
        show t * nN m + 512 * g + 512 = t * nN m + 512 * (g + 1) by omega]
    · rw [hm'.regs .r12 _ h12, show (Sym.reg .r12).eval E = _ from hH.r12, h512,
        show colOf m t - 512 * g - 512 = colOf m t - 512 * (g + 1) by omega]
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .add .W64 (E.regs .r15) (BitVec.ofNat 64 1) = _
      rw [show E.regs .r15 = _ from hH.r15]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · -- The return.
    have h0 : colOf m t - 512 * g - cntOf m t g = 0 := by
      have := hz _ hc.2.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hte := (he _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm1
    have hx : 512 * g + cntOf m t g = colOf m t := by unfold cntOf at h0 ⊢; omega
    have hsucc : (t + 1) * nN m = t * nN m + nN m := Nat.succ_mul _ _
    have hen : eOf m * nN m = (t + 1) * nN m := by rw [hte]
    refine ⟨?_, ?_, fun t' h1 h2 => hdone _ (hd ▸ hH.prog) h0 t' h1 (by omega), ?_, ?_⟩
    · rw [hpc', show (Sym.load 0 152 8).eval E = E.load 0 152 8 from rfl, hl0 152 (by decide), hH.fix.retS]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp1]
      refine (eval_ptr (env := E) (sz := 160) rfl 160).trans ?_
      rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hd]
      refine hH.prog.frame.mono fun p hp => ?_
      rcases hp with hp | hp
      · exact .inl (hp.mono (by rw [hx]; omega))
      · exact .inr hp
    · refine ⟨fun r hr => ?_, by rw [hd]; exact hkd, hm'.df.trans hH.fix.df⟩
      have hmem : ∃ o, (r, o) ∈ pushL := by
        cases r <;> simp_all [calleeSaved, pushL]
      obtain ⟨o, ho⟩ := hmem
      have hob : o + 8 ≤ 160 := by
        simp only [pushL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
        rcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
      rw [hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hpush _ ho)),
        show (Sym.load 0 o 8).eval E = E.load 0 o 8 from rfl, hl0 o hob]
      exact hH.fix.push _ ho
  · -- The next slot.
    have h0 : colOf m t - 512 * g - cntOf m t g = 0 := by
      have := hz _ hc.2.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hte : t + 1 ≠ eOf m := fun h => absurd ((he _ hc.1).mpr h) (by decide)
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm2
    have hx : 512 * g + cntOf m t g = colOf m t := by unfold cntOf at h0 ⊢; omega
    have hc' := hpre.cols (t + 1) (by omega) (by omega)
    have hsucc : (t + 1) * nN m = t * nN m + nN m := Nat.succ_mul _ _
    have hcn : colOf m t = nN m := by unfold colOf; omega
    refine ⟨hpc', by omega, by omega, ?_, (hm'.regs .rsp _ hsp2).trans (eval_ptr rfl 48),
      fix_congr hH.fix hd hm'.df, ⟨fun t' j h1 h2 h3 => ?_, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩⟩
    · rw [hm'.regs .rsi _ hsi2]
      show BinOp.apply .add .W64 (E.load 0 56 8) (BitVec.ofNat 64 1) = _
      rw [hl0 56 (by decide), hH.t56]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · rw [hd]
      exact hdone _ hH.prog h0 t' h1 (by omega) j h3
    · rw [hd]
      refine hH.prog.frame.mono fun p hp => ?_
      rcases hp with hp | hp
      · exact .inl (hp.mono (by rw [hx]; omega))
      · exact .inr hp

/-! ## The contract -/

/-- **The contract**: placed anywhere, the task writes each column of its range from the lanes, `memcpy`'s contract
a hypothesis. -/
theorem specW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => ?_
  rcases h with hR | hO
  · exact .done _ hR
  refine Eventually.bindW (outerW hp hpre st hO) fun st1 hI => ?_
  exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m)
    (fun μ st => ∃ t g, μ = (eOf m - t) * (lN m + 1) - g ∧ IHead k m t g st)
    (fun _ st ⟨t, g, hμ, hH⟩ => by
      have hblk := hH.blk
      have hlt := hH.lt
      have hcol : colOf m t ≤ lN m - t * nN m := Nat.min_le_right _ _
      have hW : (eOf m - t) * (lN m + 1) = (eOf m - (t + 1)) * (lN m + 1) + (lN m + 1) := by
        rw [show eOf m - t = (eOf m - (t + 1)) + 1 by omega, Nat.succ_mul]
      exact Eventually.bindW (toCallW hp hpre st hH) fun st2 hC =>
        call_leafW (env := Env.ofMachine st2.data [] (fun _ => 0) 0) (k := k) (i := 72) ⟨hC.pc, hC.ret⟩ hmc
          (callPre hpre hC) (mcWin hpre hC) fun st3 hpc3 hsp3 hQ =>
          Eventually.bindW (backW hp hpre st3 (at72_of hpre hC hpc3 hsp3 hQ)) fun st4 h4 => by
            rcases h4 with hR | hI | hO
            · exact .done _ (.inl hR)
            · exact .done _ (.inr ⟨_, by omega, t, g + 1, rfl, hI⟩)
            · exact Eventually.monoW (outerW hp hpre st4 hO) fun st5 hI5 =>
                .inr ⟨_, by omega, t + 1, 0, rfl, hI5⟩)
    ⟨_, _, rfl, hI⟩

end

end

end X86.Pilot.CommitStatesTask
