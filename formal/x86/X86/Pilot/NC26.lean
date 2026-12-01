module

public import X86.Pilot.NC26Step

/-!
# Pilot: `New_call_26`, the pool task of `top_layers`

The contract (`NC26Defs`): for each task `t` of the range, `layers` on its `2^g` runs at layer `layer`, index
`t / n_runs`. The entry (`entryStep`), each task through `layers` (`callStep`), the loop's test and the exit
(`backStep`), the contract by `Sym.loop` on the tasks left (`spec`).
-/

namespace X86.Pilot.NC26

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_7e7516b8 X86.Pilot.NC26Walks
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

theorem pops_all : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → False := by
  intro q hq hn
  apply hn
  have h := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops]

theorem pops_words {m d : MachineData} (h : CallFrame m (B m) (ws m) d) :
    ∀ q ∈ pops, q.2 + 8 ≤ 88 ∧ word d.dmem (B m + BitVec.ofNat 64 q.2) = m.regs.get64 q.1 := by
  have w := h.words
  simp only [pops, List.forall_mem_cons]
  exact ⟨⟨by decide, w (32, m.regs.get64 .rbx) (by simp [ws])⟩,
    ⟨by decide, w (40, m.regs.get64 .r12) (by simp [ws])⟩,
    ⟨by decide, w (48, m.regs.get64 .r13) (by simp [ws])⟩,
    ⟨by decide, w (56, m.regs.get64 .r14) (by simp [ws])⟩,
    ⟨by decide, w (64, m.regs.get64 .r15) (by simp [ws])⟩,
    ⟨by decide, w (72, m.regs.get64 .rbp) (by simp [ws])⟩,
    fun _ h => absurd h List.not_mem_nil⟩

section
variable [AllocModel] [XHostV]

/-- **The loop's test**: the next task's head, or the exit. -/
theorem backStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (hB : AtB k m t st) : Eventually (stepX) (fun st' => Hd k m (t + 1) st' ∨ Ret m st') st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hB.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  let E := Env.ofMachine st.data [(B m, 88)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hel : eOf m < 2 ^ 64 := BitVec.isLt _
  have hte : t + 1 ≤ eOf m := hB.lt
  have hl24 : E.load 0 24 8 = BitVec.ofNat 64 (eOf m) :=
    (load_eq (r := 0) rfl fm (by decide)).trans (hB.w24.trans (by rw [eOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]))
  have hcond : ∀ b : Bool, (SBool.not (.cmp .eq .W64 (.load 0 24 8) (.reg .r14))).eval E = b →
      (b = true ↔ t + 1 ≠ eOf m) := by
    intro b hb
    have h : (!CmpOp.apply .eq .W64 (E.load 0 24 8) (E.regs .r14)) = b := hb
    rw [hl24, show E.regs .r14 = _ from hB.r14, eqN, lt64 hel, lt64 (by omega_only [hte, hel])] at h
    rw [← h]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  ok_split wB_ok with k0 ax0 sp0 r80 r150 m0 p1 sp1 m1
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hlt : t + 1 < eOf m := by have := (hcond _ hc.1).mp rfl; omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m0
    simp only [Stop.Ok] at hpc'
    refine ⟨hpc', by have := hB.lo; omega, hlt, (reg_of hm' ax0).trans hB.r14,
      (reg_all hm' k0 (q := .rbx) (by simp)).trans hB.rbx, (reg_of hm' r80).trans hB.r12,
      (reg_all hm' k0 (q := .rbp) (by simp)).trans hB.rbp, (reg_all hm' k0 (q := .r13) (by simp)).trans hB.r13,
      (reg_of hm' r150).trans ?_, (reg_of hm' sp0).trans (eval_ptr (sz := 88) rfl 8),
      by rw [hd]; exact hB.w8, by rw [hd]; exact hB.w16, by rw [hd]; exact hB.w24,
      ⟨by rw [hd]; exact hB.cf.words, hm'.df.trans hB.cf.df, by rw [hd]; exact hk⟩,
      by rw [hd]; exact hB.done, by rw [hd]; exact hB.fr, fun q hq => by
        rw [show live st'.data.dmem = live st.data.dmem by rw [hd]]; exact hB.rk q hq⟩
    show BinOp.apply .add .W64 (E.regs .r13) (E.regs .r15) = _
    rw [show E.regs .r13 = _ from hB.r13, show E.regs .r15 = _ from hB.r15]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    rw [Nat.mul_succ]
    omega
  · have heq : t + 1 = eOf m := by
      have := hcond _ hc.1
      exact Decidable.byContradiction fun hne => absurd (this.mpr hne) (by decide)
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m1
    refine ⟨exit_ret (r := 0) (o := 80) rfl fm (by decide) (hB.cf.words (80, word m.dmem (rspOf m)) (by simp [ws]))
      hpc', exit_rsp hm' rfl sp1 (b88 m), ?_, ?_, fun q hq => ?_, exit_saved hm' rfl fm p1 (pops_words hB.cf)
        fun q hq hn => (pops_all q hq hn).elim, by rw [hd]; exact hk, hm'.df.trans hB.cf.df⟩
    · rw [hd, ← heq]; exact hB.done
    · rw [hd, ← heq]; exact hB.fr
    · rw [show live st'.data.dmem = live st.data.dmem by rw [hd]]; exact hB.rk q hq

/-- **The contract**: placed anywhere, given `layers`' with `RegKept`, the task runs `layers` on every task's runs. -/
theorem spec {k : Nat} (hp : Placed code k) (hly : Spec (Labels.label layL) Lay.Pre LayPost) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entryStep hp hpre) fun st h => ?_
  rcases h with hH | hr
  · exact Sym.loop (Q := Ret m)
      (fun n st => ∃ t, n = eOf m - t ∧ Hd k m t st)
      (fun _ st ⟨t, hn, hH⟩ => Eventually.bind (callStep hp hly hpre st hH) fun st' hB =>
        Eventually.mono (backStep hp hpre st' hB) fun _ h => h.elim
          (fun hH' => .inr ⟨eOf m - (t + 1), by have := hH.lt; omega, t + 1, rfl, hH'⟩) .inl)
      ⟨sOf m, rfl, hH⟩
  · exact .done _ hr

end

end

end X86.Pilot.NC26
