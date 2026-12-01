module

public import X86.Pilot.NC27Step
public import X86.Pilot.TfBKTail

/-!
# Pilot: `New_call_27`, the pool task of `transform`

The contract (`NC27Defs`): for each task `t` of the range, `transform_block` on chunk `t`'s first element at layer
`split`, index `t`. The entry (`entryStep`), each task through `transform_block` (`callStep`), the loop's test and the
exit (`backStep`), the contract by `Sym.loop` on the tasks left (`spec`).
-/

namespace X86.Pilot.NC27

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_5cc2dc65 X86.Pilot.NC27Walks

@[expose] public section

theorem pops_all : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → False := by
  intro q hq hn
  apply hn
  have h := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops]

theorem pops_words {m d : MachineData} (h : CallFrame m (B m) (ws m) d) :
    ∀ q ∈ pops, q.2 + 8 ≤ 136 ∧ word d.dmem (B m + BitVec.ofNat 64 q.2) = m.regs.get64 q.1 := by
  have w := h.words
  simp only [pops, List.forall_mem_cons]
  exact ⟨⟨by decide, w (80, m.regs.get64 .rbx) (by simp [ws])⟩,
    ⟨by decide, w (88, m.regs.get64 .r12) (by simp [ws])⟩,
    ⟨by decide, w (96, m.regs.get64 .r13) (by simp [ws])⟩,
    ⟨by decide, w (104, m.regs.get64 .r14) (by simp [ws])⟩,
    ⟨by decide, w (112, m.regs.get64 .r15) (by simp [ws])⟩,
    ⟨by decide, w (120, m.regs.get64 .rbp) (by simp [ws])⟩,
    fun _ h => absurd h List.not_mem_nil⟩

section
variable [AllocModel] [XHostV]
variable {R : Nat}

/-- **The loop's test**: the next task's head, or the exit. -/
theorem backStep {L : MachineData → MachineData → Prop} (hL : LvOk L) {k : Nat} (hp : Placed code k)
    {m : MachineData} (hpre : Pre R m) {t : Nat} (st : MachineState) (hB : AtB L R k m t st) :
    Eventually (stepX) (fun st' => Hd L R k m (t + 1) st' ∨ Ret L R m st') st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hB.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  let E := Env.ofMachine st.data [(B m, 136)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hel : eOf m < 2 ^ 64 := BitVec.isLt _
  have hte : t + 1 ≤ eOf m := hB.lt
  have hl72 : E.load 0 72 8 = BitVec.ofNat 64 (eOf m) :=
    (load_eq (r := 0) rfl fm (by decide)).trans (hB.w72.trans (by rw [eOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]))
  have hcond : ∀ b : Bool, (SBool.not (.cmp .eq .W64 (.load 0 72 8) (.reg .rbx))).eval E = b →
      (b = true ↔ t + 1 ≠ eOf m) := by
    intro b hb
    have h : (!CmpOp.apply .eq .W64 (E.load 0 72 8) (E.regs .rbx)) = b := hb
    rw [hl72, show E.regs .rbx = _ from hB.rbx, eqN, lt64 hel, lt64 (by omega_only [hte, hel])] at h
    rw [← h]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  ok_split wB_ok with k0 ax0 sp0 r120 r130 m0 p1 sp1 m1
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hlt : t + 1 < eOf m := by have := (hcond _ hc.1).mp rfl; omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m0
    have htl : tot m < 2 ^ 64 := BitVec.isLt _
    have e1 : cs m * (t + 1) = cs m * t + cs m := Nat.mul_succ _ _
    have hcs : cs m * (t + 1) + cs m ≤ tot m := by
      have e2 : cs m * (t + 2) = cs m * t + 2 * cs m := by rw [Nat.mul_add, Nat.mul_comm (cs m) 2]
      have := Nat.mul_le_mul_left (cs m) (show t + 2 ≤ eOf m from hlt)
      have := hpre.full
      omega
    have hcl : cs m < 2 ^ 64 := BitVec.isLt _
    simp only [Stop.Ok] at hpc'
    refine ⟨hpc', by have := hB.lo; omega, hlt, (reg_of hm' ax0).trans hB.rbx, (reg_of hm' r120).trans ?_,
      (reg_of hm' r130).trans ?_, (reg_all hm' k0 (q := .r14) (by simp)).trans hB.r14,
      (reg_all hm' k0 (q := .r15) (by simp)).trans hB.r15, (reg_all hm' k0 (q := .rbp) (by simp)).trans hB.rbp,
      (reg_of hm' sp0).trans (eval_ptr (sz := 136) rfl 40),
      by rw [hd]; exact hB.w40, by rw [hd]; exact hB.w48, by rw [hd]; exact hB.w56, by rw [hd]; exact hB.w64,
      by rw [hd]; exact hB.w72, ⟨by rw [hd]; exact hB.cf.words, hm'.df.trans hB.cf.df, by rw [hd]; exact hk⟩,
      by rw [hd]; exact hB.done, by rw [hd]; exact hB.fr, hL.congr hB.lv (by rw [hd])⟩
    · show BinOp.apply .sub .W64 (E.regs .r12) (E.regs .r15) = _
      rw [show E.regs .r12 = _ from hB.r12, show E.regs .r15 = _ from hB.r15]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, lt64 (n := tot m - cs m * t) (by omega_only [htl]), lt64 hcl,
        lt64 (n := tot m - cs m * (t + 1)) (by omega_only [htl])]
      simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      omega_only [e1, hcs, htl, hcl]
    · show BinOp.apply .add .W64 (E.regs .rbp) (E.regs .r13) = _
      rw [show E.regs .rbp = _ from hB.rbp, show E.regs .r13 = _ from hB.r13]
      simp only [BinOp.apply, low_W64, ext_W64, ek]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      rw [Nat.mul_succ]
      omega
  · have heq : t + 1 = eOf m := by
      have := hcond _ hc.1
      exact Decidable.byContradiction fun hne => absurd (this.mpr hne) (by decide)
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m1
    refine ⟨exit_ret (r := 0) (o := 128) rfl fm (by decide)
      (hB.cf.words (128, word m.dmem (rspOf m)) (by simp [ws])) hpc', exit_rsp hm' rfl sp1 (b136 m), ?_, ?_,
      hL.congr hB.lv (by rw [hd]), exit_saved hm' rfl fm p1 (pops_words hB.cf) fun q hq hn => (pops_all q hq hn).elim,
      by rw [hd]; exact hk, hm'.df.trans hB.cf.df⟩
    · rw [hd, ← heq]; exact hB.done
    · rw [hd, ← heq]; exact hB.fr

/-- **The contract with the registry clause `L`**, given `transform_block`'s contract with a postcondition `TQ`
giving `TfB.Post` and carrying `L`. -/
theorem specL {L : MachineData → MachineData → Prop} (hL : LvOk L) {TQ : MachineData → MachineData → Prop} {k : Nat}
    (hp : Placed code k) (htf : Spec (Labels.label tfL) TfB.Pre TQ) (hTQ : ∀ a b, TQ a b → TfB.Post a b)
    (hLQ : ∀ m d1 d2, L m d1 → Kept m.dmem d1.dmem → TQ d1 d2 → L m d2) :
    Spec (Host.addrOf k) (Pre R) (PostL L R) := by
  intro m hpre
  refine Eventually.bind (entryStep hL hp hpre) fun st h => ?_
  rcases h with hH | hr
  · exact Sym.loop (Q := Ret L R m)
      (fun n st => ∃ t, n = eOf m - t ∧ Hd L R k m t st)
      (fun _ st ⟨t, hn, hH⟩ => Eventually.bind (callStep hL hp htf hTQ (hLQ m) hpre st hH) fun st' hB =>
        Eventually.mono (backStep hL hp hpre st' hB) fun _ h => h.elim
          (fun hH' => .inr ⟨eOf m - (t + 1), by have := hH.lt; omega, t + 1, rfl, hH'⟩) .inl)
      ⟨sOf m, rfl, hH⟩
  · exact .done _ hr

/-- **The contract**: placed anywhere, given `transform_block`'s, the task transforms every task's block and hashes
its rows; the registry's entries kept or gone. -/
theorem spec {k : Nat} (hp : Placed code k) (htf : Spec (Labels.label tfL) TfB.Pre TfB.Post) :
    Spec (Host.addrOf k) (Pre R) (Post R) :=
  specL lvOk_kg hp htf (fun _ _ h => h) fun _ d1 d2 h1 hk h2 q hq => by
    rcases h2.2.2.2.1 q (hk q hq) with h | h
    · rw [h]; exact h1 q hq
    · exact .inr h

/-- **The contract with `RegKept`**, given `transform_block`'s with it. -/
theorem specK {k : Nat} (hp : Placed code k) (htf : Spec (Labels.label tfL) TfB.Pre TfB.PostK) :
    Spec (Host.addrOf k) (Pre R) (PostK R) :=
  specL lvOk_kept hp htf (fun _ _ h => h.1) fun _ _ _ h1 hk h2 q hq => (h2.2 q (hk q hq)).trans (h1 q hq)

end

end

end X86.Pilot.NC27
