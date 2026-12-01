module

public import X86.Pilot.GPowersTask
public import X86.Cfg.SpecWWalk

/-!
# Validation: `field::g_powers`' pool task, every step's writes confined

`GPowersTask.spec`'s proof with `wstep`: `walk_then` becomes `walk_thenW`, each leaf's `writesWithin` (already
decided in `wL_ok`, `wC_ok`, `wA_ok`) bounding its walk's steps; `CallFrame.step` becomes `CallFrame.stepW`, `g_pow`'s
window (its frame below the return address) inside the task's; `Sym.loop`, `Eventually.bind` and `.mono` over
`wstep`. The window `Wt m` is `Post`'s frame: the range's slots and the stack below the return address.
-/

namespace X86.Pilot.GPowersTask

open X86.Sym X86.Code.F.New_call_390ccfe5

@[expose] public section

/-- What every step of the task may write: the range's slots and the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := Xr m (8 * (eOf m - sOf m))

section
variable [XHostV]

/-- **The call**: from the head, `g_pow(i as u32)`. -/
theorem callStepW {k : Nat} (hp : Placed code k)
    (hg : SpecW (Labels.label gpowL) GPow.Pre (fun d => InRange (GPow.F d) 104) GPow.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : Head k m i st) :
    Eventually (wstep (Wt m)) (After k m i) st := by
  have hfn := f_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hkm : Mapped st.data.dmem (F m) 160 := hpre.kMap.of_kept hH.cf.kept
  let E := Env.ofMachine st.data [(F m, 160)] (fun _ => 0) (Host.addrOf (k + 16)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hkm, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 112).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with hdi hsp hr12 hbx h14 h15 hk2 hww hr
  refine walk_thenW hp wL hwf (by walk_ret) ⟨fun a ha => .inr ((written_range hww (r := 0) (sz := 160) (lo := 104)
    (hi := 112) rfl (hpre.kNw.mono (by omega)) (by decide) ha).widen (by omega) (hpre.kNw.mono (by omega))
    (by decide)), trivial⟩ hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hcf1 : CallFrame m (F m) (ws m) st1.data :=
    hH.cf.walk hm1 hwf hww (r := 0) (sz := 160) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m + BitVec.ofNat 64 104) 8) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 160) (lo := 104) (hi := 112) rfl (hpre.kNw.mono (by omega))
      (by decide)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Xr m (8 * (i - sOf m))) :=
    (hH.frame.trans hf1).mono fun q h => h.elim id fun h => .inr (h.widen (by omega) (hpre.kNw.mono (by omega))
      (by decide))
  have hn : 8 * (i - sOf m) ≤ 8 * (eOf m - sOf m) := by have := hH.lt; omega
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 104 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 104)
  have hFd : GPow.F st1.data = F m := by unfold GPow.F; rw [hsp1]; exact BitVec.add_sub_cancel _ _
  have hP := gpre hpre hsp1 hcf1.kept hn hfr1
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬InRange (F m) 104 (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    have h := words_off (ws := ws m) (lo := 0) (n := 104) hpre.kNw rfl (by decide)
    simpa only [BitVec.add_zero] using h
  have hlt : i < 2 ^ 64 := by
    have h64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    have := hH.lt
    omega
  refine CallFrame.stepW hcf1 hpc1 hg hP (fun p (hp : InRange (GPow.F st1.data) 104 p) =>
    .inr (by rw [hFd] at hp; exact hp.mono (by omega)))
    (X := InRange (F m) 104) (fun d' hq => ⟨hFd ▸ hq.2.1, hq.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hf2, -⟩ := hq
  rw [hFd] at hf2
  have hfr2 : SameOutside m.dmem st2.data.dmem (Xr m (8 * (i - sOf m))) :=
    (hfr1.trans hf2).mono fun q h => h.elim id fun h => .inr (h.mono (by omega))
  have hst2 : SameOutside st.data.dmem st2.data.dmem (InRange (F m) 152) :=
    (hf1.trans hf2).mono fun q h => h.elim (fun h => h.widen (by omega) (hpre.kNw.mono (by omega)) (by decide))
      fun h => h.mono (by omega)
  obtain ⟨t1, t2⟩ := tbl hpre hn hfr1
  have he : GPow.eOf st1.data = i % 2 ^ 32 := by
    unfold GPow.eOf
    rw [hm1.regs .rdi _ hdi]
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .r14)).toNat % 2 ^ 32 = _
    rw [trunc_mod, hH.r14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hreg : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q →
      st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq h => (hcs2 q hq).trans h
  refine ⟨hpc2, hH.ge, hH.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf2, fun t h1 h2 => ?_, hfr2⟩
  · rw [hax, gpowM_eq, he]
    exact gpowE_congr t1 t2 (Nat.mod_lt _ (by decide))
  · exact (hreg .rbx rfl (hm1.regs .rbx _ hbx)).trans hH.rbx
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ hr12]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.r14, ← BitVec.ofNat_add]
  · exact (hreg .r14 rfl (hm1.regs .r14 _ h14)).trans hH.r14
  · exact (hreg .r15 rfl (hm1.regs .r15 _ h15)).trans hH.r15
  · exact (hreg .rbp rfl (hm1.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 .rbp (by simp [kept2])))))
      |>.trans hH.rbp
  · exact (hreg .r13 rfl (hm1.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 .r13 (by simp [kept2])))))
      |>.trans hH.r13
  · rw [rsp_back hsp1 hsp2]
  · rw [hst2.word fun j hj => slot_notF hpre h1 (by have := hH.lt; omega) hj]
    exact hH.done t h1 h2


/-- **The slot**: `g_pow(i as u32)` into slot `i`; the head with `i + 1`, or the return. -/
theorem slotStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : After k m i st) : Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ Head k m (i + 1) st') st := by
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at k0 o0
  unfold Apart at oK
  have hge := hA.ge
  have hlt' : i < (m.regs.get64 .rdx).toNat := hA.lt
  have h64 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hkm : Mapped st.data.dmem (F m) 160 := hpre.kMap.of_kept hA.cf.kept
  have hsE := slot_eq (m := m) hge
  have hsm : Mapped st.data.dmem (slotA m i) 8 := by
    rw [hsE]; exact (hpre.oMap.shift (by unfold eOf; omega)).of_kept hA.cf.kept
  have hsn : NoWrap (slotA m i) 8 := by rw [hsE]; exact hpre.oNw.shift (by unfold eOf; omega) (by omega)
  have hap : Apart (F m) 160 (slotA m i) 8 := by
    rw [hsE]
    unfold eOf at o0 oK
    range_omega
  let E := Env.ofMachine st.data [(F m, 160), (slotA m i, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hkm, hpre.kNw⟩, ⟨hsm, hsn⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match E SC st.data := by
    have h0 : Match E (init [160, 8] [(.rsp, .ptr 0 112)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 112).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .mul .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 8)) = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := slotA m i) (n := 8) rfl, hA.r15, hA.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold slotA
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega
  ok_split wC_ok with hsp0 h140 hbx0 h120 h150 hk0 hw0 hww0 hr0 hsp1 hpop1 hw1 hww1 hr1
  have key : m.regs.get64 .rdx = BitVec.ofNat 64 (i + 1) ↔ i + 1 = eOf m := by
    show _ ↔ i + 1 = (m.regs.get64 .rdx).toNat
    constructor
    · intro h; rw [h, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
    · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h.symm
  have hc0 : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.reg .r12))).eval E = b →
      (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hb
    rw [← hb, show E.regs .rbx = _ from hA.rbx, show E.regs .r12 = _ from hA.r12]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, key]
  have after : ∀ (S : SState) (st' : MachineState), Match E S st'.data → loadSym S.mem 1 0 8 = .reg .rax →
      writesWithin S [(1, 0, 8)] = true → S.regions = [160, 8] →
      (∀ t, sOf m ≤ t → t < i + 1 → word st'.data.dmem (slotA m t) = gpowE m (t % 2 ^ 32)) ∧
      SameOutside m.dmem st'.data.dmem (Xr m (8 * (i + 1 - sOf m))) ∧ CallFrame m (F m) (ws m) st'.data := by
    intro S st' hm' hw hww hr
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (slotA m i) 8) := by
      have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 8) (lo := 0) (hi := 8) rfl hsn (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    refine ⟨fun t h1 h2 => ?_, (hA.frame.trans hf).mono fun q h => ?_,
      hA.cf.walk hm' hwf hww (r := 0) (sz := 160) rfl rfl fun q hq hne b sz' hb => ?_⟩
    · rcases Nat.lt_or_ge t i with h | h
      · have e : word st'.data.dmem (slotA m t) = word st.data.dmem (slotA m t) := hf.word fun j hj => by
          rw [slot_eq h1, hsE]
          unfold eOf at o0
          range_omega
        rw [e]
        exact hA.done t h1 h
      · obtain rfl : t = i := by omega
        rw [show slotA m t = slotA m t + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
          hm'.word hwf (r := 1) (sz := 8) (by rw [hr]; rfl) rfl (by decide), hw]
        exact hA.rax
    · rcases h with (h | h) | h
      · exact .inl (h.mono (by omega))
      · exact .inr h
      · rw [hsE] at h
        exact .inl (h.widen (by omega) (hpre.oNw.mono (by unfold eOf; omega)) (by decide))
    · simp only [List.mem_singleton] at hq
      subst hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1]
      exact hap.symm
  have hcovS : ∀ S : SState, writesWithin S [(1, 0, 8)] = true → ∀ a, Written E S a → Wt m a := by
    intro S hww a ha
    have h := written_range hww (r := 1) (sz := 8) (lo := 0) (hi := 8) rfl hsn (by decide) ha
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    rw [hsE] at h
    exact .inl (h.widen (by unfold eOf; omega) hpre.oNw (by decide))
  refine walk_thenW hp wC hwf (by walk_ret) ⟨hcovS _ hww0, hcovS _ hww1, trivial⟩ hA.pc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (hc0 _ hc.1).mp rfl
    obtain ⟨hdone, hfr, hcf⟩ := after _ st' hm' hw0 hww0 hr0
    exact ⟨hpc', by omega, by unfold eOf at hn ⊢; omega, (hm'.regs .rbx _ hbx0).trans hA.rbx,
      (hm'.regs .r14 _ h140).trans hA.r12, (hm'.regs .r15 _ h150).trans hA.r15,
      (hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 .rbp (by simp [kept2])))).trans hA.rbp,
      (hm'.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 .r13 (by simp [kept2])))).trans hA.r13,
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 112), hcf, hdone, hfr⟩
  · have hn : i + 1 = eOf m := by
      have := hc0 _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hdone, hfr, hcf⟩ := after _ st' hm' hw1 hww1 hr1
    refine ⟨exit_ret (r := 0) rfl hkm (o := 152) (by decide) (hA.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 160) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t h1 h2 => hdone t h1 (by omega), by rw [← hn]; exact hfr,
      exit_saved hm' rfl hkm hpop1 (fun p hp => ?_) (fun q hq hn => ?_), hcf.kept, hcf.df⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp) hn
      · exact hA.rbp
      · exact absurd (by simp) hn
      · exact hA.r13
      · exact absurd (by simp) hn
      · exact absurd (by simp) hn

/-- **The confined contract**: placed anywhere, the task writes `g_pow(t as u32)` into each slot `t` of its range,
every step, `g_pow`'s included, writing only the range's slots and the stack below the return address. -/
theorem specW {k : Nat} (hp : Placed code k)
    (hg : SpecW (Labels.label gpowL) GPow.Pre (fun d => InRange (GPow.F d) 104) GPow.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(F m, 160), (m.regs.get64 .rdi, 8)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (List.pairwise_pair.mpr hpre.cK.symm)
  have hm : Match E SE m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 152).trans (fk m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hsp0 hcs0 hm0 hbx1 h141 h151 hsp1 hk1 hw120 hw128 hw136 hw144 hw152 hww1 hr1
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_thenW hp wA hwf (by walk_ret) ⟨fun a ha => absurd ha (written_nil hm0), fun a ha => .inr ((written_range
    hww1 (r := 0) (sz := 160) (lo := 112) (hi := 152) rfl (hpre.kNw.mono (by omega)) (by decide) ha).widen (by omega)
    (hpre.kNw.mono (by omega)) (by decide)), trivial⟩ rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- An empty range.
    have hes := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    exact ⟨exit_ret (r := 0) rfl hpre.kMap (o := 152) (by decide) (by rw [fk]) hpc',
      exit_rsp hm' rfl hsp0 (k := 160) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t h1 h2 => absurd h2 (by omega), SameOutside.of_eq hd _, hm'.calleeSaved hcs0, hd ▸ Kept.refl _, hm'.df⟩
  · -- The slots.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hW : ∀ o, o + 8 ≤ 160 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 160) (by rw [hr1]; rfl) rfl ho
    have hf : SameOutside m.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 112) 40) :=
      hm'.sameOutside_range hwf hww1 (r := 0) (sz := 160) (lo := 112) (hi := 152) rfl (hpre.kNw.mono (by omega))
        (by decide)
    have hcf : CallFrame m (F m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hW 120 (by decide)).trans (by rw [hw120]; rfl)
      · exact (hW 128 (by decide)).trans (by rw [hw128]; rfl)
      · exact (hW 136 (by decide)).trans (by rw [hw136]; rfl)
      · exact (hW 144 (by decide)).trans (by rw [hw144]; rfl)
      · refine (hW 152 (by decide)).trans ?_
        rw [hw152]
        show E.load 0 152 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl hpre.kMap (by decide), fk]
    have h0 : Head k m (sOf m) st' :=
      ⟨hpc', Nat.le_refl _, hlt, hm'.regs .rbx _ hbx1, (hm'.regs .r14 _ h141).trans
        (BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)),
        (hm'.regs .r15 _ h151).trans ((load_eq (r := 1) rfl hpre.cMap (by decide)).trans
          (by rw [BitVec.add_zero]; rfl)),
        hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 .rbp (by simp [kept2]))),
        hm'.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 .r13 (by simp [kept2]))),
        (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 112), hcf, fun t h1 h2 => absurd h2 (by omega),
        hf.mono fun q h => .inr (h.widen (by omega) (hpre.kNw.mono (by omega)) (by decide))⟩
    exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ Head k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.monoW (Eventually.bindW (callStepW hp hg hpre st hH)
        fun st2 hA => slotStepW hp hpre st2 hA) fun st' h =>
          h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h0⟩

/-- The confined contract gives the plain one. -/
theorem spec' [TrapHost] {k : Nat} (hp : Placed code k)
    (hg : SpecW (Labels.label gpowL) GPow.Pre (fun d => InRange (GPow.F d) 104) GPow.Post) :
    Spec (Host.addrOf k) Pre Post := (specW hp hg).spec

/-- The concurrency layer's contract, no external function. -/
theorem specG {k : Nat} (hp : Placed code k)
    (hg : SpecW (Labels.label gpowL) GPow.Pre (fun d => InRange (GPow.F d) 104) GPow.Post) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf k) Pre Wt Post := (specW hp hg).specG

end

end

end X86.Pilot.GPowersTask
