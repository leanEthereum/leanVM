module

public import X86.Pilot.TWPTurn
public meta import X86.Code.F.Table_write_pairs
public meta import X86.Sym

/-!
# `write_pairs`: the reduction and the return

`w104` reduces each accumulated word pair (`F128Unreduced::reduce`, `ReduceMap.red64`) into the result (region 1),
pops and returns (`tail`); its leaf that exits the first inner turn is refuted by the flag's bit (`flag_set`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs
open X86.Pilot.ReduceMap (red64)

@[expose] public section

theorem flag_set [Labels] (E : Env) : flagC.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .r10)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

theorem redS_eq (lo hi : Sym) : TWPWalks.redS lo hi = ReduceMap.redS lo hi := rfl

theorem cs_pop {q : Reg64} (hq : calleeSaved q = true) : q ∈ popL.map Prod.fst := by
  cases q <;> simp_all [calleeSaved, popL]

section
variable [AllocModel] [XHost]

/-- The environment of `w104`. -/
abbrev E104 (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(B0 m, 352), (resP m, 32)] (fun _ => 0) 0

/-- **The reduction and the return.** -/
theorem tail {D k : Nat} {X : Ix} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {st : MachineState}
    (hA : A104 D k X m st) : Eventually stepX (Ret D X m) st := by
  have hN := nums h
  have ho := hN.oN
  have hr32 := hN.rN
  obtain ⟨b0m, b0n, b0g, b0r, -⟩ := reg0 h
  have hk := hA.cf.kept
  have bm := b0m.of_kept hk
  have rm := h.rMap.of_kept hk
  have hwf : (E104 m st).WF := Env.wf_of ⟨⟨bm, b0n⟩, ⟨rm, h.rNw⟩, trivial⟩ (List.pairwise_pair.2 b0r)
  have hres : word st.data.dmem (B0 m + BitVec.ofNat 64 112) = resP m := hA.cf.words (112, resP m) (by simp [wsS])
  have hm : Match (E104 m st) T104 st.data := by
    have h0 : Match (E104 m st) (init [352, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 0 168), (.r15, .ptr 0 136),
        (.r14, .ptr 0 216)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.rbx.trans (eval_ptr rfl 168).symm,
        hA.r15.trans (eval_ptr rfl 136).symm, hA.r14.trans (eval_ptr rfl 216).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias (x := .load 0 112 8) (r := 1) (o := 0) ?_
    show (E104 m st).load 0 112 8 = _
    rw [Env.base_eq (b := resP m) (n := 32) rfl, load_eq (r := 0) rfl bm (by decide), hres]
    simp
  ok_split w104_ok with a_sp a_pop a_red a_ww a_rg
  refine walk_then hp w104 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_,
    fun st1 ⟨_, hc, _⟩ => by
      have c : flagC.eval (E104 m st) = false := hc.1
      rw [flag_set] at c
      exact absurd c (by decide), trivial⟩
  -- The walk wrote the result and the stack below the return address.
  have hfw : SameOutside st.data.dmem st1.data.dmem (fun a => InRange (resP m) 32 a ∨ InRange (B0 m) 336 a) := by
    have rn := h.rNw
    have bn := b0n
    unfold NoWrap at rn bn
    refine (hm1.sameOutside_within hwf a_ww).mono fun a ⟨p, hp', b, sz, hbq, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      dsimp only at h1 h2
      exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    all_goals
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      dsimp only at h1 h2
      exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  have hfK : ∀ a, (InRange (resP m) 32 a ∨ InRange (B0 m) 336 a) →
      ¬InRange (outP m) (16 * len m) a ∧ ¬InRange base size a := fun a ha => by
    have rO := h.rO
    have rG := h.rG
    have oK := h.oK
    have oG := h.oG
    have hw := h.wNw
    have hg := h.wG
    have bg := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hw bg
    unfold Apart at rO rG oK oG hg
    rcases ha with ha | ha
    · have := (inRange_iff (by omega)).mp ha
      exact ⟨fun ho' => by have := (inRange_iff ho).mp ho'; omega, fun hb => by have := (inRange_iff bg).mp hb; omega⟩
    · have := (inRange_iff (by omega)).mp (inK h ha)
      exact ⟨fun ho' => by have := (inRange_iff ho).mp ho'; omega, fun hb => by have := (inRange_iff bg).mp hb; omega⟩
  have hlv : ∀ p, live st1.data.dmem p = live st.data.dmem p :=
    live_eq hfw fun i hi hx => (hfK _ hx).2 (DispatchKit.inRange_self base_nw hi)
  have hpop : ∀ q ∈ popL, q.2 + 8 ≤ 352 ∧ word st.data.dmem (B0 m + BitVec.ofNat 64 q.2) = m.regs.get64 q.1 := by
    intro q hq
    simp only [popL, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hA.cf.words (288, reg m .rbx) (by simp [wsS])⟩
    · exact ⟨by decide, hA.cf.words (296, reg m .r12) (by simp [wsS])⟩
    · exact ⟨by decide, hA.cf.words (304, reg m .r13) (by simp [wsS])⟩
    · exact ⟨by decide, hA.cf.words (312, reg m .r14) (by simp [wsS])⟩
    · exact ⟨by decide, hA.cf.words (320, reg m .r15) (by simp [wsS])⟩
    · exact ⟨by decide, hA.cf.words (328, reg m .rbp) (by simp [wsS])⟩
  refine ⟨exit_ret (r := 0) rfl bm (o := 336) (by decide) (hA.cf.words (336, word m.dmem (rspOf m)) (by simp [wsS]))
      hpc1, exit_rsp hm1 rfl a_sp (k := 344) (by rw [← b336 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    fun j hj => ?_, fun i hi => X.loc m i _ _ (fun p hp' => hfw p fun hx => (hfK p hx).1 (rows_out ho hp'))
      (hA.rows i hi), fun p hp' => (hlv p).trans (hA.lv p hp'), (hA.f.trans hfw).mono fun p hp' => ?_,
    exit_saved hm1 rfl bm a_pop hpop fun q hq hn => absurd (cs_pop hq) hn, fun q hq => hm1.kept hwf q (hk q hq),
    hm1.df.trans hA.cf.df⟩
  · have e := List.all_eq_true.mp (show redsOk w104.S0 = true from a_red) j
      (by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simp)
    rw [hm1.word hwf (r := 1) (by rw [a_rg]; rfl) rfl (by omega), beq_iff_eq.mp e, redS_eq, ReduceMap.redS_eval]
    show red64 ((E104 m st).load 0 (40 + 16 * j) 8) ((E104 m st).load 0 (48 + 16 * j) 8) = _
    rw [load_eq (r := 0) rfl bm (by omega), load_eq (r := 0) rfl bm (by omega),
      show 40 + 16 * j = 40 + 8 * (2 * j) by omega, show 48 + 16 * j = 40 + 8 * (2 * j + 1) by omega,
      hA.acc _ (by omega), hA.acc _ (by omega)]
  · rcases hp' with (hp' | hp') | hp' | hp'
    · exact .inr (.inl hp')
    · exact .inr (.inr hp')
    · exact .inl hp'
    · exact .inr (.inr (.inl (inK h hp')))

end

end

end X86.Pilot.TWP
