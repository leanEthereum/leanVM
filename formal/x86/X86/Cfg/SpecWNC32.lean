module

public import X86.Cfg.SpecWNC32a

/-!
# `New_call_32` (`Folded::transpose`'s pool task), every step's writes confined

The pilot's `entry`, `exitStep` and `spec` over `wstep (Wt m)`: the entry and the copy write the stack below the
return address (`wF`) and chunk `i` (`wE_cov`).
-/

namespace X86.Pilot.NC32

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_fc11af1c X86.Pilot.NC32Walks

@[expose] public section

/-- The copy's writes: the stack below the return address and chunk `i`. -/
theorem wE_cov [Labels] {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) {d : MachineData}
    {S : SState} (h : writesWithin S [(0, 136, 264), (1, 0, 128)] = true) : ∀ a, Written (EX d m i) S a → Wt m a :=
  written_cov h fun p hp b sz hb a ha1 ha2 => by
    have k0 := hpre.kNw
    have o0 := hpre.oNw
    unfold NoWrap at k0 o0
    have ri := row_nat hpre h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have hb' : some (F m, 328) = some (b, sz) := hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      dsimp only at ha1 ha2
      exact .inr (inRange_of_nat (by omega) (by omega) (by omega))
    · have hb' : some (rowA m i, 128) = some (b, sz) := hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      dsimp only at ha1 ha2
      exact .inl (inRange_of_nat (by omega) (by omega) (by omega))

section
variable [XHostV]

/-- **The copy**: the scratch into chunk `i`; the next head, or the return. -/
theorem exitStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hI : Inner k m i 8 st) : Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ Head k m (i + 1) st') st := by
  obtain ⟨hpc, hb⟩ := hI
  simp only [↓reduceIte] at hpc
  have h1 := hb.ge
  have h2 := hb.lt
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at o0
  unfold Apart at oK
  have ri := row_nat hpre h1 h2
  obtain ⟨hrm, hrn, -⟩ := rowGeo hpre hb
  have hk : Mapped st.data.dmem (F m) 328 := hpre.kMap.of_kept hb.cf.kept
  let E := EX st.data m i
  have hwf : E.WF := by env_with [⟨hk, hpre.kNw⟩, ⟨hrm, hrn⟩] [oK, ri, o0, h1, h2] using [E, EX]
  have hal : BinOp.apply .add .W64 (st.data.regs.get64 .r8)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 7)) = rowA m i := by
    have hi : i < 2 ^ 64 := by have := hpre.big; omega
    rw [hb.r8, hb.rsi, shl_ofNat _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
      show i * 2 ^ 7 = 128 * i by omega]
    rfl
  have hm : Match E SE st.data := by
    match_with using [SE] [hb.rsp] []
    show _ = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := rowA m i) (n := 128) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hal
  ok_split wE_ok with e0k e0si e0bx e0sp e0row e0ww e0rg e1sp e1pop e1row e1ww e1rg
  refine walk_thenW hp wE hwf (by walk_ret) ⟨wE_cov hpre h1 h2 e0ww, wE_cov hpre h1 h2 e1ww, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hne : i + 1 ≠ eOf m := by
      have h0 : (!CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rcx)) = true := hc.1
      simp only [CmpOp.apply, low_W64, hb.r14, hb.rcx, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h0
      intro h
      apply h0
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpre.big; omega)]
      exact h
    obtain ⟨hdone, hfr, hcf⟩ := afterE hpre hb hwf _ st' hm' e0row e0ww e0rg
    have hk' : ∀ q ∈ [Reg64.rcx, .rdi, .r8, .r10, .r11, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => kreg hm' e0k hq
    exact ⟨hpc', by omega, by omega, (hk' .rcx (by simp)).trans hb.rcx, (hk' .r8 (by simp)).trans hb.r8,
      (hk' .r10 (by simp)).trans hb.r10, (hk' .r11 (by simp)).trans hb.r11,
      (hm'.regs .rbx _ e0bx).trans hb.rbx, (hk' .rdi (by simp)).trans hb.rdi,
      (hm'.regs .rsi _ e0si).trans hb.r14, (hm'.regs .rsp _ e0sp).trans (eval_ptr rfl 120), hcf, hdone, hfr⟩
  · have heq : i + 1 = eOf m := by
      have h0 : (!CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rcx)) = false := hc.1
      simp only [CmpOp.apply, low_W64, hb.r14, hb.rcx, Bool.not_eq_false', beq_iff_eq] at h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpre.big; omega)] at this
      exact this
    obtain ⟨hdone, hfr, hcf⟩ := afterE hpre hb hwf _ st' hm' e1row e1ww e1rg
    exact ⟨exit_ret (r := 0) rfl hk (o := 320) (by decide)
      (hb.cf.words (320, word m.dmem (rspOf m))
        (by simp only [ws, List.mem_cons, true_or, or_true])) hpc',
      exit_rsp hm' rfl e1sp (k := 328) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t ht1 ht2 => hdone t ht1 (by omega), by rw [← heq]; exact hfr,
      exit_saved hm' rfl hk e1pop (popsW hb.cf) (fun q hq hn => (pops_all hq hn).elim), hcf.kept, hcf.df⟩

/-- **The entryW**: the return on an empty range, else chunk `s`'s head. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Ret m st ∨ Head k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have cK := hpre.cK
  have k0 := hpre.kNw
  unfold Apart at cK
  unfold NoWrap at k0
  have hrsp : m.regs.get64 .rsp = F m + BitVec.ofNat 64 320 := (fk m).symm
  let E := Env.ofMachine m [(F m, 328), (clo m, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩] [cK]
  have hm : Match E SA m := by match_with using [SA] [hrsp, clo] []
  have hL : ∀ o, o + 8 ≤ 48 → E.load 1 o 8 = cw m o := fun o ho => load_eq (r := 1) rfl hpre.cMap ho
  ok_split wA_ok with a0cs a0sp a0ww a0rg a1k a1bx a1cx a1di a1sp a1r8 a1r10 a1r11 a1w0 a1w272 a1w280 a1w288
    a1w296 a1w304 a1w312 a1w320 a1ww a1rg
  refine walk_thenW hp wA hwf (by walk_ret) ⟨wF hpre rfl a0ww (by decide), wF hpre rfl a1ww (by decide), trivial⟩
    (by rw [Nat.add_zero]) hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes : eOf m ≤ sOf m := by
      have h0 : (!CmpOp.apply .ult .W64 (m.regs.get64 .rsi) (m.regs.get64 .rdx)) = true := hc.1
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h0
      exact h0
    refine ⟨exit_ret (r := 0) rfl hpre.kMap (o := 320) (by decide) (by rw [fk]) hpc',
      exit_rsp hm' rfl a0sp (k := 328) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t h1 h2 => absurd h2 (by omega), ?_, fun r hr => hm'.calleeSaved a0cs r hr, hm'.kept hwf, hm'.df⟩
    exact (hm'.sameOutside_range hwf a0ww (r := 0) (sz := 328) (lo := 272) (hi := 320) rfl
      (hpre.kNw.mono (by omega)) (by decide)).mono fun p h => .inr (h.widen (by omega) (hpre.kNw.mono (by omega))
        (by decide))
  · have hlt : sOf m < eOf m := by
      have h0 : (!CmpOp.apply .ult .W64 (m.regs.get64 .rsi) (m.regs.get64 .rdx)) = false := hc.1
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq] at h0
      exact h0
    have hW : ∀ o, o + 8 ≤ 328 → word st'.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 328) (by rw [a1rg]; rfl) rfl ho
    have hf : SameOutside m.dmem st'.data.dmem (InRange (F m) 320) := by
      have h := hm'.sameOutside_range hwf a1ww (r := 0) (sz := 328) (lo := 0) (hi := 320) rfl
        (hpre.kNw.mono (by omega)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf : CallFrame m (F m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hW 0 (by decide), a1w0]
        exact hL 0 (by decide)
      · rw [hW 272 (by decide), a1w272]
        rfl
      · rw [hW 280 (by decide), a1w280]
        rfl
      · rw [hW 288 (by decide), a1w288]
        rfl
      · rw [hW 296 (by decide), a1w296]
        rfl
      · rw [hW 304 (by decide), a1w304]
        rfl
      · rw [hW 312 (by decide), a1w312]
        rfl
      · rw [hW 320 (by decide), a1w320]
        show E.load 0 320 8 = _
        rw [load_eq (r := 0) rfl hpre.kMap (by decide), fk]
    exact ⟨hpc', Nat.le_refl _, hlt, hm'.regs .rcx _ a1cx, (hm'.regs .r8 _ a1r8).trans (hL 40 (by decide)),
      (hm'.regs .r10 _ a1r10).trans (hL 8 (by decide)), (hm'.regs .r11 _ a1r11).trans (hL 16 (by decide)),
      (hm'.regs .rbx _ a1bx).trans (hL 24 (by decide)), (hm'.regs .rdi _ a1di).trans (hL 32 (by decide)),
      (kreg hm' a1k (q := .rsi) (by simp)).trans (ofNat_toNat64 _), (hm'.regs .rsp _ a1sp).trans (eval_ptr rfl 120),
      hcf, fun t h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr h⟩

/-- **The contract**: placed anywhere, the task writes chunk `i` of `Folded::transpose` for each `i` of its range. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => ?_
  rcases h with h | h
  · exact .done _ h
  · exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ Head k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.monoW (Eventually.bindW (headStepW hp hpre st hH)
        fun st1 h1 => Eventually.bindW (innerLoopW hp hpre st1 h1) fun st2 h2 => exitStepW hp hpre st2 h2)
        fun st' h => h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h⟩

end

end

end X86.Pilot.NC32
