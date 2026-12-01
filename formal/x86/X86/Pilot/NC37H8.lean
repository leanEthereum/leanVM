module

public import X86.Pilot.NC37H7

/-!
# `induce_basis`' tables task: the slot's store and the next query

`w245` back from `free(what)`: output slot `i` written from the staged words (`bs_slot`), then the next query's head
or, at the range's end, the return (`toNext`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The store's environment: the frame, output slot `i`. -/
abbrev E245 (m d : MachineData) (i : Nat) (r : BitVec 64) : Env :=
  Env.ofMachine d [(B m, 384), (outE m i, 48)] (fun _ => 0) r

/-- **The slot's store and the next query**. -/
theorem toNext {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i cL : Nat} {pL pH : BitVec 64}
    (st : MachineState) (hA : A245 k m i cL pL pH st) :
    Eventually (stepX) (fun s => H28 k m (i + 1) s ∨ Ret m s) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hq := hA.q
  have hk := hq.bs.cf.kept
  have hsi := hq.si
  have hie := hq.ie
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hn := hpre.oNw
  unfold NoWrap at hn
  have eon := outE_nat hpre hsi hie
  have hl : 48 * (i - sOf m + 1) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  have eo : outE m i = outE m (sOf m) + BitVec.ofNat 64 (48 * (i - sOf m)) := by
    unfold outE
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have oM : Mapped st.data.dmem (outE m i) 48 := by
    rw [eo]; exact (hpre.oMap.shift (by omega_only [hl])).of_kept hk
  have oN : NoWrap (outE m i) 48 := by rw [eo]; exact NoWrap.shift hpre.oNw (by omega_only [hl]) (by decide)
  have a := hpre.oW
  unfold Apart at a
  have g1' : (Wn m).toNat + (stack + 664) = (rspOf m).toNat := by rw [g1]; exact Nat.sub_add_cancel g0
  have g2' : (B m).toNat + 376 = (rspOf m).toNat := by rw [g2]; exact Nat.sub_add_cancel (by omega_only [g0])
  have hapO : Apart (outE m i) 48 (B m) 384 := by
    unfold Apart
    rw [eon]
    omega_only [a, g1', g2', hl]
  have hwf : (E245 m st.data i (Host.addrOf (k + 28)).toBitVec).WF := by
    have a' := hapO
    unfold Apart at a'
    env_with [⟨hFm, hFn⟩, ⟨oM, oN⟩] [g0, g2, g3, a']
  have hld : ∀ o, o + 8 ≤ 384 → (E245 m st.data i (Host.addrOf (k + 28)).toBitVec).load 0 o 8 =
      word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hFm ho
  have lt : ∀ o v, (o, v) ∈ tbW m i cL pL pH → (E245 m st.data i (Host.addrOf (k + 28)).toBitVec).load 0 o 8 = v :=
    fun o v h => (hld o (by
      simp only [tbW, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      omega)).trans (hq.tw (o, v) h)
  have lf : ∀ o v, (o, v) ∈ NC37Model.fw m → (E245 m st.data i (Host.addrOf (k + 28)).toBitVec).load 0 o 8 = v :=
    fun o v h => (hld o (by have := fw_le (o, v) h; dsimp only at this; omega)).trans (hq.bs.fw (o, v) h)
  have hal0 : ((E245 m st.data i (Host.addrOf (k + 28)).toBitVec).base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := B m) (n := 384) rfl, g2]
    have := hpre.al
    omega_only [this, g0]
  have h0 : Match (E245 m st.data i (Host.addrOf (k + 28)).toBitVec)
      (init [384, 48] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hq.r12.trans (eval_ptr rfl 288).symm, hq.rsp.trans (eval_ptr rfl 16).symm,
      trivial⟩ trivial trivial trivial
  have hm : Match (E245 m st.data i (Host.addrOf (k + 28)).toBitVec) S245 st.data := by
    refine (h0.withAlign hal0).withAlias ?_
    show (Sym.bin .add .W64 (.load 0 176 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14)
      (.lit 2))) (.lit 4))).eval (E245 m st.data i (Host.addrOf (k + 28)).toBitVec) = _
    rw [ev_bin, ev_bin, ev_bin, ev_bin, ev_load, ev_reg, ev_lit, ev_lit, lf 176 (outP m) (by simp [NC37Model.fw]),
      show (E245 m st.data i (Host.addrOf (k + 28)).toBitVec).regs .r14 = BitVec.ofNat 64 i from hA.r14, mulN, addN,
      shl4N, Env.base_eq (b := outE m i) (n := 48) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    unfold outE
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    omega
  have hiL : i + 1 < 2 ^ 64 := by have := (reg m .rdx).isLt; unfold eOf at hie; omega
  have hcmp : (SBool.cmp .eq .W64 (.load 0 192 8) (.reg .r13)).eval (E245 m st.data i (Host.addrOf (k + 28)).toBitVec) =
      decide (i + 1 = eOf m) := by
    rw [ev_cmp, ev_load, ev_reg, lt 192 (BitVec.ofNat 64 (i + 1)) (by simp [tbW]),
      show (E245 m st.data i (Host.addrOf (k + 28)).toBitVec).regs .r13 = reg m .rdx from hA.r13, eqN,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiL]
    rfl
  have slotQ : ∀ {S : SState} {st1 : MachineState},
      Match (E245 m st.data i (Host.addrOf (k + 28)).toBitVec) S st1.data →
      writesWithin S [(1, 0, 48)] = true → S.regions = [384, 48] → loadSym S.mem 1 0 8 = .load 0 240 8 →
      loadSym S.mem 1 8 8 = .load 0 248 8 → loadSym S.mem 1 16 8 = .load 0 256 8 →
      loadSym S.mem 1 24 8 = .load 0 264 8 → loadSym S.mem 1 32 8 = .load 0 272 8 →
      loadSym S.mem 1 40 8 = .load 0 280 8 → Bs m (i + 1) st1.data := by
    intro S st1 hm1 hww hr w0 w8 w16 w24 w32 w40
    have hf1 := hm1.sameOutside_within hwf hww
    have hk1 := hm1.kept hwf
    have hapR : ∀ q ∈ ([(1, 0, 48)] : List (Nat × Nat × Nat)), q.1 ≠ 0 → ∀ b sz',
        [(B m, 384), (outE m i, 48)][q.1]? = some (b, sz') → Apart b q.2.2 (B m) 384 := by
      intro q hq' _ b sz' hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      subst hq'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact hapO
    have hcf1 := CallFrame.walk hq.bs.cf hm1 hwf hww (r := 0) (sz := 384) rfl (by simp [wordsAvoid, ws]) hapR
    have hfX : SameOutside st.data.dmem st1.data.dmem (InRange (outE m i) 48) := hf1.mono fun x h => by
      obtain ⟨q, hq', b, sz, hb, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      subst hq'
      simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [inRange_iff oN]
      dsimp only at h1 h2
      omega_only [h1, h2]
    have hW : ∀ o, o + 8 ≤ 48 → word st1.data.dmem (outE m i + BitVec.ofNat 64 o) =
        (loadSym S.mem 1 o 8).eval (E245 m st.data i (Host.addrOf (k + 28)).toBitVec) :=
      fun o ho => hm1.word hwf (r := 1) (sz := 48) (by rw [hr]; rfl) rfl ho
    refine bs_slot hpre hsi hie hq.bs hq.fb hA.c63 hA.le hA.lv hA.hw hcf1 hfX hk1 fun q hq' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hW 0 (by decide), w0]; exact lt 240 (BitVec.ofNat 64 cL) (by simp [tbW])
    · rw [hW 8 (by decide), w8]; exact lt 248 pL (by simp [tbW])
    · rw [hW 16 (by decide), w16]; exact lt 256 (BitVec.ofNat 64 (L8 m)) (by simp [tbW])
    · rw [hW 24 (by decide), w24]; exact lt 264 (BitVec.ofNat 64 (nH m)) (by simp [tbW])
    · rw [hW 32 (by decide), w32]; exact lt 272 pH (by simp [tbW])
    · rw [hW 40 (by decide), w40]; exact lt 280 (BitVec.ofNat 64 (nH m)) (by simp [tbW])
  refine walk_then hp w245 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w245_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
    o26 o27 o28 o29 o30 o31 o32 o33 o34 o35
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_⟩
  · have c := hl.2.1.1
    dsimp only at c
    rw [ev_not, hcmp] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c
    have hm1 : Match (E245 m st.data i (Host.addrOf (k + 28)).toBitVec) w245.S0 st1.data := hl.1
    have hbs1 := slotQ hm1 o14 o15 o12 o11 o9 o8 o13 o10
    refine .done _ (.inl ⟨hl.2.2, by omega, by omega, hbs1, (hm1.regs .rsp _ o6).trans (eval_ptr rfl 16),
      (hm1.regs .r12 _ o7).trans (eval_ptr rfl 288),
      (hm1.regs .rsi _ o5).trans (lt 192 (BitVec.ofNat 64 (i + 1)) (by simp [tbW])),
      (hm1.regs .rcx _ o3).trans (lf 160 (qP m) (by simp [NC37Model.fw])),
      (hm1.regs .rbx (.reg .rbx) (keeps_reg o1 (by simp))).trans hA.rbx⟩)
  · have c := hl.2.1.1
    dsimp only at c
    rw [ev_not, hcmp] at c
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c
    have hm1 : Match (E245 m st.data i (Host.addrOf (k + 28)).toBitVec) w245.S1 st1.data := hl.1
    have hbs1 := slotQ hm1 o34 o35 o32 o31 o29 o28 o33 o30
    rw [c] at hbs1
    refine .done _ (.inr ⟨exit_ret (r := 0) (o := 376) rfl hFm (by decide)
      (hq.bs.cf.words (376, word m.dmem (rspOf m)) (by simp [ws])) hl.2.2, exit_rsp hm1 rfl o23 (b384 m),
      hbs1.done, hbs1.fr, hbs1.lv, ⟨exit_saved hm1 rfl hFm w245_pops (fun q hq' => ⟨?_, ?_⟩) fun q hq hn => ?_,
        hbs1.cf.kept, hbs1.cf.df⟩⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq.bs.cf.words (328, reg m .rbx) (by simp [ws])
      · exact hq.bs.cf.words (336, reg m .r12) (by simp [ws])
      · exact hq.bs.cf.words (344, reg m .r13) (by simp [ws])
      · exact hq.bs.cf.words (352, reg m .r14) (by simp [ws])
      · exact hq.bs.cf.words (360, reg m .r15) (by simp [ws])
      · exact hq.bs.cf.words (368, reg m .rbp) (by simp [ws])
    · exfalso
      cases q <;> simp_all [calleeSaved]

end

end

end X86.Pilot.NC37Model
