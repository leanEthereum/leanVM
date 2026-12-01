module

public import X86.Cfg.SpecWLeaf
public import X86.Pilot.F64Inv

/-!
# `F64::inv`, every step's writes confined

The pilot's steps and contract over `wstep (Wt m)`, `Wt m` the red zone below the return address (`covK`); each
walk's writes by a fresh decision.
-/

@[expose] public section

namespace X86.Pilot.F64Inv

open X86.Sym X86.Code.F.Inv_3a9d846e

theorem wE_w : allWithin (run code jumps [12] 0 SE) [(0, 0, 72)] = true := by decide +kernel
theorem wQ_w : allWithin (run code jumps [17, 40] 17 SQ) [(0, 0, 72)] = true := by decide +kernel
theorem wO_w : ∀ i < 8, allWithin (wO i) [(0, 0, 72)] = true := by decide +kernel
theorem wP_w : ∀ i < 8, allWithin (wP i) [(0, 0, 72)] = true := by decide +kernel

/-- What every step may write: the red zone below the return address. -/
def Wt (m : MachineData) : BitVec 64 → Prop := InRange (Fk m) 72

section
variable [XHostV]

theorem covK {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (Fk m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (Fk m).toNat + 72) : Wt m a := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact inRange_of_nat (n := 72) (by omega) (by omega) h2

end

end X86.Pilot.F64Inv

namespace X86.Pilot.F64Inv

open X86.Sym X86.Code.F.Inv_3a9d846e X86.Pilot.ReduceMap
open X86.Pilot.XmulXAt (pS redX redT redX_eval redT_eval mulF64 prod_lane0 prod_lane1)

section
variable [XHostV]

/-- **A step's start**: the count `n` read; the squarings' head with `n` left. -/
theorem stepOW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : Head k m i st) : Eventually (wstep (Wt m)) (QH k m i (stN i)) st := by
  have hi := hH.lt
  have h := o_ok i hi
  unfold oOk at h
  split at h
  next lf hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hsi⟩, hax⟩, hcx⟩, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := h
    have hwf := wfO hpre hH.fx.kept hH.fx.tab
    refine walk_thenW hp hlf hwf ⟨by show Stop.RetOk _ k lf.stop; rw [hstop]; trivial, trivial⟩
      (allWithin_box hlf (wO_w i hi) (r := 0) (lo := 0) (hi := 72) rfl (by decide) (covK hpre)) hH.pc (matchO hH.fx)
      ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
    rw [hstop] at hpc'
    obtain ⟨h1, -⟩ := stN_pos i hi
    refine ⟨hpc', hi, h1, Nat.le_refl _, fx_keep hH.fx ((hm'.regs .rax _ hax).trans hH.fx.rax.symm)
      ((hm'.regs .rcx _ hcx).trans hH.fx.rcx.symm)
      ((hm'.regs .rsp _ hsp).trans (((eval_ptr rfl 72).trans (fk_add m)).trans hH.fx.rsp.symm))
      (Match.dmem_eq hm' hwf hmem) (hm'.calleeSaved hcs) hm'.df, ?_, (hm'.regs .rsi _ hsi).trans rfl⟩
    rw [hm'.regs .rdx _ hdx, Nat.sub_self]
    exact hH.rdx
  next => exact absurd h Bool.false_ne_true

/-- **A squaring**: the head with one fewer left, or past the squarings. -/
theorem stepQW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hH : QH k m i j st) :
    Eventually (wstep (Wt m)) (fun st' => QH k m i (j - 1) st' ∨ Mid k m i st') st := by
  have hi := hH.lt
  have hj1 := hH.j1
  have hjn := hH.jn
  obtain ⟨-, h24⟩ := stN_pos i hi
  have hwf := wfQ hpre hH.fx.kept
  have hok := wQ_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdx, hsi⟩, hax⟩, hcx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  have keep : ∀ st' : MachineState, Match (EQ m st.data) wQ.S0 st'.data → Fx m i st'.data := fun st' hm' =>
    fx_keep hH.fx (hm'.regs .rax _ hax) (hm'.regs .rcx _ hcx)
      ((hm'.regs .rsp _ hsp).trans (((eval_ptr rfl 72).trans (fk_add m)).trans hH.fx.rsp.symm))
      (Match.dmem_eq hm' hwf hmem) (hm'.calleeSaved hcs) hm'.df
  have hrdx : ∀ st' : MachineState, Match (EQ m st.data) wQ.S0 st'.data →
      st'.data.regs.get64 .rdx = sqN (stN i - j + 1) ((tsOf (xOf m) i).getD i 0) := fun st' hm' => by
    rw [hm'.regs .rdx _ hdx, redT_eval]
    show mulF64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rdx) = _
    rw [hH.rdx]
    rfl
  have hrsi : ∀ st' : MachineState, Match (EQ m st.data) wQ.S0 st'.data →
      st'.data.regs.get64 .rsi = BitVec.ofNat 64 (j - 1) := fun st' hm' => by
    rw [hm'.regs .rsi _ hsi]
    show BinOp.apply .sub .W32 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
    rw [hH.rsi]
    exact sub32_eq j (by omega) hj1
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W32 (.bin .sub .W32 (.reg .rsi) (.lit 1)) (.lit 0))).eval
      (EQ m st.data) = b → (b = true ↔ j ≠ 1) := by
    intro b hb
    have h : (!(CmpOp.apply .eq .W32 (BinOp.apply .sub .W32 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0))) = b := hb
    rw [hH.rsi, cond32 j (by omega) hj1] at h
    rw [← h]
    simp
  refine walk_thenW hp wQ hwf (by walk_ret)
    (allWithin_box wQ wQ_w (r := 0) (lo := 0) (hi := 72) rfl (by decide) (covK hpre)) hH.pc (matchQ hH.fx) ⟨fun st'
        ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne := (hcond _ hc.1).mp rfl
    refine ⟨hpc', hi, by omega, by omega, keep st' hm', ?_, hrsi st' hm'⟩
    rw [hrdx st' hm', show stN i - j + 1 = stN i - (j - 1) by omega]
  · have heq : j = 1 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    refine ⟨hpc', hi, keep st' hm', ?_⟩
    rw [hrdx st' hm', heq, Nat.sub_add_cancel (by omega)]

/-- The squarings, to their end. -/
theorem squaringsW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hH : QH k m i j st) : Eventually (wstep (Wt m)) (Mid k m i) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := Mid k m i) (fun n st => ∃ j, n = j ∧ QH k m i j st)
    (fun _ st ⟨j, hn, hQ⟩ => Eventually.monoW (stepQW hp hpre st hQ) fun st' h =>
      h.elim (fun hq => .inr ⟨j - 1, by have := hQ.j1; omega, j - 1, rfl, hq⟩) .inl) ⟨j, rfl, hH⟩

/-- **A step's product**: `t[i + 1]` stored; the next step's head, or after the last the square returned. -/
theorem stepPW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : Mid k m i st) : Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ Head k m (i + 1) st') st := by
  have hi := hH.lt
  have k0 := hpre.kNw
  have t0 := hpre.tNw
  have tk := hpre.tk
  unfold NoWrap at k0 t0
  unfold Apart at tk
  have hwf := wfO hpre hH.fx.kept hH.fx.tab
  have hn := next_eval hpre hi hH.fx hH.rdx
  have h := p_ok i hi
  unfold pOk at h
  split at h
  next lf hlf =>
    -- What the store leaves, for either case.
    have after : ∀ st' : MachineState, Match (EO m st.data) lf.S st'.data →
        loadSym lf.S.mem 0 (8 * (i + 1)) 8 = nextS i → writesWithin lf.S [(0, 8 * (i + 1), 8 * (i + 1) + 8)] = true →
        lf.S.regions = [80, 128] →
        (∀ j < 9, word st'.data.dmem (Fk m + BitVec.ofNat 64 (8 * j)) = tv (xOf m) (i + 1) j) ∧
        word st'.data.dmem (Fk m + BitVec.ofNat 64 72) = word m.dmem (rspOf m) ∧ BytesAt st'.data.dmem T stepBytes ∧
        SameOutside m.dmem st'.data.dmem (InRange (Fk m) 72) ∧ Kept m.dmem st'.data.dmem := by
      intro st' hm' hls hww hrg
      have hf : SameOutside st.data.dmem st'.data.dmem (InRange (Fk m + BitVec.ofNat 64 (8 * (i + 1))) 8) := by
        have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 80) (lo := 8 * (i + 1)) (hi := 8 * (i + 1) + 8) rfl
          (by unfold NoWrap; omega) (by simp)
        rwa [Nat.add_sub_cancel_left] at h
      refine ⟨fun j hj => ?_, ?_, hH.fx.tab.of_sameOutside hf fun t ht => ?_, (hH.fx.frame.trans hf).mono fun p h => ?_,
        hH.fx.kept.trans (hm'.kept hwf)⟩
      · by_cases hji : j = i + 1
        · subst hji
          rw [hm'.word hwf (r := 0) (sz := 80) (by rw [hrg]; rfl) rfl (by omega), hls, hn, tv]
          simp
        · rw [hf.word fun t ht => by range_omega, hH.fx.stk j hj]
          unfold tv
          by_cases hj' : j ≤ i
          · simp only [hj', ↓reduceIte, show j ≤ i + 1 by omega, tsOf_keep _ hj']
          · simp only [hj', ↓reduceIte, show ¬j ≤ i + 1 by omega]
      · rw [hf.word fun t ht => by range_omega]
        exact hH.fx.ret
      · rw [stepBytes_length] at ht
        range_omega
      · rcases h with h | h
        · exact h
        · exact h.widen (by omega) (hpre.kNw.mono (by omega)) (by decide)
    by_cases h7 : i < 7
    · simp only [h7, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hstop, hax⟩, hcx⟩, hdx⟩, hsp⟩, hcs⟩, hls⟩, hww⟩, hrg⟩ := h
      refine walk_thenW hp hlf hwf ⟨by show Stop.RetOk _ k lf.stop; rw [hstop]; trivial, trivial⟩
        (allWithin_box hlf (wP_w i hi) (r := 0) (lo := 0) (hi := 72) rfl (by decide) (covK hpre)) hH.pc (matchO hH.fx)
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inr ?_), trivial⟩
      rw [hstop] at hpc'
      obtain ⟨hstk, hret, htab, hfr, hkept⟩ := after st' hm' hls hww hrg
      refine ⟨hpc', by omega, ⟨(hm'.regs .rax _ hax).trans rfl, (hm'.regs .rcx _ hcx).trans rfl,
        (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 72).trans (fk_add m)), hstk, hret, htab,
        fun r hr => (hm'.calleeSaved hcs r hr).trans (hH.fx.cs r hr), hm'.df.trans hH.fx.df, hfr, hkept⟩, ?_⟩
      rw [hm'.regs .rdx _ hdx, hn]
    · obtain rfl : i = 7 := by omega
      simp only [h7, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hstop, hax⟩, hsp⟩, hcs⟩, hls⟩, hww⟩, hrg⟩ := h
      refine walk_thenW hp hlf hwf ⟨by show Stop.RetOk _ k lf.stop; rw [hstop]; trivial, trivial⟩
        (allWithin_box hlf (wP_w 7 (by decide)) (r := 0) (lo := 0) (hi := 72) rfl (by decide) (covK hpre)) hH.pc
            (matchO hH.fx)
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inl ?_), trivial⟩
      rw [hstop] at hpc'
      obtain ⟨-, -, -, hfr, hkept⟩ := after st' hm' hls hww hrg
      have hpc'' : st'.pc = Int64.ofBitVec ((EO m st.data).load 0 72 8) := hpc'
      refine ⟨?_, (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 80).trans
        (by rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add])), ?_, hfr,
        fun r hr => (hm'.calleeSaved hcs r hr).trans (hH.fx.cs r hr), hkept, hm'.df.trans hH.fx.df⟩
      · rw [hpc'', load_eq (r := 0) rfl (hpre.kMap.of_kept hH.fx.kept) (by decide), hH.fx.ret]
        rfl
      · rw [hm'.regs .rax _ hax, redT_eval, hn]
        rfl
  next => exact absurd h Bool.false_ne_true

/-- A step: its squarings and product. -/
theorem stepHW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : Head k m i st) : Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ Head k m (i + 1) st') st :=
  Eventually.bindW (stepOW hp hpre st hH) fun st1 h1 =>
    Eventually.bindW (squaringsW hp hpre st1 h1) fun st2 h2 => stepPW hp hpre st2 h2

/-- **The contract**: placed anywhere, `inv` returns the Itoh-Tsujii chain's result. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have k0 := hpre.kNw
  have t0 := hpre.tNw
  have tk := hpre.tk
  unfold NoWrap at k0 t0
  unfold Apart at tk
  have hwf := wfO hpre (Kept.refl _) hpre.tAt
  have hm : Match (EO m m) SE m := by
    have h0 : Match (EO m m) (init [80, 128] [(.rsp, .ptr 0 72)] [(tL, 1)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 72).trans (fk_add m)).symm, trivial⟩ ⟨rfl, trivial⟩
        trivial trivial
    exact h0.withKnownTable (r := 1) (by rw [Env.base_eq (b := T) (n := 128) rfl]; exact hpre.tAt) known_ok
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hax, hcx⟩, hdx⟩, hsp⟩, hcs⟩, hall⟩, hww⟩, hrg⟩ := hok
  refine walk_thenW hp wE hwf (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 72) rfl (by decide) (covK hpre)) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ =>
        ?_, trivial⟩
  have hf : SameOutside m.dmem st1.data.dmem (InRange (Fk m) 72) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 80) (lo := 0) (hi := 72) rfl (hpre.kNw.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hH : Head k m 0 st1 := by
    refine ⟨hpc1, by decide, ⟨(hm1.regs .rax _ hax).trans rfl, (hm1.regs .rcx _ hcx).trans rfl,
      (hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 72).trans (fk_add m)), fun j hj => ?_, ?_,
      hpre.tAt.of_sameOutside hf fun t ht => ?_, hm1.calleeSaved hcs, hm1.df, hf, hm1.kept hwf⟩,
      (hm1.regs .rdx _ hdx).trans rfl⟩
    · rw [hm1.word hwf (r := 0) (sz := 80) (by rw [hrg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hall j (List.mem_range.mpr hj)), tv]
      by_cases h0 : j ≤ 0
      · obtain rfl : j = 0 := by omega
        rfl
      · simp only [h0, ↓reduceIte]
        rfl
    · rw [hf.word fun t ht => by range_omega, fk_add]
    · rw [stepBytes_length] at ht
      range_omega
  exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ i, n = 8 - i ∧ Head k m i st)
    (fun _ st ⟨i, hn, hH⟩ => Eventually.monoW (stepHW hp hpre st hH) fun st' h =>
      h.elim .inl fun hH' => .inr ⟨8 - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
    ⟨0, rfl, hH⟩

end

end X86.Pilot.F64Inv

end
