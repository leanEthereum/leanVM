module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanSteps1P
import ProverAsm.Heavy

/-!
# `Witness::prove`'s scan of table `1`: phase `b` (x86-64)

Phase `b` of table `1` (`c507`, `c523`) over the walks of `ScanWalks1`, with the generic steps of
`ScanPhaseB`, `ScanPushB` and `ScanRealloc` at `t = 1` (`b := 105`, `n := 70`, `cp := 106`):

- `c507_step`: the slot's bounds check, then the inner loop at offset `0`;
- `c523_616`, `c523_684`: out of table `1` after its last slot, not weighted: table `0`'s groups,
  or table `1`'s (table `0` without a weighted slot);
- `c523_step`: the inner loop's thirteen leaves.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (slotsUpto slotW)

public section

variable [Host] {k : Nat} {c : Call}

/-- **From `c507`**, phase `b`'s slot `s` of table `1`: the bounds check's panic, or the inner loop
at offset `0`. -/
theorem c507_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c507 (P507 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c523 (P523 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g ∧ tOf g' = 0) st := by
  obtain ⟨r0, r1, wm2⟩ := w507_ok
  refine At2.walk hp hA w507s ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r1 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inr (inner0B (B := c523) he (t := 1) (by decide) hA rfl rfl
        rfl rfl rfl hm hpc wm2 e507_523 e507_523_cov)), trivial⟩

/-- **Table `1` without its last slot weighted, table `0` with a weighted slot: table `0`'s groups**
(`c523` to `c616`). -/
theorem c523_616 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c523 (P523 c) g st (rtRel (RelC c)))
    (hm : Match (c523.envAt k g st.data) w523s.S5 st'.data) (hpc : st'.pc = Host.addrOf (k + c616.i))
    (hl : sOf g + 1 = nSlots c 1) (hw : slotW (wM c 1) (sOf g) = false)
    (hn0 : (slotsM c 0).length ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, wm5, -, -, -⟩ := w523_ok
  obtain ⟨-, -, r13_5, r14_5, -, -, -⟩ := w523_regs
  let env := c523.envAt k g st.data
  have hb0 := region0 hA (A := c523) rfl
  have hs := hm.sameOutside_within hA.wf wm5
  have hPB : PB c 1 g st'.data := hP.toPB.walk he (by decide) hb0 (hm.kept_ro hA.wf) hs hm.df
  have hσ : σ616d w523s.S5 = [(71, .var 67), (72, .var 103), (100, .lit 0), (101, .lit 8),
      (102, .lit 0)] := by
    simp [σ616d, regOf, r13_5, r14_5]
  have hok := e523_616
  have hcv := e523_616_cov
  rw [hσ] at hok hcv
  set g' := gOf [(71, .var 67), (72, .var 103), (100, .lit 0), (101, .lit 8), (102, .lit 0)] env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG g' g := tblG_of (by decide)
  have hd0 : TblDone c 0 g st'.data := hPB.prior 0 (by decide)
  have hgr : grpsBl g' = preBl g 1 ++ tblBl g 1 := by
    show tblBl g' 0 ++ tblBl g' 1 ++ capBl (g' 101) (g' 100) 24 = tblBl g 0 ++ tblBl g 1
    rw [tblBl_congr eT, tblBl_congr eT, show g' 100 = 0 from rfl, capBl_zero, List.append_nil]
  have hX : P616 c g' st'.data :=
    ⟨by rw [hgr]; exact hPB.sk.congr e64,
      prior_two (hd0.congr eT) ((TblDone.of_last hPB.vb hP.lt hl hw).congr eT), 0, [],
      grpDone_start rfl
        (show g' 72 = slotsBuf g' 0 by rw [show g' 72 = g 103 from rfl]; exact (eT 103 (by simp)).symm),
      Nat.pos_of_ne_zero hn0,
      by rw [show g' 71 = g 67 from rfl, Nat.sub_zero]; exact hd0.cnt⟩
  exact ⟨g', edge_stepX (B := c616) he hA hm hpc (writesWithin_of_edgeOkF hok) hok hcv
    (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
    (fun q hq ↦ by cases hq) fun _ _ _ ↦ hX⟩

/-- **Table `1` without its last slot weighted, table `0` without a weighted slot: table `1`'s
groups** (`c523` to `c684`). -/
theorem c523_684 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c523 (P523 c) g st (rtRel (RelC c)))
    (hm : Match (c523.envAt k g st.data) w523s.S7 st'.data) (hpc : st'.pc = Host.addrOf (k + c684.i))
    (hl : sOf g + 1 = nSlots c 1) (hw : slotW (wM c 1) (sOf g) = false)
    (h0 : slotsM c 0 = []) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c684 (P684 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, wm7, -, -⟩ := w523_ok
  obtain ⟨-, -, -, -, r15_7, r13_7, -⟩ := w523_regs
  let env := c523.envAt k g st.data
  have hb0 := region0 hA (A := c523) rfl
  have hs := hm.sameOutside_within hA.wf wm7
  have hPB : PB c 1 g st'.data := hP.toPB.walk he (by decide) hb0 (hm.kept_ro hA.wf) hs hm.df
  have hσ : σ684b w523s.S7 = [(71, .var 70), (72, .var 105), (100, .lit 0), (101, .lit 8),
      (102, .lit 0)] := by
    simp [σ684b, regOf, r15_7, r13_7]
  have hok := e523_684
  have hcv := e523_684_cov
  rw [hσ] at hok hcv
  set g' := gOf [(71, .var 70), (72, .var 105), (100, .lit 0), (101, .lit 8), (102, .lit 0)] env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG g' g := tblG_of (by decide)
  have hsM : slotsM c 1 = slotsUpto (wM c 1) (sOf g) := by
    rw [← slotsUpto_last hP.lt (by omega), slotsUpto_succ_false hw]
  have hgr : grpsBl g' = preBl g 1 ++ tblBl g 1 := by
    show tblBl g' 0 ++ tblBl g' 1 ++ capBl (g' 101) (g' 100) 24 = tblBl g 0 ++ tblBl g 1
    rw [tblBl_congr eT, tblBl_congr eT, show g' 100 = 0 from rfl, capBl_zero, List.append_nil]
  have hX : P684 c g' st'.data :=
    ⟨by rw [hgr]; exact hPB.sk.congr e64,
      prior_two ((hPB.prior 0 (by decide)).congr eT)
        ((TblDone.of_last hPB.vb hP.lt hl hw).congr eT), 0, [],
      grpDone_start1 h0 rfl
        (show g' 72 = slotsBuf g' 1 by rw [show g' 72 = g 105 from rfl]; exact (eT 105 (by simp)).symm),
      by rw [hsM]; exact hPB.vb.pos,
      by rw [show g' 71 = g 70 from rfl, Nat.sub_zero, hsM]; exact hPB.vb.cnt⟩
  exact ⟨g', edge_stepX (B := c684) he hA hm hpc (writesWithin_of_edgeOkF hok) hok hcv
    (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
    (fun q hq ↦ by cases hq) fun _ _ _ ↦ hX⟩

/-- Where phase `b`'s inner loop of table `1` leads. -/
abbrev Next523 (c : Call) (k : Nat) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  Exit1 c k st' ∨
    (∃ g', At2 k c.m0 2008 (Out c) NoH c507 (P507 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1) ∨
    (∃ g', At2 k c.m0 2008 (Out c) NoH c523 (P523 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g ∧
      tOf g' = tOf g + 1) ∨
    (∃ g', At2 k c.m0 2008 (Out c) NoH c584 (P584 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g) ∨
    (∃ g', At2 k c.m0 2008 (Out c) NoH c564 (P564 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g)

omit [Host] in
theorem σslot_523 : σslot0 w523s.S4 = σslot := by
  obtain ⟨r12, rcx, -⟩ := w523_regs
  simp only [σslot0, regOf, r12, rcx, Option.getD_some]
  rfl

omit [Host] in
theorem σj_523 : σj w523s.S8 .rdx = σinner := by
  obtain ⟨-, -, -, -, -, -, rdx⟩ := w523_regs
  simp only [σj, regOf, rdx, Option.getD_some]
  rfl

/-- **From `c523`**, phase `b`'s inner loop of table `1`. -/
theorem c523_step (hp : Placed WitnessProve.code k) (he : Entry c) (hre : ReallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c523 (P523 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Next523 c k g) st := by
  have hP := hA.p
  obtain ⟨wm0, rsp1, rsp3, rdi3, rcx3, rsi3, -, wm3, wm4, -, -, wm8, wm9⟩ := w523_ok
  have hv : (c523.envAt k g st.data).vars = g := rfl
  have hd0 : TblDone c 0 g st.data := hP.prior 0 (by decide)
  set L := (slotsUpto (wM c 1) (sOf g)).length
  have hcap4 := hP.vb.cap4
  have hcpv : (Sym.var 106).eval (c523.envAt k g st.data) =
      BitVec.ofNat 64 (slotsCap g 1).toNat := by
    show g 106 = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hcnt : (Sym.var 70).eval (c523.envAt k g st.data) = BitVec.ofNat 64 L := hP.vb.cnt
  have hcapLt := hP.vb.capLt
  have hcap64 := (slotsCap g 1).isLt
  -- the capacity nonzero, the count nonzero
  have hc572 : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 106) (.var 106))
      (.lit 0)).eval (c523.envAt k g st.data) = b → b = false := fun h ↦ by
    rw [← h, zero_cond hcpv hcap64]
    simp
    omega
  have hc702 : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 70) (.var 70))
      (.lit 0)).eval (c523.envAt k g st.data) = b → b = false := fun h ↦ by
    have := hP.vb.pos
    have := hP.vb.le
    rw [← h, zero_cond hcnt (by omega)]
    simp
    omega
  have hlast : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 55) (.lit 6))).eval (c523.envAt k g st.data) = b →
      b = decide (sOf g + 1 = nSlots c 1) := fun h ↦ by
    rw [← h]; exact last_eval (t := 1) hP.sk (by decide) hP.lt hv
  -- `realloc`'s leaves
  have hgrow : ∀ {st1 : MachineState} {o : Nat}, o < 2 →
      Match (c523.envAt k g st.data) w523s.S3 st1.data →
      Stop.Ok (c523.envAt k g st.data) k st1 (.callAt (.load 8 0 8) c564.i) →
      (SBool.and (.not (.cmp .ult .W64 (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var 106)
        (.var 106)) (.lit 0)) (.lit 1) (.bin .add .W64 (.var 106) (.var 106)))
        (.lit 1152921504606846975))) (.not (.cmp .eq .W64 (Sym.ite (.cmp .eq .W64
        (.bin .and .W64 (.var 106) (.var 106)) (.lit 0)) (.lit 1)
        (.bin .add .W64 (.var 106) (.var 106))) (.lit 1152921504606846975)))).eval
        (c523.envAt k g st.data) = false →
      (SBool.not (.cmp .eq .W64 (.var 70) (.var 106))).eval (c523.envAt k g st.data) = false →
      (wTest o).eval (c523.envAt k g st.data) = false →
      Eventually (step1 Host.exe) (Next523 c k g) st1 := fun ho hm hpc hb hf hw ↦
    (realloc_stepB (B := c564) he hre (t := 1) (by decide) hA rfl rfl rfl (b := 105) (n := 70)
      (cp := 106) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl rfl hm hpc wm3 rsp3 rdi3 rsi3
      rcx3 e523_564 e523_564_cov (var_eq_of_cond (not_eval_false hf))
      (cap_bound hcpv hcap4 (by omega) hb) (PBi.weighted he (by decide) hA rfl ho hw)).mono
      fun _ ⟨g', h, hs⟩ ↦ .inr (.inr (.inr (.inr ⟨g', h, hs⟩)))
  -- the pushes' leaves
  have hpush : ∀ {st' : MachineState} {S : SState} {o : Nat}, o < 2 →
      Match (c523.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + c584.i) →
      writesWithin S limMu = true → edgeOkF 18 σpush1 c523 c584 9 S lim0 = true →
      (c523.dirty ++ lim0).all (covered σpush1 [] c523 c584) = true →
      (SBool.not (.cmp .eq .W64 (.var 70) (.var 106))).eval (c523.envAt k g st.data) = true →
      (wTest o).eval (c523.envAt k g st.data) = false →
      Eventually (step1 Host.exe) (Next523 c k g) st' := fun ho hm hpc hW hok hcv hr hw ↦
    .done _ (.inr (.inr (.inr (.inl (push_entryB (B := c584) he (t := 1) (by decide) hA rfl rfl rfl
      (b := 105) (n := 70) (cp := 106) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide)
      (by decide) rfl rfl rfl rfl rfl hm hpc hW hok hcv (not_eval_true hr) ho hw)))))
  refine At2.walk hp hA w523s ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the pair's first weight nonzero, room: the push
    exact hpush (o := 0) (by decide) hm hpc wm0 e523_584a e523_584a_cov hc.1 (not_eval_true hc.2.1)
  · exact (stop_leaf hp hA rfl hm rsp1 (by decide) hpc).mono fun _ h ↦ .inl (.inl h)
  · exact absurd (hc572 hc.1) (by decide)
  · exact hgrow (o := 0) (by decide) hm hpc hc.2.1 hc.2.2.1 (not_eval_true hc.2.2.2.1)
  · -- the next slot
    obtain ⟨g', hB, hs⟩ := slot_nextB (B := c507) he (t := 1) (by decide) hA rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (.inr ⟨rfl, by decide, by decide⟩) hm hpc wm4
      (by rw [← σslot_523]; exact e523_507) (by rw [← σslot_523]; exact e523_507_cov) hc.1
      (not_eval_false hc.2.2.2.1) hc.2.2.1 hc.2.1
    exact .done _ (.inr (.inl ⟨g', hB, hs⟩))
  · -- table `1` done, table `0` with a weighted slot: table `0`'s groups
    have hl : sOf g + 1 = nSlots c 1 := of_decide_eq_true (hlast (not_eval_false hc.2.1)).symm
    have hn0 := of_decide_eq_false (cnt0_eval hd0 hv (not_eval_true hc.1)).symm
    have hw := PBi.zero he (by decide) hA rfl (not_eval_false hc.2.2.2.2.1) hc.2.2.2.1 hc.2.2.1
    obtain ⟨g', h⟩ := c523_616 he hA hm hpc hl hw hn0
    exact .done _ (.inl (.inr ⟨g', .inl h⟩))
  · exact absurd (hc702 hc.1) (by decide)
  · -- table `1` done, table `0` without a weighted slot: table `1`'s groups
    have hl : sOf g + 1 = nSlots c 1 := of_decide_eq_true (hlast (not_eval_false hc.2.2.1)).symm
    have h0 := List.eq_nil_of_length_eq_zero
      (of_decide_eq_true (cnt0_eval hd0 hv (not_eval_false hc.2.1)).symm)
    have hw := PBi.zero he (by decide) hA rfl (not_eval_false hc.2.2.2.2.2.1) hc.2.2.2.2.1
      hc.2.2.2.1
    obtain ⟨g', h⟩ := c523_684 he hA hm hpc hl hw h0
    exact .done _ (.inl (.inr ⟨g', .inr (.inl h)⟩))
  · -- the inner loop's next step
    obtain ⟨g', hB, h1, h2⟩ := inner_nextB (A := c523) he (t := 1) (by decide) hA rfl rfl rfl hm hpc
      wm8 (by rw [← σj_523]; exact e523_523) (by rw [← σj_523]; exact e523_523_cov)
      (not_eval_false hc.2.2.1) hc.2.1 hc.1
    exact .done _ (.inr (.inr (.inl ⟨g', hB, h1, h2⟩)))
  · -- the pair's second weight nonzero, room: the push
    exact hpush (o := 1) (by decide) hm hpc wm9 e523_584b e523_584b_cov hc.1 hc.2.1
  · exact (stop_leaf hp hA rfl hm rsp1 (by decide) hpc).mono fun _ h ↦ .inl (.inl h)
  · exact absurd (hc572 hc.1) (by decide)
  · exact hgrow (o := 1) (by decide) hm hpc hc.2.1 hc.2.2.1 hc.2.2.2.1

end

#guard_axioms c523_step
end ProverX64V3Clmul.KeccakGkr.Prove
