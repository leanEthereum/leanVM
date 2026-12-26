module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanSteps1

/-!
# `Witness::prove`'s scan of table `1`: the push (x86-64)

Table `1`'s push (`c584`, entry `70` of the buffer `105`) and the growth before it (`c564`, after
`realloc`), with `ScanPushB`'s `push_edge` and `ScanRealloc`'s `regrow_push` at `t = 1`:

- `push1_507`: to the next slot in phase `b`;
- `push1_616`, `push1_684`: out of the table at its last slot, to table `0`'s groups or (table `0`
  without a weighted slot) table `1`'s;
- `c584_step`, `c564_step`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (slotsUpto slotW)

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- Table `1`'s `Vec` at ghosts that keep its buffer and capacity. -/
theorem tblBl1_congr {g g' : Nat → BitVec 64} (e5 : g' 105 = g 105) (e6 : g' 106 = g 106) :
    tblBl g' 1 = tblBl g 1 := by
  show capBl (g' 105) (g' 106) 8 = capBl (g 105) (g 106) 8
  rw [e5, e6]

/-- **Table `1` scanned after a push at its last slot.** -/
theorem tblDone1_push {g g' : Nat → BitVec 64} {d0 d : MachineData}
    (hP : PPush c 1 g d0) (hl : sOf g + 1 = nSlots c 1)
    (hu : UsizesAt d.dmem (g 105) (slotsUpto (wM c 1) (sOf g + 1)))
    (e5 : g' 105 = g 105) (e6 : g' 106 = g 106)
    (e70 : g' 70 = BitVec.ofNat 64 ((slotsUpto (wM c 1) (sOf g)).length + 1)) :
    TblDone c 1 g' d := by
  have hs : slotsUpto (wM c 1) (sOf g + 1) = slotsM c 1 := slotsUpto_last hP.lt (by omega)
  have hlen : (slotsM c 1).length = (slotsUpto (wM c 1) (sOf g)).length + 1 := by
    rw [← hs, slotsUpto_succ_true hP.w, List.length_append, List.length_singleton]
  have hroom := hP.room
  exact ⟨by show UsizesAt _ (g' 105) _; rw [e5, ← hs]; exact hu,
    by show _ ≤ (g' 106).toNat; rw [e6, hlen]; exact hroom, by show g' 70 = _; rw [e70, hlen]⟩

/-- `70 + 1`, table `1`'s count after a push. -/
theorem cnt70_eval {g : Nat → BitVec 64} {d : MachineData} (hP : PPush c 1 g d) {env : Env}
    (hv : env.vars = g) :
    (Sym.bin .add .W64 (.var 70) (.lit 1)).eval env =
      BitVec.ofNat 64 ((slotsUpto (wM c 1) (sOf g)).length + 1) :=
  succ_eval (by rw [hv]; exact hP.vb.cnt)

/-- **A push's count never wraps**: the test `(70 + 1) & (70 + 1) = 0` fails. -/
theorem push1_no702 {g : Nat → BitVec 64} {d : MachineData} (hP : PPush c 1 g d) {env : Env}
    (hv : env.vars = g)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.var 70) (.lit 1))
      (.bin .add .W64 (.var 70) (.lit 1))) (.lit 0)).eval env = true) : False := by
  have := hP.vb.capLt
  have := hP.room
  rw [zero_cond (cnt70_eval hP hv) (by omega)] at hc
  simp at hc

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **Table `1`'s push to its next slot** (`c584` to `c507`). -/
theorem push1_507 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c584 (P584 c) g st (rtRel (RelC c)))
    (hm : Match (c584.envAt k g st.data) w584s.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + c507.i))
    (hlt : sOf g + 1 < nSlots c 1) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c507 (P507 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1 := by
  have hP := hA.p
  obtain ⟨hW, -, -⟩ := w584_ok
  obtain ⟨hw, -, -⟩ := w584_push
  obtain ⟨hr12, hrcx, hr15, -⟩ := w584_regs
  let env := c584.envAt k g st.data
  have hv64 : env.vars 64 = BitVec.ofNat 64 (sOf g) := (toNat_ofNat_eq (g 64)).symm
  have hσ : σslot0 w584s.S0 ++ [(70, regOf w584s.S0 .r15)] =
      [(64, .bin .add .W64 (.var 64) (.lit 1)), (65, slotSub (slotRcxB 54 64)),
        (70, .bin .add .W64 (.var 70) (.lit 1))] := by
    simp [σslot0, regOf, hr12, hrcx, hr15]
  have hok := e584_507
  have hcv := e584_507_cov
  rw [hσ] at hok hcv
  set g' := gOf [(64, .bin .add .W64 (.var 64) (.lit 1)), (65, slotSub (slotRcxB 54 64)),
    (70, .bin .add .W64 (.var 70) (.lit 1))] env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have e7 : g' 67 = g 67 := gOf_off (by decide)
  have e5 : g' 105 = g 105 := gOf_off (by decide)
  have e6 : g' 106 = g 106 := gOf_off (by decide)
  have hn64 : nSlots c 1 < 2 ^ 64 := by
    have := (hP.sk.len (t := 1) (by decide)).2; unfold nSlots; omega
  have hsO : sOf g' = sOf g + 1 := by
    rw [sOf, show g' 64 = _ from succ_eval hv64, toNat_ofNat_lt (by omega)]
  have h65 : g' 65 = wBuf g' 1 + BitVec.ofNat 64 (1536 * sOf g') := by
    show (slotSub (slotRcxB 54 64)).eval env = _
    rw [slotRcxB_eval hv64, hsO, show wBuf g' 1 = g' 54 from rfl, e64 54 (by decide)]
    rfl
  have h70 : g' 70 = _ := cnt70_eval hP (env := env) rfl
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA rfl rfl)
  have hup : slotsUpto (wM c 1) (sOf g') = slotsUpto (wM c 1) (sOf g) ++ [sOf g] := by
    rw [hsO, slotsUpto_succ_true hP.w]
  have hroom := hP.room
  refine ⟨g', push_edge he (by decide) hA rfl rfl rfl (b := 105) (n := 70) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hm hpc hW hw hok hcv (by decide) rfl
    (fun hsk r hr ↦ fresh_slot he (hA.kept.trans (hm.kept_ro hA.wf))
      (regions_pre_of hA rfl rfl rfl e64) rfl (by decide) (by decide) (by decide) h76 (by decide)
      (.inr ⟨rfl, by decide, by decide⟩) h65 (by rw [hsO]; exact hlt) (hsk.congr e64) r (by omega))
    (reAlias_at (show c507.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) (bnds := []) rfl (fun _ h ↦ by cases h)
    fun hsk hpr hu ↦ ⟨by rw [preBl1_congr e3 e4, tblBl1_congr e5 e6]; exact hsk.congr e64,
      prior_one ((hpr 0 (by decide)).congr' (show g' 103 = g 103 from e3)
        (show g' 104 = g 104 from e4) (show g' 67 = g 67 from e7)),
      by rw [hsO]; exact hlt, h65,
      ⟨by rw [hup, ← slotsUpto_succ_true hP.w]; show UsizesAt _ (g' 105) _; rw [e5]; exact hu,
        by rw [hup, List.length_append, List.length_singleton]; exact h70,
        by rw [hup]; simp,
        by rw [hup, List.length_append, List.length_singleton]; show _ ≤ (g' 106).toNat; rw [e6]
           exact hroom,
        by show 4 ≤ (g' 106).toNat; rw [e6]; exact hP.vb.cap4,
        by show (g' 106).toNat < _; rw [e6]; exact hP.vb.capLt⟩⟩, hsO⟩

/-- **Table `1`'s push at its last slot, table `0` with a weighted slot: table `0`'s groups**
(`c584` to `c616`). -/
theorem push1_616 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c584 (P584 c) g st (rtRel (RelC c)))
    (hm : Match (c584.envAt k g st.data) w584s.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + c616.i))
    (hl : sOf g + 1 = nSlots c 1) (hn0 : (slotsM c 0).length ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, hW, -⟩ := w584_ok
  obtain ⟨-, hw, -⟩ := w584_push
  obtain ⟨-, -, -, r13, r14, r15, -, -⟩ := w584_regs
  let env := c584.envAt k g st.data
  have hσ : σ616d w584s.S1 ++ [(70, regOf w584s.S1 .r15)] = [(71, .var 67), (72, .var 103),
      (100, .lit 0), (101, .lit 8), (102, .lit 0), (70, .bin .add .W64 (.var 70) (.lit 1))] := by
    simp [σ616d, regOf, r13, r14, r15]
  have hok := e584_616
  have hcv := e584_616_cov
  rw [hσ] at hok hcv
  set g' := gOf [(71, .var 67), (72, .var 103), (100, .lit 0), (101, .lit 8), (102, .lit 0),
    (70, .bin .add .W64 (.var 70) (.lit 1))] env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have e7 : g' 67 = g 67 := gOf_off (by decide)
  have e5 : g' 105 = g 105 := gOf_off (by decide)
  have e6 : g' 106 = g 106 := gOf_off (by decide)
  have h70 : g' 70 = _ := cnt70_eval hP (env := env) rfl
  have hgr : grpsBl g' = preBl g 1 ++ tblBl g 1 := by
    show tblBl g' 0 ++ tblBl g' 1 ++ capBl (g' 101) (g' 100) 24 = tblBl g 0 ++ tblBl g 1
    rw [tblBl0_congr e3 e4, tblBl1_congr e5 e6, show g' 100 = 0 from rfl, capBl_zero,
      List.append_nil]
  exact ⟨g', push_edge he (by decide) hA rfl rfl rfl (b := 105) (n := 70) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hm hpc hW hw hok hcv (by decide) rfl (fun _ ↦ fresh2_none (by decide))
    (fun q hq ↦ by cases hq) (bnds := []) rfl (fun _ h ↦ by cases h)
    fun hsk hpr hu ↦ by
      have hd0 : TblDone c 0 g st'.data := hpr 0 (by decide)
      refine ⟨by rw [hgr]; exact hsk.congr e64,
        prior_two (hd0.congr' (show g' 103 = g 103 from e3) (show g' 104 = g 104 from e4)
          (show g' 67 = g 67 from e7)) (tblDone1_push hP hl hu e5 e6 h70), 0, [],
        grpDone_start rfl
          (show g' 72 = slotsBuf g' 0 by rw [show g' 72 = g 103 from rfl]; exact e3.symm),
        Nat.pos_of_ne_zero hn0,
        (show g' 71 = g 67 from rfl).trans (by rw [Nat.sub_zero]; exact hd0.cnt)⟩⟩

/-- **Table `1`'s push at its last slot, table `0` without a weighted slot: table `1`'s groups**
(`c584` to `c684`). -/
theorem push1_684 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c584 (P584 c) g st (rtRel (RelC c)))
    (hm : Match (c584.envAt k g st.data) w584s.S3 st'.data) (hpc : st'.pc = Host.addrOf (k + c684.i))
    (hl : sOf g + 1 = nSlots c 1) (h0 : slotsM c 0 = []) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c684 (P684 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, -, hW⟩ := w584_ok
  obtain ⟨-, -, hw⟩ := w584_push
  obtain ⟨-, -, -, -, -, -, r15, r13⟩ := w584_regs
  let env := c584.envAt k g st.data
  have hσ : σ684b w584s.S3 ++ [(70, regOf w584s.S3 .r15)] =
      [(71, .bin .add .W64 (.var 70) (.lit 1)), (72, .var 105), (100, .lit 0), (101, .lit 8),
        (102, .lit 0), (70, .bin .add .W64 (.var 70) (.lit 1))] := by
    simp [σ684b, regOf, r13, r15]
  have hok := e584_684
  have hcv := e584_684_cov
  rw [hσ] at hok hcv
  set g' := gOf [(71, .bin .add .W64 (.var 70) (.lit 1)), (72, .var 105), (100, .lit 0),
    (101, .lit 8), (102, .lit 0), (70, .bin .add .W64 (.var 70) (.lit 1))] env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have e7 : g' 67 = g 67 := gOf_off (by decide)
  have e5 : g' 105 = g 105 := gOf_off (by decide)
  have e6 : g' 106 = g 106 := gOf_off (by decide)
  have h70 : g' 70 = _ := cnt70_eval hP (env := env) rfl
  have h71 : g' 71 = _ := cnt70_eval hP (env := env) rfl
  have hgr : grpsBl g' = preBl g 1 ++ tblBl g 1 := by
    show tblBl g' 0 ++ tblBl g' 1 ++ capBl (g' 101) (g' 100) 24 = tblBl g 0 ++ tblBl g 1
    rw [tblBl0_congr e3 e4, tblBl1_congr e5 e6, show g' 100 = 0 from rfl, capBl_zero,
      List.append_nil]
  have hsM : slotsM c 1 = slotsUpto (wM c 1) (sOf g) ++ [sOf g] := by
    rw [← slotsUpto_last hP.lt (by omega), slotsUpto_succ_true hP.w]
  exact ⟨g', push_edge he (by decide) hA rfl rfl rfl (b := 105) (n := 70) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hm hpc hW hw hok hcv (by decide) rfl (fun _ ↦ fresh2_none (by decide))
    (fun q hq ↦ by cases hq) (bnds := []) rfl (fun _ h ↦ by cases h)
    fun hsk hpr hu ↦
      ⟨by rw [hgr]; exact hsk.congr e64,
        prior_two ((hpr 0 (by decide)).congr' (show g' 103 = g 103 from e3)
          (show g' 104 = g 104 from e4) (show g' 67 = g 67 from e7))
          (tblDone1_push hP hl hu e5 e6 h70), 0, [],
        grpDone_start1 h0 rfl
          (show g' 72 = slotsBuf g' 1 by rw [show g' 72 = g 105 from rfl]; exact e5.symm),
        by rw [hsM]; simp,
        h71.trans (by rw [Nat.sub_zero, hsM, List.length_append, List.length_singleton])⟩⟩

/-- Where a push of table `1` leads (`Exit1`, or the next slot in phase `b`). -/
abbrev PushExit1 (c : Call) (k : Nat) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  Exit1 c k st' ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c507 (P507 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1

/-- **From a push of table `1`'s slot** (`c584`). -/
theorem c584_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c584 (P584 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (PushExit1 c k g) st := by
  have hP := hA.p
  have hv : (c584.envAt k g st.data).vars = g := rfl
  have hd0 : TblDone c 0 g st.data := hP.prior 0 (by decide)
  have hlast : ∀ {b : Bool}, (SBool.cmp .ult .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 55) (.lit 6))).eval (c584.envAt k g st.data) = b →
      b = decide (sOf g + 1 < nSlots c 1) :=
    fun h ↦ by rw [← h]; exact ultLast_eval (t := 1) hP.sk (by decide) hP.lt hv
  refine At2.walk hp hA w584s ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (.inr (push1_507 he hA hm hpc (of_decide_eq_true (hlast hc.1).symm)))
  · obtain ⟨g', h⟩ := push1_616 he hA hm hpc (last_of_not hP (hlast hc.2.1) rfl)
      (of_decide_eq_false (cnt0_eval hd0 hv (not_eval_true hc.1)).symm)
    exact .done _ (.inl (.inr ⟨g', .inl h⟩))
  · exact (push1_no702 hP rfl hc.1).elim
  · obtain ⟨g', h⟩ := push1_684 he hA hm hpc (last_of_not hP (hlast hc.2.2.1) rfl)
      (List.eq_nil_of_length_eq_zero
        (of_decide_eq_true (cnt0_eval hd0 hv (not_eval_false hc.2.1)).symm))
    exact .done _ (.inl (.inr ⟨g', .inr (.inl h)⟩))

/-- **From `c564`**, after `realloc`: its failure's stop, or the push into the new block (`c584`). -/
theorem c564_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c564 (P564 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c584 (P584 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g) st := by
  obtain ⟨wm0, r1⟩ := w564_ok
  refine At2.walk hp hA w564s ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (regrow_push (B := c584) he (t := 1) (by decide) hA rfl
        rfl rfl (b := 105) (n := 70) (cp := 106) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by decide) (by decide) (by decide) (by decide)
        (fun _ e ↦ ⟨preBl1_congr (e 103 (by decide)) (e 104 (by decide)), fun j hj ↦ by
          obtain rfl : j = 0 := by omega
          exact ⟨e 103 (by decide), e 104 (by decide), e 67 (by decide)⟩⟩)
        rfl rfl rfl rfl rfl hm hpc wm0 e564_584 e564_584_cov (zero69 (not_eval_true hc.1)))),
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r1 (by decide) hpc).mono fun _ h ↦ .inl h,
      trivial⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
