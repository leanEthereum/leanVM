module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanSteps0
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanRealloc
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanHeadG
import ProverAsm.Heavy

/-!
# `Witness::prove`'s scan of table `0`: phase `b`'s steps (x86-64)

Phase `b` of table `0` (`c347`, `c361`, `c398`) over the walks of `ScanWalks0`, with the generic
steps of `ScanPhaseB`, `ScanPushB` and `ScanRealloc`:

- `c347_step`: the slot's bounds check, then the inner loop at offset `0`;
- `c398_step`: after `realloc`, a stop or the push (`c414`);
- `c361_457`, `c361_616`: out of table `0` after its last slot, not weighted;
- `c361_step`: the inner loop's thirteen leaves.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (slotsUpto slotW)

public section

variable [Host] {k : Nat} {c : Call}

/-- **From `c347`**, phase `b`'s slot `s`: the bounds check's panic, or the inner loop at offset
`0`. -/
theorem c347_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c347 (P347 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c361 (P361 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g ∧ tOf g' = 0) st := by
  obtain ⟨r0, r1, wm2⟩ := w347_ok
  refine At2.walk hp hA w347s ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r1 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inr (inner0B (B := c361) he (t := 0) (by decide) hA rfl rfl
        rfl rfl rfl hm hpc wm2 e347_361 e347_361_cov)), trivial⟩

/-- **From `c398`**, after `realloc`: its failure's stop, or the push into the new block (`c414`). -/
theorem c398_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c398 (P398 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c414 (P414 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g) st := by
  obtain ⟨wm0, r1⟩ := w398_ok
  refine At2.walk hp hA w398s ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (regrow_push (B := c414) he (t := 0) (by decide) hA rfl
        rfl rfl (b := 103) (n := 67) (cp := 104) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by decide) (by decide) (by decide) (by decide)
        (fun _ _ ↦ ⟨rfl, fun j hj ↦ absurd hj (by omega)⟩) rfl rfl rfl rfl rfl hm hpc wm0
        e398_414 e398_414_cov (zero69 (not_eval_true hc.1)))),
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r1 (by decide) hpc).mono fun _ h ↦ .inl h,
      trivial⟩

/-- **Table `0` without its last slot weighted, into table `1`'s first slot** (`c361` to `c457`). -/
theorem c361_457 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c361 (P361 c) g st (rtRel (RelC c)))
    (hm : Match (c361.envAt k g st.data) w361s.S5 st'.data) (hpc : st'.pc = Host.addrOf (k + c457.i))
    (hl : sOf g + 1 = nSlots c 0) (hw : slotW (wM c 0) (sOf g) = false) (hne : nSlots c 1 ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, wm5, -, -, -, -⟩ := w361_ok
  obtain ⟨-, -, rdx5, -, -, -⟩ := w361_regs
  let env := c361.envAt k g st.data
  have hb0 := region0 hA (A := c361) rfl
  have hs := hm.sameOutside_within hA.wf wm5
  have hk1 := hm.kept_ro hA.wf
  have hPB : PB c 0 g st'.data := hP.toPB.walk he (by decide) hb0 hk1 hs hm.df
  set g' := gOf (σ457c w361s.S5) env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG g' g := tblG_of (by decide)
  have h65 : g' 65 = g 54 := by
    show (slotSub (regOf w361s.S5 .rdx)).eval env = _
    rw [regOf, rdx5, Option.getD_some, slotSub_add40]
    rfl
  have hsO : sOf g' = 0 := rfl
  have hbase : g' 65 = wBuf g' 1 + BitVec.ofNat 64 (1536 * sOf g') := by
    rw [hsO, h65, show wBuf g' 1 = g' 54 from rfl, e64 54 (by decide)]
    simp
  have hlt : sOf g' < nSlots c 1 := by omega
  have hd0 : TblDone c 0 g st'.data := TblDone.of_last hPB.vb hP.lt hl hw
  have hsk : ScanK c (preBl g' 1) g' st'.data := by
    rw [preBl_congr eT]
    exact (hPB.sk : ScanK c (tblBl g 0) g st'.data).congr e64
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA rfl rfl)
  have hfr : Fresh2 c.m0 st'.data (Out c) c457 g' 8 :=
    fresh_slot he (hA.kept.trans hk1) (regions_pre_of hA rfl rfl rfl e64) rfl (by decide)
      (by decide) (by decide) h76 (by decide) (.inr ⟨rfl, by decide, by decide⟩) hbase hlt hsk
  exact ⟨g', edge_stepX (B := c457) he hA hm hpc (writesWithin_of_edgeOkF e361_457) e361_457
    e361_457_cov (by decide) rfl (fun r hr ↦ hfr r (by omega))
    (reAlias_at (show c457.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) rfl (fun q hq ↦ by cases hq)
    fun _ _ _ ↦ ⟨hsk, prior_one (hd0.congr eT), hlt, hbase, by rw [hsO]; rfl⟩⟩

/-- **Table `0` without its last slot weighted, table `1` empty: table `0`'s groups** (`c361` to
`c616`). -/
theorem c361_616 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c361 (P361 c) g st (rtRel (RelC c)))
    (hm : Match (c361.envAt k g st.data) w361s.S6 st'.data) (hpc : st'.pc = Host.addrOf (k + c616.i))
    (hl : sOf g + 1 = nSlots c 0) (hw : slotW (wM c 0) (sOf g) = false)
    (h1 : slotsM c 1 = []) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, wm6, -, -, -⟩ := w361_ok
  obtain ⟨-, -, -, r13_6, r14_6, -⟩ := w361_regs
  let env := c361.envAt k g st.data
  have hb0 := region0 hA (A := c361) rfl
  have hs := hm.sameOutside_within hA.wf wm6
  have hk1 := hm.kept_ro hA.wf
  have hPB : PB c 0 g st'.data := hP.toPB.walk he (by decide) hb0 hk1 hs hm.df
  have hσ : σ616b w361s.S6 = [(70, .lit 0), (71, .var 67), (72, .var 103), (100, .lit 0),
      (101, .lit 8), (102, .lit 0), (105, .lit 8), (106, .lit 0)] := by
    simp [σ616b, regOf, r13_6, r14_6]
  have hok := e361_616
  have hcv := e361_616_cov
  rw [hσ] at hok hcv
  set g' := gOf [(70, .lit 0), (71, .var 67), (72, .var 103), (100, .lit 0), (101, .lit 8),
    (102, .lit 0), (105, .lit 8), (106, .lit 0)] env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have e7 : g' 67 = g 67 := gOf_off (by decide)
  have h71 : g' 71 = g 67 := rfl
  have h72 : g' 72 = g 103 := rfl
  have hsM : slotsM c 0 = slotsUpto (wM c 0) (sOf g) := by
    rw [← slotsUpto_last hP.lt (by omega), slotsUpto_succ_false hw]
  have hd0 : TblDone c 0 g' st'.data :=
    (TblDone.of_last hPB.vb hP.lt hl hw).congr' (show g' 103 = g 103 from e3)
      (show g' 104 = g 104 from e4) (show g' 67 = g 67 from e7)
  have hgr : grpsBl g' = tblBl g 0 := by
    show tblBl g' 0 ++ capBl (g' 105) (g' 106) 8 ++ capBl (g' 101) (g' 100) 24 = _
    rw [tblBl0_congr e3 e4, show g' 106 = 0 from rfl, show g' 100 = 0 from rfl, capBl_zero,
      capBl_zero]
    simp
  have hX : P616 c g' st'.data :=
    ⟨by rw [hgr]; exact (hPB.sk : ScanK c (tblBl g 0) g st'.data).congr e64,
      prior_two hd0 (tblDone_empty h1 rfl), 0, [],
      grpDone_start rfl (show g' 72 = slotsBuf g' 0 by rw [h72]; exact e3.symm),
      by rw [hsM]; exact hPB.vb.pos,
      by rw [h71, Nat.sub_zero, hsM]; exact hPB.vb.cnt⟩
  exact ⟨g', edge_stepX (B := c616) he hA hm hpc (writesWithin_of_edgeOkF hok) hok hcv
    (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
    (fun q hq ↦ by cases hq) fun _ _ _ ↦ hX⟩

/-- Where phase `b`'s inner loop of table `0` leads. -/
abbrev Next361 (c : Call) (k : Nat) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  Exit0 c k st' ∨
    (∃ g', At2 k c.m0 2008 (Out c) NoH c347 (P347 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1) ∨
    (∃ g', At2 k c.m0 2008 (Out c) NoH c361 (P361 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g ∧
      tOf g' = tOf g + 1) ∨
    (∃ g', At2 k c.m0 2008 (Out c) NoH c337 (P337 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g) ∨
    (∃ g', At2 k c.m0 2008 (Out c) NoH c398 (P398 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g)

omit [Host] in
theorem σnext_361 : σnext w361s.S4 .rcx = σslot := by
  obtain ⟨r12, rcx, -⟩ := w361_regs
  simp only [σnext, regOf, r12, rcx, Option.getD_some]
  rfl

omit [Host] in
theorem σj_361 : σj w361s.S8 .rdx = σinner := by
  obtain ⟨-, -, -, -, -, rdx⟩ := w361_regs
  simp only [σj, regOf, rdx, Option.getD_some]
  rfl

/-- **From `c361`**, phase `b`'s inner loop of table `0`. -/
theorem c361_step (hp : Placed WitnessProve.code k) (he : Entry c) (hre : ReallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c361 (P361 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Next361 c k g) st := by
  have hP := hA.p
  obtain ⟨wm0, rsp1, rsp3, rdi3, rcx3, rsi3, -, wm3, wm4, -, -, wm8, wm9, -⟩ := w361_ok
  have hv : (c361.envAt k g st.data).vars = g := rfl
  set L := (slotsUpto (wM c 0) (sOf g)).length
  have hcap4 := hP.vb.cap4
  have hcpv : (Sym.var 104).eval (c361.envAt k g st.data) = BitVec.ofNat 64 (slotsCap g 0).toNat := by
    show g 104 = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hcnt : (Sym.var 67).eval (c361.envAt k g st.data) = BitVec.ofNat 64 L := hP.vb.cnt
  have hcapLt := hP.vb.capLt
  have hcap64 := (slotsCap g 0).isLt
  -- the capacity nonzero, the count nonzero
  have hc401 : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 104) (.var 104))
      (.lit 0)).eval (c361.envAt k g st.data) = b → b = false := fun h ↦ by
    rw [← h, zero_cond hcpv hcap64]
    simp
    omega
  have hc702 : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 67) (.var 67))
      (.lit 0)).eval (c361.envAt k g st.data) = b → b = false := fun h ↦ by
    have := hP.vb.pos
    have := hP.vb.le
    rw [← h, zero_cond hcnt (by omega)]
    simp
    omega
  have hlast : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 62) (.lit 6))).eval (c361.envAt k g st.data) = b →
      b = decide (sOf g + 1 = nSlots c 0) := fun h ↦ by
    rw [← h]; exact last_eval (t := 0) hP.sk (by decide) hP.lt hv
  have hemp : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 55) (.lit 6))
      (.lit 0)).eval (c361.envAt k g st.data) = b → b = decide (nSlots c 1 = 0) := fun h ↦ by
    rw [← h]; exact empty_eval (t := 1) hP.sk (by decide) hv
  -- `realloc`'s leaves
  have hgrow : ∀ {st1 : MachineState} {o : Nat}, o < 2 →
      Match (c361.envAt k g st.data) w361s.S3 st1.data →
      Stop.Ok (c361.envAt k g st.data) k st1 (.callAt (.load 8 0 8) c398.i) →
      (SBool.and (.not (.cmp .ult .W64 (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var 104)
        (.var 104)) (.lit 0)) (.lit 1) (.bin .add .W64 (.var 104) (.var 104)))
        (.lit 1152921504606846975))) (.not (.cmp .eq .W64 (Sym.ite (.cmp .eq .W64
        (.bin .and .W64 (.var 104) (.var 104)) (.lit 0)) (.lit 1)
        (.bin .add .W64 (.var 104) (.var 104))) (.lit 1152921504606846975)))).eval
        (c361.envAt k g st.data) = false →
      (SBool.not (.cmp .eq .W64 (.var 67) (.var 104))).eval (c361.envAt k g st.data) = false →
      (wTest o).eval (c361.envAt k g st.data) = false →
      Eventually (step1 Host.exe) (Next361 c k g) st1 := fun ho hm hpc hb hf hw ↦
    (realloc_stepB (B := c398) he hre (t := 0) (by decide) hA rfl rfl rfl (b := 103) (n := 67)
      (cp := 104) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl rfl hm hpc wm3 rsp3 rdi3 rsi3
      rcx3 e361_398 e361_398_cov (var_eq_of_cond (not_eval_false hf))
      (cap_bound hcpv hcap4 (by omega) hb) (PBi.weighted he (by decide) hA rfl ho hw)).mono
      fun _ ⟨g', h, hs⟩ ↦ .inr (.inr (.inr (.inr ⟨g', h, hs⟩)))
  -- the pushes' leaves
  have hpush : ∀ {st' : MachineState} {S : SState} {o : Nat}, o < 2 →
      Match (c361.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + c337.i) →
      writesWithin S limMu = true → edgeOkF 18 σpush0 c361 c337 9 S lim0 = true →
      (c361.dirty ++ lim0).all (covered σpush0 [] c361 c337) = true →
      (SBool.not (.cmp .eq .W64 (.var 67) (.var 104))).eval (c361.envAt k g st.data) = true →
      (wTest o).eval (c361.envAt k g st.data) = false →
      Eventually (step1 Host.exe) (Next361 c k g) st' := fun ho hm hpc hW hok hcv hr hw ↦
    .done _ (.inr (.inr (.inr (.inl (push_entryB (B := c337) he (t := 0) (by decide) hA rfl rfl rfl
      (b := 103) (n := 67) (cp := 104) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide)
      (by decide) rfl rfl rfl rfl rfl hm hpc hW hok hcv (not_eval_true hr) ho hw)))))
  refine At2.walk hp hA w361s ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the pair's first weight nonzero, room: the push
    exact hpush (o := 0) (by decide) hm hpc wm0 e361_337a e361_337a_cov hc.1 (not_eval_true hc.2.1)
  · exact (stop_leaf hp hA rfl hm rsp1 (by decide) hpc).mono fun _ h ↦ .inl (.inl h)
  · exact absurd (hc401 hc.1) (by decide)
  · exact hgrow (o := 0) (by decide) hm hpc hc.2.1 hc.2.2.1 (not_eval_true hc.2.2.2.1)
  · -- the next slot
    obtain ⟨g', hB, hs⟩ := slot_nextB (B := c347) he (t := 0) (by decide) hA rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (.inl ⟨rfl, by decide⟩) hm hpc wm4
      (by rw [← σnext_361]; exact e361_347) (by rw [← σnext_361]; exact e361_347_cov) hc.1
      (not_eval_false hc.2.2.2.1) hc.2.2.1 hc.2.1
    exact .done _ (.inr (.inl ⟨g', hB, hs⟩))
  · -- table `0` done: table `1`'s first slot
    have hl : sOf g + 1 = nSlots c 0 := of_decide_eq_true (hlast (not_eval_false hc.2.1)).symm
    have hne : nSlots c 1 ≠ 0 := of_decide_eq_false (hemp (not_eval_true hc.1)).symm
    have hw := PBi.zero he (by decide) hA rfl (not_eval_false hc.2.2.2.2.1) hc.2.2.2.1 hc.2.2.1
    obtain ⟨g', h⟩ := c361_457 he hA hm hpc hl hw hne
    exact .done _ (.inl (.inr ⟨g', .inl h⟩))
  · -- table `0` done, table `1` empty: table `0`'s groups
    have hl : sOf g + 1 = nSlots c 0 := of_decide_eq_true (hlast (not_eval_false hc.2.2.1)).symm
    have h1 : nSlots c 1 = 0 := of_decide_eq_true (hemp (not_eval_false hc.2.1)).symm
    have hw := PBi.zero he (by decide) hA rfl (not_eval_false hc.2.2.2.2.2.1) hc.2.2.2.2.1
      hc.2.2.2.1
    obtain ⟨g', h⟩ := c361_616 he hA hm hpc hl hw (slotsM_nil0 h1)
    exact .done _ (.inl (.inr ⟨g', .inr (.inl h)⟩))
  · exact absurd (hc702 (not_eval_false hc.1)) (by decide)
  · -- the inner loop's next step
    obtain ⟨g', hB, h1, h2⟩ := inner_nextB (A := c361) he (t := 0) (by decide) hA rfl rfl rfl hm hpc
      wm8 (by rw [← σj_361]; exact e361_361) (by rw [← σj_361]; exact e361_361_cov)
      (not_eval_false hc.2.2.1) hc.2.1 hc.1
    exact .done _ (.inr (.inr (.inl ⟨g', hB, h1, h2⟩)))
  · -- the pair's second weight nonzero, room: the push
    exact hpush (o := 1) (by decide) hm hpc wm9 e361_337b e361_337b_cov hc.1 hc.2.1
  · exact (stop_leaf hp hA rfl hm rsp1 (by decide) hpc).mono fun _ h ↦ .inl (.inl h)
  · exact absurd (hc401 hc.1) (by decide)
  · exact hgrow (o := 1) (by decide) hm hpc hc.2.1 hc.2.2.1 hc.2.2.2.1

end

#guard_axioms c361_step
end ProverX64V3Clmul.KeccakGkr.Prove
