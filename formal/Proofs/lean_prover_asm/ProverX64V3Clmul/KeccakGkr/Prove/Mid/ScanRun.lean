module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanT1
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Compose
public import ProverAsm.Heavy

/-!
# `Witness::prove` from `slot_weights`' return to the groups built (`c267` → `c702`) (x86-64)

`scan_267_702 : Scan702Stmt ScanH`: from `c267` with `P267`, a stop or `c702` with `P702`.

- `P267.scanK`: `P267` gives the scans' facts with no block of their own yet (`ScanK c []`);
- `c267_step`: the walk from `c267`, to table `0`'s first slot (`c289`), to table `1`'s (`c457`,
  table `0` empty) or to the groups built (`c702`, both empty);
- the composition: table `0`'s scan (`T0`), table `1`'s (`T1`), the groups' loops (`G0`, `G1`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.RawVec (GrowOneSpecFor)

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d : MachineData}

/-- **The scans' facts at `267`**: `P267`'s run with its blocks reordered (`committed_weights`'
last), the output claim's value from the entry. -/
theorem P267.scanK (he : Entry c) (h : P267 c g d) : ScanK c [] g d := by
  have hp : (tailBl c g).Perm (scanBl c g []) :=
    .cons _ (.cons _ (.cons _ (List.perm_append_singleton _ _).symm))
  exact ⟨⟨h.df, h.g30, h.g31, h.g56, h.seg, h.segLen, h.segCap, h.segCap0, h.point, h.pointLen,
      h.clone, h.weightsLen, h.mu, h.eq, h.eqLen, he.output.2.2.2⟩,
    MidRun.perm1 ⟨h.run, h.blPos, h.disj⟩ hp, h.cw, h.cwLen, h.bw, h.bwLen⟩

end

public section

variable [Host] {k : Nat} {c : Call}

/-- `realloc`'s GOT slot's address, as an edge's ghost. -/
theorem gotRe_eval {env : Env} : gotRe.eval env = gotAddr "realloc" := by
  simp [gotRe, gotAddr, Sym.eval]

/-- **Table `0` without a slot, into table `1`'s first** (`c267` to `c457`). -/
theorem c267_457 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At267 k c g st) (hm : Match (c267.envAt k g st.data) w267s.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + c457.i)) (h0 : nSlots c 0 = 0) (hne : nSlots c 1 ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st' (rtRel (RelC c)) := by
  have hsk0 := hA.p.scanK he
  obtain ⟨wm0, -, -⟩ := w267_ok
  obtain ⟨rdx0, -⟩ := w267_regs
  let env := c267.envAt k g st.data
  have hb0 := region0 hA (A := c267) rfl
  have hs := hm.sameOutside_within hA.wf wm0
  have hk1 := hm.kept_ro hA.wf
  set g' := gOf (σ457a w267s.S0) env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have h64 : g' 64 = 0 := rfl
  have h65 : g' 65 = g 54 := by
    show (slotSub (regOf w267s.S0 .rdx)).eval env = _
    rw [regOf, rdx0, Option.getD_some, slotSub_add40]
    rfl
  have h67 : g' 67 = 0 := rfl
  have h104 : g' 104 = 0 := rfl
  have h76 : g' 76 = gotAddr "realloc" := gotRe_eval
  have hsk1 : ScanK c [] g' st'.data :=
    (hsk0.write he hk1 hs (fun _ ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs)
      (hm.df.trans hsk0.k.df)).congr e64
  have hpre : preBl g' 1 = [] := by
    show capBl (g' 103) (g' 104) 8 = []
    rw [h104, capBl_zero]
  have hsk : ScanK c (preBl g' 1) g' st'.data := by rw [hpre]; exact hsk1
  have hsO : sOf g' = 0 := by rw [sOf, h64]; rfl
  have hbase : g' 65 = wBuf g' 1 + BitVec.ofNat 64 (1536 * sOf g') := by
    rw [hsO, h65, show wBuf g' 1 = g' 54 from rfl, e64 54 (by decide)]
    simp
  have hlt : sOf g' < nSlots c 1 := by omega
  have hfr : Fresh2 c.m0 st'.data (Out c) c457 g' 8 :=
    fresh_slot he (hA.kept.trans hk1) (regions_pre_of hA (ex := []) (List.append_nil _).symm rfl
      rfl e64) rfl (by decide) (by decide) (by decide) h76 (by decide)
      (.inr ⟨rfl, by decide, by decide⟩) hbase hlt hsk
  exact ⟨g', edge_stepX (B := c457) he hA hm hpc (writesWithin_of_edgeOkF e267_457) e267_457
    e267_457_cov (by decide) rfl hfr
    (reAlias_at (show c457.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) rfl (fun q hq ↦ by cases hq)
    fun _ _ _ ↦ ⟨hsk, prior_one (tblDone_empty (slotsM_nil0 h0) h67), hlt, hbase,
      by rw [hsO]; rfl⟩⟩

/-- **Both tables without a slot, to the groups built** (`c267` to `c702`). -/
theorem c267_702 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At267 k c g st) (hm : Match (c267.envAt k g st.data) w267s.S1 st'.data)
    (hpc : st'.pc = Host.addrOf (k + c702.i)) (h0 : nSlots c 0 = 0) (h1 : nSlots c 1 = 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st' (rtRel (RelC c)) := by
  have hsk0 := hA.p.scanK he
  obtain ⟨-, wm1, -⟩ := w267_ok
  let env := c267.envAt k g st.data
  have hb0 := region0 hA (A := c267) rfl
  have hs := hm.sameOutside_within hA.wf wm1
  set g' := gOf σ702a env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have hsk : ScanK c [] g' st'.data :=
    (hsk0.write he (hm.kept_ro hA.wf) hs (fun _ ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs)
      (hm.df.trans hsk0.k.df)).congr e64
  exact ⟨g', edge_stepX (B := c702) (σ := σ702a) he hA hm hpc (writesWithin_of_edgeOkF e267_702)
    e267_702 e267_702_cov (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
    (fun q hq ↦ by cases hq) fun _ _ _ ↦
      P702.of_empty hsk (slotsM_nil0 h0) (slotsM_nil0 h1) rfl rfl rfl rfl he.bws⟩

/-- **Into table `0`'s first slot** (`c267` to `c289`). -/
theorem c267_289 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At267 k c g st) (hm : Match (c267.envAt k g st.data) w267s.S2 st'.data)
    (hpc : st'.pc = Host.addrOf (k + c289.i)) (hne : nSlots c 0 ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c289 (P289 c) g' st' (rtRel (RelC c)) := by
  have hsk0 := hA.p.scanK he
  obtain ⟨-, -, wm2⟩ := w267_ok
  obtain ⟨-, rdx2⟩ := w267_regs
  let env := c267.envAt k g st.data
  have hb0 := region0 hA (A := c267) rfl
  have hs := hm.sameOutside_within hA.wf wm2
  have hk1 := hm.kept_ro hA.wf
  set g' := gOf (σ289a w267s.S2) env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have h64 : g' 64 = 0 := rfl
  have h65 : g' 65 = g 61 := by
    show (slotSub (regOf w267s.S2 .rdx)).eval env = _
    rw [regOf, rdx2, Option.getD_some, slotSub_add40]
    rfl
  have h76 : g' 76 = gotAddr "realloc" := gotRe_eval
  have hsk : ScanK c [] g' st'.data :=
    (hsk0.write he hk1 hs (fun _ ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs)
      (hm.df.trans hsk0.k.df)).congr e64
  have hsO : sOf g' = 0 := by rw [sOf, h64]; rfl
  have hbase : g' 65 = wBuf g' 0 + BitVec.ofNat 64 (1536 * sOf g') := by
    rw [hsO, h65, show wBuf g' 0 = g' 61 from rfl, e64 61 (by decide)]
    simp
  have hlt : sOf g' < nSlots c 0 := by omega
  have hfr : Fresh2 c.m0 st'.data (Out c) c289 g' 8 :=
    fresh_slot he (hA.kept.trans hk1) (regions_pre_of hA (ex := []) (List.append_nil _).symm rfl
      rfl e64) rfl (by decide) (by decide) (by decide) h76 (by decide) (.inl ⟨rfl, by decide⟩)
      hbase hlt hsk
  exact ⟨g', edge_stepX (B := c289) he hA hm hpc (writesWithin_of_edgeOkF e267_289) e267_289
    e267_289_cov (by decide) rfl hfr
    (reAlias_at (show c289.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) rfl (fun q hq ↦ by cases hq)
    fun _ _ _ ↦ ⟨hsk, prior_zero, hlt, hbase, by rw [hsO]; rfl⟩⟩

/-- **From `c267`**, `slot_weights`' return: table `0`'s first slot (`c289`), table `1`'s (`c457`,
table `0` empty) or the groups built (`c702`, both tables empty). -/
theorem c267_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At267 k c g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st' (rtRel (RelC c)) ∨
        At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st' (rtRel (RelC c)) ∨
        At2 k c.m0 2008 (Out c) NoH c289 (P289 c) g' st' (rtRel (RelC c))) st := by
  have hsk := hA.p.scanK he
  have hv : (c267.envAt k g st.data).vars = g := rfl
  have hemp : ∀ (t : Nat), t < 2 → ∀ (b : Bool), (SBool.cmp .eq .W64
      (.bin .shr .W64 (.var (lenV t)) (.lit 6)) (.lit 0)).eval (c267.envAt k g st.data) = b →
      b = decide (nSlots c t = 0) := fun _ ht _ h ↦ by rw [← h]; exact empty_eval hsk ht hv
  refine At2.walk hp hA w267s ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨g', h⟩ := c267_457 he hA hm hpc
      (of_decide_eq_true (hemp 0 (by decide) _ hc.2.1).symm)
      (of_decide_eq_false (hemp 1 (by decide) _ (not_eval_true hc.1)).symm)
    exact .done _ ⟨g', .inl h⟩
  · obtain ⟨g', h⟩ := c267_702 he hA hm hpc
      (of_decide_eq_true (hemp 0 (by decide) _ hc.2.1).symm)
      (of_decide_eq_true (hemp 1 (by decide) _ (not_eval_false hc.1)).symm)
    exact .done _ ⟨g', .inr (.inl h)⟩
  · obtain ⟨g', h⟩ := c267_289 he hA hm hpc
      (of_decide_eq_false (hemp 0 (by decide) _ hc.1).symm)
    exact .done _ ⟨g', .inr (.inr h)⟩

/-- The callees' contracts the scans and the groups take: `malloc` (a scan's first weighted
slot), `realloc` (a scan's growth, through its GOT slot) and `RawVec::grow_one` (the groups'). -/
abbrev ScanH (c : Call) : Prop :=
  MallocSpec c.rt c.S ∧ ReallocSpec c.rt c.S ∧
    GrowOneSpecFor ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 c.rt c.S

/-- **The slot scans and the groups** (`267 → 702`): from `slot_weights`' return with `P267`, a
stop or the groups built with `P702`. -/
theorem scan_267_702 : Scan702Stmt ScanH := by
  intro k c g st hp he hH hA
  obtain ⟨hmal, hre, hgo⟩ := hH
  -- table `1`'s scan, then the groups
  have hT1 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (ExitG c k) st := fun hB ↦
    (T1 hp he hmal hre hB).bind fun _ h ↦ by
      rcases h with h | ⟨g', h | h | h⟩
      · exact .done _ (.inl h)
      · exact G0 hp he hgo h
      · exact G1 hp he hgo h
      · exact .done _ (.inr ⟨g', h⟩)
  refine (c267_step hp he hA).bind fun _ ⟨g1, h⟩ ↦ ?_
  rcases h with h | h | h
  · exact hT1 h
  · exact .done _ (.inr ⟨g1, h⟩)
  · refine (T0 hp he hmal hre h).bind fun _ h ↦ ?_
    rcases h with h | ⟨g2, h | h | h⟩
    · exact .done _ (.inl h)
    · exact hT1 h
    · exact G0 hp he hgo h
    · exact .done _ (.inr ⟨g2, h⟩)

end

#guard_axioms P267.scanK
#guard_axioms c267_step
#guard_axioms T0
#guard_axioms T1
#guard_axioms G0
#guard_axioms G1
#guard_axioms scan_267_702

end ProverX64V3Clmul.KeccakGkr.Prove
