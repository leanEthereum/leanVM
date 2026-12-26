module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanPushB
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanWalks0

/-!
# `Witness::prove`'s scan of table `0` (`committed_weights`): the steps (x86-64)

From `slot_weights`' return (`c267`) through table `0`'s scan: each cut's step over the walks of
`ScanWalks0`, with `ScanKit`'s lemmas.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Host] {k : Nat} {c : Call}

/-- Where table `0`'s scan leaves: a stop, table `1`'s first slot, table `0`'s groups, or the
groups built. -/
abbrev Exit0 (c : Call) (k : Nat) (st : MachineState) : Prop :=
  AtStop st ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st (rtRel (RelC c)) ∨
    At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st (rtRel (RelC c)) ∨ At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st (rtRel (RelC c))

/-- **From `c289`**, phase `a`'s slot `s`: the bound's panic, or the inner loop at offset `0`. -/
theorem c289_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c289 (P289 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g' st' (rtRel (RelC c)) ∧ g' 64 = g 64 ∧ g' 66 = 0) st := by
  have hP := hA.p
  obtain ⟨r0, wm1⟩ := w289_ok
  refine At2.walk hp hA w289s ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c289.envAt k g st.data
  have hb0 := region0 hA (A := c289) rfl
  have hs := hm.sameOutside_within hA.wf wm1
  have e64 : ∀ i < 64, gOf [(66, .lit 0)] env i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG (gOf [(66, .lit 0)] env) g := tblG_of (by decide)
  refine .done _ (.inr ⟨gOf [(66, .lit 0)] env, edge_stepX (B := c298) (σ := [(66, .lit 0)]) he hA
    hm hpc (writesWithin_of_edgeOkF e289_298) e289_298 e289_298_cov (by decide) rfl
    (fresh2_none (by decide)) (fun q hq ↦ ?_) rfl (fun q hq ↦ ?_) fun hk _ hdf ↦ ?_,
    gOf_off (by decide), rfl⟩)
  · simp only [c298, scanCut, List.mem_singleton] at hq
    subst hq
    refine reAlias_ok ?_
    refine Env.base_eq (n := 8) ?_
    show (c298.regions _)[8]? = _
    rw [Cut.regions_get]
    show some (gOf [(66, .lit 0)] env 76, 8) = _
    rw [gOf_off (by decide), show env.vars 76 = g 76 from rfl, g76_eq hA rfl rfl]
  · simp only [List.mem_singleton] at hq
    subst hq
    show (gOf [(66, .lit 0)] env 66).toNat < 1489
    show (BitVec.ofNat 64 0).toNat < 1489
    decide
  · exact ⟨(hP.walk he (by decide) hb0 hk hs hdf).congr e64 eT (gOf_off (by decide))
      (gOf_off (by decide)), 0, by decide, rfl, fun z hz ↦ absurd hz (by omega)⟩

omit [Host] in
/-- The edge from phase `a`'s inner loop to the next slot. -/
theorem σnext_298 : σnext w298s.S1 .rdx = σslot := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, r12, rdx1, -, -⟩ := w298_ok
  simp only [σnext, regOf, r12, rdx1, Option.getD_some]
  rfl

omit [Host] in
theorem σj_298 : σj w298s.S4 .rsi = σinner := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, rsi4, -⟩ := w298_ok
  simp only [σj, regOf, rsi4, Option.getD_some]
  rfl

/-- **Table `0` without a weighted slot, into table `1`'s first slot** (`c298` to `c457`). -/
theorem c298_457 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g st (rtRel (RelC c)))
    (hm : Match (c298.envAt k g st.data) w298s.S2 st'.data) (hpc : st'.pc = Host.addrOf (k + c457.i))
    (h0 : slotsM c 0 = []) (hne : nSlots c 1 ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, -, -, -, -, wm2, -, -, -, -, -, -, -, -, -, rdx2⟩ := w298_ok
  let env := c298.envAt k g st.data
  have hb0 := region0 hA (A := c298) rfl
  have hs := hm.sameOutside_within hA.wf wm2
  have hk1 := hm.kept_ro hA.wf
  let σ := σ457b w298s.S2 (.lit 0) (.lit 8) (.lit 0)
  set g' := gOf σ env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have h64 : g' 64 = 0 := rfl
  have h65 : g' 65 = g 54 := by
    show (slotSub (regOf w298s.S2 .rdx)).eval env = _
    rw [regOf, rdx2, Option.getD_some, slotSub_add40]
    rfl
  have h67 : g' 67 = 0 := rfl
  have h104 : g' 104 = 0 := rfl
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA rfl rfl)
  have hsk0 : ScanK c [] g st'.data :=
    hP.sk.write he hk1 hs (fun _ ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs)
      (hm.df.trans hP.sk.k.df)
  have hpre : preBl g' 1 = [] := by show capBl (g' 103) (g' 104) 8 = []; rw [h104, capBl_zero]
  have hsk : ScanK c (preBl g' 1) g' st'.data := by rw [hpre]; exact hsk0.congr e64
  have hsO : sOf g' = 0 := by rw [sOf, h64]; rfl
  have hbase : g' 65 = wBuf g' 1 + BitVec.ofNat 64 (1536 * sOf g') := by
    rw [hsO, h65, show wBuf g' 1 = g' 54 from rfl, e64 54 (by decide)]
    simp
  have hlt : sOf g' < nSlots c 1 := by omega
  have hfr : Fresh2 c.m0 st'.data (Out c) c457 g' 8 :=
    fresh_slot he (hA.kept.trans hk1) (regions_pre_of hA rfl rfl rfl e64) rfl (by decide)
      (by decide) (by decide) h76 (by decide) (.inr ⟨rfl, by decide, by decide⟩) hbase hlt hsk
  exact ⟨g', edge_stepX (B := c457) (σ := σ) he hA hm hpc (writesWithin_of_edgeOkF e298_457)
    e298_457 e298_457_cov (by decide) rfl (fun r hr ↦ hfr r (by omega))
    (reAlias_at (show c457.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) rfl (fun q hq ↦ by cases hq)
    fun _ _ _ ↦ ⟨hsk, prior_one (tblDone_empty h0 h67), hlt, hbase, by rw [hsO]; rfl⟩⟩

/-- **Both tables without a weighted slot, to the groups built** (`c298` to `c702`). -/
theorem c298_702 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g st (rtRel (RelC c)))
    (hm : Match (c298.envAt k g st.data) w298s.S3 st'.data) (hpc : st'.pc = Host.addrOf (k + c702.i))
    (h0 : slotsM c 0 = []) (h1 : slotsM c 1 = []) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, -, -, -, -, -, wm3, -, -, -, -, -, -, -, -, -⟩ := w298_ok
  let env := c298.envAt k g st.data
  have hb0 := region0 hA (A := c298) rfl
  have hs := hm.sameOutside_within hA.wf wm3
  have hk1 := hm.kept_ro hA.wf
  set g' := gOf σ702a env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have hsk : ScanK c [] g' st'.data :=
    (hP.sk.write he hk1 hs (fun _ ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs)
      (hm.df.trans hP.sk.k.df)).congr e64
  exact ⟨g', edge_stepX (B := c702) (σ := σ702a) he hA hm hpc (writesWithin_of_edgeOkF e298_702)
    e298_702 e298_702_cov (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
    (fun q hq ↦ by cases hq) fun _ _ _ ↦ P702.of_empty hsk h0 h1 rfl rfl rfl rfl he.bws⟩

/-- **From `c298`**, phase `a`'s inner loop of table `0`: the first weighted slot's `malloc`, the
next step, the next slot, or out of the table (no weighted slot): table `1`'s first slot or the
groups built. -/
theorem c298_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ Exit0 c k st' ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c317 (P317 c) g' st' (rtRel (RelC c))) ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c289 (P289 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1) ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g ∧
        tOf g' = tOf g + 1)) st := by
  have hP := hA.p
  obtain ⟨r0, rdi0, wl0, wm0, -, -, -, wm4, r5, rdi5, wl5, wm5, -, -, -, -⟩ := w298_ok
  have hv : (c298.envAt k g st.data).vars = g := rfl
  have hlast : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 62) (.lit 6))).eval (c298.envAt k g st.data) = b →
      b = decide (sOf g + 1 = nSlots c 0) := fun h ↦ by
    rw [← h]; exact last_eval (t := 0) hP.sk (by decide) hP.lt hv
  have hemp : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 55) (.lit 6))
      (.lit 0)).eval (c298.envAt k g st.data) = b → b = decide (nSlots c 1 = 0) := fun h ↦ by
    rw [← h]; exact empty_eval (t := 1) hP.sk (by decide) hv
  refine At2.walk hp hA w298s ⟨rfl, trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the pair's first weight nonzero: `malloc(32)`
    exact (first_malloc (B := c317) he hmal (by decide) hA rfl rfl rfl rfl rfl rfl hm hpc wl0 wm0 r0 rdi0
      e298_317a e298_317a_cov (PAi.weighted he (by decide) hA rfl (o := 0) (by decide)
        (not_eval_true hc.1))).mono fun _ h ↦ .inr (.inl h)
  · -- the next slot
    obtain ⟨g', hB, hs⟩ := slot_next (B := c289) he (t := 0) (by decide) hA rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (.inl ⟨rfl, by decide⟩) hm hpc w298_ok.2.2.2.2.1
      (by rw [← σnext_298]; exact e298_289) (by rw [← σnext_298]; exact e298_289_cov) hc.1
      (not_eval_false hc.2.2.2.1) hc.2.2.1 hc.2.1
    exact .done _ (.inr (.inr (.inl ⟨g', hB, hs⟩)))
  · -- table `0` done, empty; table `1`'s first slot
    have hl : sOf g + 1 = nSlots c 0 := of_decide_eq_true (hlast (not_eval_false hc.2.1)).symm
    have he1 : nSlots c 1 ≠ 0 := of_decide_eq_false (hemp (not_eval_true hc.1)).symm
    have hw := PAi.zero he (by decide) hA rfl (not_eval_false hc.2.2.2.2.1) hc.2.2.2.1 hc.2.2.1
    obtain ⟨g', h⟩ := c298_457 he hA hm hpc (slotsM_nil hP.none hw hl) he1
    exact .done _ (.inl (.inr ⟨g', .inl h⟩))
  · -- both tables empty: the groups built
    have hl : sOf g + 1 = nSlots c 0 := of_decide_eq_true (hlast (not_eval_false hc.2.1)).symm
    have he1 : nSlots c 1 = 0 := of_decide_eq_true (hemp (not_eval_false hc.1)).symm
    have hw := PAi.zero he (by decide) hA rfl (not_eval_false hc.2.2.2.2.1) hc.2.2.2.1 hc.2.2.1
    obtain ⟨g', h⟩ := c298_702 he hA hm hpc (slotsM_nil hP.none hw hl) (slotsM_nil0 he1)
    exact .done _ (.inl (.inr ⟨g', .inr (.inr h)⟩))
  · -- the next step of the inner loop
    obtain ⟨g', hB, h1, h2⟩ := inner_next he (t := 0) (by decide) hA rfl rfl rfl hm hpc wm4
      (by rw [← σj_298]; exact e298_298) (by rw [← σj_298]; exact e298_298_cov)
      (not_eval_false hc.2.2.1) hc.2.1 hc.1
    exact .done _ (.inr (.inr (.inr ⟨g', hB, h1, h2⟩)))
  · -- the pair's second weight nonzero: `malloc(32)`
    exact (first_malloc (B := c317) he hmal (by decide) hA rfl rfl rfl rfl rfl rfl hm hpc wl5 wm5 r5 rdi5
      e298_317b e298_317b_cov (PAi.weighted he (by decide) hA rfl (o := 1) (by decide)
        hc.1)).mono fun _ h ↦ .inr (.inl h)

/-- **From `c317`**: a null block stops (`handle_error`); otherwise the block (`c319`). -/
theorem c317_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c317 (P317 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c319 (P319 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g) st := by
  obtain ⟨r0, wm1⟩ := w317_ok
  refine At2.walk hp hA w317s ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (first_block (B := c319) he (t := 0) (by decide) hA rfl
        rfl rfl rfl rfl rfl rfl rfl hm hpc wm1 e317_319 e317_319_cov hc.1)), trivial⟩

/-- The facts after the first slot's push (`c319`'s, `c491`'s leaves): `ScanK` with the block, the
tables before kept, the slot at the block's start. -/
theorem push_first (he : Entry c) {A : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PAb c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (69, 32)]) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hW : writesWithin S (limMu ++ [(9, 0, 32)]) = true)
    (hw : ∀ t < 8, findWrite 9 (0 + t) S.mem = some (.var 64, t)) :
    ScanK c (preBl g t ++ [(g 69, 32)]) g st'.data ∧ Prior c t g st'.data ∧
      UsizesAt st'.data.dmem (g 69) [sOf g] := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs := hm.sameOutside_within hA.wf hW
  have hk1 := hm.kept_ro hA.wf
  have h9 : env.regions[9]? = some (g 69, 32) := regions9 hArs
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hP.sk.run
  have hnw : (g 69).toNat + 32 ≤ 2 ^ 64 :=
    hr.blockNw (ex_scanBl (g 69, 32) (List.mem_append_right _ (List.mem_singleton_self _)))
  have hin9 : ∀ p, InLim env [(9, 0, 32)] p → InRange (g 69) 32 p := fun p h ↦
    inLim_region h9 le_rfl hnw h
  have hW' : ∀ p, InLim env (limMu ++ [(9, 0, 32)]) p →
      InLim env limMu p ∨ ∃ x ∈ preBl g t ++ [(g 69, 32)], InRange x.1 x.2 p := fun p hp ↦ by
    rcases inLim_append.mp hp with h | h
    · exact .inl h
    · exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hin9 p h⟩
  have hpre : AgreeBl (preBl g t) st.data.dmem st'.data.dmem :=
    hP.sk.agree_pre he hs fun p hp ↦ by
      rcases inLim_append.mp hp with h | h
      · exact .inl (limMu_stack he hb0 h)
      · exact .inr (hin9 p h)
  refine ⟨hP.sk.walkEx he hk1 hb0 hs hW' (hm.df.trans hP.sk.k.df),
    hP.prior.keep fun _ hj ↦ hpre.of_sub (prior_mem ht hj), usizesAt_one ?_ (by omega)⟩
  have := leaf_usize hm h9 (off := 0) (by decide) hw
  simp only [show (BitVec.ofNat 64 0 : BitVec 64) = 0 from rfl, add_zero] at this
  exact this

omit [Host] in
/-- The first push's block, `[(69, 32)]`, as table `0`'s `Vec` of capacity `4` at `69`. -/
theorem tblBl_four {g g' : Nat → BitVec 64} (h103 : g' 103 = g 69)
    (h104 : g' 104 = BitVec.ofNat 64 4) : tblBl g' 0 = [(g 69, 32)] := by
  show capBl (g' 103) (g' 104) 8 = _
  rw [h103, h104, capBl_of_ne (by decide)]
  rfl

/-- **Table `0` scanned with one weighted slot**, its `Vec` the first push's block. -/
theorem tblDone_one {g g' : Nat → BitVec 64} {d : MachineData} {s : Nat}
    (h0 : slotsM c 0 = [s]) (hu : UsizesAt d.dmem (g 69) [s]) (h67 : g' 67 = 1)
    (h103 : g' 103 = g 69) (h104 : g' 104 = BitVec.ofNat 64 4) : TblDone c 0 g' d :=
  ⟨by rw [h0]; show UsizesAt _ (g' 103) _; rw [h103]; exact hu,
    by rw [h0]; show 1 ≤ (g' 104).toNat; rw [h104]; decide,
    by rw [h0]; exact h67⟩

/-- **A table with one weighted slot**, the last. -/
theorem slotsM_one {t s : Nat} (hnone : ProverAsm.Model.KeccakGkr.slotsUpto (wM c t) s = [])
    (hw : ProverAsm.Model.KeccakGkr.slotW (wM c t) s = true) (hl : s + 1 = nSlots c t) :
    slotsM c t = [s] := by
  rw [slotsM_eq, ← hl, slotsUpto_first hnone hw]

/-- The first push's block's bytes: outer memory or unmapped at the entry. -/
theorem c319_out {A : Cut2} {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A (PAb c t) g st (rtRel (RelC c))) :
    ∀ i < 32, Out c (g 69 + BitVec.ofNat 64 i) ∨ Unm c.m0 (g 69 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hA.p.sk.run
  exact fun i hi ↦ hr.block_out (ex_scanBl _ (List.mem_append_right _ (List.mem_singleton_self _)))
    (inRange_of_lt _ hi)

/-- **Table `0` done with one slot, table `1` empty**: table `0`'s groups (`c319` to `c616`). -/
theorem c319_616 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c319 (P319 c) g st (rtRel (RelC c)))
    (hm : Match (c319.envAt k g st.data) w319s.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + c616.i))
    (hl : sOf g + 1 = nSlots c 0) (h1 : slotsM c 1 = []) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨w0, -, -, f0, -⟩ := w319_ok
  let env := c319.envAt k g st.data
  have h9 : env.regions[9]? = some (g 69, 32) := regions9 rfl
  have hb9 : env.base 9 = g 69 := Env.base_eq h9
  obtain ⟨hsk1, -, hu⟩ := push_first he (t := 0) (by decide) hA rfl hm w0 f0
  have h0 := slotsM_one hP.none hP.w hl
  set g' := gOf σ616a env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have h103 : g' 103 = g 69 := ptr9_eval hb9
  have h72 : g' 72 = g 69 := ptr9_eval hb9
  have h104 : g' 104 = BitVec.ofNat 64 4 := rfl
  have h106 : g' 106 = 0 := rfl
  have h100 : g' 100 = 0 := rfl
  have hgr : grpsBl g' = [(g 69, 32)] := by
    rw [grpsBl, tblBl_four h103 h104, tblBl, grpBl, show slotsCap g' 1 = g' 106 from rfl, h106,
      h100, capBl_zero, capBl_zero]
    rfl
  have hX : P616 c g' st'.data :=
    ⟨by rw [hgr]; exact hsk1.congr e64,
      prior_two (tblDone_one h0 hu rfl h103 h104) (tblDone_empty h1 rfl),
      0, [], grpDone_start rfl (by rw [h72]; exact h103.symm), by rw [h0]; exact Nat.one_pos,
      by rw [h0]; rfl⟩
  exact ⟨g', edge_stepD (B := c616) he hA (r := 9) (n := 32) h9 rfl hm hpc e319_616 e319_616_cov
    (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (bnds := []) rfl
    (fun _ h ↦ by cases h) (c319_out hA) hX⟩

/-- **Table `0` done with one slot**: table `1`'s first slot (`c319` to `c457`). -/
theorem c319_457 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c319 (P319 c) g st (rtRel (RelC c)))
    (hm : Match (c319.envAt k g st.data) w319s.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + c457.i))
    (hl : sOf g + 1 = nSlots c 0) (hne : nSlots c 1 ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, w1, -, -, f1, -, rdx1, -⟩ := w319_ok
  let env := c319.envAt k g st.data
  have h9 : env.regions[9]? = some (g 69, 32) := regions9 rfl
  have hb9 : env.base 9 = g 69 := Env.base_eq h9
  obtain ⟨hsk1, -, hu⟩ := push_first he (t := 0) (by decide) hA rfl hm w1 f1
  have h0 := slotsM_one hP.none hP.w hl
  set g' := gOf (σ457b w319s.S1 (.lit 1) (.ptr 9 0) (.lit 4)) env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have h103 : g' 103 = g 69 := ptr9_eval hb9
  have h104 : g' 104 = BitVec.ofNat 64 4 := rfl
  have h64 : g' 64 = 0 := rfl
  have hsO : sOf g' = 0 := by rw [sOf, h64]; rfl
  have h65 : g' 65 = g 54 := by
    show (slotSub (regOf w319s.S1 .rdx)).eval env = _
    rw [regOf, rdx1, Option.getD_some, slotSub_add40]
    rfl
  have hbase : g' 65 = wBuf g' 1 + BitVec.ofNat 64 (1536 * sOf g') := by
    rw [hsO, h65, show wBuf g' 1 = g' 54 from rfl, e64 54 (by decide)]
    simp
  have hlt : sOf g' < nSlots c 1 := by omega
  have hpre : preBl g' 1 = [(g 69, 32)] := tblBl_four h103 h104
  have hsk : ScanK c (preBl g' 1) g' st'.data := by rw [hpre]; exact hsk1.congr e64
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA rfl rfl)
  have hfr : Fresh2 c.m0 st'.data (Out c) c457 g' 8 :=
    fresh_slot he (hA.kept.trans (hm.kept_ro hA.wf)) (regions_pre_of hA rfl rfl rfl e64) rfl
      (by decide) (by decide) (by decide) h76 (by decide) (.inr ⟨rfl, by decide, by decide⟩) hbase
      hlt hsk
  exact ⟨g', edge_stepD (B := c457) he hA (r := 9) (n := 32) h9 rfl hm hpc e319_457 e319_457_cov
    (by decide) rfl (fun r hr ↦ hfr r (by omega))
    (reAlias_at (show c457.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) (bnds := []) rfl (fun _ h ↦ by cases h) (c319_out hA)
    ⟨hsk, prior_one (tblDone_one h0 hu rfl h103 h104), hlt, hbase, by rw [hsO]; rfl⟩⟩

/-- **Table `0`'s next slot, phase `b`** (`c319` to `c347`): the `Vec` the first push's block. -/
theorem c319_347 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c319 (P319 c) g st (rtRel (RelC c)))
    (hm : Match (c319.envAt k g st.data) w319s.S2 st'.data) (hpc : st'.pc = Host.addrOf (k + c347.i))
    (hlt : sOf g + 1 < nSlots c 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c347 (P347 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1 := by
  have hP := hA.p
  obtain ⟨-, -, w2, -, -, f2, -, r12_2, rcx2⟩ := w319_ok
  let env := c319.envAt k g st.data
  have h9 : env.regions[9]? = some (g 69, 32) := regions9 rfl
  have hb9 : env.base 9 = g 69 := Env.base_eq h9
  have hv64 : env.vars 64 = BitVec.ofNat 64 (sOf g) := (toNat_ofNat_eq (g 64)).symm
  obtain ⟨hsk1, -, hu⟩ := push_first he (t := 0) (by decide) hA rfl hm w2 f2
  set g' := gOf (σslot0 w319s.S2 ++ ([(67, .lit 1), (103, .ptr 9 0), (104, .lit 4)] :
    List (Nat × Sym))) env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have h103 : g' 103 = g 69 := ptr9_eval hb9
  have h104 : g' 104 = BitVec.ofNat 64 4 := rfl
  have h64 : g' 64 = BitVec.ofNat 64 (sOf g + 1) := by
    show (regOf w319s.S2 .r12).eval env = _
    rw [regOf, r12_2, Option.getD_some]
    exact succ_eval hv64
  have hn : nSlots c 0 < 2 ^ 64 := by
    have := (hP.sk.len (t := 0) (by decide)).2; unfold nSlots; omega
  have hsO : sOf g' = sOf g + 1 := by rw [sOf, h64, toNat_ofNat_lt (by omega)]
  have h65 : g' 65 = wBuf g' 0 + BitVec.ofNat 64 (1536 * sOf g') := by
    show (slotSub (regOf w319s.S2 .rcx)).eval env = _
    rw [regOf, rcx2, Option.getD_some, slotRcx_eval hv64, hsO, show wBuf g' 0 = g' 61 from rfl,
      e64 61 (by decide)]
    rfl
  have hsk : ScanK c (preBl g' 0 ++ tblBl g' 0) g' st'.data := by
    rw [show preBl g' 0 = [] from rfl, tblBl_four h103 h104]
    exact hsk1.congr e64
  have hup : ProverAsm.Model.KeccakGkr.slotsUpto (wM c 0) (sOf g') = [sOf g] := by
    rw [hsO, slotsUpto_first hP.none hP.w]
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA rfl rfl)
  have hfr : Fresh2 c.m0 st'.data (Out c) c347 g' 8 :=
    fresh_slot he (hA.kept.trans (hm.kept_ro hA.wf)) (regions_pre_of hA rfl rfl rfl e64) rfl
      (by decide) (by decide) (by decide) h76 (by decide) (.inl ⟨rfl, by decide⟩) h65
      (by rw [hsO]; exact hlt) hsk
  have hvb : VecB c 0 g' st'.data :=
    ⟨by rw [hup]; show UsizesAt _ (g' 103) _; rw [h103]; exact hu, by rw [hup]; rfl,
      by rw [hup]; exact Nat.one_pos, by rw [hup]; show 1 ≤ (g' 104).toNat; rw [h104]; decide,
      by show 4 ≤ (g' 104).toNat; rw [h104]; decide,
      by show (g' 104).toNat < _; rw [h104]; decide⟩
  exact ⟨g', edge_stepD (B := c347) he hA (r := 9) (n := 32) h9 rfl hm hpc e319_347 e319_347_cov
    (by decide) rfl (fun r hr ↦ hfr r (by omega))
    (reAlias_at (show c347.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) (bnds := []) rfl (fun _ h ↦ by cases h) (c319_out hA)
    ⟨hsk, prior_zero, by rw [hsO]; exact hlt, h65, hvb⟩, hsO⟩

/-- **From the first weighted slot's block** (`c319`): its push, then table `0`'s next slot in
phase `b` (`c347`), table `1`'s first slot (`c457`), or table `0`'s groups (`c616`, table `1`
empty). -/
theorem c319_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c319 (P319 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ Exit0 c k st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c347 (P347 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1) st := by
  have hP := hA.p
  have hv : (c319.envAt k g st.data).vars = g := rfl
  have hlast : ∀ {b : Bool}, (SBool.cmp .ult .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 62) (.lit 6))).eval (c319.envAt k g st.data) = b →
      b = decide (sOf g + 1 < nSlots c 0) :=
    fun h ↦ by rw [← h]; exact ultLast_eval (t := 0) hP.sk (by decide) hP.lt hv
  have hemp : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 55) (.lit 6))
      (.lit 0)).eval (c319.envAt k g st.data) = b → b = decide (nSlots c 1 = 0) :=
    fun h ↦ by rw [← h]; exact empty_eval (t := 1) hP.sk (by decide) hv
  have hl : ∀ {b}, (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 62) (.lit 6)))).eval (c319.envAt k g st.data) = b → b = true →
      sOf g + 1 = nSlots c 0 := fun h hb ↦ by
    subst hb
    have := hlast (not_eval_true h)
    have := hP.lt
    simp only [Bool.false_eq, decide_eq_false_iff_not] at *
    omega
  refine At2.walk hp hA w319s ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨g', h⟩ := c319_616 he hA hm hpc (hl hc.2.1 rfl)
      (slotsM_nil0 (of_decide_eq_true (hemp hc.1).symm))
    exact .done _ (.inl (.inr ⟨g', .inr (.inl h)⟩))
  · obtain ⟨g', h⟩ := c319_457 he hA hm hpc (hl hc.2.1 rfl) (of_decide_eq_false (hemp hc.1).symm)
    exact .done _ (.inl (.inr ⟨g', .inl h⟩))
  · exact .done _ (.inr (c319_347 he hA hm hpc
      (of_decide_eq_true (hlast (not_eval_false hc.1)).symm)))

/-! ## Table `0`'s pushes (`c337`, `c414`) -/

omit [Host] in
/-- Table `0`'s `Vec` at ghosts that keep its buffer and capacity. -/
theorem tblBl0_congr {g g' : Nat → BitVec 64} (e3 : g' 103 = g 103) (e4 : g' 104 = g 104) :
    tblBl g' 0 = tblBl g 0 := by
  show capBl (g' 103) (g' 104) 8 = capBl (g 103) (g 104) 8
  rw [e3, e4]

/-- **Table `0` scanned after a push at its last slot.** -/
theorem tblDone0_push {g g' : Nat → BitVec 64} {d0 d : MachineData}
    (hP : PPush c 0 g d0) (hl : sOf g + 1 = nSlots c 0)
    (hu : UsizesAt d.dmem (g 103) (ProverAsm.Model.KeccakGkr.slotsUpto (wM c 0) (sOf g + 1)))
    (e3 : g' 103 = g 103) (e4 : g' 104 = g 104)
    (e7 : g' 67 = BitVec.ofNat 64 ((ProverAsm.Model.KeccakGkr.slotsUpto (wM c 0) (sOf g)).length + 1)) :
    TblDone c 0 g' d := by
  have hs : ProverAsm.Model.KeccakGkr.slotsUpto (wM c 0) (sOf g + 1) = slotsM c 0 :=
    slotsUpto_last hP.lt (by omega)
  have hlen : (slotsM c 0).length = (ProverAsm.Model.KeccakGkr.slotsUpto (wM c 0) (sOf g)).length + 1 := by
    rw [← hs, slotsUpto_succ_true hP.w, List.length_append, List.length_singleton]
  have hroom := hP.room
  exact ⟨by show UsizesAt _ (g' 103) _; rw [e3, ← hs]; exact hu,
    by show _ ≤ (g' 104).toNat; rw [e4, hlen]; exact hroom, by show g' 67 = _; rw [e7, hlen]⟩

/-- `67 + 1`, the count after a push. -/
theorem cnt1_eval {g : Nat → BitVec 64} {d : MachineData} (hP : PPush c 0 g d) {env : Env}
    (hv : env.vars = g) :
    (Sym.bin .add .W64 (.var 67) (.lit 1)).eval env =
      BitVec.ofNat 64 ((ProverAsm.Model.KeccakGkr.slotsUpto (wM c 0) (sOf g)).length + 1) :=
  succ_eval (by rw [hv]; exact hP.vb.cnt)

/-- **A push's count never wraps**: the test `(67 + 1) & (67 + 1) = 0` fails. -/
theorem push0_no702 {g : Nat → BitVec 64} {d : MachineData} (hP : PPush c 0 g d) {env : Env}
    (hv : env.vars = g)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.var 67) (.lit 1))
      (.bin .add .W64 (.var 67) (.lit 1))) (.lit 0)).eval env = true) : False := by
  have := hP.vb.capLt
  have := hP.room
  rw [zero_cond (cnt1_eval hP hv) (by omega)] at hc
  simp at hc

/-- **Table `0`'s push to its next slot** (`c337`, `c414` to `c347`). -/
theorem push0_347 (he : Entry c) {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH (push0 i) (PPush c 0) g st (rtRel (RelC c))) {S : SState}
    (hm : Match ((push0 i).envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + c347.i))
    (hW : writesWithin S (limMu ++ [(9, 0, 8)]) = true)
    (hw : ∀ i < 8, findWrite 9 (0 + i) S.mem = some (.var 64, i))
    (hr12 : S.reg .r12 = some (.bin .add .W64 (.var 64) (.lit 1)))
    (hrcx : S.reg .rcx = some (slotRcxB 61 64))
    (hr13 : S.reg .r13 = some (.bin .add .W64 (.var 67) (.lit 1)))
    (hok : edgeOkF 18 (σslot0 S ++ [(67, regOf S .r13)]) (push0 i) c347 9 S
      (lim0 ++ [(9, 0, 8)]) = true)
    (hcv : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all
      (covered (σslot0 S ++ [(67, regOf S .r13)]) [] (push0 i) c347) = true)
    (hlt : sOf g + 1 < nSlots c 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c347 (P347 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1 := by
  have hP := hA.p
  let env := (push0 i).envAt k g st.data
  have hv64 : env.vars 64 = BitVec.ofNat 64 (sOf g) := (toNat_ofNat_eq (g 64)).symm
  have hσ : σslot0 S ++ [(67, regOf S .r13)] = [(64, .bin .add .W64 (.var 64) (.lit 1)),
      (65, slotSub (slotRcxB 61 64)), (67, .bin .add .W64 (.var 67) (.lit 1))] := by
    simp [σslot0, regOf, hr12, hrcx, hr13]
  rw [hσ] at hok hcv
  set g' := gOf [(64, .bin .add .W64 (.var 64) (.lit 1)), (65, slotSub (slotRcxB 61 64)),
    (67, .bin .add .W64 (.var 67) (.lit 1))] env with hg'
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have hn64 : nSlots c 0 < 2 ^ 64 := by
    have := (hP.sk.len (t := 0) (by decide)).2; unfold nSlots; omega
  have hsO : sOf g' = sOf g + 1 := by
    rw [sOf, show g' 64 = _ from succ_eval hv64, toNat_ofNat_lt (by omega)]
  have h65 : g' 65 = wBuf g' 0 + BitVec.ofNat 64 (1536 * sOf g') := by
    show (slotSub (slotRcxB 61 64)).eval env = _
    rw [slotRcxB_eval hv64, hsO, show wBuf g' 0 = g' 61 from rfl, e64 61 (by decide)]
    rfl
  have h67 : g' 67 = _ := cnt1_eval hP (env := env) rfl
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA rfl rfl)
  have htb := tblBl0_congr e3 e4
  have hup : ProverAsm.Model.KeccakGkr.slotsUpto (wM c 0) (sOf g') =
      ProverAsm.Model.KeccakGkr.slotsUpto (wM c 0) (sOf g) ++ [sOf g] := by
    rw [hsO, slotsUpto_succ_true hP.w]
  have hroom := hP.room
  refine ⟨g', push_edge he (by decide) hA rfl rfl rfl (b := 103) (n := 67) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hm hpc hW hw hok hcv (by decide) rfl
    (fun hsk r hr ↦ fresh_slot he (hA.kept.trans (hm.kept_ro hA.wf))
      (regions_pre_of hA rfl rfl rfl e64) rfl (by decide) (by decide) (by decide) h76 (by decide)
      (.inl ⟨rfl, by decide⟩) h65 (by rw [hsO]; exact hlt) (hsk.congr e64) r (by omega))
    (reAlias_at (show c347.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) (bnds := []) rfl (fun _ h ↦ by cases h)
    fun hsk _ hu ↦ ⟨by rw [show preBl g' 0 = [] from rfl, htb]; exact hsk.congr e64, prior_zero,
      by rw [hsO]; exact hlt, h65,
      ⟨by rw [hup, ← slotsUpto_succ_true hP.w]; show UsizesAt _ (g' 103) _; rw [e3]; exact hu,
        by rw [hup, List.length_append, List.length_singleton]; exact h67,
        by rw [hup]; simp,
        by rw [hup, List.length_append, List.length_singleton]; show _ ≤ (g' 104).toNat; rw [e4]
           exact hroom,
        by show 4 ≤ (g' 104).toNat; rw [e4]; exact hP.vb.cap4,
        by show (g' 104).toNat < _; rw [e4]; exact hP.vb.capLt⟩⟩, hsO⟩

/-- **Table `0`'s push at its last slot, to table `1`'s first slot** (`c337`, `c414` to `c457`). -/
theorem push0_457 (he : Entry c) {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH (push0 i) (PPush c 0) g st (rtRel (RelC c))) {S : SState}
    (hm : Match ((push0 i).envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + c457.i))
    (hW : writesWithin S (limMu ++ [(9, 0, 8)]) = true)
    (hw : ∀ i < 8, findWrite 9 (0 + i) S.mem = some (.var 64, i))
    (hrdx : S.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 40)))
    (hr13 : S.reg .r13 = some (.bin .add .W64 (.var 67) (.lit 1)))
    (hok : edgeOkF 18 (σ457c S ++ [(67, regOf S .r13)]) (push0 i) c457 9 S
      (lim0 ++ [(9, 0, 8)]) = true)
    (hcv : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all
      (covered (σ457c S ++ [(67, regOf S .r13)]) [] (push0 i) c457) = true)
    (hl : sOf g + 1 = nSlots c 0) (hne : nSlots c 1 ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  let env := (push0 i).envAt k g st.data
  have hσ : σ457c S ++ [(67, regOf S .r13)] = [(64, .lit 0),
      (65, slotSub (.bin .add .W64 (.var 54) (.lit 40))), (67, .bin .add .W64 (.var 67) (.lit 1))] := by
    simp [σ457c, regOf, hrdx, hr13]
  rw [hσ] at hok hcv
  set g' := gOf [(64, .lit 0), (65, slotSub (.bin .add .W64 (.var 54) (.lit 40))),
    (67, .bin .add .W64 (.var 67) (.lit 1))] env with hg'
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have hsO : sOf g' = 0 := rfl
  have h65 : g' 65 = g 54 := by
    show (slotSub (.bin .add .W64 (.var 54) (.lit 40))).eval env = _
    rw [slotSub_add40]
    rfl
  have hbase : g' 65 = wBuf g' 1 + BitVec.ofNat 64 (1536 * sOf g') := by
    rw [hsO, h65, show wBuf g' 1 = g' 54 from rfl, e64 54 (by decide)]
    simp
  have hlt : sOf g' < nSlots c 1 := by omega
  have h67 : g' 67 = _ := cnt1_eval hP (env := env) rfl
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA rfl rfl)
  have hpre : preBl g' 1 = [] ++ tblBl g 0 := tblBl0_congr e3 e4
  exact ⟨g', push_edge he (by decide) hA rfl rfl rfl (b := 103) (n := 67) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hm hpc hW hw hok hcv (by decide) rfl
    (fun hsk r hr ↦ fresh_slot he (hA.kept.trans (hm.kept_ro hA.wf))
      (regions_pre_of hA rfl rfl rfl e64) rfl (by decide) (by decide) (by decide) h76 (by decide)
      (.inr ⟨rfl, by decide, by decide⟩) hbase hlt (hsk.congr e64) r (by omega))
    (reAlias_at (show c457.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) (bnds := []) rfl (fun _ h ↦ by cases h)
    fun hsk _ hu ↦ ⟨by rw [hpre]; exact hsk.congr e64,
      prior_one (tblDone0_push hP hl hu e3 e4 h67), hlt, hbase, by rw [hsO]; rfl⟩⟩

/-- **Table `0`'s push at its last slot, table `1` empty: table `0`'s groups** (`c337`, `c414` to
`c616`). -/
theorem push0_616 (he : Entry c) {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH (push0 i) (PPush c 0) g st (rtRel (RelC c))) {S : SState}
    (hm : Match ((push0 i).envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + c616.i))
    (hW : writesWithin S (limMu ++ [(9, 0, 8)]) = true)
    (hw : ∀ i < 8, findWrite 9 (0 + i) S.mem = some (.var 64, i))
    (hr13 : S.reg .r13 = some (.bin .add .W64 (.var 67) (.lit 1)))
    (hr14 : S.reg .r14 = some (.var 103))
    (hok : edgeOkF 18 (σ616b S ++ [(67, regOf S .r13)]) (push0 i) c616 8 S
      (lim0 ++ [(9, 0, 8)]) = true)
    (hcv : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all
      (covered (σ616b S ++ [(67, regOf S .r13)]) [] (push0 i) c616) = true)
    (hl : sOf g + 1 = nSlots c 0) (h1 : slotsM c 1 = []) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  let env := (push0 i).envAt k g st.data
  have hσ : σ616b S ++ [(67, regOf S .r13)] = [(70, .lit 0), (71, .bin .add .W64 (.var 67) (.lit 1)),
      (72, .var 103), (100, .lit 0), (101, .lit 8), (102, .lit 0), (105, .lit 8), (106, .lit 0),
      (67, .bin .add .W64 (.var 67) (.lit 1))] := by
    simp [σ616b, regOf, hr13, hr14]
  rw [hσ] at hok hcv
  set g' := gOf [(70, .lit 0), (71, .bin .add .W64 (.var 67) (.lit 1)),
      (72, .var 103), (100, .lit 0), (101, .lit 8), (102, .lit 0), (105, .lit 8), (106, .lit 0),
      (67, .bin .add .W64 (.var 67) (.lit 1))] env with hg'
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have h67 : g' 67 = _ := cnt1_eval hP (env := env) rfl
  have h71 : g' 71 = _ := cnt1_eval hP (env := env) rfl
  have h72 : g' 72 = g 103 := rfl
  have hgr : grpsBl g' = [] ++ tblBl g 0 := by
    show tblBl g' 0 ++ capBl (g' 105) (g' 106) 8 ++ capBl (g' 101) (g' 100) 24 = _
    rw [tblBl0_congr e3 e4, show g' 106 = 0 from rfl, show g' 100 = 0 from rfl, capBl_zero,
      capBl_zero]
    simp
  exact ⟨g', push_edge he (by decide) hA rfl rfl rfl (b := 103) (n := 67) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hm hpc hW hw hok hcv (by decide) rfl (fun _ ↦ fresh2_none (by decide))
    (fun q hq ↦ by cases hq) (bnds := []) rfl (fun _ h ↦ by cases h)
    fun hsk _ hu ↦ by
      have hd0 := tblDone0_push hP hl hu e3 e4 h67
      have hlen := hd0.cnt
      refine ⟨by rw [hgr]; exact hsk.congr e64, prior_two hd0 (tblDone_empty h1 rfl), 0, [],
        grpDone_start rfl (show g' 72 = slotsBuf g' 0 by rw [h72]; exact e3.symm), ?_, ?_⟩
      · have : 0 < (slotsM c 0).length := by
          rw [← slotsUpto_last hP.lt (by omega), slotsUpto_succ_true hP.w]; simp
        exact this
      · show g' 71 = _
        rw [h71, Nat.sub_zero, ← slotsUpto_last hP.lt (by omega), slotsUpto_succ_true hP.w,
          List.length_append, List.length_singleton]⟩

/-- Where a push of table `0` leads (`Exit0`, or the next slot in phase `b`). -/
abbrev PushExit0 (c : Call) (k : Nat) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  Exit0 c k st' ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c347 (P347 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1

/-- The tests of a push's leaves: the next slot, table `1` empty. -/
theorem push0_tests {i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH (push0 i) (PPush c 0) g st (rtRel (RelC c))) :
    (∀ {b : Bool}, (SBool.cmp .ult .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 62) (.lit 6))).eval ((push0 i).envAt k g st.data) = b →
      b = decide (sOf g + 1 < nSlots c 0)) ∧
    (∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 55) (.lit 6))
      (.lit 0)).eval ((push0 i).envAt k g st.data) = b → b = decide (nSlots c 1 = 0)) :=
  ⟨fun h ↦ by rw [← h]; exact ultLast_eval (t := 0) hA.p.sk (by decide) hA.p.lt rfl,
    fun h ↦ by rw [← h]; exact empty_eval (t := 1) hA.p.sk (by decide) rfl⟩

theorem last_of_not {t : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : PPush c t g d)
    {b : Bool} (h : b = decide (sOf g + 1 < nSlots c t)) (hb : b = false) :
    sOf g + 1 = nSlots c t := by
  subst hb
  have := hP.lt
  simp only [Bool.false_eq, decide_eq_false_iff_not] at h
  omega

/-- **From a push of table `0`'s slot without growth** (`c337`). -/
theorem c337_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c337 (P337 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (PushExit0 c k g) st := by
  have hP := hA.p
  obtain ⟨w0, w2, w3⟩ := w337_ok
  obtain ⟨f0, f2, f3⟩ := w337_push
  obtain ⟨r13_0, r14_0, rdx2, r13_2, r12_3, rcx3, r13_3⟩ := w337_regs
  obtain ⟨hlast, hemp⟩ := push0_tests hA
  refine At2.walk hp hA w337s ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨g', h⟩ := push0_616 he hA hm hpc w0 f0 r13_0 r14_0 e337_616 e337_616_cov
      (last_of_not hP (hlast (not_eval_true hc.2.2.1)) rfl)
      (slotsM_nil0 (of_decide_eq_true (hemp hc.2.1).symm))
    exact .done _ (.inl (.inr ⟨g', .inr (.inl h)⟩))
  · exact (push0_no702 hP rfl (not_eval_false hc.1)).elim
  · obtain ⟨g', h⟩ := push0_457 he hA hm hpc w2 f2 rdx2 r13_2 e337_457 e337_457_cov
      (last_of_not hP (hlast (not_eval_true hc.2.1)) rfl) (of_decide_eq_false (hemp hc.1).symm)
    exact .done _ (.inl (.inr ⟨g', .inl h⟩))
  · exact .done _ (.inr (push0_347 he hA hm hpc w3 f3 r12_3 rcx3 r13_3 e337_347 e337_347_cov
      (of_decide_eq_true (hlast (not_eval_false hc.1)).symm)))

/-- **From a push of table `0`'s slot after growth** (`c414`). -/
theorem c414_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c414 (P414 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (PushExit0 c k g) st := by
  have hP := hA.p
  obtain ⟨w0, w1, w3⟩ := w414_ok
  obtain ⟨f0, f1, f3⟩ := w414_push
  obtain ⟨r12_0, rcx0, r13_0, r13_1, r14_1, rdx3, r13_3⟩ := w414_regs
  obtain ⟨hlast, hemp⟩ := push0_tests hA
  refine At2.walk hp hA w414s ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (.inr (push0_347 he hA hm hpc w0 f0 r12_0 rcx0 r13_0 e414_347 e414_347_cov
      (of_decide_eq_true (hlast hc.1).symm)))
  · obtain ⟨g', h⟩ := push0_616 he hA hm hpc w1 f1 r13_1 r14_1 e414_616 e414_616_cov
      (last_of_not hP (hlast hc.2.2.1) rfl)
      (slotsM_nil0 (of_decide_eq_true (hemp hc.2.1).symm))
    exact .done _ (.inl (.inr ⟨g', .inr (.inl h)⟩))
  · exact (push0_no702 hP rfl (not_eval_false hc.1)).elim
  · obtain ⟨g', h⟩ := push0_457 he hA hm hpc w3 f3 rdx3 r13_3 e414_457 e414_457_cov
      (last_of_not hP (hlast hc.2.1) rfl) (of_decide_eq_false (hemp hc.1).symm)
    exact .done _ (.inl (.inr ⟨g', .inl h⟩))

end

end ProverX64V3Clmul.KeccakGkr.Prove
