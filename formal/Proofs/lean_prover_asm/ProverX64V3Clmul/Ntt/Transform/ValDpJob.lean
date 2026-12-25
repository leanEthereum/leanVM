module

public import ProverX64V3Clmul.Ntt.Transform.ValDpCtx
public import ProverX64V3Clmul.Ntt.Transform.ValDpLin
public import ProverX64V3Clmul.Ntt.Deep.Budget

/-!
# The deep pass's job at `transform`'s deep site: its contract (slice (i))

- `Call.dp_jobSpec`: `Deep.DArgs.jobSpec` applied at `Call.dpArgs ev tb`, with the stack budgets at an instance
  (`Deep.deep_budget`, `Sd = deepSd S0 Ss`), `DeepInPlaceSpec`'s premises from `transform`'s precondition
  (`ValDpPre`, `Pre.dp_rows`, `Deep.Caller`) and the job's regions (`ValDpCtx`). It holds with a sink and
  without one.
- `JobSpecInLive.same_imp`: the contract for a weaker `Same`.
- `JobSpecInLive.nil_proj`: with an empty heap and every byte in `Fresh`, the contract gives `JobSpec`,
  `JobSpecIn` (with `Fresh` every byte) and `KeepsLiveJob` from the same claims.
- `Call.dp_jobSpec_noSink`: with no sink (the plan does not fuse rows), the job's `JobSpec`, `JobSpecIn` and
  `KeepsLiveJob` at the claims `Call.dpEffS`, `Same` `CellSame` and the empty heap (the race-free route's).

Named hypotheses of `Call.dp_jobSpec` beyond the callees, the allocator and `hw0` (each with its intended producer):
- `hslot`: with a sink, its `call` slot off the sink's bytes. OPEN. Producer: the held draft R1'(a) rev 3's clause
  (the hand-over's `hslot`).
- `hslotW`: with a sink, its `call` slot off the window. OPEN. Producer: the held draft R1'(a) rev 4, which puts the
  slot among `TransformPre`'s regions (apart from the window's words).
- `hJro`: with a sink, the table, `twiddle`'s tables and `SCRATCH`'s `tls_index` off the sink's bytes. OPEN.
  `SinkAdmissible` does not give it: its region list (`a.regions … ++ tableRegions transformTables ++ sc.regions T`)
  bounds only the claims' writes (`W c p → J p ∧ ¬ InRegions rs p`), and of `J` it states only `OffRt`. Producer:
  a statement change to `TransformPre` (`J` off those regions), or a proof that `J` holds none of them.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

section
variable [Host] {c : Call}

/-- **The deep job's contract at `transform`'s deep site** (`Deep.DArgs.jobSpec` at `Call.dpArgs ev tb`, for
`TransformPre`'s table buffers `ev`, `tb`): the claims on `deepSd S0 Ss` bytes of stack, the callees' budgets the
instance's (`Deep.deepSc`, `deepSr`, `deepSrg`), the sink's stack `Ss` the contract's call's (`Call.Of`). With a
sink and without one. Named: `hslot`, `hslotW`, `hJro` (see the module's docstring). -/
theorem Call.dp_jobSpec (h : Pre c) {rt : Runtime} {St Ss : Nat} {cl tbk : BitVec 64} {offk : Nat}
    (hc : c.Of rt St Ss cl tbk offk) {ev tb : BitVec 64} (htab : c.DpTab ev tb) {S0 Salloc k kr ka kf : Nat}
    (hk : Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code k)
    (htls : TlsGetAddrSpec rt (Deep.deepSc S0 Ss) (c.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr")
    (hset : MemsetSpec (Deep.deepSc S0 Ss)) (hpr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hdk : DfKept) (hcxa : CxaThreadAtexitSpec rt (Deep.deepSrg S0 Ss))
    (hpa : Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hres : Deep.Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Deep.deepSc S0 Ss)
    (hrl : Deep.RunLayersSpecD (Deep.deepSr S0 Ss)) (hw0 : c.a.w ≠ 0)
    (hslot : c.plan.fusesRows = true → ∀ p, InRange c.slotA 8 p → ¬ c.J p)
    (hslotW : c.plan.fusesRows = true → ∀ p, InRange c.slotA 8 p → ¬ c.dpWin p)
    (hJro : c.plan.fusesRows = true → ∀ p, InRegions (c.dpRo ev tb) p → ¬ c.J p) :
    JobSpecInLive rt (Deep.deepSd S0 Ss) c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell (c.dpArgs ev tb).Inv
      ((c.dpArgs ev tb).bytes c.J) (c.dpArgs ev tb).ready c.dpEff (SameAfterCell (c.sc.tbs 0) c.sc.off c.dpBase)
      c.dpH (c.dpArgs ev tb).fresh (LiveInHeap c.T c.dpH) := by
  obtain ⟨-, hR⟩ := htab
  have hb := Deep.deep_budget S0 Ss (Deep.deepSd S0 Ss) Salloc ProverAsm.Runtime.X64.ReservePcs.Rf 0
    (Deep.deepSkeep S0 Ss) (Nat.le_refl _) hres (Nat.add_le_add_right (Nat.zero_le S0) _)
  obtain ⟨-, -, hSc, hSr, hSrg, -, -, h9, -⟩ := hb
  obtain ⟨h5, h6, h7, h8⟩ := h.dp_rows
  -- the regions do not wrap
  have h12 : ∀ r ∈ (c.dpArgs ev tb).rs ++ [(c.dpArgs ev tb).win], NoWrap r.1 r.2 := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases c.dp_rs_cases hr with ⟨o, n, hon, hn, rfl⟩ | hr | ⟨-, rfl⟩
      · exact (c.dp_frame h hon hn).1
      · exact (c.dp_ro h hR hr).1
      · exact h.slot_nw
    · obtain rfl := List.mem_singleton.mp hr
      exact h.win_noWrap
  -- the regions are apart from the window
  have h13 : ∀ q, InRegions (c.dpArgs ev tb).rs q →
      ¬ InRange (c.dpArgs ev tb).win.1 (c.dpArgs ev tb).win.2 q := by
    rintro q ⟨r, hr, hin⟩ hw
    rcases c.dp_rs_cases hr with ⟨o, n, hon, hn, rfl⟩ | hr | ⟨hf, rfl⟩
    · exact ((c.dp_frame h hon hn).2 q hin).2 hw
    · exact (c.dp_ro h hR hr).2 q hin hw
    · exact hslotW hf q hin hw
  -- the window is apart from `run_layers`' tables
  have h14 : ApartTables (c.dpArgs ev tb).w (8 * ((c.dpArgs ev tb).held * (c.dpArgs ev tb).p.numNtts))
      runLayersTables := fun t ht ↦
    c.win_apart_ro hR (r := ((Kraken.label! t.1).toBitVec, t.2.length))
      (List.mem_append_left _ (List.mem_append_right _ (by
        unfold tableRegions
        exact List.mem_map.mpr ⟨t, Deep.runLayersTables_sub ht, rfl⟩)))
  -- the heap reads the sink's bytes and its blocks; with no sink it is empty
  have h15 : HeapReads (fun q ↦ (c.dpArgs ev tb).sink.isSome ∧ c.J q) (c.dpArgs ev tb).H := by
    intro d d' hag
    cases hf : c.plan.fusesRows
    · have eH : (c.dpArgs ev tb).H = fun _ ↦ [] := c.dpH_of_not hf
      rw [eH]
    · have eH : (c.dpArgs ev tb).H = c.H := c.dpH_of_fuses hf
      have hS : (c.dpArgs ev tb).sink.isSome = true := by
        show c.dpSink.isSome = true
        rw [c.dpSink_of_fuses hf]
        rfl
      rw [eH] at hag ⊢
      exact h.heapReads d d' fun p hp ↦ hag p (hp.imp (fun hj ↦ ⟨hS, hj⟩) id)
  have h15' : (c.dpArgs ev tb).sink = none → ∀ d, (c.dpArgs ev tb).H d = [] := by
    intro hn d
    cases hf : c.plan.fusesRows
    · have eH : (c.dpArgs ev tb).H = fun _ ↦ [] := c.dpH_of_not hf
      rw [eH]
    · exact absurd ((c.dpSink_of_fuses hf).symm.trans hn) (Option.some_ne_none _)
  -- with a sink, its context
  have h16 : ∀ s ∈ (c.dpArgs ev tb).sink,
      SinkCallCtx rt Ss s.1 s.2 c.J (c.dpArgs ev tb).H ((c.dpArgs ev tb).rs ++ [(c.dpArgs ev tb).win])
        (InRange (c.dpArgs ev tb).win.1 (c.dpArgs ev tb).win.2) ∧ s.2.SameWrite c.J (c.dpArgs ev tb).H := by
    intro s hs
    obtain ⟨hf, rfl⟩ := c.dpSink_mem hs
    have eH : (c.dpArgs ev tb).H = c.H := c.dpH_of_fuses hf
    have hap : ∀ p, InRegions ((c.dpArgs ev tb).rs ++ [(c.dpArgs ev tb).win]) p → ¬ c.J p := by
      rintro p ⟨r, hr, hin⟩
      rcases List.mem_append.mp hr with hr | hr
      · rcases c.dp_rs_cases hr with ⟨o, n, hon, hn, rfl⟩ | hr | ⟨-, rfl⟩
        · exact ((c.dp_frame h hon hn).2 p hin).1
        · exact hJro hf p ⟨r, hr, hin⟩
        · exact hslot hf p hin
      · obtain rfl := List.mem_singleton.mp hr
        exact h.win_off_J hin
    rw [eH]
    exact ⟨⟨hc.sink, hc.steps,
      SinkSeq.of_composes hc.composes.1 h.heapReads (fun _ hp ↦ h.win_off_J hp) hc.composes.2, hap⟩,
      hc.composes.1.sameWrite⟩
  -- the sink's environment is not null
  have hdata : ∀ s ∈ (c.dpArgs ev tb).sink, s.1.data ≠ 0 := fun s hs ↦ by
    obtain ⟨-, rfl⟩ := c.dpSink_mem hs
    exact Deep.sinkData_of_pre h.pre (c.a.sink, c.j) (Option.mem_def.mpr rfl)
  exact Deep.DArgs.jobSpec (x := c.dpArgs ev tb) (rt := rt) (S := Deep.deepSd S0 Ss) (Ss := Ss) (cell := c.cell)
    (tbs := c.sc.tbs) (off := c.sc.off) (Sc := Deep.deepSc S0 Ss) (Sr := Deep.deepSr S0 Ss)
    (Srg := Deep.deepSrg S0 Ss) hk hSc hSr hSrg htls hplt hset hpr hdk hcxa hpa hpf hpm hcpy hfree hres hrl hdata
    (Deep.tableAlign_of_pre h.pre) (Deep.logD_pos_of_pre h.pre) hw0 c.T c.J h.dp_numNtts_pos h.dp_deepStart_le
    (ProverAsm.Model.Ntt.Plan.logSub_le_logTask c.T c.plan)
    (ProverAsm.Model.Ntt.Plan.logTask_le c.T c.plan h.dp_deepStart_le) h5 h6 h7 h8 h9 h.dp_dtpoff h.dp_cxa h12 h13
    h14 h15 h15' h16

end

/-- **The trampoline's contract for a weaker `Same`**: each claim's `Same` implies the weaker one. -/
theorem JobSpecInLive.same_imp [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job}
    {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
    {eff : Claim → DataMem → DataMem} {Same Same' : DataMem → DataMem → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {Fresh : BitVec 64 → Prop} {Live : LiveBound}
    (h : JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same H Fresh Live)
    (hS : ∀ d e, Same d e → Same' d e) :
    JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same' H Fresh Live := by
  intro c hc σ lines m hpre
  refine (h c hc σ lines m hpre).mono fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, hs, hso⟩, hrest⟩, hpost⟩
  exact ⟨hpc, hsp, σ', lines', ⟨⟨d, hS _ _ hs, hso⟩, hrest⟩, hpost⟩

-- dedup: replaced by lane A's E3 `JobSpecInLive.jobSpec` (Transform/ValGen.lean, prover-fv/a-valho-gen) once merged.
/-- **The trampoline's contract with an empty heap** and every byte in `Fresh`: from the same claims, `JobSpec`,
`JobSpecIn` with `Fresh` every byte, and `KeepsLiveJob` (`LiveInHeap` at the empty heap is `NewLiveIn []`). -/
theorem JobSpecInLive.nil_proj [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job}
    {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {Fresh : BitVec 64 → Prop}
    (h : JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H))
    (hH : ∀ d, H d = []) (hF : ∀ p, Fresh p) :
    JobSpec rt S T tbs off job cell Inv J Ready eff Same H ∧
      JobSpecIn rt S T tbs off job cell Inv J Ready eff Same H (fun _ ↦ True) ∧
      KeepsLiveJob rt S T tbs off job cell Inv J Ready eff Same H := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc σ lines m hm
    refine (h c hc σ lines m ⟨hm, fun p _ ↦ hF p⟩).mono fun _ hpo ↦ hpo.imp_left ?_
    rintro ⟨hpc, hsp, σ', lines', hp, hr, hj, -, -⟩
    exact ⟨hpc, hsp, σ', lines', hp, hr, hj⟩
  · intro c hc σ lines m hm
    refine (h c hc σ lines m ⟨hm.1, fun p _ ↦ hF p⟩).mono fun _ hpo ↦ hpo.imp_left ?_
    rintro ⟨hpc, hsp, σ', lines', hp, hr, hj, ho, -⟩
    exact ⟨hpc, hsp, σ', lines', hp, hr, hj, ho⟩
  · intro c hc σ lines m hm
    refine (h c hc σ lines m ⟨hm, fun p _ ↦ hF p⟩).mono fun _ hpo ↦ hpo.imp_left ?_
    rintro ⟨hpc, hsp, σ', lines', hp, hr, hj, -, hl, -⟩
    rw [hH] at hl
    exact ⟨hpc, hsp, σ', lines', hp, hr, hj, hl⟩

section
variable [Host] {c : Call}

/-- **The deep job's contract with no sink** (the plan does not fuse rows), for the race-free route: from
`Call.dp_jobSpec`'s (`hjs`), the claims `Call.dpEffS` (`Call.dpEff_eq`, the window mapped by the invariant),
`Same` `CellSame` (`sameAfterCell_eq_iff`), the empty heap: `JobSpec`, `JobSpecIn` with `Fresh` every byte, and
`KeepsLiveJob`. -/
theorem Call.dp_jobSpec_noSink (h : Pre c) (hnf : c.plan.fusesRows = false) {rt : Runtime} {S : Nat}
    {ev tb : BitVec 64}
    (hjs : JobSpecInLive rt S c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell (c.dpArgs ev tb).Inv
      ((c.dpArgs ev tb).bytes c.J) (c.dpArgs ev tb).ready c.dpEff (SameAfterCell (c.sc.tbs 0) c.sc.off c.dpBase)
      c.dpH (c.dpArgs ev tb).fresh (LiveInHeap c.T c.dpH)) :
    JobSpec rt S c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell (c.dpArgs ev tb).Inv
        ((c.dpArgs ev tb).bytes c.J) (c.dpArgs ev tb).ready c.dpEffS (CellSame (c.sc.tbs 0) c.sc.off)
        (fun _ ↦ []) ∧
      JobSpecIn rt S c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell (c.dpArgs ev tb).Inv
        ((c.dpArgs ev tb).bytes c.J) (c.dpArgs ev tb).ready c.dpEffS (CellSame (c.sc.tbs 0) c.sc.off)
        (fun _ ↦ []) (fun _ ↦ True) ∧
      KeepsLiveJob rt S c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell (c.dpArgs ev tb).Inv
        ((c.dpArgs ev tb).bytes c.J) (c.dpArgs ev tb).ready c.dpEffS (CellSame (c.sc.tbs 0) c.sc.off)
        (fun _ ↦ []) := by
  have eH : c.dpH = fun _ ↦ [] := c.dpH_of_not hnf
  have eB : c.dpBase = Eq := by
    unfold Call.dpBase
    rw [c.dpSink_of_not hnf] <;> rfl
  have eE : c.dpEff = loopEff (deepTaskEff c.plan c.dpL c.a.firstRow c.a.windowRows c.a.w none false) := by
    unfold Call.dpEff
    rw [c.dpSink_of_not hnf, hnf] <;> rfl
  have hN : c.dpNB ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) h.win_noWrap
  obtain ⟨-, hfr, hheld, -⟩ := h.dp_rows
  have hF : ∀ p, (c.dpArgs ev tb).fresh p := fun p s hs ↦ by
    have hf := (c.dpSink_mem hs).1
    rw [hnf] at hf
    cases hf
  rw [eH, eB] at hjs
  have h1 := JobSpecInLive.same_imp hjs (Same' := CellSame (c.sc.tbs 0) c.sc.off)
    fun _ _ hs ↦ sameAfterCell_eq_iff.mp hs
  have h2 := JobSpecInLive.weaken h1 (Inv' := (c.dpArgs ev tb).Inv) (Ready' := (c.dpArgs ev tb).ready)
    (eff' := c.dpEffS) (fun _ hI ↦ hI) (fun _ _ _ hR ↦ hR) fun cl d _ hI _ ↦ by
      rw [eE]
      exact c.dpEff_eq hN hfr hheld hI.2.2.2.2.2.1 cl
  exact JobSpecInLive.nil_proj h2 (fun _ ↦ rfl) hF

end

end

end ProverX64V3Clmul.Ntt.Transform
