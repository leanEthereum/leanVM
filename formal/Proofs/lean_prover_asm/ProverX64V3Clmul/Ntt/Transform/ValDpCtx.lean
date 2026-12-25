module

public import ProverX64V3Clmul.Ntt.Transform.ValDpDefs
public import ProverX64V3Clmul.Ntt.Transform.ValDpPre
public import ProverX64V3Clmul.Ntt.Transform.ValDpLin
public import ProverX64V3Clmul.Ntt.Transform.ValHoCtx
public import ProverX64V3Clmul.Ntt.Transform.ValHead
public import ProverX64V3Clmul.Ntt.Transform.ValTpOut
public import ProverX64V3Clmul.Ntt.Transform.ValTpWin
public import ProverX64V3Clmul.Ntt.Transform.ValTpHin
public import ProverX64V3Clmul.Ntt.Transform.ValLinMap
public import ProverX64V3Clmul.Ntt.Transform.Edge
public import ProverX64V3Clmul.Ntt.Deep.Caller
public import ProverAsm.Contract.Commit.BlockLog

/-!
# The deep pass's job: its context at `transform`'s deep site

What `Deep.DArgs.jobSpec` asks of `Call.dpArgs` (slice (i)), and the job's facts at the dispatch's head
(`c1022`), from `transform`'s precondition (`Pre`) and the cut's facts:

- `Call.dpSink_mem`, `Call.dpH_of_fuses`, `Call.dpH_of_not`: the job's sink and heap by the plan's
  `fuses_rows`.
- `logTask_lt_of_rebuilds`: a plan that rebuilds from the lanes has `log_task < log_d` (the reviewer's
  argument on `planDeepStart`, `planParLog`, `planFit`); `Pre.dp_rows`: `log_d ≤ 63`, `2^log_task` divides the
  window's first row and its rows, the window inside the domain.
- `Call.DpTab ev tb`, `Pre.dpTab`: `TransformPre`'s table buffers, the table at the entry and the
  regions' disjointness at them.
- `Call.dp_rs_cases`: each of the job's regions is a frame word (`transform`'s frame, below `576`), a
  read-only region (`Call.dpRo`: the table, `twiddle`'s tables, `SCRATCH`'s `tls_index`), or, with a sink, its
  `call` slot. `Call.dp_frame`, `Call.dp_ro`, `Pre.slot_nw`: their wrap and their separation from the window
  and the sink's bytes; `Call.win_apart_ro`: the window apart from the read-only regions.
- `Call.dp_envEq`: the job's environment is the kit's (`dpK.e`, the kit's `136`).
- `Call.dp_env`: the job's environment and captures at the head (`ChunksEnvAt`, `DeepCapsAt`, the words
  `dpEnvW` stores, `Call.DpAt`'s ghosts); `Call.dp_inv`: the job's invariant at the head, with the table and
  the tables (`htabs`) and the sink's invariant (`hsk`) named.
- `Call.dp_ready_noSink`: with no sink every claim is ready.

Named hypotheses of `Call.dp_inv` (each with its intended producer):
- `htabs`: the table and `twiddle`'s tables at the head as at the entry. OPEN. Producer: phase `3`'s memory
  (`Call.PhN 3`) carrying `Call.TabAt`, as phases `0` to `2` do through `Call.MsgAt` (`ValPM`).
- `hsk`: with a sink, its invariant (`SinkInv`: the `call` slot, `j.Inv`, the heap off the regions). OPEN.
  Producer: the analogue of the hand-over's `hrest` (the dispatches' frames, R1'(a) rev 3's (2) and (4)).
Readiness with a sink (the first claim's `deepReady`) is OPEN (the sink route): not stated here.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-! ## The plan's numbers -/

/-- **A plan that rebuilds from the lanes has `log_task < log_d`.** `RebuildsFromLanes` gives
`start < deep_start`. With `par_log > 0`, both arms of `log_task` are below `log_d`. With `par_log = 0`, a fit of
`log_d` or more would make `deep_start = start`; so `max_g < log_d`. -/
theorem logTask_lt_of_rebuilds {T N numNtts start : Nat} (h : RebuildsFromLanes T N numNtts start) :
    (ProverAsm.Model.Ntt.Plan.new T N numNtts start).logTask T < N := by
  have hr := (ProverAsm.Contract.Commit.BlockLog.rebuildsFromLanes_iff T N numNtts start).2 h
  have hreads : (ProverAsm.Model.Ntt.Plan.new T N numNtts start).readsLanes = true := by
    simp only [ProverAsm.Model.Ntt.Plan.rebuildsFromLanes, Bool.and_eq_true] at hr
    exact hr.1
  have hsd := ProverAsm.Model.Ntt.Plan.start_lt_of_readsLanes hreads
  have e1 : (ProverAsm.Model.Ntt.Plan.new T N numNtts start).start = start := rfl
  have e2 : (ProverAsm.Model.Ntt.Plan.new T N numNtts start).logD = N := rfl
  have e3 : (ProverAsm.Model.Ntt.Plan.new T N numNtts start).deepStart =
      ProverAsm.Model.Ntt.deepStart T N numNtts start := rfl
  have e4 : (ProverAsm.Model.Ntt.Plan.new T N numNtts start).maxG =
      ProverAsm.Model.Ntt.fit ProverAsm.Model.Ntt.l2Words numNtts := rfl
  rw [e1, e3] at hsd
  unfold ProverAsm.Model.Ntt.Plan.logTask ProverAsm.Model.Ntt.Plan.logSub
  rw [e2, e3, e4]
  unfold ProverAsm.Model.Ntt.deepStart at hsd ⊢
  unfold ProverAsm.Model.Ntt.parLog at hsd ⊢
  dsimp only at hsd ⊢
  split_ifs at hsd ⊢ <;> omega

section
variable [Host] {c : Call}

/-- **The deep job's numbers from `TransformPre`**: `log_d ≤ 63`, `2^log_task` divides the window's first row and
its rows (the window is the domain, or half of it when the plan rebuilds from the lanes, `logTask_lt_of_rebuilds`;
the first row a multiple of the window's rows), the window inside the domain. -/
theorem Pre.dp_rows (h : Pre c) :
    c.plan.logD ≤ 63 ∧ 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows ∧
      c.a.firstRow + c.a.windowRows ≤ 2 ^ c.plan.logD := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, hN63, hrows, hfm, hfl, -⟩ := h.pre
  have hlt : c.dpLt ≤ c.a.N := ProverAsm.Model.Ntt.Plan.logTask_le c.T c.plan h.dp_deepStart_le
  have hdw : 2 ^ c.dpLt ∣ c.a.windowRows := by
    rcases hrows with he | ⟨he, hr⟩
    · rw [he]
      exact Nat.pow_dvd_pow 2 hlt
    · rw [he]
      exact Nat.pow_dvd_pow 2 (Nat.le_sub_one_of_lt (logTask_lt_of_rebuilds hr))
  exact ⟨hN63, Nat.dvd_trans hdw (Nat.dvd_of_mod_eq_zero hfm), hdw, hfl⟩

/-! ## The sink and the heap by the plan -/

omit [Host] in
/-- With the plan fusing rows, the deep job's sink is `transform`'s. -/
theorem Call.dpSink_of_fuses (hf : c.plan.fusesRows = true) : c.dpSink = some (c.a.sink, c.j) := ite_eq_left hf

omit [Host] in
/-- Not fusing rows, the deep job has no sink. -/
theorem Call.dpSink_of_not (hf : c.plan.fusesRows = false) : c.dpSink = none := ite_eq_right (by simp [hf])

omit [Host] in
/-- With the plan fusing rows, the deep job's heap is `transform`'s. -/
theorem Call.dpH_of_fuses (hf : c.plan.fusesRows = true) : c.dpH = c.H := ite_eq_left hf

omit [Host] in
/-- Not fusing rows, the deep job's heap is empty. -/
theorem Call.dpH_of_not (hf : c.plan.fusesRows = false) : c.dpH = fun _ ↦ [] := ite_eq_right (by simp [hf])

omit [Host] in
/-- **The deep job's sink, if any, is `transform`'s**, and then the plan fuses rows. -/
theorem Call.dpSink_mem {s : Sink × SinkJob} (hs : s ∈ c.dpSink) :
    c.plan.fusesRows = true ∧ s = (c.a.sink, c.j) := by
  unfold Call.dpSink at hs
  by_cases hf : c.plan.fusesRows = true
  · rw [ite_eq_left hf] at hs
    exact ⟨hf, (Option.some_inj.mp (Option.mem_def.mp hs)).symm⟩
  · rw [ite_eq_right hf] at hs
    simp at hs

omit [Host] in
/-- A region the sink gives the job's list (`Option.toList`): the plan fuses rows, and it is the sink's. -/
theorem Call.dpSink_toList {β : Type} {f : Sink × SinkJob → β} {r : β} (h : r ∈ (c.dpSink.map f).toList) :
    c.plan.fusesRows = true ∧ r = f (c.a.sink, c.j) := by
  unfold Call.dpSink at h
  by_cases hf : c.plan.fusesRows = true
  · rw [ite_eq_left hf] at h
    exact ⟨hf, by simpa using h⟩
  · rw [ite_eq_right hf] at h
    simp at h

/-! ## The job's regions -/

/-- `TransformPre`'s table buffers `ev`, `tb`: the table at the entry, and `TransformPre`'s regions (`Call.rs`)
apart at them. -/
def Call.DpTab (c : Call) (ev tb : BitVec 64) : Prop :=
  NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N ∧ Regions c.σ c.m0 c.S (c.rs ev tb)

/-- `TransformPre` names its table buffers (`Call.DpTab`). -/
theorem Pre.dpTab (h : Pre c) : ∃ ev tb, c.DpTab ev tb := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, hntt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -⟩ := h.pre
  exact ⟨ev, tb, hntt, hR⟩

/-- The job's frame words in `transform`'s frame (`DArgs.rs`'s first fourteen). -/
abbrev Call.dpFr (c : Call) : List (BitVec 64 × Nat) :=
  [(c.tpB + BitVec.ofNat 64 128, 8), (c.tpB + BitVec.ofNat 64 176, 16), (c.tpB + BitVec.ofNat 64 152, 8),
    (c.tpB + BitVec.ofNat 64 40, 24), (c.tpB + BitVec.ofNat 64 216, 80), (c.tpB + BitVec.ofNat 64 208, 8),
    (c.tpB + BitVec.ofNat 64 328 + 80#64, 1), (c.tpB + BitVec.ofNat 64 568, 8), (c.tpB + BitVec.ofNat 64 544, 8),
    (c.tpB + BitVec.ofNat 64 552, 8), (c.tpB + BitVec.ofNat 64 560, 8), (c.tpB + BitVec.ofNat 64 192, 8),
    (c.tpB + BitVec.ofNat 64 296, 8), (c.tpB + BitVec.ofNat 64 200, 8)]

/-- The job's read-only regions: the table with its buffers, `twiddle`'s tables, `SCRATCH`'s `tls_index`. -/
abbrev Call.dpRo (c : Call) (ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables ++
    tlsIndexRegions [addrOf scratchTlsIndexLabel]

/-- The job's regions, spelled out. -/
theorem Call.dpArgs_rs (ev tb : BitVec 64) :
    (c.dpArgs ev tb).rs = c.dpFr ++ nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel] ++
      (c.dpSink.map fun s ↦ (s.1.vtable + BitVec.ofNat 64 vtableCall, 8)).toList ++
      (c.dpSink.map fun _ ↦ (c.tpB + BitVec.ofNat 64 296 + 8#64, 8)).toList := rfl

/-- **Each of the job's regions** is a frame word below `576`, a read-only region, or, with a sink, its `call`
slot. -/
theorem Call.dp_rs_cases {ev tb : BitVec 64} {r : BitVec 64 × Nat} (hr : r ∈ (c.dpArgs ev tb).rs) :
    (∃ o n, o + n ≤ 576 ∧ 0 < n ∧ r = (c.tpB + BitVec.ofNat 64 o, n)) ∨ r ∈ c.dpRo ev tb ∨
      (c.plan.fusesRows = true ∧ r = (c.slotA, 8)) := by
  rw [Call.dpArgs_rs] at hr
  rcases List.mem_append.mp hr with hr | hA8
  · rcases List.mem_append.mp hr with hr | hSl
    · rcases List.mem_append.mp hr with hr | hTls
      · rcases List.mem_append.mp hr with hr | hTab
        · rcases List.mem_append.mp hr with hFr | hNtt
          · refine .inl ?_
            simp only [Call.dpFr, List.mem_cons, List.not_mem_nil, or_false] at hFr
            rcases hFr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨128, 8, by decide, by decide, rfl⟩
            · exact ⟨176, 16, by decide, by decide, rfl⟩
            · exact ⟨152, 8, by decide, by decide, rfl⟩
            · exact ⟨40, 24, by decide, by decide, rfl⟩
            · exact ⟨216, 80, by decide, by decide, rfl⟩
            · exact ⟨208, 8, by decide, by decide, rfl⟩
            · exact ⟨328 + 80, 1, by decide, by decide, by rw [add_add_ofNat]⟩
            · exact ⟨568, 8, by decide, by decide, rfl⟩
            · exact ⟨544, 8, by decide, by decide, rfl⟩
            · exact ⟨552, 8, by decide, by decide, rfl⟩
            · exact ⟨560, 8, by decide, by decide, rfl⟩
            · exact ⟨192, 8, by decide, by decide, rfl⟩
            · exact ⟨296, 8, by decide, by decide, rfl⟩
            · exact ⟨200, 8, by decide, by decide, rfl⟩
          · exact .inr (.inl (List.mem_append_left _ (List.mem_append_left _ hNtt)))
        · exact .inr (.inl (List.mem_append_left _ (List.mem_append_right _ hTab)))
      · exact .inr (.inl (List.mem_append_right _ hTls))
    · exact .inr (.inr (c.dpSink_toList hSl))
  · obtain ⟨-, rfl⟩ := c.dpSink_toList hA8
    exact .inl ⟨296 + 8, 8, by decide, by decide, by rw [add_add_ofNat]⟩

/-- A read-only region is one of `TransformPre`'s (`Call.rs`). -/
theorem Call.dpRo_mem {ev tb : BitVec 64} {r : BitVec 64 × Nat} (hr : r ∈ c.dpRo ev tb) : r ∈ c.rs ev tb := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ?_))
      unfold TransformArgs.regions
      exact List.mem_append_right _ hr
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hr))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hr))

/-- **The window is apart from the read-only regions** (`TransformPre`'s `Regions`, in the list's order). -/
theorem Call.win_apart_ro {ev tb : BitVec 64} (hR : Regions c.σ c.m0 c.S (c.rs ev tb)) {r : BitVec 64 × Nat}
    (hr : r ∈ c.dpRo ev tb) : Apart c.a.w (8 * (c.a.windowRows * c.a.numNtts)) r.1 r.2 := by
  have hP := (List.pairwise_cons.mp hR.2).2
  have mW : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · have hA := (List.pairwise_append.mp (List.pairwise_append.mp hP).1).1
      unfold TransformArgs.regions at hA
      exact (List.pairwise_append.mp hA).2.2 _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ hr
    · exact (List.pairwise_append.mp (List.pairwise_append.mp hP).1).2.2 _ mW _ hr
  · exact (List.pairwise_append.mp hP).2.2 _ (List.mem_append_left _ mW) _ (List.mem_append_right _ hr)

/-- **A frame word of the job** (below `576`): it does not wrap, and its bytes are none of the sink's and off the
window (they are of the stack, the window's are not). -/
theorem Call.dp_frame (h : Pre c) {o n : Nat} (hon : o + n ≤ 576) (hn : 0 < n) :
    NoWrap (c.tpB + BitVec.ofNat 64 o) n ∧
      ∀ q, InRange (c.tpB + BitVec.ofNat 64 o) n q → ¬ c.J q ∧ ¬ c.dpWin q :=
  ⟨h.frame_nw (by omega) hn, fun q hq ↦ ⟨h.frame_off_J (h.frame_sr (by omega) hq),
    fun hw ↦ (h.argSafe (.inl hw)).stk (h.frame_sr (by omega) hq)⟩⟩

/-- **A read-only region of the job**: it does not wrap, and its bytes are off the window. -/
theorem Call.dp_ro (h : Pre c) {ev tb : BitVec 64} (hR : Regions c.σ c.m0 c.S (c.rs ev tb))
    {r : BitVec 64 × Nat} (hr : r ∈ c.dpRo ev tb) : NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ c.dpWin q := by
  have hnw : NoWrap r.1 r.2 := (hR.1 r (c.dpRo_mem hr)).1.1
  exact ⟨hnw, fun q hq hw ↦
    ProverAsm.Runtime.not_both_of_apart (c.win_apart_ro hR hr) h.win_noWrap hnw hw hq⟩

/-- The sink's `call` slot does not wrap (`Call.ho_nw`). -/
theorem Pre.slot_nw (h : Pre c) : NoWrap c.slotA 8 :=
  Call.ho_nw h (c.slotA, 8) (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
    List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _
      List.mem_cons_self)

/-! ## The job at the head -/

omit [Host] in
/-- **The job's environment is the kit's** (`dpK.e`, the kit's `136`), the kit's frame at the cut's ghosts
(`kbase g`) and region `0` at `transform`'s frame. -/
theorem Call.dp_envEq [Kraken.Labels] {kc : DispCtx} {g : Nat → BitVec 64} (hb : kc.base = kbase g)
    (h17 : g 17 = c.tpB) (ev tb : BitVec 64) : (c.dpArgs ev tb).env = dpK.e kc := by
  have e : kbase g = kbase (fun _ ↦ c.tpB) := by unfold kbase; rw [h17]
  show c.tpB + BitVec.ofNat 64 128 = kc.base + BitVec.ofNat 64 136
  rw [hb, e]
  exact (kbase_off (fun _ ↦ c.tpB) 128).symm

/-- **The job's environment and captures at the head** (`c1022`, the words `dpEnvW` stores, `Call.DpAt`'s ghosts,
`log_d`, `num_ntts` and `deep_start` the plan's ghosts): `ChunksEnvAt` and `DeepCapsAt` at `Call.dpArgs`, in
memory `d` that agrees with the head's on the frame. -/
theorem Call.dp_env {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st) (h17 : g 17 = c.tpB) (hdp : c.DpAt g)
    {d : DataMem} (hag : ∀ q, InRange c.tpB 632 q → d.get? q = st.data.dmem.get? q) :
    ChunksEnvAt d (c.tpB + BitVec.ofNat 64 128) (c.tpB + BitVec.ofNat 64 176) (c.tpB + BitVec.ofNat 64 152)
        (c.tpB + BitVec.ofNat 64 216) (c.tpB + BitVec.ofNat 64 40) c.a.w (c.a.numNtts * 2 ^ c.dpLt)
        (c.a.windowRows * c.a.numNtts) ∧
      DeepCapsAt d (c.tpB + BitVec.ofNat 64 216) (reg c.m0 .rsi) (c.tpB + BitVec.ofNat 64 208)
        (c.tpB + BitVec.ofNat 64 328) (c.tpB + BitVec.ofNat 64 568) (c.tpB + BitVec.ofNat 64 544)
        (c.tpB + BitVec.ofNat 64 552) (c.tpB + BitVec.ofNat 64 560) (c.tpB + BitVec.ofNat 64 192)
        (c.tpB + BitVec.ofNat 64 296) (c.tpB + BitVec.ofNat 64 200) c.plan c.dpLt c.a.firstRow
        (c.dpSink.map (·.1)) c.plan.fusesRows := by
  obtain ⟨⟨-, hb⟩, -⟩ := hA.p
  obtain ⟨w150, w151, w152, w153, w154, w155, w156, w157, w158, w159⟩ := hdp
  let E := c1022.envAt k g st.data
  have hb0 : E.base 0 = g 17 :=
    Env.base_eq (regions_at (A := c1022) (g := g) (d := st.data) (k := k) (r := 0) (j := 17) (n := fsz + 8) rfl)
  have hb2 : E.base 2 = reg c.m0 .rsi := by
    rw [Env.base_eq (regions_at (A := c1022) (g := g) (d := st.data) (k := k) (r := 2) (j := Reg64.rsi.idx)
      (n := 48) rfl)]
    exact hA.fixed.regs .rsi
  -- a frame word of `c1022` at region `0`'s `o`
  have hword : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ c1022.words → o + 8 ≤ 632 →
      WordAt d (c.tpB + BitVec.ofNat 64 o) 8 (v.eval E).toNat := fun hw ho ↦
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, add_add_ofNat, hag _ (ProverAsm.Commit.X64.inRange_add _ (by omega)),
        ← h17]
      exact hA.m.known _ hw i hi
  have usz : ∀ {o : Nat} {v : Sym} {x : BitVec 64}, (⟨0, o, 8, v⟩ : Write) ∈ c1022.words → o + 8 ≤ 632 →
      v.eval E = x → UsizeAt d (c.tpB + BitVec.ofNat 64 o) x.toNat := fun hw ho he ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt (he ▸ hword hw ho) (BitVec.isLt _)
  -- a ghost's word, its value `n`
  have gv : ∀ {o j n : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ c1022.words → o + 8 ≤ 632 → (g j).toNat = n →
      UsizeAt d (c.tpB + BitVec.ofNat 64 o) n := fun {o j n} hw ho he ↦ by
    have := usz hw ho rfl
    simp only [Sym.eval] at this
    rw [show E.vars j = g j from rfl, he] at this
    exact this
  -- a pointer into the frame, and the table's
  have hptr : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval E = c.tpB + BitVec.ofNat 64 o := fun o ↦ by
    show E.base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [hb0, h17, BitVec.ofInt_natCast]
  have hp2 : (Sym.ptr 2 0).eval E = reg c.m0 .rsi := by
    show E.base 2 + BitVec.ofInt 64 0 = _
    rw [hb2]
    exact BitVec.add_zero _
  have eo : ∀ a o : Nat, off (c.tpB + BitVec.ofNat 64 a) o = c.tpB + BitVec.ofNat 64 (a + o) := fun a o ↦
    add_add_ofNat _ _ _
  -- the captures' words, at the captures' `j`
  have cw : ∀ {j : Nat} {v : Sym} {x : BitVec 64}, (⟨0, 216 + j, 8, v⟩ : Write) ∈ c1022.words → j + 8 ≤ 80 →
      v.eval E = x → UsizeAt d (off (c.tpB + BitVec.ofNat 64 216) j) x.toNat := fun hw hj he ↦ by
    rw [eo]
    exact usz hw (by omega) he
  have u157 : UsizeAt d (c.tpB + BitVec.ofNat 64 296) (((c.dpSink.map (·.1)).map (·.data.toNat)).getD 0) :=
    gv (o := 296) (j := 157) (by decide) (by decide) (by
      rw [w157]
      by_cases hf : c.plan.fusesRows = true <;> simp [hf, Call.dpSink])
  refine ⟨⟨usz (o := 128) (v := .ptr 0 176) (by decide) (by decide) (hptr 176),
      usz (o := 176) (v := .ptr 0 152) (by decide) (by decide) (hptr 152),
      by show UsizeAt d (off (c.tpB + BitVec.ofNat 64 176) 8) _
         rw [eo]; exact usz (o := 184) (v := .ptr 0 40) (by decide) (by decide) (hptr 40),
      usz (o := 152) (v := .ptr 0 216) (by decide) (by decide) (hptr 216),
      gv (o := 40) (j := 150) (by decide) (by decide) (congrArg BitVec.toNat w150),
      by show UsizeAt d (off (c.tpB + BitVec.ofNat 64 40) 8) _
         rw [eo]; exact gv (o := 48) (j := 151) (by decide) (by decide) (by rw [w151, w156]),
      by show UsizeAt d (off (c.tpB + BitVec.ofNat 64 40) 16) _
         rw [eo]; exact gv (o := 56) (j := 152) (by decide) (by decide) w152⟩,
    ?_, gv (o := 208) (j := 153) (by decide) (by decide) (by rw [w153, w156]), ?_,
    gv (o := 568) (j := 154) (by decide) (by decide) (by rw [w154, w151, w156]; rfl),
    gv (o := 544) (j := 21) (by decide) (by decide) hb.b0.logd,
    gv (o := 552) (j := 29) (by decide) (by decide) hb.b0.num,
    gv (o := 560) (j := 26) (by decide) (by decide) (hb.g26 (by decide)),
    gv (o := 192) (j := 155) (by decide) (by decide) (by rw [w155, w156]; rfl),
    u157, gv (o := 200) (j := 156) (by decide) (by decide) w156, ?_⟩
  · -- the ten captures
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cw (j := 0) (v := .ptr 0 208) (by decide) (by decide) (hptr 208)
    · exact cw (j := 8) (v := .ptr 0 328) (by decide) (by decide) (hptr 328)
    · exact cw (j := 16) (v := .ptr 0 568) (by decide) (by decide) (hptr 568)
    · exact cw (j := 24) (v := .ptr 2 0) (by decide) (by decide) hp2
    · exact cw (j := 32) (v := .ptr 0 544) (by decide) (by decide) (hptr 544)
    · exact cw (j := 40) (v := .ptr 0 552) (by decide) (by decide) (hptr 552)
    · exact cw (j := 48) (v := .ptr 0 560) (by decide) (by decide) (hptr 560)
    · exact cw (j := 56) (v := .ptr 0 192) (by decide) (by decide) (hptr 192)
    · exact cw (j := 64) (v := .ptr 0 296) (by decide) (by decide) (hptr 296)
    · exact cw (j := 72) (v := .ptr 0 200) (by decide) (by decide) (hptr 200)
  · -- the defer byte, at the plan's copy's `80` (region `0`'s `408`)
    intro i hi
    simp only [List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    have hk := hA.m.known (⟨0, 408, 1, .var 159⟩ : Write) (by decide) 0 (by decide)
    rw [show off (c.tpB + BitVec.ofNat 64 328) 80 + BitVec.ofNat 64 0 = c.tpB + BitVec.ofNat 64 (328 + 80 + 0) by
        show c.tpB + BitVec.ofNat 64 328 + BitVec.ofNat 64 80 + BitVec.ofNat 64 0 = _
        rw [add_add_ofNat, add_add_ofNat],
      hag _ (ProverAsm.Commit.X64.inRange_add _ (by decide)), ← h17]
    refine hk.trans ?_
    simp only [List.getElem_singleton]
    congr 1
    show UInt8.ofNat ((g 159).toNat / 2 ^ (8 * 0)) = _
    rw [show 8 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one, w159]
    cases c.plan.fusesRows <;> rfl
  · -- the sink's vtable, `a8`'s second word (region `0`'s `304`)
    intro s hs
    obtain ⟨s', hs', rfl⟩ := Option.mem_map.mp hs
    obtain ⟨-, rfl⟩ := c.dpSink_mem hs'
    show UsizeAt d (off (c.tpB + BitVec.ofNat 64 296) 8) _
    rw [eo]
    exact gv (o := 304) (j := 158) (by decide) (by decide) (congrArg BitVec.toNat w158)

/-- **The job's invariant at the head** (`c1022`): the environment and the captures (`Call.dp_env`), `SCRATCH`'s
`tls_index` (the read-only bytes as at the entry, `Pre.dp_tlsIndexAt`), the window mapped (the entry's mapped memory
kept, `Call.DoneAt`), from the cut's facts (phase `3`'s memory, `Call.Mid`); named: the table and `twiddle`'s
tables as at the entry (`htabs`: phase `3`'s memory does not carry `Call.TabAt`), and with a sink its invariant
(`hsk`, the hand-over's `hrest`'s analogue). -/
theorem Call.dp_inv {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st) (ev tb : BitVec 64)
    (htabs : NttAt st.data.dmem (reg c.m0 .rsi) ev tb c.a.N ∧
      ∀ t ∈ transformTables, BytesAt st.data.dmem (addrOf t.1) t.2)
    (hsk : ∀ s ∈ c.dpSink, SinkInv s.1 s.2 c.dpH ((c.dpArgs ev tb).rs ++ [(c.dpArgs ev tb).win]) st.data.dmem) :
    (c.dpArgs ev tb).Inv st.data.dmem := by
  obtain ⟨⟨-, hb⟩, h, h17, -, hmem⟩ := hA.p
  have hdp : c.DpAt g := hb.seg.2.2.2.2 rfl
  rw [c.memAt_eq (i := 1022) (by decide)] at hmem
  obtain ⟨_, _, _, -, _, _, hdn, -, -, -, hro⟩ := hmem
  obtain ⟨_, -, -, -, hK0⟩ := hdn
  obtain ⟨hE, hC⟩ := c.dp_env hA h17 hdp (fun _ _ ↦ rfl)
  exact ⟨hE, hC, htabs.1, htabs.2, h.dp_tlsIndexAt hro,
    fun i hi ↦ hK0 _ (h.entry_win_mapped (ProverAsm.Commit.X64.inRange_add _ hi)), hsk⟩

omit [Host] in
/-- **With no sink every claim is ready** (`deepReady` quantifies over the sink's job). -/
theorem Call.dp_ready_noSink (hnf : c.plan.fusesRows = false) (ev tb : BitVec 64) :
    ∀ cl d, (c.dpArgs ev tb).ready cl d := by
  intro cl d j hj
  obtain ⟨s, hs, -⟩ := Option.mem_map.mp hj
  have hf := (c.dpSink_mem hs).1
  rw [hnf] at hf
  cases hf

end

end

end ProverX64V3Clmul.Ntt.Transform
