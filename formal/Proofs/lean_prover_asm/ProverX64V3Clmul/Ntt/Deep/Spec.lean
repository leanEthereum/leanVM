module

public import ProverX64V3Clmul.Ntt.Deep.Callees
public import ProverX64V3Clmul.Ntt.Deep.DeferTask
public import ProverX64V3Clmul.Ntt.Deep.Exit

/-!
# `DeepPass::in_place`'s closure: its contract at given arguments, under four facts

- `DCtx.taskRun`: every task runs (`TaskRun`), by cases on the defer flag: `task_nd` (`defer = false`) and
  `task_def` (`defer = true`).
- `deepInPlace_of_facts`: `DeepInPlaceSpec`'s conclusion at the given arguments, from the callees' contracts
  (`DeepCallees`) and four facts that `DeepInPlaceSpec` does not state:
  - `hdata`: the sink's environment is not null (`sinkData_of_pre` gives it from `TransformPre`);
  - `htal`: `run_layers`' tables are aligned (`tableAlign_of_pre` gives it from `TransformPre`);
  - `hlogD`: `1 ≤ log_d` (`logD_pos_of_pre` gives it from `TransformPre`);
  - `hw0`: the window's words are not at address `0` (only the deferred path uses it: `run_layers`' source is
    `Some(words)`, a nonzero pointer, `RunLayersPre`). Open: `commit_keeping` has it at the window buffer's
    construction (`malloc`'s result tested against null, `Keep.PL`'s `g 42 ≠ 0#64`), and `transform` reads the
    deep pass's window from the `Window` at RDX (pinned assembly lines 244828, 244928, 245771, 245774, 245800),
    but `TransformPre` does not carry `a.w ≠ 0` to the deep site.

`DeepCallees`'s `ReserveSpecFor pcsReserveSym lineBytes lineBytes true` (the 64-byte-line reserve) comes from the
allocator's contracts (`DeepCallees.ofAlloc`, used by `DArgs.jobSpec`). Still open besides: the stack budget at the
instance (`Budget.deep_budget`'s `hSw`, `hres`, `hpath`, the path `Fpath`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverAsm.Statement.RawVec (ReserveSpecFor)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)

set_option Elab.async false

public section

theorem code_0 : DeepDeepPassClosure0.code[0]? = some (.label "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64Kj1_NCINvB4_10chunks_mutB13_NCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt4deepNtB2y_8DeepPass8in_place0E0E0E0B2C_") := by
  decide +kernel

/-- The trampoline `deepInPlaceVtableLabel`'s vtable holds: the closure. -/
theorem vtEntry_eq [Kraken.Labels] : vtEntry deepInPlaceVtableLabel = Kraken.label!
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64Kj1_NCINvB4_10chunks_mutB13_NCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt4deepNtB2y_8DeepPass8in_place0E0E0E0B2C_" := by
  unfold vtEntry
  congr 1

variable [Host] {k : Nat}

namespace DCtx

variable {x : DCtx}

/-- **Every task runs**, deferred or not: `task_nd` for `defer = false`, `task_def` for `defer = true`. -/
theorem taskRun (hp : Placed code k) (hx : x.Ok) {Srg : Nat}
    (hreg : ProverX64V3Clmul.Runtime.Register.RegisterSpec x.rt Srg) (hrg : Srg + 56 ≤ x.Sc) (hset : MemsetSpec x.Sc)
    (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.Sc) (hrl : RunLayersSpecD x.Sr)
    (htal : ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0)
    (hlogD : 1 ≤ x.p.logD) (hw0 : x.w ≠ 0) (hdata : ∀ s ∈ x.sink, s.1.data ≠ 0) : x.TaskRun k := by
  cases hd : x.defer
  · exact task_nd hp hx hrl htal hlogD hdata hd
  · exact task_def hp hx hreg hrg hset hres hrl htal hlogD hw0 hdata hd

end DCtx

/-- **`DeepPass::in_place`'s closure meets `DeepInPlaceSpec` at the given arguments**, given its callees' contracts
(`DeepCallees`, at worker `0`'s thread-local block) and four facts that `DeepInPlaceSpec` does not state: the sink's
environment not null (`hdata`), `run_layers`' tables aligned (`htal`), `1 ≤ log_d` (`hlogD`), the window's words
not at address `0` (`hw0`). The conclusion is `DeepInPlaceSpec`'s body at these arguments (checked by the
`example` below); its `match` on `sink` does not generalize `hdata` (`generalizing := false`), as there. -/
theorem deepInPlace_of_facts (hp : Placed code k) {rt : Runtime} {S Ss : Nat} {cell : BitVec 64}
    {tbs : Nat → BitVec 64} {off : Nat} (hcal : DeepCallees rt S (tbs 0))
    (T : Nat) (p : Plan) (lt firstRow held : Nat) (defer : Bool)
    (env e clp cl view w ntt ev tb a0 a1 a2 a4 a5 a6 a7 a8 a9 : BitVec 64)
    (sink : Option (Sink × SinkJob)) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (hdata : ∀ s ∈ sink, s.1.data ≠ 0)
    (htal : ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0)
    (hlogD : 1 ≤ p.logD) (hw0 : w ≠ 0) :
    let win := winRegion w p.numNtts held
    let rs : List (BitVec 64 × Nat) :=
      [(env, 8), (e, 16), (clp, 8), (view, 24), (cl, 80), (a0, 8), (a1 + 80#64, 1),
        (a2, 8), (a4, 8), (a5, 8), (a6, 8), (a7, 8), (a8, 8), (a9, 8)] ++
        nttRegions ntt ev tb p.logD ++ tableRegions transformTables ++
        tlsIndexRegions [addrOf scratchTlsIndexLabel] ++
        (sink.map fun s ↦ (s.1.vtable + BitVec.ofNat 64 vtableCall, 8)).toList ++
        (sink.map fun _ ↦ (a8 + 8#64, 8)).toList
    0 < p.numNtts → p.deepStart ≤ p.logD →
    p.logD - p.deepStart ≤ lt → lt ≤ p.logD → p.logD ≤ 63 → 2 ^ lt ∣ firstRow → 2 ^ lt ∣ held →
    firstRow + held ≤ 2 ^ p.logD → Ss + 160 ≤ S → ScratchDtpoff off → CxaThreadAtexitLinked →
    (∀ r ∈ rs ++ [win], NoWrap r.1 r.2) → (∀ q, InRegions rs q → ¬ InRange win.1 win.2 q) →
    ApartTables w (8 * (held * p.numNtts)) runLayersTables → HeapReads (fun q ↦ sink.isSome ∧ J q) H →
    (sink = none → ∀ d, H d = []) →
    (∀ s ∈ sink, SinkCallCtx rt Ss s.1 s.2 J H (rs ++ [win]) (InRange win.1 win.2) ∧ s.2.SameWrite J H) →
    let job : Job := ⟨env, addrOf deepInPlaceVtableLabel, held / 2 ^ lt, vtEntry deepInPlaceVtableLabel⟩
    JobSpecInLive rt S T tbs off job cell
      (fun d ↦ ChunksEnvAt d env e clp cl view w (p.numNtts * 2 ^ lt) (held * p.numNtts) ∧
        DeepCapsAt d cl ntt a0 a1 a2 a4 a5 a6 a7 a8 a9 p lt firstRow (sink.map (·.1)) defer ∧
        NttAt d ntt ev tb p.logD ∧ (∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) ∧
        TlsIndexAt d (addrOf scratchTlsIndexLabel) ∧
        Mapped d w (8 * (held * p.numNtts)) ∧ ∀ s ∈ sink, SinkInv s.1 s.2 H (rs ++ [win]) d)
      (fun q ↦ InRegions (rs ++ [win]) q ∨ (sink.isSome ∧ J q))
      (deepReady p lt firstRow w (sink.map (·.2)))
      (loopEff (deepTaskEff p lt firstRow held w (sink.map (·.2)) defer))
      (SameAfterCell (tbs 0) off
        (match (generalizing := false) sink with | some s => s.2.Same | none => Eq)) H
      (fun q ↦ ∀ s ∈ sink, s.2.Fresh q)
      (LiveInHeap T H) := by
  intro _ _ hn hds hlt1 hlt2 hlog hdf hdh hfr hss hdtp hcxa hnw hwa htab hHR hHn hctx _ c hc σ lines m hpre
  obtain ⟨Sc, Sr, Srg, hSc, hSr, hSrg, htls, hplt, hset, hreg, hres, hrl⟩ := hcal
  let x : DCtx :=
    { p := p, lt := lt, firstRow := firstRow, held := held, defer := defer, env := env, e := e, clp := clp,
      cl := cl, view := view, w := w, ntt := ntt, ev := ev, tb := tb, a0 := a0, a1 := a1, a2 := a2, a4 := a4,
      a5 := a5, a6 := a6, a7 := a7, a8 := a8, a9 := a9, sink := sink, H := H, rt := rt, S := S, Ss := Ss,
      Sr := Sr, Sc := Sc, T := T, tbs := tbs, off := off, cell := cell, J := J, c := c, σ0 := σ, lines := lines,
      m0 := m }
  have hx : x.Ok := ⟨hn, hds, hlt1, hlt2, hlog, hdf, hdh, hfr, hss, hSr, hSc, hdtp, hcxa, hnw, hwa, htab, hHR, hHn,
    hctx, hc, hpre.1, hpre.2⟩
  have hrun : x.TaskRun k := DCtx.taskRun hp hx hreg hSrg hset hres hrl htal hlogD hw0 hdata
  show Eventually (step1 Host.exe) _ { data := m, pc := vtEntry deepInPlaceVtableLabel }
  rw [vtEntry_eq, show Kraken.label! _ = Host.addrOf (k + 0) from hp.label code_0]
  refine (DCtx.claim hp hx htls hplt hrun).mono fun st h ↦ ?_
  rcases h with ⟨hpc, hrsp, σ', lines', hpost⟩ | hs
  · rw [DCtx.j_same] at hpost
    exact .inl ⟨hpc, hrsp, σ', lines', hpost⟩
  · exact .inr hs

/-- `deepInPlace_of_facts`'s conclusion is `DeepInPlaceSpec`'s body: given the four facts at every argument, it
gives `DeepInPlaceSpec`. A definitional check only; the facts do not hold at every argument. -/
example (hp : Placed code k) {rt : Runtime} {S Ss : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
    (hcal : DeepCallees rt S (tbs 0))
    (hF : ∀ (p : Plan) (w : BitVec 64) (sink : Option (Sink × SinkJob)),
      (∀ s ∈ sink, s.1.data ≠ 0) ∧ 1 ≤ p.logD ∧ w ≠ 0)
    (htal : ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0) :
    DeepInPlaceSpec rt S Ss cell tbs off :=
  fun T p lt firstRow held defer env e clp cl view w ntt ev tb a0 a1 a2 a4 a5 a6 a7 a8 a9 sink J H ↦
    deepInPlace_of_facts hp hcal T p lt firstRow held defer env e clp cl view w ntt ev tb a0 a1 a2 a4 a5 a6 a7 a8
      a9 sink J H (hF p w sink).1 htal (hF p w sink).2.1 (hF p w sink).2.2

end

#guard_axioms deepInPlace_of_facts

end ProverX64V3Clmul.Ntt.Deep
