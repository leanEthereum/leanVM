module

public import ProverX64V3Clmul.Pool.FinishCall.CountPass
public import ProverX64V3Clmul.Pool.FinishCall.AppendCall

/-!
# `finish` in the pinned `segments::run`, from its first block to `RowSet::append`'s entry (x86-64)

`finish_to_append` joins the two passes and the way to the call: `FinG.first_pass` (`L567` to `L608`), `FinG.count_pass` (to `L731`) and
`append_call_of_passes` (to `RowSet::append`'s entry). The state after the passes is the machine's own; what is assumed is about `L567`'s memory, the
host and the callees.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallPre AppendCallSite rowSetAppendSym)

public section

/-- `CntOut` speaks only of the parts of the context that a later memory keeps. -/
theorem FinG.CntOut.of_move [Kraken.Labels] {F : FinG} {rt : Runtime} {σ1 σ2 : RtState} {l1 l2 : Nat → BitVec 64 × Nat} {m1 m2 : DataMem} {b : BitVec 64}
    (h : (F.move σ1 l1 m1).CntOut rt σ1 l1 m1 σ2 l2 m2 b) : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b :=
  ⟨h.reach, h.rt, h.tls, h.frame, h.same, h.counts, h.bufCap, h.buf, h.bufLive⟩

/-- **`finish`, from its first block to `RowSet::append`'s call** (x86-64), CONDITIONAL on the input facts about `L567`'s memory (`FinPre`, `FixPre`,
`CntPre`) and on `FinG.SrcPcs`. From `L567` (directive `3625`) in the pinned `segments::run`, with RSP the frame's address and the direction flag clear,
the code reaches a stop entry (`AtStop`; nothing is said of why), or `RowSet::append`'s entry, where `AppendCallPre` holds for the caller's values
`F.callG m2 l2 σ' pp`, and with it, for two threads or more, `EntryOk` for each table's dispatch (`AppendCallSite`). `m1` and `m2` are the memories that
the passes really left at `L608` and `L731`, with `FixOut` and `CntOut`.

Premises, and who supplies each:
- `hp`, `hpT`, `hpC`, `hdk`: hypotheses on the host: it places the pinned `segments::run` and the two trampolines, and no step changes the direction flag;
- `hd`: the pool's one contract on the machine, for both dispatches; `h208`, `hbud`: its stack holds a trampoline's bytes and a call of the runtime;
- `hres`, `halloc`: the contracts of `do_reserve_and_handle` and `__rust_alloc`, proved from the C library's; `hcpy`: `memcpy`'s, assumed of it. Only the
  way from `L731` to the call takes `hres` and `hcpy`;
- `h`, `hx`, `hc`: INPUT facts about `L567`'s memory, not a proved real entry; their docstrings name the suppliers, or say that there is none on this base;
- `hpcs`: each source row's pc is below its output's offsets' count. NOTHING ON THIS BASE SUPPLIES IT.

The witness for the premises has one pc, so it goes through the count pass's scan in place. THE COUNT PASS'S DISPATCH, for `4097` pcs and two threads or
more, HAS NO WITNESS. -/
theorem finish_to_append [Host] {k kt kc : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hdk : DfKept) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd)
    (hbud : rt.budget ≤ F.Sd) (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Kraken.label! rowSetAppendSym ∧
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.Called k rt σ2 l2 m2 σ' pp st'.data ∧
        AppendCallPre rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data)) st := by
  refine (FinG.first_pass hp hpT hd h208 hbud h hx hpc hrsp hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, hrsp1, hdf1, σ1, l1, hF⟩
  · exact .done _ (.inl h1)
  refine (FinG.count_pass (F := F.move σ1 l1 st1.data.dmem) hp hpC hdk halloc hd (Nat.le_trans (by decide) h208) hbud (hF.ctx h) (hc.at h hF hx.wIt)
    hpc1 hrsp1 hdf1 rfl).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, hrsp2, hrax2, hdf2, σ2, l2, b, hC⟩
  · exact .done _ (.inl h2)
  have hC := hC.of_move
  exact (append_call_of_passes hp hdk hres hcpy halloc h hpcs hF hC hpc2 hrsp2 hrax2 hdf2 rfl).mono fun st3 h3 ↦ h3.imp_right
    fun ⟨g1, σ', pp, g2, g3, g4⟩ ↦ ⟨g1, σ1, l1, _, σ2, l2, _, b, σ', pp, hF, hC, g2, g3, g4⟩

#guard_axioms finish_to_append

end

end ProverX64V3Clmul.Pool.FinishCall
