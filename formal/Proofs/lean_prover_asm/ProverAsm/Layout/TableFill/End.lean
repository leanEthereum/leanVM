module

public import ProverAsm.Layout.TableFill.Tls

/-!
# `Table::fill`: the dispatch's end and the return

`DoneP`: the facts at the dispatch's end (the block after `IN_TASK`'s clear, `cBack`) that `TableFillPost` states,
all but the return's (`Saved`, the return address). `FillDisp`: a fill's dispatch, from `__tls_get_addr`'s return
(the cut's facts, `AfterTls` among them) to a stop or the dispatch's end with `DoneP`. Lane B's dispatch kit (`Layout.TableFill.Dispatch`) gives
it for a site whose code fits the kit; until then each fill's spec takes it as a hypothesis.

`fill_exit`: the return from the dispatch's end, a walk that writes nothing, meets `TableFillPost`.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout

@[expose] public section

section
variable [Kraken.Labels]

/-- The bytes `TableFillPost` lets the fill write besides those of code that dispatches: the windows, `filled`, and,
when `TABLES` was not built at the entry, `TABLES` and its buffers at `d`. -/
def FillW (c : Call) (d : DataMem) (p : BitVec 64) : Prop :=
  InRegions c.a.regions p ∨ InRange (off c.ctx 96) 8 p ∨
    (¬ TablesBuilt c.m0.dmem ∧ (InRange (addrOf gPowTablesLabel) 56 p ∨ InRegions (gPowBlocks d) p))

/-- **At the dispatch's end**, data `d`: the runtime and the pool after the dispatch (`DispatchRt`, the scratches
holding `lines'`), memory the entry's but for what code that dispatches may write and `FillW`; `IN_TASK` clear;
`TABLES` built or not, its buffers off the workers' scratches (`OffScratchAt`); `filled` the column count; every window empty or of the height, each window of the height
holding its column of the model's `TableKind.fill`. -/
def DoneP (c : Call) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ' lines', DispatchRt c.rt c.σ σ' c.pool c.wp c.cell c.T c.sc [] lines' c.m0 d ∧
    SameOutside c.m0.dmem d.dmem (fun p ↦ (DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 p ∧
      ¬ NewLive c.σ σ' c.T c.sc.lines lines' p) ∨ FillW c d.dmem p) ∧
    ProverAsm.Runtime.WordAt d.dmem c.it 1 0 ∧ GPowTablesAt σ' d.dmem ∧ GPowBuiltFresh c.σ c.T c.sc.lines c.m0.dmem d.dmem ∧
    (∀ b ∈ gPowBlocks d.dmem, OffScratchAt d.dmem c.T c.sc.tbs c.sc.off b) ∧ UsizeAt d.dmem (off c.ctx 96) c.n ∧ (∀ w ∈ c.a.windows, w.2 = 0 ∨ w.2 = c.a.height) ∧
    ∀ i (h : i < c.a.windows.length), c.a.windows[i].2 = c.a.height →
      KsAt d.dmem c.a.windows[i].1 ((c.kind.fill (c.a.ctx c.kind) c.a.out).getD i #[]).toList

end

section
variable [Host]

/-- **A fill's dispatch**, its code at `k`, its frame `O`: from `__tls_get_addr`'s return (`cT`, with the facts `P`)
to a stop or the dispatch's end (`cD`) with `DoneP`. -/
def FillDisp (k : Nat) (O : Offs) (cT cD : Cut2) (c : Call) (P : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g st, At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT P g st →
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => True) cD (DoneP c) g' st') st

/-- **The return** from the dispatch's end: a `ret` leaf of a walk that writes nothing. -/
theorem fill_exit {k : Nat} {O : Offs} {c : Call} {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => True) A (DoneP c) g st)
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk O.fsz A.toCut S (.var 16) [] = true) :
    st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧
      TableFillPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.tb c.sc c.kind c.a c.m0 st'.data := by
  obtain ⟨h1, h2, h3, -⟩ := At2.exit hA hm hpc hok
  have hww : writesWithin S [] = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hso := hm.sameOutside_within hA.wf hww
  have heq : st'.data.dmem = st.data.dmem :=
    Std.ExtHashMap.ext_getElem? fun p => by
      rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
      exact hso p fun ⟨_, hq, _⟩ => by cases hq
  obtain ⟨hdf, σ', lines', hrt, hsame, hit, hgt, hfresh, hosc, hfl, hwl, hks⟩ := hA.p
  refine ⟨h1, h2, σ', ⟨lines', ?_, h3, hm.df.trans hdf, ?_⟩, ?_⟩
  · unfold DispatchRt at hrt ⊢
    rw [heq]; exact hrt
  · unfold FillW at hsame
    rw [heq]; exact hsame
  · rw [heq]; exact ⟨hit, hgt, hfresh, hosc, hfl, hwl, hks⟩

end

end

end ProverAsm.Layout.TableFill
