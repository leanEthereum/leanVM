module

public import ProverAsm.Layout.X64.Build.S4
public import ProverAsm.Layout.X64.Build.S6Cuts
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Heavy

/-!
# The build fragment's contract (`BuildSpec`), from its segments

`build_spec`: `BuildSpec` at `prove_execution`'s placement (directive `118` to `2656`, `proveBuildLoc`), from

- **the segments before S4** (`Early`, S1 to D3): from `BuildPre` at the start, S4's start `c4` with D4's facts
  (`PD4`, the runtime `RunD` with no block given back, the model's buffers `M`), or a stop;
- **S4** (`s4_run`, proved), its tables' fill calls (`FillStep4`) a hypothesis;
- **D4 to S6** (`Rest`): from D4's start `c5` with the buffers after the six tables' fills, the steps of D4 (`c5`
  to S5's start `c6`), S5 (to the counters' dispatch `cT5`), D5 (to S6's start `c7`) and S6 (to the stop `c8`),
  each a `Seg` between facts `P6`, `PT5`, `P7`, `P8`, and at `c8` the build's result (`AtEnd`);
- the workers' scratch cells apart from the GOT slots (`hcg`, which `RunD`'s runtime facts read).

The hypotheses are the segments not yet proved, in the shapes their proofs give.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host]

/-- The outer memory from D4 on: S4's (`OutF`). -/
abbrev OutE (S : Nat) (σs : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (tb : BitVec 64)
    (m0 : MachineData) (a : BuildArgs) : BitVec 64 → Prop :=
  OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a

/-- **A segment from `A` with facts `P` to `B` with facts `Q`**, or a stop. -/
def Seg (k S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64) (a : BuildArgs)
    (m0 : MachineData) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g st, At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False) A P g st →
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False)
      B Q g st2) ∨ AtStop st2) st

/-- **The build's result at the stop** (`c8`) with the facts `P8`. -/
def AtEnd (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData) (P8 : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g st, At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False) c8 P8 g st →
    BuildPost rt S σs T pool wp cell tb sc proveBuildLoc a m0 st.data

/-- **D4 to S6**: from D4's start with the buffers after the six tables' fills (`M`, the runtime `R₂`), the four
segments' steps and the result at the stop. -/
def Rest (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) : Prop :=
  ∃ P6 PT5 P7 P8,
    Seg k S σs T pool wp sc tb a m0 c5 (fun g d => PF2 R₂ σs T sc pool wp k tb m0 M 6 g d ∧ Win5 a M g) c6 P6 ∧
    Seg k S σs T pool wp sc tb a m0 c6 P6 cT5 PT5 ∧ Seg k S σs T pool wp sc tb a m0 cT5 PT5 c7 P7 ∧
    Seg k S σs T pool wp sc tb a m0 c7 P7 c8 P8 ∧ AtEnd k rt S σs T pool wp cell tb sc a m0 P8

/-- **The segments before S4** (S1 to D3): from the start, `c4` with D4's facts, the runtime with no block given
back, for some model's buffers `M`; or a stop. -/
def Early (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (m0 : MachineData) : Prop :=
  Eventually (step1 Host.exe) (fun st => (∃ g M, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
    (fun _ _ => False) c4 (PD4 (RunD rt σs T pool wp cell sc m0 []) σs T sc pool wp k tb m0 M) g st) ∨ AtStop st)
    ⟨m0, Host.addrOf (k + 118)⟩

/-- **D4 to S6 give the build's result**: from `c5`, the stop with `BuildPost`, or a stop. -/
theorem rest_run {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {R₂ : RtState → MachineData → Prop} {M : Model4}
    (hR : Rest k rt S σs T pool wp cell tb sc a m0 R₂ M) {st : MachineState}
    (hD : Done4 k S σs T pool wp sc tb a m0 R₂ M st) :
    Eventually (step1 Host.exe) (fun st2 => (st2.pc = Host.addrOf (k + 2656) ∧
      BuildPost rt S σs T pool wp cell tb sc proveBuildLoc a m0 st2.data) ∨ AtStop st2) st := by
  obtain ⟨P6, PT5, P7, P8, h4, h5, h5d, h6, hE⟩ := hR
  rcases hD with ⟨g, hA⟩ | hs
  · refine (h4 g st hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1⟩ | hs
    swap
    · exact .done _ (.inr hs)
    refine (h5 g1 st1 hA1).bind fun st2 h2 => ?_
    rcases h2 with ⟨g2, hA2⟩ | hs
    swap
    · exact .done _ (.inr hs)
    refine (h5d g2 st2 hA2).bind fun st3 h3 => ?_
    rcases h3 with ⟨g3, hA3⟩ | hs
    swap
    · exact .done _ (.inr hs)
    refine (h6 g3 st3 hA3).bind fun st4 h4 => ?_
    rcases h4 with ⟨g4, hA4⟩ | hs
    · exact .done _ (.inl ⟨hA4.pc, hE g4 st4 hA4⟩)
    · exact .done _ (.inr hs)
  · exact .done _ (.inr hs)

/-- **The build's contract** at `prove_execution`'s placement, from the segments not yet proved (`Early`, the tables'
fills `FillStep4`, `Rest`) and the scratch cells apart from the GOT slots. -/
theorem build_spec {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sj Sl Sb Sp Sf Ss : Nat}
    {cell tb : BitVec 64} {off : Nat}
    (hearly : ∀ σs T pool wp sc a m0, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      Early k rt S σs T pool wp cell tb sc m0)
    (hcg : ∀ σs T pool wp (sc : Scratches) a m0, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      ∀ i < T, GotApart (scratchCell (sc.tbs i) sc.off) scratchCellBytes)
    (hfill : ∀ σs T pool wp sc a m0 M, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      FillStep4 k S σs T pool wp sc tb a m0 (RunD rt σs T pool wp cell sc m0 (tkB a)) M)
    (hrest : ∀ σs T pool wp sc a m0 M, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      Rest k rt S σs T pool wp cell tb sc a m0 (RunD rt σs T pool wp cell sc m0 (tkB a)) M) :
    BuildSpec rt S Sj Sl Sb Sp Sf Ss cell tb off (Host.addrOf (k + 118)) (Host.addrOf (k + 2656)) proveBuildLoc := by
  intro hSb hSj hSp _ _ hC _ _ _ _ _ _ _ hnc hpad _ _ σs T pool wp sc a _ _ m0 h
  have hS8 : 8 ≤ S := by omega
  have hfree : FreeSpec rt Sj := by unfold Contracts at hC; exact hC.2.2.2.2.2.2.2.2.1
  have hSf : Sj + 8 ≤ S := by omega
  have htk0 : ∀ x ∈ ([] : List (BitVec 64 × Nat)), x ∈ a.taken := fun _ h => absurd h List.not_mem_nil
  have hRO := runD_ok h hS8 htk0 (hcg _ _ _ _ _ _ _ h)
  have hRO₂ := runD_ok h hS8 (fun _ hx => tkB_sub hx) (hcg _ _ _ _ _ _ _ h)
  refine (hearly σs T pool wp sc a m0 h).bind fun st1 h1 => ?_
  rcases h1 with ⟨g, M, hA⟩ | hs
  · exact (s4_run hp h hS8 hSf hfree hSp hpad hnc hRO (freesTo_runD h hS8)
      (fun _ _ hr => RunD.mono (fun _ hx => absurd hx List.not_mem_nil) hr) hRO₂
      (hfill σs T pool wp sc a m0 M h) hA).bind fun st2 h2 => rest_run (hrest σs T pool wp sc a m0 M h) h2
  · exact .done _ (.inr hs)

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.build_spec
