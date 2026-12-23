module

public import ProverAsm.Layout.X64.Build.End
public import ProverAsm.Layout.X64.Build.Win5
public import ProverAsm.Layout.X64.Build.RunG
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Heavy

/-!
# The build fragment's contract (`BuildSpec`), from its segments

`build_spec`: `BuildSpec` at `prove_execution`'s placement (directive `118` to `2656`, `proveBuildLoc`), from

- **the segments before S4** (`Early`, S1 to D3): from `BuildPre` at the start, S4's start `c4` with D4's facts
  (`PD4`, the runtime `RunD` with no block given back, the model's buffers `M`), `g_powers`' buffer and the buffers'
  headers (`X4`), `M` `build`'s up to `place` (`Link4`), or a stop;
- **S4** (`S4X`): from `c4` with those facts, D4's start `c5` with the buffers after the six tables' fills, `X4`
  and `TABLES` kept (`TabKeep`), or a stop: `s4X`, from `s4_runG` (proved) whose steps keep what `X4` reads
  (`Keep4`), its tables' fill calls `fillStep4`; what those calls need that S4's cuts do not carry (`FillCtx4`) and
  the workers' cells apart from the GOT slots (`RunD`'s `RunOk`) are hypotheses;
- **D4 to S6** (`Rest`): from `c5`, the steps of D4 (`c5` to S5's start `c6`, a `SegF`: outer memory S4's, widened at `c6`), S5 (to the counters' dispatch
  `cT5`), D5 (to S6's start `c7`) and S6 (to the stop `c8`), each a `Seg` between facts `P6`, `PT5`, `P7` and
  `P8`, whose state at `c8` is the build's result (`atEnd`, proved);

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

/-- **A segment from `A` with facts `P` to `B` with facts `Q`**, or a stop. -/
def Seg (k S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64) (a : BuildArgs)
    (m0 : MachineData) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g st, At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False) A P g st →
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False)
      B Q g st2) ∨ AtStop st2) st

/-- **D4's segment**: as `Seg`, the outer memory S4's (`OutF`). -/
def SegF (k S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64) (a : BuildArgs)
    (m0 : MachineData) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g st, At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A P g st →
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel)
      m0 a) (fun _ _ => False) B Q g st2) ∨ AtStop st2) st

/-- **D4 to S6**: from D4's start with the buffers after the six tables' fills (`M`, the runtime `R₂`), the four
segments' steps and the result at the stop. -/
def Rest (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) : Prop :=
  ∃ P6 PT5 P7,
    (∀ g d, P6 g d → ∃ X b, P4B R₂ X σs T sc pool wp k tb m0 M b g d) ∧
    SegF k S σs T pool wp sc tb a m0 c5
      (fun g d => PF2 R₂ σs T sc pool wp k tb m0 M 6 g d ∧ X4 a M g d ∧ TabKeep m0 d ∧ Win5 a M g) c6 P6 ∧
    Seg k S σs T pool wp sc tb a m0 c6 P6 cT5 PT5 ∧ Seg k S σs T pool wp sc tb a m0 cT5 PT5 c7 P7 ∧
    Seg k S σs T pool wp sc tb a m0 c7 P7 c8 (P8 rt S σs T pool wp cell tb sc a k m0)

/-- **The segments before S4** (S1 to D3): from the start, `c4` with D4's facts, the runtime with no block given
back, and `X4`, for some model's buffers `M` that are `build`'s up to `place`; or a stop. -/
def Early (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData) : Prop :=
  Eventually (step1 Host.exe) (fun st => (∃ g M, Link4 a M ∧
    At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
      (fun g d => PD4 (RunD rt σs T pool wp cell sc m0 []) σs T sc pool wp k tb m0 M g d ∧ X4 a M g d ∧
        TabKeep m0 d ∧ GbOff T sc m0 d) g st) ∨
    AtStop st) ⟨m0, Host.addrOf (k + 118)⟩

/-- D4's start (`c5`) with the buffers after the six tables' fills, `X4`, `TABLES` kept and the first four windows
(`Win5`), or a stop. -/
def Done4X (k : Nat) (S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) (st : MachineState) :
    Prop :=
  (∃ g, At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) c5
    (fun g d => PF2 R₂ σs T sc pool wp k tb m0 M 6 g d ∧ X4 a M g d ∧ TabKeep m0 d ∧ Win5 a M g) g st) ∨
    AtStop st

/-- **S4 carrying `X4` and `TabKeep`**: from `c4` to `Done4X`. -/
def S4X (k : Nat) (S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64)
    (a : BuildArgs) (m0 : MachineData) (R R₂ : RtState → MachineData → Prop) (M : Model4) : Prop :=
  ∀ g st, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
    (fun g d => PD4 R σs T sc pool wp k tb m0 M g d ∧ X4 a M g d ∧ TabKeep m0 d ∧ GbOff T sc m0 d) g st →
    Eventually (step1 Host.exe) (Done4X k S σs T pool wp sc tb a m0 R₂ M) st

/-- **S4 carrying `X4` and `TabKeep`** (`S4X`): `s4_runG`, whose steps keep what `X4` reads (`Keep4`, `X4.keep`). -/
theorem s4X {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sf Sp : Nat} {σs : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {M : Model4}
    (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hSf : Sf + 8 ≤ S)
    (hfree : FreeSpec rt Sf) (hSp : Sp + 8 ≤ S) (hpad : PaddingSpec rt Sp) (hnc : NCommittedSpec)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] (RunD rt σs T pool wp cell sc m0 []))
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a)
      (RunD rt σs T pool wp cell sc m0 (tkB a)))
    (hfill : FillStep4 k S σs T pool wp sc tb a m0 (RunG rt σs T pool wp cell sc m0 (tkB a)) M) :
    S4X k S σs T pool wp sc tb a m0 (RunD rt σs T pool wp cell sc m0 []) (RunD rt σs T pool wp cell sc m0 (tkB a)) M := by
  intro g st hA
  obtain ⟨hPD, hX, hkp, hgb⟩ := hA.p
  refine (s4_runG hp h hS8 hSf hfree hSp hpad hnc hRO hRO₂ hfill (g := g) (st := st)
    { hA with p := ⟨hPD, hkp, hgb⟩ }).mono fun st2 h2 => ?_
  rcases h2 with ⟨g2, hA2, hK⟩ | hs
  · obtain ⟨hPF, hw5, hkp2⟩ := hA2.p
    exact .inl ⟨g2, { hA2 with p := ⟨hPF, hX.keep hK, hkp2, hw5⟩ }⟩
  · exact .inr hs

/-- **D4 to S6 give the build's result**: from `c5`, the stop with `BuildPost`, or a stop. -/
theorem rest_run {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {R₂ : RtState → MachineData → Prop} {M : Model4}
    (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hR : Rest k rt S σs T pool wp cell tb sc a m0 R₂ M) {st : MachineState}
    (hD : Done4X k S σs T pool wp sc tb a m0 R₂ M st) :
    Eventually (step1 Host.exe) (fun st2 => (st2.pc = Host.addrOf (k + 2656) ∧
      BuildPost rt S σs T pool wp cell tb sc proveBuildLoc a m0 st2.data) ∨ AtStop st2) st := by
  obtain ⟨P6, PT5, P7, hP6, h4, h5, h5d, h6⟩ := hR
  rcases hD with ⟨g, hA⟩ | hs
  · refine (h4 g st hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1⟩ | hs
    swap
    · exact .done _ (.inr hs)
    refine (h5 g1 st1 (widenE h hS8 rfl rfl hP6 hA1)).bind fun st2 h2 => ?_
    rcases h2 with ⟨g2, hA2⟩ | hs
    swap
    · exact .done _ (.inr hs)
    refine (h5d g2 st2 hA2).bind fun st3 h3 => ?_
    rcases h3 with ⟨g3, hA3⟩ | hs
    swap
    · exact .done _ (.inr hs)
    refine (h6 g3 st3 hA3).bind fun st4 h4 => ?_
    rcases h4 with ⟨g4, hA4⟩ | hs
    · exact .done _ (.inl ⟨hA4.pc, atEnd h hS8 hA4⟩)
    · exact .done _ (.inr hs)
  · exact .done _ (.inr hs)

/-- **The build's contract** at `prove_execution`'s placement, from the segments not yet proved (`Early`, what S4's
tables' fill calls need that its cuts do not carry `FillCtx4`, the workers' cells apart from the GOT slots, `Rest`);
S4 carrying `X4` and `TabKeep` is `s4X` with `fillStep4`, its `free` the runtime's (`Contracts`). -/
theorem build_spec {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sj Sl Sb Sp Sf Ss : Nat}
    {cell tb : BitVec 64} {off : Nat}
    (hearly : ∀ σs T pool wp sc a m0, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      Early k rt S σs T pool wp cell tb sc a m0)
    (hcg : ∀ σs T pool wp sc a m0, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      ∀ i < T, GotApart (scratchCell (sc.tbs i) sc.off) scratchCellBytes)
    (hctx : ∀ σs T pool wp sc a m0 M, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 → Link4 a M →
      FillCtx4 k rt S σs T pool wp cell sc tb a m0 M)
    (hrest : ∀ σs T pool wp sc a m0 M, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 → Link4 a M →
      Rest k rt S σs T pool wp cell tb sc a m0 (RunD rt σs T pool wp cell sc m0 (tkB a)) M) :
    BuildSpec rt S Sj Sl Sb Sp Sf Ss cell tb off (Host.addrOf (k + 118)) (Host.addrOf (k + 2656)) proveBuildLoc := by
  intro hSb hSj hSp hSf _ hC _ _ _ _ _ _ _ hnc hpad hTF _ σs T pool wp sc a htb hoff m0 h
  have hS8 : 8 ≤ S := by omega
  have hcg' := hcg σs T pool wp sc a m0 h
  refine (hearly σs T pool wp sc a m0 h).bind fun st1 h1 => ?_
  rcases h1 with ⟨g, M, hL, hA⟩ | hs
  · exact (s4X hp h hS8 (by omega : Sj + 8 ≤ S) hC.2.2.2.2.2.2.2.2.1 hSp hpad hnc
      (runD_ok h hS8 (fun _ h => absurd h List.not_mem_nil) hcg') (runD_ok h hS8 (fun _ hx => tkB_sub hx) hcg')
      (fillStep4 hp h hS8 hSf (hoff ▸ hTF) htb (runD_ok h hS8 (fun _ hx => tkB_sub hx) hcg') hL
        (hctx σs T pool wp sc a m0 M h hL)) g st1 hA).bind fun st2 h2 =>
      rest_run h hS8 (hrest σs T pool wp sc a m0 M h hL) h2
  · exact .done _ (.inr hs)

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.build_spec
