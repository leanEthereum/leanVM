module

public import ProverAsm.Layout.X64.Build.S4Call
public import ProverAsm.Layout.X64.Build.S4Table0
public import ProverAsm.Layout.X64.Build.S4Table1
public import ProverAsm.Layout.X64.Build.S4Table2
public import ProverAsm.Layout.X64.Build.S4Table3
public import ProverAsm.Layout.X64.Build.S4Table4
public import ProverAsm.Layout.X64.Build.S4Table5
public import ProverAsm.Model.Witness.Columns.SplitApart

/-!
# The tables' loop (S4): from its start to D4's

`s4_run`: from S4's start (`c4`, `PD4`) the run reaches D4's start (`c5`) with the model's buffers after the six
tables' fills (`PF2` at `t = 6`), or stops. Each table's fill call, from `cPd t` to `cFl t`, is `FillStep4`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (keccakIn keccakOut)

set_option Elab.async false

@[expose] public section

/-- **Table `t < 6`'s walks** each pass their leaf checks. -/
theorem wkT_ok {t : Nat} (ht : t < 6) :
    leavesOk (run code jt cuts4 (cH t).i (cH t).S) (leafS4Ok t (cH t)) = true ∧
      leavesOk (run code jt cuts4 (cN t).i (cN t).S) (leafS4Ok t (cN t)) = true ∧
      leavesOk (run code jt cuts4 (cPd t).i (cPd t).S) (leafS4Ok t (cPd t)) = true ∧
      leavesOk (run code jt cuts4 (cFl t).i (cFl t).S) (leafS4Ok t (cFl t)) = true ∧
      leavesOk (run code jt cuts4 (cRf t).i (cRf t).S) (leafS4Ok t (cRf t)) = true := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨wkH0_ok, wkN0_ok, wkP0_ok, wkFl0_ok, wkR0_ok⟩
  · exact ⟨wkH1_ok, wkN1_ok, wkP1_ok, wkFl1_ok, wkR1_ok⟩
  · exact ⟨wkH2_ok, wkN2_ok, wkP2_ok, wkFl2_ok, wkR2_ok⟩
  · exact ⟨wkH3_ok, wkN3_ok, wkP3_ok, wkFl3_ok, wkR3_ok⟩
  · exact ⟨wkH4_ok, wkN4_ok, wkP4_ok, wkFl4_ok, wkR4_ok⟩
  · exact ⟨wkH5_ok, wkN5_ok, wkP5_ok, wkFl5_ok, wkR5_ok⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf Sp : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R R₂ : RtState → MachineData → Prop} {M : Model4}

/-- **Table `t`'s fill** (`fill` at 2112, back at 2113), as S4 needs it: from `cPd t` to `cFl t`, the buffers
stepping to `fillTable`'s of table `t` (`PFl`), or a stop. -/
def FillStep4 (k : Nat) (S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) : Prop :=
  ∀ t < 6, ∀ (g : Nat → BitVec 64) (st : MachineState),
    At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st →
    Eventually (step1 Host.exe) (fun st2 => (∃ g',
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cFl t)
        (PFl R₂ σs T sc pool wp k tb m0 (tkB a) M t) g' st2 ∧ Keep4 g st.data g' st2.data) ∨ AtStop st2) st

/-- **What each table's fill call needs** at `cPd t` that S4's cuts do not carry, the runtime along `RunG`:
`g_powers`' buffer, if any, a block handed out along the fragment, and `Ctx4`. -/
def FillCtx4 (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (tb : BitVec 64) (a : BuildArgs) (m0 : MachineData) (M : Model4) : Prop :=
  ∀ t < 6, ∀ (g : Nat → BitVec 64) (st : MachineState),
    At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd (RunG rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 (tkB a) M t) g st →
    (∀ σ, RunD rt σs T pool wp cell sc m0 (tkB a) σ st.data →
      g 26 = 0 ∨ FreshB σs T sc (tkB a) σ m0 (g 22, 8 * (g 26).toNat) st.data) ∧ Ctx4 a M t m0 g st.data

/-- `BuildPre`'s `KECCAK` input lanes' columns (91 to 115) unplaced. -/
theorem lanes_none (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) :
    ∀ c, 91 ≤ c → c < 116 → a.layout.placements.getD c none = none :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **The `KECCAK` input lanes' windows are empty** in `build`'s model buffers (`Link4`), their columns unplaced. -/
theorem kin_of_link4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hL : Link4 a M) :
    ∀ t < 6, kindOf t = .keccak → ∀ i, keccakIn ≤ i → i < keccakOut →
      (ProverAsm.Model.Witness.Columns.tableWin M.wins t i).len = 0 := by
  intro t ht hk i h1 h2
  have h5 : t = 5 := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd hk (by decide)
  subst h5
  obtain ⟨-, qLen, b, wins, -, hs, -, hw, -⟩ := hL
  have hIn : ProverAsm.Model.Witness.Columns.keccakBase + keccakIn = 91 := by decide
  have hOut : ProverAsm.Model.Witness.Columns.keccakBase + keccakOut = 116 := by decide
  rw [ProverAsm.Model.Witness.Columns.tableWin, hw,
    show LeanVM.Protocol.Verifier.globalColumnBases.getD 5 0 = ProverAsm.Model.Witness.Columns.keccakBase from rfl]
  exact ProverAsm.Model.Witness.Columns.splitStack_lanes (fun c hc => lanes_none h c (by omega) (by omega)) hs _ _
    ⟨by omega, by omega⟩

/-- **Table `t`'s fill** for each `t < 6` (`cPd_step`), the runtime along S4 `RunG` (`TABLES`' buffers the start's or
off the scratches), `M` `build`'s up to `place` (`Link4`: the windows pairwise apart, each empty or of its table's
height, the `KECCAK` input lanes' empty, the columns `tableFill`'s), from what the cuts do not carry to each fill call
(`FillCtx4`). -/
theorem fillStep4 (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Sl : Nat} (hSl : Sl + 8 ≤ S) (hfs : TableFillSpec rt Sl cell tb sc.off) (htb : sc.tbs 0 = tb)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a)
      (RunD rt σs T pool wp cell sc m0 (tkB a)))
    (hL : Link4 a M) (hctx : FillCtx4 k rt S σs T pool wp cell sc tb a m0 M) :
    FillStep4 k S σs T pool wp sc tb a m0 (RunG rt σs T pool wp cell sc m0 (tkB a)) M := fun t ht g st hA =>
  have hM : ∀ i, M.fill t i = tableFill a.trace a.mem (ProverAsm.Model.Witness.Columns.gPowers a.run.span)
      a.prog (keccakInputsOf a.blocks (stepsOf a)) a.layout.taus.toList t i := fun i => by
    rw [hL.1]
    rfl
  have hwap : ProverAsm.Model.Witness.Columns.WinsApart M.wins := by
    obtain ⟨-, qLen, b, wins, -, hs, -, hw, -⟩ := hL
    rw [hw]
    exact ProverAsm.Model.Witness.Columns.splitStack_winsApart hs _
  cPd_step hp h hS8 hSl hfs htb (runG_ok h hS8 (fun _ hx => tkB_sub hx) hRO₂) ht (wkT_ok ht).2.2.1 hA
    (kin_of_link4 h hL t ht) (fun σ hr => (hctx t ht g st hA).1 σ hr.1) (hctx t ht g st hA).2.2.2.2.1
    (fillCall4_of h hS8 hSl hRO₂ ht hA (hctx t ht g st hA).2 hwap (winsH_of_link4 h.tableVars hL)
      (hctx t ht g st hA).1 hM)

/-- D4's start (`c5`) with the buffers after the six tables' fills and the memory's four windows (`Win5`), what
`X4` reads kept since ghosts `g0` in `d0` (`Keep4`), or a stop. -/
def Done4 (k : Nat) (S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) (g0 : Nat → BitVec 64)
    (d0 : MachineData) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) c5
    (fun g d => PF2 R₂ σs T sc pool wp k tb m0 M 6 g d ∧ Win5 a M g) g st ∧ Keep4 g0 d0 g st.data) ∨ AtStop st

/-- **The tables' loop from table `t`'s head** (`cH t`) to D4's start, what `X4` reads kept since `g0` in `d0`. -/
theorem loop4 (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf) (hSp : Sp + 8 ≤ S) (hpad : PaddingSpec rt Sp)
    (hnc : NCommittedSpec)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    (hfill : FillStep4 k S σs T pool wp sc tb a m0 R₂ M) {g0 : Nat → BitVec 64} {d0 : MachineData} :
    ∀ n t, t + n = 6 → t < 6 → ∀ (g : Nat → BitVec 64) (st : MachineState),
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cH t)
        (PF2 R₂ σs T sc pool wp k tb m0 M t) g st → Keep4 g0 d0 g st.data →
      Eventually (step1 Host.exe) (Done4 k S σs T pool wp sc tb a m0 R₂ M g0 d0) st := by
  intro n
  induction n with
  | zero => intro t h0 ht; omega
  | succ n ih =>
    intro t htn ht g st hA hK
    obtain ⟨wH, wN, wP, wFl, wR⟩ := wkT_ok ht
    -- the next table's head, or D4's start
    have next : ∀ (gm : Nat → BitVec 64) (dm : MachineData), Keep4 g0 d0 gm dm → ∀ st2, (t < 5 ∧ ∃ g',
        At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cH (t + 1))
          (PF2 R₂ σs T sc pool wp k tb m0 M (t + 1)) g' st2 ∧ Keep4 gm dm g' st2.data) ∨
        (t = 5 ∧ ∃ g', At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
          (fun _ _ => False) c5 (fun g d => PF2 R₂ σs T sc pool wp k tb m0 M (t + 1) g d ∧ Win5 a M g) g' st2 ∧
          Keep4 gm dm g' st2.data) ∨
        AtStop st2 →
        Eventually (step1 Host.exe) (Done4 k S σs T pool wp sc tb a m0 R₂ M g0 d0) st2 := by
      rintro gm dm hKm st2 (⟨ht5, g2, hA2, hK2⟩ | ⟨rfl, g2, hA2, hK2⟩ | hs)
      · exact ih (t + 1) (by omega) (by omega) g2 st2 hA2 (hKm.trans hK2)
      · exact .done _ (.inl ⟨g2, hA2, hKm.trans hK2⟩)
      · exact .done _ (.inr hs)
    refine (cH_step hp h hS8 hnc hRO₂ ht wH hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1, hK1⟩ | hs
    swap
    · exact .done _ (.inr hs)
    refine (cN_step hp h hS8 hSp hpad hRO₂ ht wN hA1).bind fun st2 h2 => ?_
    rcases h2 with ⟨g2, hA2, hK2⟩ | hs
    swap
    · exact .done _ (.inr hs)
    refine (hfill t ht g2 st2 hA2).bind fun st3 h3 => ?_
    rcases h3 with ⟨g3, hA3, hK3⟩ | hs
    swap
    · exact .done _ (.inr hs)
    have hK03 := ((hK.trans hK1).trans hK2).trans hK3
    refine (cFl_step hp h hS8 hSf hfree hRO₂ ht wFl hA3).bind fun st4 h4 => ?_
    rcases h4 with ⟨g4, hA4, hK4⟩ | h4
    · exact (cRf_step hp h hS8 hRO₂ wR hA4).bind (next g4 st4.data (hK03.trans hK4))
    · exact next g3 st3.data hK03 st4 h4

/-- **S4**: from its start (`c4`) to D4's (`c5`), the `Blocks`' buffer freed (`FreesTo`, from `R` to `R₂`), the
buffers after the six tables' fills, what `X4` reads kept, or a stop. -/
theorem s4_run (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf) (hSp : Sp + 8 ≤ S) (hpad : PaddingSpec rt Sp)
    (hnc : NCommittedSpec) (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hFT : FreesTo rt S σs T sc m0 (a.blocksBuf, 200 * a.blocksCap) R R₂) (hRR : ∀ σ d, R σ d → R₂ σ d)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    (hfill : FillStep4 k S σs T pool wp sc tb a m0 R₂ M)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
      (PD4 R σs T sc pool wp k tb m0 M) g st) :
    Eventually (step1 Host.exe) (Done4 k S σs T pool wp sc tb a m0 R₂ M g st.data) st := by
  refine (c4_step hp h hS8 hSf hfree hRO hA).bind fun st1 h1 => ?_
  rcases h1 with ⟨g1, hA1, hK1⟩ | hs
  swap
  · exact .done _ (.inr hs)
  refine (cF1_step hp h hS8 hSf hfree hRO hFT hRR hA1).bind fun st2 h2 => ?_
  rcases h2 with ⟨g2, hA2, hK2⟩ | hs
  swap
  · exact .done _ (.inr hs)
  refine (cF2_step hp h hS8 hRO₂ hA2).bind fun st3 h3 => ?_
  rcases h3 with ⟨g3, hA3, hK3⟩ | hs
  · exact loop4 hp h hS8 hSf hfree hSp hpad hnc hRO₂ hfill 6 0 rfl (by omega) g3 st3 hA3
      ((hK1.trans hK2).trans hK3)
  · exact .done _ (.inr hs)

/-- **S4 along `RunG`**: from its start (`c4`) with `RunD` and no block given back, `TABLES` kept since the start
(`TabKeep`) and its buffers the start's or off the scratches (`GbOff`), to D4's start with the buffers after the six
tables' fills, the memory's four windows (`Win5`) and `TABLES` kept, `RunD` with the `Blocks`' buffer given back,
what `X4` reads kept (`Keep4`); or a stop. The tables' fill calls (`FillStep4`) are along `RunG`, whose `GbOff` they
need. -/
theorem s4_runG (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf) (hSp : Sp + 8 ≤ S) (hpad : PaddingSpec rt Sp)
    (hnc : NCommittedSpec)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] (RunD rt σs T pool wp cell sc m0 []))
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a)
      (RunD rt σs T pool wp cell sc m0 (tkB a)))
    (hfill : FillStep4 k S σs T pool wp sc tb a m0 (RunG rt σs T pool wp cell sc m0 (tkB a)) M)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
      (fun g d => PD4 (RunD rt σs T pool wp cell sc m0 []) σs T sc pool wp k tb m0 M g d ∧ TabKeep m0 d ∧
        GbOff T sc m0 d) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 8
      (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) c5
      (fun g d => PF2 (RunD rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 M 6 g d ∧ Win5 a M g ∧
        TabKeep m0 d) g' st2 ∧ Keep4 g st.data g' st2.data) ∨ AtStop st2) st := by
  have hnil : ∀ x ∈ ([] : List (BitVec 64 × Nat)), x ∈ a.taken := fun _ h => absurd h List.not_mem_nil
  obtain ⟨⟨hPR, h165⟩, hkp, hgb⟩ := hA.p
  have hA' : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
      (PD4 (RunG rt σs T pool wp cell sc m0 []) σs T sc pool wp k tb m0 M) g st :=
    { hA with p := ⟨PR.step hPR (fun _ _ => rfl) rfl (fun _ h => h) fun _ hr => ⟨⟨hr.1, hgb, hkp⟩, hr.2⟩, h165⟩ }
  refine (s4_run hp h hS8 hSf hfree hSp hpad hnc (runG_ok h hS8 hnil hRO) (freesTo_runG h hS8 (freesTo_runD h hS8))
    (fun _ _ hr => ⟨RunD.mono (fun _ h => absurd h List.not_mem_nil) hr.1, hr.2⟩)
    (runG_ok h hS8 (fun _ hx => tkB_sub hx) hRO₂) hfill hA').mono fun st2 h2 => ?_
  rcases h2 with ⟨g2, hA2, hK2⟩ | hs
  swap
  · exact .inr hs
  refine .inl ?_
  obtain ⟨⟨hPR2, h1652⟩, hw5⟩ := hA2.p
  obtain ⟨⟨⟨-, σ, hr, -⟩, -⟩, -⟩ := id hPR2
  exact ⟨g2, { hA2 with p := ⟨⟨PR.step hPR2 (fun _ _ => rfl) rfl (fun _ h => h) fun _ hr => ⟨hr.1.1, hr.2⟩, h1652⟩,
    hw5, hr.1.2.2⟩ }, hK2⟩

end

end

end ProverAsm.Layout.X64.Build
