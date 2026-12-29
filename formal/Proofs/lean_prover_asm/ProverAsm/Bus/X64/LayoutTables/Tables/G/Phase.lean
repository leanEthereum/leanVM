module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Pair
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Named
public import ProverAsm.Bus.X64.LayoutTables.Tables.HExit

/-!
# `tables`' phase G, and from it to the return

The steps of phase G in order (`phaseG1` to `phaseG3`), then `gPr` as the drops' entry, the drops and phase H
(`phaseG`): from `gF` to the return, or a stop entry.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sn Sc Sp Sa Sl Sd Sb Sm Sk Sx Sq : Nat} {σ0 : RtState}
  {m0 : MachineData}

/-- **Phase G to `state_derived`**, from `gF` to `gS`: `named`, the two `cols`, the next `pc` and `fp`, JUMP's
`Flushes`' first row. -/
theorem phaseG1 (hp : Placed code k) (hnamed : NamedSpec rt Sn) (hSn : namedStack Sn + 2064 ≤ S) (hc9 : ColsSpec 9 Sc)
    (hc5 : ColsSpec 5 Sc) (hSc : Sc + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hprod : ProdSpec rt Sp)
    (hSp : Sp + 2064 ≤ S) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 2064 ≤ S) (hcol : ColSpec rt Sl)
    (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd) (hSd : Sd + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gF (GFacts rt σ0 m0 0 {} []) g st) :
    Eventually (step1 Host.exe)
    (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gS (GFacts rt σ0 m0 14 rS []) g' st') st := by
  refine Eventually.bind (gF_step hp hnamed hSn hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gN_step hp hc9 hSc hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gC9_step hp hc5 hSc hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gC5_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM1_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM2_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB2_step hp hprod hSp hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gP_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gA1_step hp hcol hSl hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gL1_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gA2_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM3_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB3_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM4_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB4_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM5_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB5_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM6_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB6_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD2_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gA3_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM7_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB7_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM8_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB8_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD3_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact gA4_step hp hsd hSd hpre hA

/-- **Phase G's `bytecode` and `memory_cols`**, from `gS` to `gMC3`: JUMP's `Flushes`' next four rows. -/
theorem phaseG2 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hbc : BytecodeSpec rt Sb)
    (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hmc : MemoryColsSpec rt Sm) (hSm : memoryColsStack Sm 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gS (GFacts rt σ0 m0 14 rS []) g st) :
    Eventually (step1 Host.exe)
    (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gMC3 (GFacts rt σ0 m0 14 rMC3 []) g' st') st := by
  refine Eventually.bind (gS_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM9_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB9_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM10_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB10_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM11_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB11_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD4_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM12_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB12_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM13_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB13_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD5_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM14_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB14_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM15_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB15_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD6_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM16_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB16_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD7_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM17_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB17_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gV_step hp hbc hSb hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gBC_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM18_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB18_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM19_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB19_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD8_step hp hmc hSm hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gMC1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM20_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB20_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM21_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB21_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD9_step hp hmc hSm hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gMC2_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM22_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB22_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM23_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB23_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  exact gD10_step hp hmc hSm hpre hA

/-- **Phase G's `constraints`**, from `gMC3` to `gPr`: JUMP's `Flushes`' last row, the four temporaries. -/
theorem phaseG3 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hadd : FormAddSpec rt Sa)
    (hSa : formAddStack Sa + 2064 ≤ S) (hcl : Clone.CloneSubtreeSpec rt Sk) (hSk : Clone.cloneStack Sk 0 + 2064 ≤ S)
    (hcc : ConcatFormsSpec rt Sx) (hSx : concatFormsStack Sx 0 + 2064 ≤ S) (hpair : PairSpec rt Sq)
    (hSq : Sq + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gMC3 (GFacts rt σ0 m0 14 rMC3 []) g st) :
    Eventually (step1 Host.exe)
    (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gPr (GFacts rt σ0 m0 14 rPr []) g' st') st := by
  refine Eventually.bind (gMC3_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM24_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB24_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM25_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB25_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM26_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB26_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD11_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM27_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB27_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM28_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB28_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD12_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gA5_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM29_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB29_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM30_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB30_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD13_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM31_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB31_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM32_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB32_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD14_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gA6_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gV2_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM33_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB33_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gD15_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM34_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB34_step hp hcl hSk hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gK_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gV3_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM35_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB35_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM36_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB36_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gV4_step hp hcc hSx hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gC1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM37_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB37_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gM38_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (gB38_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (gV5_step hp hcc hSx hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact gC2_step hp hpair hSq hpre hA

/-- **From phase G to the return**: phase G, the drops and phase H, from `gF` to the return or a stop entry. -/
theorem phaseG (hp : Placed code k) (hnamed : NamedSpec rt Sn) (hSn : namedStack Sn + 2064 ≤ S)
    (hc9 : ColsSpec 9 Sc) (hc5 : ColsSpec 5 Sc) (hSc : Sc + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S) {Sg : Nat} (hdrop : DropFormsSpec rt Sg)
    (hSg : Sg + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 2064 ≤ S)
    (hcol : ColSpec rt Sl) (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd) (hSd : Sd + 2064 ≤ S)
    (hbc : BytecodeSpec rt Sb) (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hmc : MemoryColsSpec rt Sm)
    (hSm : memoryColsStack Sm 0 + 2064 ≤ S) (hcl : Clone.CloneSubtreeSpec rt Sk)
    (hSk : Clone.cloneStack Sk 0 + 2064 ≤ S) (hcc : ConcatFormsSpec rt Sx) (hSx : concatFormsStack Sx 0 + 2064 ≤ S)
    (hpair : PairSpec rt Sq) (hSq : Sq + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gF (GFacts rt σ0 m0 0 {} []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (phaseG1 hp hnamed hSn hc9 hc5 hSc hmal hSr hprod hSp hadd hSa hcol hSl hsd hSd hpre hS hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (phaseG2 hp hmal hSr hbc hSb hmc hSm hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (phaseG3 hp hmal hSr hadd hSa hcl hSk hcc hSx hpair hSq hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  obtain ⟨t₁, t₂, t₃, t₄, hok, hA⟩ := gPr_dPair hpre hS hA
  refine Eventually.bind (drops hp hdrop hSg hfree hSr hpre hok hA) fun st ⟨g, hA⟩ => ?_
  exact phaseH hp hmal hset hSr hpre hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
