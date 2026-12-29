module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OVec
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Memory
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts

/-!
# `tables`' phase B: value slot cell 3

The walks of slot 3's body (`SCuts`) and its steps (`SlotKit`), from the loop's head `slotH 3` to `vM`. Its
limbs are `prod 81 99 0` and `constant 0`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wSH3 := run code jt cutsBSo (slotH 3).i (withRo (slotH 3) valueAtW).S

theorem sH3_ok : wSH3.S0.reg .rsp = some (.ptr 0 0) ∧ wSH3.S0.reg .rdi = some (.lit 78) ∧
    wSH3.S0.reg .rsi = some (.lit 82) ∧ wSH3.S0.reg .rdx = some (.lit 0) ∧
    callOk2 [] [(.rax, 140), (.rdx, 141)] [] (slotH 3) (sV1v 3) (slotH 3).rs.length wSH3.S0 [(0, 0, 2064)] [] []
      = true ∧
    ((slotH 3).dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [(.rax, 140), (.rdx, 141)] []) (slotH 3)
      (sV1v 3)) = true ∧ Std0 (slotH 3) = true ∧ Std0 (sV1v 3) = true ∧
    (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSH3.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wSV13 := run code jt cutsBSo (sV1 3).i (withRo (sV1 3) []).S

theorem sV13_ok : wSV13.S0.reg .rsp = some (.ptr 0 0) ∧ wSV13.S0.reg .rdi = some (.lit 86) ∧
    wSV13.S0.reg .rsi = some (.lit 82) ∧ wSV13.S0.reg .rdx = some (.lit 0) ∧
    callOk2 [] [(.rax, 142), (.rdx, 143)] [] (sV1 3) (sV2v 3) (sV1 3).rs.length wSV13.S0 [(0, 0, 2064)] [] []
      = true ∧
    ((sV1 3).dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [(.rax, 142), (.rdx, 143)] []) (sV1 3)
      (sV2v 3)) = true ∧ Std0 (sV1 3) = true ∧ Std0 (sV2v 3) = true ∧
    (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSV13.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wSV23 := run code jt cutsBSo (sV2 3).i (sV2 3).S

theorem SV23_ok : wSV23.S0.reg .rsp = some (.ptr 0 0) ∧ wSV23.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 144)] [] (sV2 3) (sM1 3) (sV2 3).rs.length wSV23.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sV2 3).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 144)] []) (sV2 3) (sM1 3) (sV2 3).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSV23.S0 0 q.1 q.2) = true ∧
    ((([] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sV2 3) wSV23.S0 o o) = true ∧
    Std0 (sV2 3) = true ∧ Std0 (sM1 3) = true ∧ BornG (sV2 3) = true ∧ LabsOk (sV2 3) = true := by
  decide +kernel

sym_walk wSM13 := run code jt cutsBSo (sM1 3).i (sM1 3).S

theorem SM13_ok : edgeOk2 [] (sM1 3) (sB1 3) (sM1 3).rs.length wSM13.S1 [] = true ∧
    writesWithin wSM13.S1 [] = true ∧ Std0 (sM1 3) = true ∧ Std0 (sB1 3) = true ∧
    BornG (sM1 3) = true ∧ (sM1 3).rs.length ∈ (sB1 3).born ∧
    (∀ q ∈ (sM1 3).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM1 3).dirty, q ∈ (sB1 3).dirty) ∧
    LabsOk (sM1 3) = true := by
  decide +kernel

sym_walk wSB13 := run code jt cutsBSo (sB1 3).i (sB1 3).S

theorem SB13_ok : edgeOk2 [(144, .ptr 50 0)] (sB1 3) (sC1c 3) 50 wSB13.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB13.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB1 3).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [(144, .ptr 50 0)] [] (sB1 3) (sC1c 3) 50) = true ∧
    limG [(144, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSB13.S0 0 q.1 q.2) = true ∧
    Std0 (sB1 3) = true ∧ Std0 (sC1c 3) = true ∧ LabsOk (sB1 3) = true := by
  decide +kernel

sym_walk wSC13 := run code jt cutsBSo (sC1c 3).i (sC1c 3).S

theorem SC13_ok : wSC13.S0.reg .rsp = some (.ptr 0 0) ∧ wSC13.S0.reg .rdi = some (.lit 16) ∧
    callOk2 [] [(.rax, 48)] [] (sC1c 3) (sK1 3) (sC1c 3).rs.length wSC13.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sC1c 3).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 48)] []) (sC1c 3) (sK1 3) (sC1c 3).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSC13.S0 0 q.1 q.2) = true ∧
    Std0 (sC1c 3) = true ∧ Std0 (sK1 3) = true ∧ BornG (sC1c 3) = true ∧ LabsOk (sC1c 3) = true := by
  decide +kernel

sym_walk wSK13 := run code jt cutsBSo (sK1 3).i (sK1 3).S

theorem SK13_ok : edgeOk2 [] (sK1 3) (sY1 3) (sK1 3).rs.length wSK13.S1 [] = true ∧
    writesWithin wSK13.S1 [] = true ∧ Std0 (sK1 3) = true ∧ Std0 (sY1 3) = true ∧
    BornG (sK1 3) = true ∧ (sK1 3).rs.length ∈ (sY1 3).born ∧
    (∀ q ∈ (sK1 3).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sK1 3).dirty, q ∈ (sY1 3).dirty) ∧
    LabsOk (sK1 3) = true := by
  decide +kernel

sym_walk wSY13 := run code jt cutsBSo (sY1 3).i (sY1 3).S

theorem SY13_ok : wSY13.S0.reg .rsp = some (.ptr 0 0) ∧ wSY13.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 49)] [] (sY1 3) (sL1 3) (sY1 3).rs.length wSY13.S0 [(0, 0, 2064), (50, 0, 16)] [] [] = true ∧
    ((sY1 3).dirty ++ [(0, 0, 2064), (50, 0, 16)] ++ []).all
      (coveredP [] (exOf [(.rax, 49)] []) (sY1 3) (sL1 3) (sY1 3).rs.length) = true ∧
    limG [(48, 16)] [(0, 0, 2064), (50, 0, 16)] labsB.length = true ∧
        (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSY13.S0 0 q.1 q.2) = true ∧
    Std0 (sY1 3) = true ∧ Std0 (sL1 3) = true ∧ BornG (sY1 3) = true ∧ LabsOk (sY1 3) = true := by
  decide +kernel

sym_walk wSL13 := run code jt cutsBSo (sL1 3).i (sL1 3).S

theorem SL13_ok : edgeOk2 [] (sL1 3) (sZ1 3) (sL1 3).rs.length wSL13.S1 [] = true ∧
    writesWithin wSL13.S1 [] = true ∧ Std0 (sL1 3) = true ∧ Std0 (sZ1 3) = true ∧
    BornG (sL1 3) = true ∧ (sL1 3).rs.length ∈ (sZ1 3).born ∧
    (∀ q ∈ (sL1 3).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sL1 3).dirty, q ∈ (sZ1 3).dirty) ∧
    LabsOk (sL1 3) = true := by
  decide +kernel

sym_walk wSZ13 := run code jt cutsBSo (sZ1 3).i (sZ1 3).S

theorem SZ13_ok : wSZ13.S0.reg .rsp = some (.ptr 0 0) ∧ wSZ13.S0.reg .rdi = some (.var 144) ∧
    callOk2 [] [] [] (sZ1 3) (sF1 3) (sZ1 3).rs.length wSZ13.S0 [(0, 0, 2064), (51, 0, 544)] [] [] = true ∧
    ((sZ1 3).dirty ++ [(0, 0, 2064), (51, 0, 544)] ++ []).all
      (coveredP [] (exOf [] []) (sZ1 3) (sF1 3) (sZ1 3).rs.length) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
        (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSZ13.S0 0 q.1 q.2) = true ∧
    Std0 (sZ1 3) = true ∧ Std0 (sF1 3) = true ∧ BornG (sZ1 3) = true ∧ LabsOk (sZ1 3) = true := by
  decide +kernel

sym_walk wSF13 := run code jt cutsBSo (sF1 3).i (sF1 3).S

theorem SF13_ok : edgeOk2 [] (sF1 3) (sR1 3) 50 wSF13.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSF13.S0 [(0, 0, 2064)] = true ∧
    ((sF1 3).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sF1 3) (sR1 3) 50) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSF13.S0 0 q.1 q.2) = true ∧
    (formW 88 51 ++ (leafW 51 50 2).take 7 ++ keyW 50 [.lit 81, .lit 99]).all (hasWord (sF1 3) wSF13.S0) = true ∧
    hasLen (sF1 3) wSF13.S0 51 = true ∧
    Std0 (sF1 3) = true ∧ Std0 (sR1 3) = true ∧ LabsOk (sF1 3) = true := by
  decide +kernel

sym_walk wSR13 := run code jt cutsBSo (sR1 3).i (sR1 3).S

theorem SR13_ok : wSR13.S0.reg .rsp = some (.ptr 0 0) ∧ wSR13.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 145)] [] (sR1 3) (sM2 3) (sR1 3).rs.length wSR13.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sR1 3).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 145)] []) (sR1 3) (sM2 3) (sR1 3).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSR13.S0 0 q.1 q.2) = true ∧
    ((([(88, prod 81 99 0)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sR1 3) wSR13.S0 o o) = true ∧
    Std0 (sR1 3) = true ∧ Std0 (sM2 3) = true ∧ BornG (sR1 3) = true ∧ LabsOk (sR1 3) = true := by
  decide +kernel

sym_walk wSM23 := run code jt cutsBSo (sM2 3).i (sM2 3).S

theorem SM23_ok : edgeOk2 [] (sM2 3) (sB2 3) (sM2 3).rs.length wSM23.S1 [] = true ∧
    writesWithin wSM23.S1 [] = true ∧ Std0 (sM2 3) = true ∧ Std0 (sB2 3) = true ∧
    BornG (sM2 3) = true ∧ (sM2 3).rs.length ∈ (sB2 3).born ∧
    (∀ q ∈ (sM2 3).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM2 3).dirty, q ∈ (sB2 3).dirty) ∧
    LabsOk (sM2 3) = true := by
  decide +kernel

sym_walk wSB23 := run code jt cutsBSo (sB2 3).i (sB2 3).S

theorem SB23_ok : edgeOk2 [] (sB2 3) (sR2 3) 50 wSB23.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB23.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB2 3).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (sB2 3) (sR2 3) 50) = true ∧
    limG [(145, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSB23.S0 0 q.1 q.2) = true ∧
    ((([(88, prod 81 99 0)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sB2 3) wSB23.S0 o o) = true ∧
    (formWr 0 112 50 ++ constW 50).all (hasWord (sB2 3) wSB23.S0) = true ∧ wroteLen wSB23.S0 50 = true ∧
    Std0 (sB2 3) = true ∧ Std0 (sR2 3) = true ∧ LabsOk (sB2 3) = true := by
  decide +kernel

sym_walk wSR23 := run code jt cutsBSo (sR2 3).i (sR2 3).S

theorem SR23_ok : edgeOk2 [] (sR2 3) (sP 3) 50 wSR23.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSR23.S0 [(0, 0, 2064)] = true ∧
    ((sR2 3).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sR2 3) (sP 3) 50) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSR23.S0 0 q.1 q.2) = true ∧
    ((([(88, prod 81 99 0), (112, constant 0)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
        (sR2 3) wSR23.S0 o ((fun o => if o = 88 then 872 else 1144) o)) = true ∧
    Std0 (sR2 3) = true ∧ Std0 (sP 3) = true ∧ LabsOk (sR2 3) = true := by
  decide +kernel

sym_walk wSP3 := run code jt cutsBSo (sP 3).i (sP 3).S

theorem SP3_ok : wSP3.S0.reg .rsp = some (.ptr 0 0) ∧ wSP3.S0.reg .rdi = some (.ptr 0 1936) ∧
    wSP3.S0.reg .rsi = some (.var 32) ∧ wSP3.S0.reg .rdx = some (.lit 14) ∧
    wSP3.S0.reg .rcx = some (.lit 1) ∧
    callOk2 [] [] [] (sP 3) (sPd 3) 50 wSP3.S0 [(0, 0, 2064)] [(0, 1936, 1936 + 24)] [] = true ∧
    ((sP 3).dirty ++ [(0, 0, 2064)] ++ [(0, 1936, 1936 + 24)]).all
      (coveredP [] (exOf [] []) (sP 3) (sPd 3) 50) = true ∧
          (({ (rBQ 3) with fs := [(872, prod 81 99 0), (1144, constant 0)] } :
              GRecs).recs.all fun q => untouched wSP3.S0 0 q.1 q.2) = true ∧
    Std0 (sP 3) = true ∧ DirtyG (sP 3) = true ∧ LimG (sP 3) [(0, 0, 2064)] = true ∧
    BornG (sP 3) = true ∧ LabsOk (sP 3) = true ∧ Std0 (sPd 3) = true := by
  decide +kernel

sym_walk wSPd3 := run code jt cutsBSo (sPd 3).i (sPd 3).S

theorem SPd3_ok : wSPd3.S0.reg .rsp = some (.ptr 0 0) ∧ wSPd3.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 146)] [] (sPd 3) (sM3 3) (sPd 3).rs.length wSPd3.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sPd 3).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 146)] []) (sPd 3) (sM3 3) (sPd 3).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQz 3) with fs := [] } : GRecs).recs.all fun q => untouched wSPd3.S0 0 q.1 q.2) = true ∧
    ((([(872, prod 81 99 0), (1144, constant 0), (1936, prod 1 14 1)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sPd 3) wSPd3.S0 o o) = true ∧
    Std0 (sPd 3) = true ∧ Std0 (sM3 3) = true ∧ BornG (sPd 3) = true ∧ LabsOk (sPd 3) = true := by
  decide +kernel

sym_walk wSM33 := run code jt cutsBSo (sM3 3).i (sM3 3).S

theorem SM33_ok : edgeOk2 [] (sM3 3) (sB3 3) (sM3 3).rs.length wSM33.S1 [] = true ∧
    writesWithin wSM33.S1 [] = true ∧ Std0 (sM3 3) = true ∧ Std0 (sB3 3) = true ∧
    BornG (sM3 3) = true ∧ (sM3 3).rs.length ∈ (sB3 3).born ∧
    (∀ q ∈ (sM3 3).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM3 3).dirty, q ∈ (sB3 3).dirty) ∧
    LabsOk (sM3 3) = true := by
  decide +kernel

sym_walk wSB33 := run code jt cutsBSo (sB3 3).i (sB3 3).S

theorem SB33_ok : edgeOk2 [] (sB3 3) (sK3 3) 50 wSB33.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB33.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB3 3).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (sB3 3) (sK3 3) 50) = true ∧
    limG [(146, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQz 3) with fs := [] } : GRecs).recs.all fun q => untouched wSB33.S0 0 q.1 q.2) = true ∧
    ((([(872, prod 81 99 0), (1144, constant 0), (1936, prod 1 14 1)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sB3 3) wSB33.S0 o
            ((fun o => if o = 872 then 88 else if o = 1144 then 112 else o) o)) = true ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (sB3 3) wSB33.S0) = true ∧ wroteLen wSB33.S0 50 = true ∧
    Std0 (sB3 3) = true ∧ Std0 (sK3 3) = true ∧ LabsOk (sB3 3) = true := by
  decide +kernel

sym_walk wSK33 := run code jt cutsBSo (sK3 3).i (sK3 3).S

theorem SK33_ok : wSK33.S0.reg .rsp = some (.ptr 0 0) ∧ wSK33.S0.reg .rdi = some (.ptr 0 1176) ∧
    wSK33.S0.reg .rsi = some (.ptr 0 1936) ∧ wSK33.S0.reg .rcx = some (.ptr 0 88) ∧
    wSK33.S0.reg .rdx = some (.lit 122) ∧ hasWord (sK3 3) wSK33.S0 ⟨0, 88 + 8, 8, .lit 0⟩ = true ∧
    hasWord (sK3 3) wSK33.S0 ⟨0, 88 + 32, 8, .lit 0⟩ = true ∧
    hasWord (sK3 3) wSK33.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    callOk2 [] [] [] (sK3 3) (sDr 3) 50 wSK33.S0 [(0, 0, 2064)]
      ([(1176, 48), (1936, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((sK3 3).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (1936, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (sK3 3) (sDr 3) 50) = true ∧
    (({ (rBQz 3) with fs := memVals 88 #v[prod 81 99 0, constant 0, constant 0] ++ [(1936, prod 1 14 1)] } :
        GRecs).recs.all fun q => untouched wSK33.S0 0 q.1 q.2) = true ∧
    Std0 (sK3 3) = true ∧ DirtyG (sK3 3) = true ∧ LimG (sK3 3) [(0, 0, 2064)] = true ∧
    BornG (sK3 3) = true ∧ LabsOk (sK3 3) = true ∧ Std0 (sDr 3) = true := by
  decide +kernel

sym_walk wSD3 := run code jt cutsBSo (sDr 3).i (sDr 3).S

theorem SD3_ok : wSD3.S0.reg .rsp = some (.ptr 0 0) ∧ wSD3.S0.reg .rdi = some (.ptr 0 88) ∧
    wSD3.S0.reg .rsi = some (.lit 3) ∧
    callOk2 [] [] [] (sDr 3) (sX 3) 50 wSD3.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sDr 3).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (sDr 3) (sX 3) 50) = true ∧
    (({ { (rBQz 3) with fl := some ((flSlot 3).memory (prod 1 14 1) 122 #v[prod 81 99 0, constant 0, constant 0]), fs :=
        [] } with fs := memVals 88 #v[prod 81 99 0, constant 0, constant 0] } :
            GRecs).recs.all fun q => untouched wSD3.S0 0 q.1 q.2) = true ∧
    Std0 (sDr 3) = true ∧ BornG (sDr 3) = true ∧ LabsOk (sDr 3) = true ∧ Std0 (sX 3) = true := by
  decide +kernel

sym_walk wSX3 := run code jt cutsBSo (sX 3).i (sX 3).S

theorem SX3_ok : wSX3.S0.reg .rsp = some (.ptr 0 0) ∧ wSX3.S0.reg .rdi = some (.lit 32) ∧
    callOk2 [] [(.rax, 120)] [] (sX 3) vM (sX 3).rs.length wSX3.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sX 3).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 120)] []) (sX 3) vM (sX 3).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBK 0) with fs := [] } : GRecs).recs.all fun q => untouched wSX3.S0 0 q.1 q.2) = true ∧
    Std0 (sX 3) = true ∧ Std0 vM = true ∧ BornG (sX 3) = true ∧ LabsOk (sX 3) = true := by
  decide +kernel

theorem flSlot3_succ : (flSlot 3).memory (prod 1 14 1) 122 #v[prod 81 99 0, constant 0, constant 0] = flSlot 4 := by
  rw [flSlot_succ]
  rfl

end

end ProverAsm.Bus.X64.LayoutTables.Tables
