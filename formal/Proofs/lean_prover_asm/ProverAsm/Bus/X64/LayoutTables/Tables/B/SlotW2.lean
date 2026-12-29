module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OVec
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Memory
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts

/-!
# `tables`' phase B: value slot cell 2

The walks of slot 2's body (`SCuts`) and its steps (`SlotKit`), from the loop's head `slotH 2` to `slotH 3`. Its
limbs are `prod 81 97 0` and `prod 81 98 0`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wSH2 := run code jt cutsBS (slotH 2).i (withRo (slotH 2) valueAtW).S

theorem sH2_ok : wSH2.S0.reg .rsp = some (.ptr 0 0) ∧ wSH2.S0.reg .rdi = some (.lit 62) ∧
    wSH2.S0.reg .rsi = some (.lit 70) ∧ wSH2.S0.reg .rdx = some (.lit 0) ∧
    callOk2 [] [(.rax, 140), (.rdx, 141)] [] (slotH 2) (sV1v 2) (slotH 2).rs.length wSH2.S0 [(0, 0, 2064)] [] []
      = true ∧
    ((slotH 2).dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [(.rax, 140), (.rdx, 141)] []) (slotH 2)
      (sV1v 2)) = true ∧ Std0 (slotH 2) = true ∧ Std0 (sV1v 2) = true ∧
    (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSH2.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wSV12 := run code jt cutsBS (sV1 2).i (withRo (sV1 2) []).S

theorem sV12_ok : wSV12.S0.reg .rsp = some (.ptr 0 0) ∧ wSV12.S0.reg .rdi = some (.lit 70) ∧
    wSV12.S0.reg .rsi = some (.lit 78) ∧ wSV12.S0.reg .rdx = some (.lit 0) ∧
    callOk2 [] [(.rax, 142), (.rdx, 143)] [] (sV1 2) (sV2v 2) (sV1 2).rs.length wSV12.S0 [(0, 0, 2064)] [] []
      = true ∧
    ((sV1 2).dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [(.rax, 142), (.rdx, 143)] []) (sV1 2)
      (sV2v 2)) = true ∧ Std0 (sV1 2) = true ∧ Std0 (sV2v 2) = true ∧
    (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSV12.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wSV22 := run code jt cutsBS (sV2 2).i (sV2 2).S

theorem SV22_ok : wSV22.S0.reg .rsp = some (.ptr 0 0) ∧ wSV22.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 144)] [] (sV2 2) (sM1 2) (sV2 2).rs.length wSV22.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sV2 2).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 144)] []) (sV2 2) (sM1 2) (sV2 2).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSV22.S0 0 q.1 q.2) = true ∧
    ((([] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sV2 2) wSV22.S0 o o) = true ∧
    Std0 (sV2 2) = true ∧ Std0 (sM1 2) = true ∧ BornG (sV2 2) = true ∧ LabsOk (sV2 2) = true := by
  decide +kernel

sym_walk wSM12 := run code jt cutsBS (sM1 2).i (sM1 2).S

theorem SM12_ok : edgeOk2 [] (sM1 2) (sB1 2) (sM1 2).rs.length wSM12.S1 [] = true ∧
    writesWithin wSM12.S1 [] = true ∧ Std0 (sM1 2) = true ∧ Std0 (sB1 2) = true ∧
    BornG (sM1 2) = true ∧ (sM1 2).rs.length ∈ (sB1 2).born ∧
    (∀ q ∈ (sM1 2).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM1 2).dirty, q ∈ (sB1 2).dirty) ∧
    LabsOk (sM1 2) = true := by
  decide +kernel

sym_walk wSB12 := run code jt cutsBS (sB1 2).i (sB1 2).S

theorem SB12_ok : edgeOk2 [(144, .ptr 50 0)] (sB1 2) (sC1c 2) 50 wSB12.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB12.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB1 2).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [(144, .ptr 50 0)] [] (sB1 2) (sC1c 2) 50) = true ∧
    limG [(144, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSB12.S0 0 q.1 q.2) = true ∧
    Std0 (sB1 2) = true ∧ Std0 (sC1c 2) = true ∧ LabsOk (sB1 2) = true := by
  decide +kernel

sym_walk wSC12 := run code jt cutsBS (sC1c 2).i (sC1c 2).S

theorem SC12_ok : wSC12.S0.reg .rsp = some (.ptr 0 0) ∧ wSC12.S0.reg .rdi = some (.lit 16) ∧
    callOk2 [] [(.rax, 48)] [] (sC1c 2) (sK1 2) (sC1c 2).rs.length wSC12.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sC1c 2).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 48)] []) (sC1c 2) (sK1 2) (sC1c 2).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSC12.S0 0 q.1 q.2) = true ∧
    Std0 (sC1c 2) = true ∧ Std0 (sK1 2) = true ∧ BornG (sC1c 2) = true ∧ LabsOk (sC1c 2) = true := by
  decide +kernel

sym_walk wSK12 := run code jt cutsBS (sK1 2).i (sK1 2).S

theorem SK12_ok : edgeOk2 [] (sK1 2) (sY1 2) (sK1 2).rs.length wSK12.S1 [] = true ∧
    writesWithin wSK12.S1 [] = true ∧ Std0 (sK1 2) = true ∧ Std0 (sY1 2) = true ∧
    BornG (sK1 2) = true ∧ (sK1 2).rs.length ∈ (sY1 2).born ∧
    (∀ q ∈ (sK1 2).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sK1 2).dirty, q ∈ (sY1 2).dirty) ∧
    LabsOk (sK1 2) = true := by
  decide +kernel

sym_walk wSY12 := run code jt cutsBS (sY1 2).i (sY1 2).S

theorem SY12_ok : wSY12.S0.reg .rsp = some (.ptr 0 0) ∧ wSY12.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 49)] [] (sY1 2) (sL1 2) (sY1 2).rs.length wSY12.S0 [(0, 0, 2064), (50, 0, 16)] [] [] = true ∧
    ((sY1 2).dirty ++ [(0, 0, 2064), (50, 0, 16)] ++ []).all
      (coveredP [] (exOf [(.rax, 49)] []) (sY1 2) (sL1 2) (sY1 2).rs.length) = true ∧
    limG [(48, 16)] [(0, 0, 2064), (50, 0, 16)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSY12.S0 0 q.1 q.2) = true ∧
    Std0 (sY1 2) = true ∧ Std0 (sL1 2) = true ∧ BornG (sY1 2) = true ∧ LabsOk (sY1 2) = true := by
  decide +kernel

sym_walk wSL12 := run code jt cutsBS (sL1 2).i (sL1 2).S

theorem SL12_ok : edgeOk2 [] (sL1 2) (sZ1 2) (sL1 2).rs.length wSL12.S1 [] = true ∧
    writesWithin wSL12.S1 [] = true ∧ Std0 (sL1 2) = true ∧ Std0 (sZ1 2) = true ∧
    BornG (sL1 2) = true ∧ (sL1 2).rs.length ∈ (sZ1 2).born ∧
    (∀ q ∈ (sL1 2).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sL1 2).dirty, q ∈ (sZ1 2).dirty) ∧
    LabsOk (sL1 2) = true := by
  decide +kernel

sym_walk wSZ12 := run code jt cutsBS (sZ1 2).i (sZ1 2).S

theorem SZ12_ok : wSZ12.S0.reg .rsp = some (.ptr 0 0) ∧ wSZ12.S0.reg .rdi = some (.var 144) ∧
    callOk2 [] [] [] (sZ1 2) (sF1 2) (sZ1 2).rs.length wSZ12.S0 [(0, 0, 2064), (51, 0, 544)] [] [] = true ∧
    ((sZ1 2).dirty ++ [(0, 0, 2064), (51, 0, 544)] ++ []).all
      (coveredP [] (exOf [] []) (sZ1 2) (sF1 2) (sZ1 2).rs.length) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSZ12.S0 0 q.1 q.2) = true ∧
    Std0 (sZ1 2) = true ∧ Std0 (sF1 2) = true ∧ BornG (sZ1 2) = true ∧ LabsOk (sZ1 2) = true := by
  decide +kernel

sym_walk wSF12 := run code jt cutsBS (sF1 2).i (sF1 2).S

theorem SF12_ok : edgeOk2 [] (sF1 2) (sR1 2) 50 wSF12.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSF12.S0 [(0, 0, 2064)] = true ∧
    ((sF1 2).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sF1 2) (sR1 2) 50) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSF12.S0 0 q.1 q.2) = true ∧
    (formW 88 51 ++ (leafW 51 50 2).take 7 ++ keyW 50 [.lit 81, .lit 97]).all (hasWord (sF1 2) wSF12.S0) = true ∧
    hasLen (sF1 2) wSF12.S0 51 = true ∧
    Std0 (sF1 2) = true ∧ Std0 (sR1 2) = true ∧ LabsOk (sF1 2) = true := by
  decide +kernel

sym_walk wSR12 := run code jt cutsBS (sR1 2).i (sR1 2).S

theorem SR12_ok : wSR12.S0.reg .rsp = some (.ptr 0 0) ∧ wSR12.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 145)] [] (sR1 2) (sM2 2) (sR1 2).rs.length wSR12.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sR1 2).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 145)] []) (sR1 2) (sM2 2) (sR1 2).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSR12.S0 0 q.1 q.2) = true ∧
    ((([(88, prod 81 97 0)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sR1 2) wSR12.S0 o o) = true ∧
    Std0 (sR1 2) = true ∧ Std0 (sM2 2) = true ∧ BornG (sR1 2) = true ∧ LabsOk (sR1 2) = true := by
  decide +kernel

sym_walk wSM22 := run code jt cutsBS (sM2 2).i (sM2 2).S

theorem SM22_ok : edgeOk2 [] (sM2 2) (sB2 2) (sM2 2).rs.length wSM22.S1 [] = true ∧
    writesWithin wSM22.S1 [] = true ∧ Std0 (sM2 2) = true ∧ Std0 (sB2 2) = true ∧
    BornG (sM2 2) = true ∧ (sM2 2).rs.length ∈ (sB2 2).born ∧
    (∀ q ∈ (sM2 2).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM2 2).dirty, q ∈ (sB2 2).dirty) ∧
    LabsOk (sM2 2) = true := by
  decide +kernel

sym_walk wSB22 := run code jt cutsBS (sB2 2).i (sB2 2).S

theorem SB22_ok : edgeOk2 [(145, .ptr 50 0)] (sB2 2) (sC2c 2) 50 wSB22.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB22.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB2 2).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [(145, .ptr 50 0)] [] (sB2 2) (sC2c 2) 50) = true ∧
    limG [(145, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [(88, prod 81 97 0)] } : GRecs).recs.all fun q => untouched wSB22.S0 0 q.1 q.2) = true ∧
    Std0 (sB2 2) = true ∧ Std0 (sC2c 2) = true ∧ LabsOk (sB2 2) = true := by
  decide +kernel

sym_walk wSC22 := run code jt cutsBS (sC2c 2).i (sC2c 2).S

theorem SC22_ok : wSC22.S0.reg .rsp = some (.ptr 0 0) ∧ wSC22.S0.reg .rdi = some (.lit 16) ∧
    callOk2 [] [(.rax, 48)] [] (sC2c 2) (sK2 2) (sC2c 2).rs.length wSC22.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sC2c 2).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 48)] []) (sC2c 2) (sK2 2) (sC2c 2).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [(88, prod 81 97 0)] } : GRecs).recs.all fun q => untouched wSC22.S0 0 q.1 q.2) = true ∧
    Std0 (sC2c 2) = true ∧ Std0 (sK2 2) = true ∧ BornG (sC2c 2) = true ∧ LabsOk (sC2c 2) = true := by
  decide +kernel

sym_walk wSK22 := run code jt cutsBS (sK2 2).i (sK2 2).S

theorem SK22_ok : edgeOk2 [] (sK2 2) (sY2 2) (sK2 2).rs.length wSK22.S1 [] = true ∧
    writesWithin wSK22.S1 [] = true ∧ Std0 (sK2 2) = true ∧ Std0 (sY2 2) = true ∧
    BornG (sK2 2) = true ∧ (sK2 2).rs.length ∈ (sY2 2).born ∧
    (∀ q ∈ (sK2 2).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sK2 2).dirty, q ∈ (sY2 2).dirty) ∧
    LabsOk (sK2 2) = true := by
  decide +kernel

sym_walk wSY22 := run code jt cutsBS (sY2 2).i (sY2 2).S

theorem SY22_ok : wSY22.S0.reg .rsp = some (.ptr 0 0) ∧ wSY22.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 49)] [] (sY2 2) (sL2 2) (sY2 2).rs.length wSY22.S0 [(0, 0, 2064), (50, 0, 16)] [] [] = true ∧
    ((sY2 2).dirty ++ [(0, 0, 2064), (50, 0, 16)] ++ []).all
      (coveredP [] (exOf [(.rax, 49)] []) (sY2 2) (sL2 2) (sY2 2).rs.length) = true ∧
    limG [(48, 16)] [(0, 0, 2064), (50, 0, 16)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [(88, prod 81 97 0)] } : GRecs).recs.all fun q => untouched wSY22.S0 0 q.1 q.2) = true ∧
    Std0 (sY2 2) = true ∧ Std0 (sL2 2) = true ∧ BornG (sY2 2) = true ∧ LabsOk (sY2 2) = true := by
  decide +kernel

sym_walk wSL22 := run code jt cutsBS (sL2 2).i (sL2 2).S

theorem SL22_ok : edgeOk2 [] (sL2 2) (sZ2 2) (sL2 2).rs.length wSL22.S1 [] = true ∧
    writesWithin wSL22.S1 [] = true ∧ Std0 (sL2 2) = true ∧ Std0 (sZ2 2) = true ∧
    BornG (sL2 2) = true ∧ (sL2 2).rs.length ∈ (sZ2 2).born ∧
    (∀ q ∈ (sL2 2).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sL2 2).dirty, q ∈ (sZ2 2).dirty) ∧
    LabsOk (sL2 2) = true := by
  decide +kernel

sym_walk wSZ22 := run code jt cutsBS (sZ2 2).i (sZ2 2).S

theorem SZ22_ok : wSZ22.S0.reg .rsp = some (.ptr 0 0) ∧ wSZ22.S0.reg .rdi = some (.var 145) ∧
    callOk2 [] [] [] (sZ2 2) (sF2 2) (sZ2 2).rs.length wSZ22.S0 [(0, 0, 2064), (51, 0, 544)] [] [] = true ∧
    ((sZ2 2).dirty ++ [(0, 0, 2064), (51, 0, 544)] ++ []).all
      (coveredP [] (exOf [] []) (sZ2 2) (sF2 2) (sZ2 2).rs.length) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [(88, prod 81 97 0)] } : GRecs).recs.all fun q => untouched wSZ22.S0 0 q.1 q.2) = true ∧
    Std0 (sZ2 2) = true ∧ Std0 (sF2 2) = true ∧ BornG (sZ2 2) = true ∧ LabsOk (sZ2 2) = true := by
  decide +kernel

sym_walk wSF22 := run code jt cutsBS (sF2 2).i (sF2 2).S

theorem SF22_ok : edgeOk2 [] (sF2 2) (sR2 2) 50 wSF22.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSF22.S0 [(0, 0, 2064)] = true ∧
    ((sF2 2).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sF2 2) (sR2 2) 50) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [(88, prod 81 97 0)] } : GRecs).recs.all fun q => untouched wSF22.S0 0 q.1 q.2) = true ∧
    (formW 112 51 ++ (leafW 51 50 2).take 7 ++ keyW 50 [.lit 81, .lit 98]).all (hasWord (sF2 2) wSF22.S0) = true ∧
    hasLen (sF2 2) wSF22.S0 51 = true ∧
    Std0 (sF2 2) = true ∧ Std0 (sR2 2) = true ∧ LabsOk (sF2 2) = true := by
  decide +kernel

sym_walk wSR22 := run code jt cutsBS (sR2 2).i (sR2 2).S

theorem SR22_ok : edgeOk2 [] (sR2 2) (sP 2) 50 wSR22.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSR22.S0 [(0, 0, 2064)] = true ∧
    ((sR2 2).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sR2 2) (sP 2) 50) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSR22.S0 0 q.1 q.2) = true ∧
    ((([(88, prod 81 97 0), (112, prod 81 98 0)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
        (sR2 2) wSR22.S0 o ((fun o => if o = 88 then 872 else 1144) o)) = true ∧
    Std0 (sR2 2) = true ∧ Std0 (sP 2) = true ∧ LabsOk (sR2 2) = true := by
  decide +kernel

sym_walk wSP2 := run code jt cutsBS (sP 2).i (sP 2).S

theorem SP2_ok : wSP2.S0.reg .rsp = some (.ptr 0 0) ∧ wSP2.S0.reg .rdi = some (.ptr 0 1936) ∧
    wSP2.S0.reg .rsi = some (.var 32) ∧ wSP2.S0.reg .rdx = some (.lit 14) ∧
    wSP2.S0.reg .rcx = some (.lit 0) ∧
    callOk2 [] [] [] (sP 2) (sPd 2) 50 wSP2.S0 [(0, 0, 2064)] [(0, 1936, 1936 + 24)] [] = true ∧
    ((sP 2).dirty ++ [(0, 0, 2064)] ++ [(0, 1936, 1936 + 24)]).all
      (coveredP [] (exOf [] []) (sP 2) (sPd 2) 50) = true ∧
          (({ (rBQ 2) with fs := [(872, prod 81 97 0), (1144, prod 81 98 0)] } :
              GRecs).recs.all fun q => untouched wSP2.S0 0 q.1 q.2) = true ∧
    Std0 (sP 2) = true ∧ DirtyG (sP 2) = true ∧ LimG (sP 2) [(0, 0, 2064)] = true ∧
    BornG (sP 2) = true ∧ LabsOk (sP 2) = true ∧ Std0 (sPd 2) = true := by
  decide +kernel

sym_walk wSPd2 := run code jt cutsBS (sPd 2).i (sPd 2).S

theorem SPd2_ok : wSPd2.S0.reg .rsp = some (.ptr 0 0) ∧ wSPd2.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 146)] [] (sPd 2) (sM3 2) (sPd 2).rs.length wSPd2.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sPd 2).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 146)] []) (sPd 2) (sM3 2) (sPd 2).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQz 2) with fs := [] } : GRecs).recs.all fun q => untouched wSPd2.S0 0 q.1 q.2) = true ∧
    ((([(872, prod 81 97 0), (1144, prod 81 98 0), (1936, prod 1 14 0)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sPd 2) wSPd2.S0 o o) = true ∧
    Std0 (sPd 2) = true ∧ Std0 (sM3 2) = true ∧ BornG (sPd 2) = true ∧ LabsOk (sPd 2) = true := by
  decide +kernel

sym_walk wSM32 := run code jt cutsBS (sM3 2).i (sM3 2).S

theorem SM32_ok : edgeOk2 [] (sM3 2) (sB3 2) (sM3 2).rs.length wSM32.S1 [] = true ∧
    writesWithin wSM32.S1 [] = true ∧ Std0 (sM3 2) = true ∧ Std0 (sB3 2) = true ∧
    BornG (sM3 2) = true ∧ (sM3 2).rs.length ∈ (sB3 2).born ∧
    (∀ q ∈ (sM3 2).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM3 2).dirty, q ∈ (sB3 2).dirty) ∧
    LabsOk (sM3 2) = true := by
  decide +kernel

sym_walk wSB32 := run code jt cutsBS (sB3 2).i (sB3 2).S

theorem SB32_ok : edgeOk2 [] (sB3 2) (sK3 2) 50 wSB32.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB32.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB3 2).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (sB3 2) (sK3 2) 50) = true ∧
    limG [(146, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQz 2) with fs := [] } : GRecs).recs.all fun q => untouched wSB32.S0 0 q.1 q.2) = true ∧
    ((([(872, prod 81 97 0), (1144, prod 81 98 0), (1936, prod 1 14 0)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sB3 2) wSB32.S0 o
            ((fun o => if o = 872 then 88 else if o = 1144 then 112 else o) o)) = true ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (sB3 2) wSB32.S0) = true ∧ wroteLen wSB32.S0 50 = true ∧
    Std0 (sB3 2) = true ∧ Std0 (sK3 2) = true ∧ LabsOk (sB3 2) = true := by
  decide +kernel

sym_walk wSK32 := run code jt cutsBS (sK3 2).i (sK3 2).S

theorem SK32_ok : wSK32.S0.reg .rsp = some (.ptr 0 0) ∧ wSK32.S0.reg .rdi = some (.ptr 0 1176) ∧
    wSK32.S0.reg .rsi = some (.ptr 0 1936) ∧ wSK32.S0.reg .rcx = some (.ptr 0 88) ∧
    wSK32.S0.reg .rdx = some (.lit 121) ∧ hasWord (sK3 2) wSK32.S0 ⟨0, 88 + 8, 8, .lit 0⟩ = true ∧
    hasWord (sK3 2) wSK32.S0 ⟨0, 88 + 32, 8, .lit 0⟩ = true ∧
    hasWord (sK3 2) wSK32.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    callOk2 [] [] [] (sK3 2) (sDr 2) 50 wSK32.S0 [(0, 0, 2064)]
      ([(1176, 48), (1936, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((sK3 2).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (1936, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (sK3 2) (sDr 2) 50) = true ∧
    (({ (rBQz 2) with fs := memVals 88 #v[prod 81 97 0, prod 81 98 0, constant 0] ++ [(1936, prod 1 14 0)] } :
        GRecs).recs.all fun q => untouched wSK32.S0 0 q.1 q.2) = true ∧
    Std0 (sK3 2) = true ∧ DirtyG (sK3 2) = true ∧ LimG (sK3 2) [(0, 0, 2064)] = true ∧
    BornG (sK3 2) = true ∧ LabsOk (sK3 2) = true ∧ Std0 (sDr 2) = true := by
  decide +kernel

sym_walk wSD2 := run code jt cutsBS (sDr 2).i (sDr 2).S

theorem SD2_ok : wSD2.S0.reg .rsp = some (.ptr 0 0) ∧ wSD2.S0.reg .rdi = some (.ptr 0 88) ∧
    wSD2.S0.reg .rsi = some (.lit 3) ∧
    callOk2 [] [] [] (sDr 2) (sX 2) 50 wSD2.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sDr 2).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (sDr 2) (sX 2) 50) = true ∧
    (({ { (rBQz 2) with
        fl := some ((flSlot 2).memory (prod 1 14 0) 121 #v[prod 81 97 0, prod 81 98 0, constant 0]),
        fs := [] } with fs := memVals 88 #v[prod 81 97 0, prod 81 98 0, constant 0] } :
            GRecs).recs.all fun q => untouched wSD2.S0 0 q.1 q.2) = true ∧
    Std0 (sDr 2) = true ∧ BornG (sDr 2) = true ∧ LabsOk (sDr 2) = true ∧ Std0 (sX 2) = true := by
  decide +kernel

sym_walk wSX2 := run code jt cutsBS (sX 2).i (sX 2).S

theorem SX2_ok : edgeOk2 [] (sX 2) (slotH 3) 50 wSX2.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSX2.S0 [(0, 0, 2064)] = true ∧
    ((sX 2).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sX 2) (slotH 3) 50) = true ∧
    (({ (rBQ 3) with fs := [] } : GRecs).recs.all fun q => untouched wSX2.S0 0 q.1 q.2) = true ∧ Std0 (sX 2) = true ∧
        Std0 (slotH 3) = true ∧ LabsOk (sX 2) = true := by
  decide +kernel

theorem flSlot2_succ : (flSlot 2).memory (prod 1 14 0) 121 #v[prod 81 97 0, prod 81 98 0, constant 0] = flSlot 3 := by
  rw [flSlot_succ]
  rfl

end

end ProverAsm.Bus.X64.LayoutTables.Tables
