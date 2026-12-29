module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OVec
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Memory
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts

/-!
# `tables`' phase B: value slot cell 0

The walks of slot 0's body (`SCuts`) and its steps (`SlotKit`), from the loop's head `slotH 0` to `slotH 1`. Its
limbs are `prod 81 94 0` and `prod 81 95 0`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wSH0 := run code jt cutsBS (slotH 0).i (withRo (slotH 0) valueAtW).S

theorem sH0_ok : wSH0.S0.reg .rsp = some (.ptr 0 0) ∧ wSH0.S0.reg .rdi = some (.lit 42) ∧
    wSH0.S0.reg .rsi = some (.lit 50) ∧ wSH0.S0.reg .rdx = some (.lit 0) ∧
    callOk2 [] [(.rax, 140), (.rdx, 141)] [] (slotH 0) (sV1v 0) (slotH 0).rs.length wSH0.S0 [(0, 0, 2064)] [] []
      = true ∧
    ((slotH 0).dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [(.rax, 140), (.rdx, 141)] []) (slotH 0)
      (sV1v 0)) = true ∧ Std0 (slotH 0) = true ∧ Std0 (sV1v 0) = true ∧
    (({ (rBQ 0) with fs := [] } : GRecs).recs.all fun q => untouched wSH0.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wSV10 := run code jt cutsBS (sV1 0).i (withRo (sV1 0) []).S

theorem sV10_ok : wSV10.S0.reg .rsp = some (.ptr 0 0) ∧ wSV10.S0.reg .rdi = some (.lit 50) ∧
    wSV10.S0.reg .rsi = some (.lit 58) ∧ wSV10.S0.reg .rdx = some (.lit 0) ∧
    callOk2 [] [(.rax, 142), (.rdx, 143)] [] (sV1 0) (sV2v 0) (sV1 0).rs.length wSV10.S0 [(0, 0, 2064)] [] []
      = true ∧
    ((sV1 0).dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [(.rax, 142), (.rdx, 143)] []) (sV1 0)
      (sV2v 0)) = true ∧ Std0 (sV1 0) = true ∧ Std0 (sV2v 0) = true ∧
    (({ (rBQ 0) with fs := [] } : GRecs).recs.all fun q => untouched wSV10.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wSV20 := run code jt cutsBS (sV2 0).i (sV2 0).S

theorem SV20_ok : wSV20.S0.reg .rsp = some (.ptr 0 0) ∧ wSV20.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 144)] [] (sV2 0) (sM1 0) (sV2 0).rs.length wSV20.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sV2 0).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 144)] []) (sV2 0) (sM1 0) (sV2 0).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [] } : GRecs).recs.all fun q => untouched wSV20.S0 0 q.1 q.2) = true ∧
    ((([] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sV2 0) wSV20.S0 o o) = true ∧
    Std0 (sV2 0) = true ∧ Std0 (sM1 0) = true ∧ BornG (sV2 0) = true ∧ LabsOk (sV2 0) = true := by
  decide +kernel

sym_walk wSM10 := run code jt cutsBS (sM1 0).i (sM1 0).S

theorem SM10_ok : edgeOk2 [] (sM1 0) (sB1 0) (sM1 0).rs.length wSM10.S1 [] = true ∧
    writesWithin wSM10.S1 [] = true ∧ Std0 (sM1 0) = true ∧ Std0 (sB1 0) = true ∧
    BornG (sM1 0) = true ∧ (sM1 0).rs.length ∈ (sB1 0).born ∧
    (∀ q ∈ (sM1 0).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM1 0).dirty, q ∈ (sB1 0).dirty) ∧
    LabsOk (sM1 0) = true := by
  decide +kernel

sym_walk wSB10 := run code jt cutsBS (sB1 0).i (sB1 0).S

theorem SB10_ok : edgeOk2 [(144, .ptr 50 0)] (sB1 0) (sC1c 0) 50 wSB10.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB10.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB1 0).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [(144, .ptr 50 0)] [] (sB1 0) (sC1c 0) 50) = true ∧
    limG [(144, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [] } : GRecs).recs.all fun q => untouched wSB10.S0 0 q.1 q.2) = true ∧
    Std0 (sB1 0) = true ∧ Std0 (sC1c 0) = true ∧ LabsOk (sB1 0) = true := by
  decide +kernel

sym_walk wSC10 := run code jt cutsBS (sC1c 0).i (sC1c 0).S

theorem SC10_ok : wSC10.S0.reg .rsp = some (.ptr 0 0) ∧ wSC10.S0.reg .rdi = some (.lit 16) ∧
    callOk2 [] [(.rax, 48)] [] (sC1c 0) (sK1 0) (sC1c 0).rs.length wSC10.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sC1c 0).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 48)] []) (sC1c 0) (sK1 0) (sC1c 0).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [] } : GRecs).recs.all fun q => untouched wSC10.S0 0 q.1 q.2) = true ∧
    Std0 (sC1c 0) = true ∧ Std0 (sK1 0) = true ∧ BornG (sC1c 0) = true ∧ LabsOk (sC1c 0) = true := by
  decide +kernel

sym_walk wSK10 := run code jt cutsBS (sK1 0).i (sK1 0).S

theorem SK10_ok : edgeOk2 [] (sK1 0) (sY1 0) (sK1 0).rs.length wSK10.S1 [] = true ∧
    writesWithin wSK10.S1 [] = true ∧ Std0 (sK1 0) = true ∧ Std0 (sY1 0) = true ∧
    BornG (sK1 0) = true ∧ (sK1 0).rs.length ∈ (sY1 0).born ∧
    (∀ q ∈ (sK1 0).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sK1 0).dirty, q ∈ (sY1 0).dirty) ∧
    LabsOk (sK1 0) = true := by
  decide +kernel

sym_walk wSY10 := run code jt cutsBS (sY1 0).i (sY1 0).S

theorem SY10_ok : wSY10.S0.reg .rsp = some (.ptr 0 0) ∧ wSY10.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 49)] [] (sY1 0) (sL1 0) (sY1 0).rs.length wSY10.S0 [(0, 0, 2064), (50, 0, 16)] [] [] = true ∧
    ((sY1 0).dirty ++ [(0, 0, 2064), (50, 0, 16)] ++ []).all
      (coveredP [] (exOf [(.rax, 49)] []) (sY1 0) (sL1 0) (sY1 0).rs.length) = true ∧
    limG [(48, 16)] [(0, 0, 2064), (50, 0, 16)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [] } : GRecs).recs.all fun q => untouched wSY10.S0 0 q.1 q.2) = true ∧
    Std0 (sY1 0) = true ∧ Std0 (sL1 0) = true ∧ BornG (sY1 0) = true ∧ LabsOk (sY1 0) = true := by
  decide +kernel

sym_walk wSL10 := run code jt cutsBS (sL1 0).i (sL1 0).S

theorem SL10_ok : edgeOk2 [] (sL1 0) (sZ1 0) (sL1 0).rs.length wSL10.S1 [] = true ∧
    writesWithin wSL10.S1 [] = true ∧ Std0 (sL1 0) = true ∧ Std0 (sZ1 0) = true ∧
    BornG (sL1 0) = true ∧ (sL1 0).rs.length ∈ (sZ1 0).born ∧
    (∀ q ∈ (sL1 0).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sL1 0).dirty, q ∈ (sZ1 0).dirty) ∧
    LabsOk (sL1 0) = true := by
  decide +kernel

sym_walk wSZ10 := run code jt cutsBS (sZ1 0).i (sZ1 0).S

theorem SZ10_ok : wSZ10.S0.reg .rsp = some (.ptr 0 0) ∧ wSZ10.S0.reg .rdi = some (.var 144) ∧
    callOk2 [] [] [] (sZ1 0) (sF1 0) (sZ1 0).rs.length wSZ10.S0 [(0, 0, 2064), (51, 0, 544)] [] [] = true ∧
    ((sZ1 0).dirty ++ [(0, 0, 2064), (51, 0, 544)] ++ []).all
      (coveredP [] (exOf [] []) (sZ1 0) (sF1 0) (sZ1 0).rs.length) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [] } : GRecs).recs.all fun q => untouched wSZ10.S0 0 q.1 q.2) = true ∧
    Std0 (sZ1 0) = true ∧ Std0 (sF1 0) = true ∧ BornG (sZ1 0) = true ∧ LabsOk (sZ1 0) = true := by
  decide +kernel

sym_walk wSF10 := run code jt cutsBS (sF1 0).i (sF1 0).S

theorem SF10_ok : edgeOk2 [] (sF1 0) (sR1 0) 50 wSF10.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSF10.S0 [(0, 0, 2064)] = true ∧
    ((sF1 0).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sF1 0) (sR1 0) 50) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [] } : GRecs).recs.all fun q => untouched wSF10.S0 0 q.1 q.2) = true ∧
    (formW 88 51 ++ (leafW 51 50 2).take 7 ++ keyW 50 [.lit 81, .lit 94]).all (hasWord (sF1 0) wSF10.S0) = true ∧
    hasLen (sF1 0) wSF10.S0 51 = true ∧
    Std0 (sF1 0) = true ∧ Std0 (sR1 0) = true ∧ LabsOk (sF1 0) = true := by
  decide +kernel

sym_walk wSR10 := run code jt cutsBS (sR1 0).i (sR1 0).S

theorem SR10_ok : wSR10.S0.reg .rsp = some (.ptr 0 0) ∧ wSR10.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 145)] [] (sR1 0) (sM2 0) (sR1 0).rs.length wSR10.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sR1 0).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 145)] []) (sR1 0) (sM2 0) (sR1 0).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [] } : GRecs).recs.all fun q => untouched wSR10.S0 0 q.1 q.2) = true ∧
    ((([(88, prod 81 94 0)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sR1 0) wSR10.S0 o o) = true ∧
    Std0 (sR1 0) = true ∧ Std0 (sM2 0) = true ∧ BornG (sR1 0) = true ∧ LabsOk (sR1 0) = true := by
  decide +kernel

sym_walk wSM20 := run code jt cutsBS (sM2 0).i (sM2 0).S

theorem SM20_ok : edgeOk2 [] (sM2 0) (sB2 0) (sM2 0).rs.length wSM20.S1 [] = true ∧
    writesWithin wSM20.S1 [] = true ∧ Std0 (sM2 0) = true ∧ Std0 (sB2 0) = true ∧
    BornG (sM2 0) = true ∧ (sM2 0).rs.length ∈ (sB2 0).born ∧
    (∀ q ∈ (sM2 0).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM2 0).dirty, q ∈ (sB2 0).dirty) ∧
    LabsOk (sM2 0) = true := by
  decide +kernel

sym_walk wSB20 := run code jt cutsBS (sB2 0).i (sB2 0).S

theorem SB20_ok : edgeOk2 [(145, .ptr 50 0)] (sB2 0) (sC2c 0) 50 wSB20.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB20.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB2 0).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [(145, .ptr 50 0)] [] (sB2 0) (sC2c 0) 50) = true ∧
    limG [(145, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [(88, prod 81 94 0)] } : GRecs).recs.all fun q => untouched wSB20.S0 0 q.1 q.2) = true ∧
    Std0 (sB2 0) = true ∧ Std0 (sC2c 0) = true ∧ LabsOk (sB2 0) = true := by
  decide +kernel

sym_walk wSC20 := run code jt cutsBS (sC2c 0).i (sC2c 0).S

theorem SC20_ok : wSC20.S0.reg .rsp = some (.ptr 0 0) ∧ wSC20.S0.reg .rdi = some (.lit 16) ∧
    callOk2 [] [(.rax, 48)] [] (sC2c 0) (sK2 0) (sC2c 0).rs.length wSC20.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sC2c 0).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 48)] []) (sC2c 0) (sK2 0) (sC2c 0).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [(88, prod 81 94 0)] } : GRecs).recs.all fun q => untouched wSC20.S0 0 q.1 q.2) = true ∧
    Std0 (sC2c 0) = true ∧ Std0 (sK2 0) = true ∧ BornG (sC2c 0) = true ∧ LabsOk (sC2c 0) = true := by
  decide +kernel

sym_walk wSK20 := run code jt cutsBS (sK2 0).i (sK2 0).S

theorem SK20_ok : edgeOk2 [] (sK2 0) (sY2 0) (sK2 0).rs.length wSK20.S1 [] = true ∧
    writesWithin wSK20.S1 [] = true ∧ Std0 (sK2 0) = true ∧ Std0 (sY2 0) = true ∧
    BornG (sK2 0) = true ∧ (sK2 0).rs.length ∈ (sY2 0).born ∧
    (∀ q ∈ (sK2 0).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sK2 0).dirty, q ∈ (sY2 0).dirty) ∧
    LabsOk (sK2 0) = true := by
  decide +kernel

sym_walk wSY20 := run code jt cutsBS (sY2 0).i (sY2 0).S

theorem SY20_ok : wSY20.S0.reg .rsp = some (.ptr 0 0) ∧ wSY20.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 49)] [] (sY2 0) (sL2 0) (sY2 0).rs.length wSY20.S0 [(0, 0, 2064), (50, 0, 16)] [] [] = true ∧
    ((sY2 0).dirty ++ [(0, 0, 2064), (50, 0, 16)] ++ []).all
      (coveredP [] (exOf [(.rax, 49)] []) (sY2 0) (sL2 0) (sY2 0).rs.length) = true ∧
    limG [(48, 16)] [(0, 0, 2064), (50, 0, 16)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [(88, prod 81 94 0)] } : GRecs).recs.all fun q => untouched wSY20.S0 0 q.1 q.2) = true ∧
    Std0 (sY2 0) = true ∧ Std0 (sL2 0) = true ∧ BornG (sY2 0) = true ∧ LabsOk (sY2 0) = true := by
  decide +kernel

sym_walk wSL20 := run code jt cutsBS (sL2 0).i (sL2 0).S

theorem SL20_ok : edgeOk2 [] (sL2 0) (sZ2 0) (sL2 0).rs.length wSL20.S1 [] = true ∧
    writesWithin wSL20.S1 [] = true ∧ Std0 (sL2 0) = true ∧ Std0 (sZ2 0) = true ∧
    BornG (sL2 0) = true ∧ (sL2 0).rs.length ∈ (sZ2 0).born ∧
    (∀ q ∈ (sL2 0).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sL2 0).dirty, q ∈ (sZ2 0).dirty) ∧
    LabsOk (sL2 0) = true := by
  decide +kernel

sym_walk wSZ20 := run code jt cutsBS (sZ2 0).i (sZ2 0).S

theorem SZ20_ok : wSZ20.S0.reg .rsp = some (.ptr 0 0) ∧ wSZ20.S0.reg .rdi = some (.var 145) ∧
    callOk2 [] [] [] (sZ2 0) (sF2 0) (sZ2 0).rs.length wSZ20.S0 [(0, 0, 2064), (51, 0, 544)] [] [] = true ∧
    ((sZ2 0).dirty ++ [(0, 0, 2064), (51, 0, 544)] ++ []).all
      (coveredP [] (exOf [] []) (sZ2 0) (sF2 0) (sZ2 0).rs.length) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [(88, prod 81 94 0)] } : GRecs).recs.all fun q => untouched wSZ20.S0 0 q.1 q.2) = true ∧
    Std0 (sZ2 0) = true ∧ Std0 (sF2 0) = true ∧ BornG (sZ2 0) = true ∧ LabsOk (sZ2 0) = true := by
  decide +kernel

sym_walk wSF20 := run code jt cutsBS (sF2 0).i (sF2 0).S

theorem SF20_ok : edgeOk2 [] (sF2 0) (sR2 0) 50 wSF20.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSF20.S0 [(0, 0, 2064)] = true ∧
    ((sF2 0).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sF2 0) (sR2 0) 50) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [(88, prod 81 94 0)] } : GRecs).recs.all fun q => untouched wSF20.S0 0 q.1 q.2) = true ∧
    (formW 112 51 ++ (leafW 51 50 2).take 7 ++ keyW 50 [.lit 81, .lit 95]).all (hasWord (sF2 0) wSF20.S0) = true ∧
    hasLen (sF2 0) wSF20.S0 51 = true ∧
    Std0 (sF2 0) = true ∧ Std0 (sR2 0) = true ∧ LabsOk (sF2 0) = true := by
  decide +kernel

sym_walk wSR20 := run code jt cutsBS (sR2 0).i (sR2 0).S

theorem SR20_ok : edgeOk2 [] (sR2 0) (sP 0) 50 wSR20.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSR20.S0 [(0, 0, 2064)] = true ∧
    ((sR2 0).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sR2 0) (sP 0) 50) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 0) with fs := [] } : GRecs).recs.all fun q => untouched wSR20.S0 0 q.1 q.2) = true ∧
    ((([(88, prod 81 94 0), (112, prod 81 95 0)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
        (sR2 0) wSR20.S0 o ((fun o => if o = 88 then 872 else 1144) o)) = true ∧
    Std0 (sR2 0) = true ∧ Std0 (sP 0) = true ∧ LabsOk (sR2 0) = true := by
  decide +kernel

sym_walk wSP0 := run code jt cutsBS (sP 0).i (sP 0).S

theorem SP0_ok : wSP0.S0.reg .rsp = some (.ptr 0 0) ∧ wSP0.S0.reg .rdi = some (.ptr 0 1936) ∧
    wSP0.S0.reg .rsi = some (.var 32) ∧ wSP0.S0.reg .rdx = some (.lit 13) ∧
    wSP0.S0.reg .rcx = some (.lit 0) ∧
    callOk2 [] [] [] (sP 0) (sPd 0) 50 wSP0.S0 [(0, 0, 2064)] [(0, 1936, 1936 + 24)] [] = true ∧
    ((sP 0).dirty ++ [(0, 0, 2064)] ++ [(0, 1936, 1936 + 24)]).all
      (coveredP [] (exOf [] []) (sP 0) (sPd 0) 50) = true ∧
          (({ (rBQ 0) with fs := [(872, prod 81 94 0), (1144, prod 81 95 0)] } :
              GRecs).recs.all fun q => untouched wSP0.S0 0 q.1 q.2) = true ∧
    Std0 (sP 0) = true ∧ DirtyG (sP 0) = true ∧ LimG (sP 0) [(0, 0, 2064)] = true ∧
    BornG (sP 0) = true ∧ LabsOk (sP 0) = true ∧ Std0 (sPd 0) = true := by
  decide +kernel

sym_walk wSPd0 := run code jt cutsBS (sPd 0).i (sPd 0).S

theorem SPd0_ok : wSPd0.S0.reg .rsp = some (.ptr 0 0) ∧ wSPd0.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 146)] [] (sPd 0) (sM3 0) (sPd 0).rs.length wSPd0.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sPd 0).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 146)] []) (sPd 0) (sM3 0) (sPd 0).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQz 0) with fs := [] } : GRecs).recs.all fun q => untouched wSPd0.S0 0 q.1 q.2) = true ∧
    ((([(872, prod 81 94 0), (1144, prod 81 95 0), (1936, prod 1 13 0)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sPd 0) wSPd0.S0 o o) = true ∧
    Std0 (sPd 0) = true ∧ Std0 (sM3 0) = true ∧ BornG (sPd 0) = true ∧ LabsOk (sPd 0) = true := by
  decide +kernel

sym_walk wSM30 := run code jt cutsBS (sM3 0).i (sM3 0).S

theorem SM30_ok : edgeOk2 [] (sM3 0) (sB3 0) (sM3 0).rs.length wSM30.S1 [] = true ∧
    writesWithin wSM30.S1 [] = true ∧ Std0 (sM3 0) = true ∧ Std0 (sB3 0) = true ∧
    BornG (sM3 0) = true ∧ (sM3 0).rs.length ∈ (sB3 0).born ∧
    (∀ q ∈ (sM3 0).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM3 0).dirty, q ∈ (sB3 0).dirty) ∧
    LabsOk (sM3 0) = true := by
  decide +kernel

sym_walk wSB30 := run code jt cutsBS (sB3 0).i (sB3 0).S

theorem SB30_ok : edgeOk2 [] (sB3 0) (sK3 0) 50 wSB30.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB30.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB3 0).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (sB3 0) (sK3 0) 50) = true ∧
    limG [(146, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQz 0) with fs := [] } : GRecs).recs.all fun q => untouched wSB30.S0 0 q.1 q.2) = true ∧
    ((([(872, prod 81 94 0), (1144, prod 81 95 0), (1936, prod 1 13 0)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sB3 0) wSB30.S0 o
            ((fun o => if o = 872 then 88 else if o = 1144 then 112 else o) o)) = true ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (sB3 0) wSB30.S0) = true ∧ wroteLen wSB30.S0 50 = true ∧
    Std0 (sB3 0) = true ∧ Std0 (sK3 0) = true ∧ LabsOk (sB3 0) = true := by
  decide +kernel

sym_walk wSK30 := run code jt cutsBS (sK3 0).i (sK3 0).S

theorem SK30_ok : wSK30.S0.reg .rsp = some (.ptr 0 0) ∧ wSK30.S0.reg .rdi = some (.ptr 0 1176) ∧
    wSK30.S0.reg .rsi = some (.ptr 0 1936) ∧ wSK30.S0.reg .rcx = some (.ptr 0 88) ∧
    wSK30.S0.reg .rdx = some (.lit 119) ∧ hasWord (sK3 0) wSK30.S0 ⟨0, 88 + 8, 8, .lit 0⟩ = true ∧
    hasWord (sK3 0) wSK30.S0 ⟨0, 88 + 32, 8, .lit 0⟩ = true ∧
    hasWord (sK3 0) wSK30.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    callOk2 [] [] [] (sK3 0) (sDr 0) 50 wSK30.S0 [(0, 0, 2064)]
      ([(1176, 48), (1936, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((sK3 0).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (1936, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (sK3 0) (sDr 0) 50) = true ∧
    (({ (rBQz 0) with fs := memVals 88 #v[prod 81 94 0, prod 81 95 0, constant 0] ++ [(1936, prod 1 13 0)] } :
        GRecs).recs.all fun q => untouched wSK30.S0 0 q.1 q.2) = true ∧
    Std0 (sK3 0) = true ∧ DirtyG (sK3 0) = true ∧ LimG (sK3 0) [(0, 0, 2064)] = true ∧
    BornG (sK3 0) = true ∧ LabsOk (sK3 0) = true ∧ Std0 (sDr 0) = true := by
  decide +kernel

sym_walk wSD0 := run code jt cutsBS (sDr 0).i (sDr 0).S

theorem SD0_ok : wSD0.S0.reg .rsp = some (.ptr 0 0) ∧ wSD0.S0.reg .rdi = some (.ptr 0 88) ∧
    wSD0.S0.reg .rsi = some (.lit 3) ∧
    callOk2 [] [] [] (sDr 0) (sX 0) 50 wSD0.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sDr 0).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (sDr 0) (sX 0) 50) = true ∧
    (({ { (rBQz 0) with
        fl := some ((flSlot 0).memory (prod 1 13 0) 119 #v[prod 81 94 0, prod 81 95 0, constant 0]),
        fs := [] } with fs := memVals 88 #v[prod 81 94 0, prod 81 95 0, constant 0] } :
            GRecs).recs.all fun q => untouched wSD0.S0 0 q.1 q.2) = true ∧
    Std0 (sDr 0) = true ∧ BornG (sDr 0) = true ∧ LabsOk (sDr 0) = true ∧ Std0 (sX 0) = true := by
  decide +kernel

sym_walk wSX0 := run code jt cutsBS (sX 0).i (sX 0).S

theorem SX0_ok : edgeOk2 [] (sX 0) (slotH 1) 50 wSX0.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSX0.S0 [(0, 0, 2064)] = true ∧
    ((sX 0).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sX 0) (slotH 1) 50) = true ∧
    (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSX0.S0 0 q.1 q.2) = true ∧ Std0 (sX 0) = true ∧
        Std0 (slotH 1) = true ∧ LabsOk (sX 0) = true := by
  decide +kernel

theorem flSlot0_succ : (flSlot 0).memory (prod 1 13 0) 119 #v[prod 81 94 0, prod 81 95 0, constant 0] = flSlot 1 := by
  rw [flSlot_succ]
  rfl

end

end ProverAsm.Bus.X64.LayoutTables.Tables
