module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OVec
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Memory
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts

/-!
# `tables`' phase B: value slot cell 1

The walks of slot 1's body (`SCuts`) and its steps (`SlotKit`), from the loop's head `slotH 1` to `slotH 2`. Its
limbs are `prod 81 96 0` and `constant 0`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wSH1 := run code jt cutsBSo (slotH 1).i (withRo (slotH 1) valueAtW).S

theorem sH1_ok : wSH1.S0.reg .rsp = some (.ptr 0 0) ∧ wSH1.S0.reg .rdi = some (.lit 58) ∧
    wSH1.S0.reg .rsi = some (.lit 62) ∧ wSH1.S0.reg .rdx = some (.lit 0) ∧
    callOk2 [] [(.rax, 140), (.rdx, 141)] [] (slotH 1) (sV1v 1) (slotH 1).rs.length wSH1.S0 [(0, 0, 2064)] [] []
      = true ∧
    ((slotH 1).dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [(.rax, 140), (.rdx, 141)] []) (slotH 1)
      (sV1v 1)) = true ∧ Std0 (slotH 1) = true ∧ Std0 (sV1v 1) = true ∧
    (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSH1.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wSV11 := run code jt cutsBSo (sV1 1).i (withRo (sV1 1) []).S

theorem sV11_ok : wSV11.S0.reg .rsp = some (.ptr 0 0) ∧ wSV11.S0.reg .rdi = some (.lit 66) ∧
    wSV11.S0.reg .rsi = some (.lit 62) ∧ wSV11.S0.reg .rdx = some (.lit 0) ∧
    callOk2 [] [(.rax, 142), (.rdx, 143)] [] (sV1 1) (sV2v 1) (sV1 1).rs.length wSV11.S0 [(0, 0, 2064)] [] []
      = true ∧
    ((sV1 1).dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [(.rax, 142), (.rdx, 143)] []) (sV1 1)
      (sV2v 1)) = true ∧ Std0 (sV1 1) = true ∧ Std0 (sV2v 1) = true ∧
    (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSV11.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wSV21 := run code jt cutsBSo (sV2 1).i (sV2 1).S

theorem SV21_ok : wSV21.S0.reg .rsp = some (.ptr 0 0) ∧ wSV21.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 144)] [] (sV2 1) (sM1 1) (sV2 1).rs.length wSV21.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sV2 1).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 144)] []) (sV2 1) (sM1 1) (sV2 1).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSV21.S0 0 q.1 q.2) = true ∧
    ((([] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sV2 1) wSV21.S0 o o) = true ∧
    Std0 (sV2 1) = true ∧ Std0 (sM1 1) = true ∧ BornG (sV2 1) = true ∧ LabsOk (sV2 1) = true := by
  decide +kernel

sym_walk wSM11 := run code jt cutsBSo (sM1 1).i (sM1 1).S

theorem SM11_ok : edgeOk2 [] (sM1 1) (sB1 1) (sM1 1).rs.length wSM11.S1 [] = true ∧
    writesWithin wSM11.S1 [] = true ∧ Std0 (sM1 1) = true ∧ Std0 (sB1 1) = true ∧
    BornG (sM1 1) = true ∧ (sM1 1).rs.length ∈ (sB1 1).born ∧
    (∀ q ∈ (sM1 1).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM1 1).dirty, q ∈ (sB1 1).dirty) ∧
    LabsOk (sM1 1) = true := by
  decide +kernel

sym_walk wSB11 := run code jt cutsBSo (sB1 1).i (sB1 1).S

theorem SB11_ok : edgeOk2 [(144, .ptr 50 0)] (sB1 1) (sC1c 1) 50 wSB11.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB11.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB1 1).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [(144, .ptr 50 0)] [] (sB1 1) (sC1c 1) 50) = true ∧
    limG [(144, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSB11.S0 0 q.1 q.2) = true ∧
    Std0 (sB1 1) = true ∧ Std0 (sC1c 1) = true ∧ LabsOk (sB1 1) = true := by
  decide +kernel

sym_walk wSC11 := run code jt cutsBSo (sC1c 1).i (sC1c 1).S

theorem SC11_ok : wSC11.S0.reg .rsp = some (.ptr 0 0) ∧ wSC11.S0.reg .rdi = some (.lit 16) ∧
    callOk2 [] [(.rax, 48)] [] (sC1c 1) (sK1 1) (sC1c 1).rs.length wSC11.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sC1c 1).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 48)] []) (sC1c 1) (sK1 1) (sC1c 1).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSC11.S0 0 q.1 q.2) = true ∧
    Std0 (sC1c 1) = true ∧ Std0 (sK1 1) = true ∧ BornG (sC1c 1) = true ∧ LabsOk (sC1c 1) = true := by
  decide +kernel

sym_walk wSK11 := run code jt cutsBSo (sK1 1).i (sK1 1).S

theorem SK11_ok : edgeOk2 [] (sK1 1) (sY1 1) (sK1 1).rs.length wSK11.S1 [] = true ∧
    writesWithin wSK11.S1 [] = true ∧ Std0 (sK1 1) = true ∧ Std0 (sY1 1) = true ∧
    BornG (sK1 1) = true ∧ (sK1 1).rs.length ∈ (sY1 1).born ∧
    (∀ q ∈ (sK1 1).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sK1 1).dirty, q ∈ (sY1 1).dirty) ∧
    LabsOk (sK1 1) = true := by
  decide +kernel

sym_walk wSY11 := run code jt cutsBSo (sY1 1).i (sY1 1).S

theorem SY11_ok : wSY11.S0.reg .rsp = some (.ptr 0 0) ∧ wSY11.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 49)] [] (sY1 1) (sL1 1) (sY1 1).rs.length wSY11.S0 [(0, 0, 2064), (50, 0, 16)] [] [] = true ∧
    ((sY1 1).dirty ++ [(0, 0, 2064), (50, 0, 16)] ++ []).all
      (coveredP [] (exOf [(.rax, 49)] []) (sY1 1) (sL1 1) (sY1 1).rs.length) = true ∧
    limG [(48, 16)] [(0, 0, 2064), (50, 0, 16)] labsB.length = true ∧
        (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSY11.S0 0 q.1 q.2) = true ∧
    Std0 (sY1 1) = true ∧ Std0 (sL1 1) = true ∧ BornG (sY1 1) = true ∧ LabsOk (sY1 1) = true := by
  decide +kernel

sym_walk wSL11 := run code jt cutsBSo (sL1 1).i (sL1 1).S

theorem SL11_ok : edgeOk2 [] (sL1 1) (sZ1 1) (sL1 1).rs.length wSL11.S1 [] = true ∧
    writesWithin wSL11.S1 [] = true ∧ Std0 (sL1 1) = true ∧ Std0 (sZ1 1) = true ∧
    BornG (sL1 1) = true ∧ (sL1 1).rs.length ∈ (sZ1 1).born ∧
    (∀ q ∈ (sL1 1).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sL1 1).dirty, q ∈ (sZ1 1).dirty) ∧
    LabsOk (sL1 1) = true := by
  decide +kernel

sym_walk wSZ11 := run code jt cutsBSo (sZ1 1).i (sZ1 1).S

theorem SZ11_ok : wSZ11.S0.reg .rsp = some (.ptr 0 0) ∧ wSZ11.S0.reg .rdi = some (.var 144) ∧
    callOk2 [] [] [] (sZ1 1) (sF1 1) (sZ1 1).rs.length wSZ11.S0 [(0, 0, 2064), (51, 0, 544)] [] [] = true ∧
    ((sZ1 1).dirty ++ [(0, 0, 2064), (51, 0, 544)] ++ []).all
      (coveredP [] (exOf [] []) (sZ1 1) (sF1 1) (sZ1 1).rs.length) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
        (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSZ11.S0 0 q.1 q.2) = true ∧
    Std0 (sZ1 1) = true ∧ Std0 (sF1 1) = true ∧ BornG (sZ1 1) = true ∧ LabsOk (sZ1 1) = true := by
  decide +kernel

sym_walk wSF11 := run code jt cutsBSo (sF1 1).i (sF1 1).S

theorem SF11_ok : edgeOk2 [] (sF1 1) (sR1 1) 50 wSF11.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSF11.S0 [(0, 0, 2064)] = true ∧
    ((sF1 1).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sF1 1) (sR1 1) 50) = true ∧
    limG [(48, 16), (49, 544)] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSF11.S0 0 q.1 q.2) = true ∧
    (formW 88 51 ++ (leafW 51 50 2).take 7 ++ keyW 50 [.lit 81, .lit 96]).all (hasWord (sF1 1) wSF11.S0) = true ∧
    hasLen (sF1 1) wSF11.S0 51 = true ∧
    Std0 (sF1 1) = true ∧ Std0 (sR1 1) = true ∧ LabsOk (sF1 1) = true := by
  decide +kernel

sym_walk wSR11 := run code jt cutsBSo (sR1 1).i (sR1 1).S

theorem SR11_ok : wSR11.S0.reg .rsp = some (.ptr 0 0) ∧ wSR11.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 145)] [] (sR1 1) (sM2 1) (sR1 1).rs.length wSR11.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sR1 1).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 145)] []) (sR1 1) (sM2 1) (sR1 1).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSR11.S0 0 q.1 q.2) = true ∧
    ((([(88, prod 81 96 0)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sR1 1) wSR11.S0 o o) = true ∧
    Std0 (sR1 1) = true ∧ Std0 (sM2 1) = true ∧ BornG (sR1 1) = true ∧ LabsOk (sR1 1) = true := by
  decide +kernel

sym_walk wSM21 := run code jt cutsBSo (sM2 1).i (sM2 1).S

theorem SM21_ok : edgeOk2 [] (sM2 1) (sB2 1) (sM2 1).rs.length wSM21.S1 [] = true ∧
    writesWithin wSM21.S1 [] = true ∧ Std0 (sM2 1) = true ∧ Std0 (sB2 1) = true ∧
    BornG (sM2 1) = true ∧ (sM2 1).rs.length ∈ (sB2 1).born ∧
    (∀ q ∈ (sM2 1).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM2 1).dirty, q ∈ (sB2 1).dirty) ∧
    LabsOk (sM2 1) = true := by
  decide +kernel

sym_walk wSB21 := run code jt cutsBSo (sB2 1).i (sB2 1).S

theorem SB21_ok : edgeOk2 [] (sB2 1) (sR2 1) 50 wSB21.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB21.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB2 1).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (sB2 1) (sR2 1) 50) = true ∧
    limG [(145, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSB21.S0 0 q.1 q.2) = true ∧
    ((([(88, prod 81 96 0)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sB2 1) wSB21.S0 o o) = true ∧
    (formWr 0 112 50 ++ constW 50).all (hasWord (sB2 1) wSB21.S0) = true ∧ wroteLen wSB21.S0 50 = true ∧
    Std0 (sB2 1) = true ∧ Std0 (sR2 1) = true ∧ LabsOk (sB2 1) = true := by
  decide +kernel

sym_walk wSR21 := run code jt cutsBSo (sR2 1).i (sR2 1).S

theorem SR21_ok : edgeOk2 [] (sR2 1) (sP 1) 50 wSR21.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSR21.S0 [(0, 0, 2064)] = true ∧
    ((sR2 1).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sR2 1) (sP 1) 50) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQ 1) with fs := [] } : GRecs).recs.all fun q => untouched wSR21.S0 0 q.1 q.2) = true ∧
    ((([(88, prod 81 96 0), (112, constant 0)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
        (sR2 1) wSR21.S0 o ((fun o => if o = 88 then 872 else 1144) o)) = true ∧
    Std0 (sR2 1) = true ∧ Std0 (sP 1) = true ∧ LabsOk (sR2 1) = true := by
  decide +kernel

sym_walk wSP1 := run code jt cutsBSo (sP 1).i (sP 1).S

theorem SP1_ok : wSP1.S0.reg .rsp = some (.ptr 0 0) ∧ wSP1.S0.reg .rdi = some (.ptr 0 1936) ∧
    wSP1.S0.reg .rsi = some (.var 32) ∧ wSP1.S0.reg .rdx = some (.lit 13) ∧
    wSP1.S0.reg .rcx = some (.lit 1) ∧
    callOk2 [] [] [] (sP 1) (sPd 1) 50 wSP1.S0 [(0, 0, 2064)] [(0, 1936, 1936 + 24)] [] = true ∧
    ((sP 1).dirty ++ [(0, 0, 2064)] ++ [(0, 1936, 1936 + 24)]).all
      (coveredP [] (exOf [] []) (sP 1) (sPd 1) 50) = true ∧
          (({ (rBQ 1) with fs := [(872, prod 81 96 0), (1144, constant 0)] } :
              GRecs).recs.all fun q => untouched wSP1.S0 0 q.1 q.2) = true ∧
    Std0 (sP 1) = true ∧ DirtyG (sP 1) = true ∧ LimG (sP 1) [(0, 0, 2064)] = true ∧
    BornG (sP 1) = true ∧ LabsOk (sP 1) = true ∧ Std0 (sPd 1) = true := by
  decide +kernel

sym_walk wSPd1 := run code jt cutsBSo (sPd 1).i (sPd 1).S

theorem SPd1_ok : wSPd1.S0.reg .rsp = some (.ptr 0 0) ∧ wSPd1.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 146)] [] (sPd 1) (sM3 1) (sPd 1).rs.length wSPd1.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sPd 1).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 146)] []) (sPd 1) (sM3 1) (sPd 1).rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
        (({ (rBQz 1) with fs := [] } : GRecs).recs.all fun q => untouched wSPd1.S0 0 q.1 q.2) = true ∧
    ((([(872, prod 81 96 0), (1144, constant 0), (1936, prod 1 13 1)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sPd 1) wSPd1.S0 o o) = true ∧
    Std0 (sPd 1) = true ∧ Std0 (sM3 1) = true ∧ BornG (sPd 1) = true ∧ LabsOk (sPd 1) = true := by
  decide +kernel

sym_walk wSM31 := run code jt cutsBSo (sM3 1).i (sM3 1).S

theorem SM31_ok : edgeOk2 [] (sM3 1) (sB3 1) (sM3 1).rs.length wSM31.S1 [] = true ∧
    writesWithin wSM31.S1 [] = true ∧ Std0 (sM3 1) = true ∧ Std0 (sB3 1) = true ∧
    BornG (sM3 1) = true ∧ (sM3 1).rs.length ∈ (sB3 1).born ∧
    (∀ q ∈ (sM3 1).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (sM3 1).dirty, q ∈ (sB3 1).dirty) ∧
    LabsOk (sM3 1) = true := by
  decide +kernel

sym_walk wSB31 := run code jt cutsBSo (sB3 1).i (sB3 1).S

theorem SB31_ok : edgeOk2 [] (sB3 1) (sK3 1) 50 wSB31.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    writesWithin wSB31.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((sB3 1).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (sB3 1) (sK3 1) 50) = true ∧
    limG [(146, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
        (({ (rBQz 1) with fs := [] } : GRecs).recs.all fun q => untouched wSB31.S0 0 q.1 q.2) = true ∧
    ((([(872, prod 81 96 0), (1144, constant 0), (1936, prod 1 13 1)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (sB3 1) wSB31.S0 o
            ((fun o => if o = 872 then 88 else if o = 1144 then 112 else o) o)) = true ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (sB3 1) wSB31.S0) = true ∧ wroteLen wSB31.S0 50 = true ∧
    Std0 (sB3 1) = true ∧ Std0 (sK3 1) = true ∧ LabsOk (sB3 1) = true := by
  decide +kernel

sym_walk wSK31 := run code jt cutsBSo (sK3 1).i (sK3 1).S

theorem SK31_ok : wSK31.S0.reg .rsp = some (.ptr 0 0) ∧ wSK31.S0.reg .rdi = some (.ptr 0 1176) ∧
    wSK31.S0.reg .rsi = some (.ptr 0 1936) ∧ wSK31.S0.reg .rcx = some (.ptr 0 88) ∧
    wSK31.S0.reg .rdx = some (.lit 120) ∧ hasWord (sK3 1) wSK31.S0 ⟨0, 88 + 8, 8, .lit 0⟩ = true ∧
    hasWord (sK3 1) wSK31.S0 ⟨0, 88 + 32, 8, .lit 0⟩ = true ∧
    hasWord (sK3 1) wSK31.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    callOk2 [] [] [] (sK3 1) (sDr 1) 50 wSK31.S0 [(0, 0, 2064)]
      ([(1176, 48), (1936, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((sK3 1).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (1936, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (sK3 1) (sDr 1) 50) = true ∧
    (({ (rBQz 1) with fs := memVals 88 #v[prod 81 96 0, constant 0, constant 0] ++ [(1936, prod 1 13 1)] } :
        GRecs).recs.all fun q => untouched wSK31.S0 0 q.1 q.2) = true ∧
    Std0 (sK3 1) = true ∧ DirtyG (sK3 1) = true ∧ LimG (sK3 1) [(0, 0, 2064)] = true ∧
    BornG (sK3 1) = true ∧ LabsOk (sK3 1) = true ∧ Std0 (sDr 1) = true := by
  decide +kernel

sym_walk wSD1 := run code jt cutsBSo (sDr 1).i (sDr 1).S

theorem SD1_ok : wSD1.S0.reg .rsp = some (.ptr 0 0) ∧ wSD1.S0.reg .rdi = some (.ptr 0 88) ∧
    wSD1.S0.reg .rsi = some (.lit 3) ∧
    callOk2 [] [] [] (sDr 1) (sX 1) 50 wSD1.S0 [(0, 0, 2064)] [] [] = true ∧
    ((sDr 1).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (sDr 1) (sX 1) 50) = true ∧
    (({ { (rBQz 1) with fl := some ((flSlot 1).memory (prod 1 13 1) 120 #v[prod 81 96 0, constant 0, constant 0]), fs :=
        [] } with fs := memVals 88 #v[prod 81 96 0, constant 0, constant 0] } :
            GRecs).recs.all fun q => untouched wSD1.S0 0 q.1 q.2) = true ∧
    Std0 (sDr 1) = true ∧ BornG (sDr 1) = true ∧ LabsOk (sDr 1) = true ∧ Std0 (sX 1) = true := by
  decide +kernel

sym_walk wSX1 := run code jt cutsBSo (sX 1).i (sX 1).S

theorem SX1_ok : edgeOk2 [] (sX 1) (slotH 2) 50 wSX1.S0 [(0, 0, 2064)] = true ∧
    writesWithin wSX1.S0 [(0, 0, 2064)] = true ∧
    ((sX 1).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (sX 1) (slotH 2) 50) = true ∧
    (({ (rBQ 2) with fs := [] } : GRecs).recs.all fun q => untouched wSX1.S0 0 q.1 q.2) = true ∧ Std0 (sX 1) = true ∧
        Std0 (slotH 2) = true ∧ LabsOk (sX 1) = true := by
  decide +kernel

theorem flSlot1_succ : (flSlot 1).memory (prod 1 13 1) 120 #v[prod 81 96 0, constant 0, constant 0] = flSlot 2 := by
  rw [flSlot_succ]
  rfl

end

end ProverAsm.Bus.X64.LayoutTables.Tables
