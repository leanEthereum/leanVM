module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 1

The walks of output cell 1's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 1` to
`kH 2`; KECCAK's `Flushes` `flOut 2`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH1 := run code jt cutsBOut (kH 1).i (kH 1).S

theorem KH1_ok : Std0 (kH 1) = true ∧ Std0 (kL1 1) = true ∧ DirtyG (kH 1) = true ∧
    LimG (kH 1) [(0, 0, 2064)] = true ∧ BornG (kH 1) = true ∧ LabsOk (kH 1) = true ∧
    callOk2 [] [] [] (kH 1) (kL1 1) 51 wKH1.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 1).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 1) (kL1 1) 51) = true ∧
    wKH1.S0.reg .rsp = some (.ptr 0 0) ∧ wKH1.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH1.S0 .rsi .rdx (((keccakCellLanesRs false).getD 1 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH1.S0 .rcx .r8 (((keccakCellLanesRs true).getD 1 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH1.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 1) wKH1.S0 ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 1) with fs := [] } : GRecs).recs.all fun q => untouched wKH1.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL11 := run code jt cutsBOut (kL1 1).i (kL1 1).S

theorem KL11_ok : Std0 (kL1 1) = true ∧ Std0 (kL2 1) = true ∧ DirtyG (kL1 1) = true ∧
    LimG (kL1 1) [(0, 0, 2064)] = true ∧ BornG (kL1 1) = true ∧ LabsOk (kL1 1) = true ∧
    callOk2 [] [] [] (kL1 1) (kL2 1) 51 wKL11.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 1).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 1) (kL2 1) 51) = true ∧
    wKL11.S0.reg .rsp = some (.ptr 0 0) ∧ wKL11.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL11.S0 .rsi .rdx (((keccakCellLanesRs false).getD 1 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL11.S0 .rcx .r8 (((keccakCellLanesRs true).getD 1 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL11.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 1) wKL11.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 1) with fs := [(848, outLoRs 1)] } : GRecs).recs.all fun q => untouched wKL11.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL21 := run code jt cutsBOut (kL2 1).i (kL2 1).S

theorem KL21_ok : Std0 (kL2 1) = true ∧ Std0 (kP 1) = true ∧ DirtyG (kL2 1) = true ∧
    LimG (kL2 1) [(0, 0, 2064)] = true ∧ BornG (kL2 1) = true ∧ LabsOk (kL2 1) = true ∧
    callOk2 [] [] [] (kL2 1) (kP 1) 51 wKL21.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 1).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 1) (kP 1) 51) = true ∧
    wKL21.S0.reg .rsp = some (.ptr 0 0) ∧ wKL21.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL21.S0.reg .rsi = some (.var 32) ∧ wKL21.S0.reg .rdx = some (.var 42) ∧
    wKL21.S0.reg .rcx = some (.lit 1) ∧
        (({ (rBK 1) with fs := [(848, outLoRs 1), (824, outHiRs 1)] } :
            GRecs).recs.all fun q => untouched wKL21.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP1 := run code jt cutsBOut (kP 1).i (kP 1).S

theorem KP1_ok : Std0 (kP 1) = true ∧ Std0 (kQ1 1) = true ∧ DirtyG (kP 1) = true ∧
    LimG (kP 1) [(0, 0, 2064)] = true ∧ BornG (kP 1) = true ∧ LabsOk (kP 1) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 1) (kQ1 1) 51 wKP1.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 1).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 1) (kQ1 1) 51) = true ∧
    wKP1.S0.reg .rsp = some (.ptr 0 0) ∧ wKP1.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP1.S0.reg .rsi = some (.ptr 0 920) ∧ wKP1.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP1.S0.reg .rcx = some (.lit 2) ∧ (natsW 0 920 placeB).all (hasWord (kP 1) wKP1.S0) = true ∧
    (({ (rBKz 1) with fs := [] } : GRecs).recs.all fun q => untouched wKP1.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 1), (24, prod 1 12 1)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 1) wKP1.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ11 := run code jt cutsBOut (kQ1 1).i (kQ1 1).S

theorem KQ11_ok : Std0 (kQ1 1) = true ∧ Std0 (kQ2 1) = true ∧ DirtyG (kQ1 1) = true ∧
    LimG (kQ1 1) [(0, 0, 2064)] = true ∧ BornG (kQ1 1) = true ∧ LabsOk (kQ1 1) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 1) (kQ2 1) 51 wKQ11.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 1).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 1) (kQ2 1) 51) = true ∧
    wKQ11.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ11.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ11.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ11.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ11.S0.reg .rcx = some (.lit 3) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 1) wKQ11.S0) = true ∧
    (({ (rBKz 1) with fs := [] } : GRecs).recs.all fun q => untouched wKQ11.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 1), (56, keccakPlacedRs placeB (outLoRs 1) 2)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 1) wKQ11.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ21 := run code jt cutsBOut (kQ2 1).i (kQ2 1).S

theorem KQ21_ok : edgeOk2 [] (kQ2 1) (kV 1) 51 wKQ21.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ21.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 1).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 1) (kV 1) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 1) with fs := [] } : GRecs).recs.all fun q => untouched wKQ21.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 1), (56, keccakPlacedRs placeB (outLoRs 1) 2), (1032, keccakPlacedRs placeB (outHiRs 1) 3)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kQ2 1) wKQ21.S0 o
            ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 1) = true ∧ Std0 (kV 1) = true ∧ LabsOk (kQ2 1) = true := by
  decide +kernel

sym_walk wKV1 := run code jt cutsBOut (kV 1).i (kV 1).S

theorem KV1_ok : wKV1.S0.reg .rsp = some (.ptr 0 0) ∧ wKV1.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 1) (kM 1) (kV 1).rs.length wKV1.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 1).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 1) (kM 1) (kV 1).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 1) with fs := [] } : GRecs).recs.all fun q => untouched wKV1.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 1), (280, keccakPlacedRs placeB (outLoRs 1) 2), (1032, keccakPlacedRs placeB (outHiRs 1) 3)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kV 1) wKV1.S0 o o) = true ∧
    Std0 (kV 1) = true ∧ Std0 (kM 1) = true ∧ BornG (kV 1) = true ∧ LabsOk (kV 1) = true := by
  decide +kernel

sym_walk wKM1 := run code jt cutsBOut (kM 1).i (kM 1).S

theorem KM1_ok : edgeOk2 [] (kM 1) (kB 1) (kM 1).rs.length wKM1.S1 [] = true ∧
    writesWithin wKM1.S1 [] = true ∧ Std0 (kM 1) = true ∧ Std0 (kB 1) = true ∧
    BornG (kM 1) = true ∧ (kM 1).rs.length ∈ (kB 1).born ∧
    (∀ q ∈ (kM 1).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 1).dirty, q ∈ (kB 1).dirty) ∧
    LabsOk (kM 1) = true := by
  decide +kernel

sym_walk wKB1 := run code jt cutsBOut (kB 1).i (kB 1).S

theorem KB1_ok : edgeOk2 [] (kB 1) (kK 1) 51 wKB1.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB1.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 1).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 1) (kK 1) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 1) with fs := [] } : GRecs).recs.all fun q => untouched wKB1.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 1), (280, keccakPlacedRs placeB (outLoRs 1) 2), (1032, keccakPlacedRs placeB (outHiRs 1) 3)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kB 1) wKB1.S0 o
            ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 1) wKB1.S0) = true ∧ wroteLen wKB1.S0 51 = true ∧
    Std0 (kB 1) = true ∧ Std0 (kK 1) = true ∧ LabsOk (kB 1) = true := by
  decide +kernel

sym_walk wKK1 := run code jt cutsBOut (kK 1).i (kK 1).S

theorem KK1_ok : Std0 (kK 1) = true ∧ Std0 (kD 1) = true ∧ DirtyG (kK 1) = true ∧
    LimG (kK 1) [(0, 0, 2064)] = true ∧ BornG (kK 1) = true ∧ LabsOk (kK 1) = true ∧
    callOk2 [] [] [] (kK 1) (kD 1) 51 wKK1.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 1).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 1) (kD 1) 51) = true ∧
    wKK1.S0.reg .rsp = some (.ptr 0 0) ∧ wKK1.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 1) wKK1.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 1) wKK1.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 1) wKK1.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 1) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 1) 2, keccakPlacedRs placeB (outHiRs 1) 3,
        constant 0] ++ [(24, prod 1 12 1)] } : GRecs).recs.all fun q => untouched wKK1.S0 0 q.1 q.2) = true ∧
    wKK1.S0.reg .rsi = some (.ptr 0 24) ∧ wKK1.S0.reg .rcx = some (.ptr 0 88) ∧
    wKK1.S0.reg .rdx = some (.lit 124) := by
  decide +kernel

sym_walk wKD1 := run code jt cutsBOut (kD 1).i (kD 1).S

theorem KD1_ok : Std0 (kD 1) = true ∧ Std0 (kX 1) = true ∧ BornG (kD 1) = true ∧ LabsOk (kD 1) = true ∧
    callOk2 [] [] [] (kD 1) (kX 1) 51 wKD1.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 1).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 1) (kX 1) 51) = true ∧
    wKD1.S0.reg .rsp = some (.ptr 0 0) ∧ wKD1.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD1.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 1) 2, keccakPlacedRs placeB (outHiRs 1) 3, constant 0]))) ∧
    (({ { (rBKz 1) with
        fl := some (((flOut 1).memory
            (prod 1 12 1) 124 #v[keccakPlacedRs placeB (outLoRs 1) 2, keccakPlacedRs placeB (outHiRs 1) 3,
                constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 1) 2, keccakPlacedRs placeB
                (outHiRs 1) 3, constant 0] } : GRecs).recs.all fun q => untouched wKD1.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKX1 := run code jt cutsBOut (kX 1).i (kX 1).S

theorem KX1_ok : edgeOk2 [] (kX 1) (kH 2) 51 wKX1.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX1.S0 [(0, 0, 2064)] = true ∧
    ((kX 1).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kX 1) (kH 2) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBK 2) with fs := [] } : GRecs).recs.all fun q => untouched wKX1.S0 0 q.1 q.2) = true ∧
    Std0 (kX 1) = true ∧ Std0 (kH 2) = true ∧ LabsOk (kX 1) = true := by
  decide +kernel

theorem flOut1_succ : (flOut 1).memory
    (prod 1 12 1) 124 #v[keccakPlacedRs placeB (outLoRs 1) 2, keccakPlacedRs placeB (outHiRs 1) 3,
        constant 0] = flOut 2 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 1**, from the loop's head `kH 1` to `kH 2`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 2`. -/
theorem out1_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 1) (FS rt σ0 m0 (rBK 1) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 2) (FS rt σ0 m0 (rBK 2) [] kBl (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH1_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 1) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH1 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL11_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 1 with hz := [848] }) (fs := [(848, outLoRs 1)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL11 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL21_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 1) (r0 := { rBK 1 with hz := [848, 824] })
    (fs := [(848, outLoRs 1), (824, outHiRs 1)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL21 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 1 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 1), (824, outHiRs 1), (24, prod 1 12 1)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP1_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 1 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 1)
    (fs := [(824, outHiRs 1), (24, prod 1 12 1)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP1 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ11_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 1 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 1)
    (fs := [(24, prod 1 12 1), (56, keccakPlacedRs placeB (outLoRs 1) 2)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ11 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 1)
      [(24, prod 1 12 1), (56, keccakPlacedRs placeB (outLoRs 1) 2), (1032, keccakPlacedRs placeB (outHiRs 1) 3)] kBl
          (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ21_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 1)
      (fs := [(24, prod 1 12 1), (56, keccakPlacedRs placeB (outLoRs 1) 2),
          (1032, keccakPlacedRs placeB (outHiRs 1) 3)]) (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
              (p := 51) hp hpre hS wKQ21
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV1_ok
  refine Eventually.bind (f_malL (r0 := rBKz 1)
      (fs := [(24, prod 1 12 1), (280, keccakPlacedRs placeB (outLoRs 1) 2),
          (1032, keccakPlacedRs placeB (outHiRs 1) 3)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV1 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM1_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM1 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB1_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 1)
      (fs := [(24, prod 1 12 1), (280, keccakPlacedRs placeB (outLoRs 1) 2),
          (1032, keccakPlacedRs placeB (outHiRs 1) 3)]) (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
              (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB1 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 1)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 1) 2, keccakPlacedRs placeB (outHiRs 1) 3, constant 0] ++
          [(24, prod 1 12 1)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rcx, rdx⟩ := KK1_ok
  refine Eventually.bind (f_memB (c := 12) (r0 := rBKz 1)
      (vs := #v[keccakPlacedRs placeB (outLoRs 1) 2, keccakPlacedRs placeB (outHiRs 1) 3, constant 0])
          (fA := prod 1 12 1) (ov := 88) (oa := 24)
    (cnt := 124) (j1 := 130) (j2 := 131) (p := 51) hp hmem hSm hpre wKK1 rfl a0 b0 dg lg bn al (by decide) rfl rfl
    rfl rfl (by decide) (by decide) (by decide) ok cv rsp rdi rsi rcx rdx (by decide) v1 v2 v3 un (by decide)
    (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD1_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 1) with
        fl := some
          (((flOut 1).memory (prod 1 12 1) 124 #v[keccakPlacedRs placeB (outLoRs 1) 2, keccakPlacedRs placeB
              (outHiRs 1) 3, constant 0])), fs := [] })
                  (fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 1) 2, keccakPlacedRs placeB (outHiRs 1) 3,
                      constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD1 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut1_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := KX1_ok
  exact (f_edgeL (r0 := rBK 2) (fs := []) (Q := fun _ => True) hp hpre hS wKX1 x6 x7 (by decide) rfl rfl rfl x4 x1
    x2 x3 x5 (by decide) (hA.reP ⟨hF, trivial⟩) rfl x8).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
