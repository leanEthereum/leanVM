module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 3

The walks of output cell 3's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 3` to
`kH 4`; KECCAK's `Flushes` `flOut 4`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH3 := run code jt cutsBOut (kH 3).i (kH 3).S

theorem KH3_ok : Std0 (kH 3) = true ∧ Std0 (kL1 3) = true ∧ DirtyG (kH 3) = true ∧
    LimG (kH 3) [(0, 0, 2064)] = true ∧ BornG (kH 3) = true ∧ LabsOk (kH 3) = true ∧
    callOk2 [] [] [] (kH 3) (kL1 3) 51 wKH3.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 3).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 3) (kL1 3) 51) = true ∧
    wKH3.S0.reg .rsp = some (.ptr 0 0) ∧ wKH3.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH3.S0 .rsi .rdx (((keccakCellLanesRs false).getD 3 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH3.S0 .rcx .r8 (((keccakCellLanesRs true).getD 3 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH3.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 3) wKH3.S0 ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 3) with fs := [] } : GRecs).recs.all fun q => untouched wKH3.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL13 := run code jt cutsBOut (kL1 3).i (kL1 3).S

theorem KL13_ok : Std0 (kL1 3) = true ∧ Std0 (kL2 3) = true ∧ DirtyG (kL1 3) = true ∧
    LimG (kL1 3) [(0, 0, 2064)] = true ∧ BornG (kL1 3) = true ∧ LabsOk (kL1 3) = true ∧
    callOk2 [] [] [] (kL1 3) (kL2 3) 51 wKL13.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 3).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 3) (kL2 3) 51) = true ∧
    wKL13.S0.reg .rsp = some (.ptr 0 0) ∧ wKL13.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL13.S0 .rsi .rdx (((keccakCellLanesRs false).getD 3 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL13.S0 .rcx .r8 (((keccakCellLanesRs true).getD 3 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL13.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 3) wKL13.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 3) with fs := [(848, outLoRs 3)] } : GRecs).recs.all fun q => untouched wKL13.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL23 := run code jt cutsBOut (kL2 3).i (kL2 3).S

theorem KL23_ok : Std0 (kL2 3) = true ∧ Std0 (kP 3) = true ∧ DirtyG (kL2 3) = true ∧
    LimG (kL2 3) [(0, 0, 2064)] = true ∧ BornG (kL2 3) = true ∧ LabsOk (kL2 3) = true ∧
    callOk2 [] [] [] (kL2 3) (kP 3) 51 wKL23.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 3).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 3) (kP 3) 51) = true ∧
    wKL23.S0.reg .rsp = some (.ptr 0 0) ∧ wKL23.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL23.S0.reg .rsi = some (.var 32) ∧ wKL23.S0.reg .rdx = some (.var 42) ∧
    wKL23.S0.reg .rcx = some (.lit 3) ∧
        (({ (rBK 3) with fs := [(848, outLoRs 3), (824, outHiRs 3)] } :
            GRecs).recs.all fun q => untouched wKL23.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP3 := run code jt cutsBOut (kP 3).i (kP 3).S

theorem KP3_ok : Std0 (kP 3) = true ∧ Std0 (kQ1 3) = true ∧ DirtyG (kP 3) = true ∧
    LimG (kP 3) [(0, 0, 2064)] = true ∧ BornG (kP 3) = true ∧ LabsOk (kP 3) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 3) (kQ1 3) 51 wKP3.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 3).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 3) (kQ1 3) 51) = true ∧
    wKP3.S0.reg .rsp = some (.ptr 0 0) ∧ wKP3.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP3.S0.reg .rsi = some (.ptr 0 920) ∧ wKP3.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP3.S0.reg .rcx = some (.lit 6) ∧ (natsW 0 920 placeB).all (hasWord (kP 3) wKP3.S0) = true ∧
    (({ (rBKz 3) with fs := [] } : GRecs).recs.all fun q => untouched wKP3.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 3), (24, prod 1 12 3)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 3) wKP3.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ13 := run code jt cutsBOut (kQ1 3).i (kQ1 3).S

theorem KQ13_ok : Std0 (kQ1 3) = true ∧ Std0 (kQ2 3) = true ∧ DirtyG (kQ1 3) = true ∧
    LimG (kQ1 3) [(0, 0, 2064)] = true ∧ BornG (kQ1 3) = true ∧ LabsOk (kQ1 3) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 3) (kQ2 3) 51 wKQ13.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 3).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 3) (kQ2 3) 51) = true ∧
    wKQ13.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ13.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ13.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ13.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ13.S0.reg .rcx = some (.lit 7) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 3) wKQ13.S0) = true ∧
    (({ (rBKz 3) with fs := [] } : GRecs).recs.all fun q => untouched wKQ13.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 3), (56, keccakPlacedRs placeB (outLoRs 3) 6)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 3) wKQ13.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ23 := run code jt cutsBOut (kQ2 3).i (kQ2 3).S

theorem KQ23_ok : edgeOk2 [] (kQ2 3) (kV 3) 51 wKQ23.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ23.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 3).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 3) (kV 3) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 3) with fs := [] } : GRecs).recs.all fun q => untouched wKQ23.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 3), (56, keccakPlacedRs placeB (outLoRs 3) 6), (1032, keccakPlacedRs placeB (outHiRs 3) 7)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kQ2 3) wKQ23.S0 o
            ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 3) = true ∧ Std0 (kV 3) = true ∧ LabsOk (kQ2 3) = true := by
  decide +kernel

sym_walk wKV3 := run code jt cutsBOut (kV 3).i (kV 3).S

theorem KV3_ok : wKV3.S0.reg .rsp = some (.ptr 0 0) ∧ wKV3.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 3) (kM 3) (kV 3).rs.length wKV3.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 3).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 3) (kM 3) (kV 3).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 3) with fs := [] } : GRecs).recs.all fun q => untouched wKV3.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 3), (280, keccakPlacedRs placeB (outLoRs 3) 6), (1032, keccakPlacedRs placeB (outHiRs 3) 7)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kV 3) wKV3.S0 o o) = true ∧
    Std0 (kV 3) = true ∧ Std0 (kM 3) = true ∧ BornG (kV 3) = true ∧ LabsOk (kV 3) = true := by
  decide +kernel

sym_walk wKM3 := run code jt cutsBOut (kM 3).i (kM 3).S

theorem KM3_ok : edgeOk2 [] (kM 3) (kB 3) (kM 3).rs.length wKM3.S1 [] = true ∧
    writesWithin wKM3.S1 [] = true ∧ Std0 (kM 3) = true ∧ Std0 (kB 3) = true ∧
    BornG (kM 3) = true ∧ (kM 3).rs.length ∈ (kB 3).born ∧
    (∀ q ∈ (kM 3).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 3).dirty, q ∈ (kB 3).dirty) ∧
    LabsOk (kM 3) = true := by
  decide +kernel

sym_walk wKB3 := run code jt cutsBOut (kB 3).i (kB 3).S

theorem KB3_ok : edgeOk2 [] (kB 3) (kK 3) 51 wKB3.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB3.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 3).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 3) (kK 3) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 3) with fs := [] } : GRecs).recs.all fun q => untouched wKB3.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 3), (280, keccakPlacedRs placeB (outLoRs 3) 6), (1032, keccakPlacedRs placeB (outHiRs 3) 7)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kB 3) wKB3.S0 o
            ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 3) wKB3.S0) = true ∧ wroteLen wKB3.S0 51 = true ∧
    Std0 (kB 3) = true ∧ Std0 (kK 3) = true ∧ LabsOk (kB 3) = true := by
  decide +kernel

sym_walk wKK3 := run code jt cutsBOut (kK 3).i (kK 3).S

theorem KK3_ok : Std0 (kK 3) = true ∧ Std0 (kD 3) = true ∧ DirtyG (kK 3) = true ∧
    LimG (kK 3) [(0, 0, 2064)] = true ∧ BornG (kK 3) = true ∧ LabsOk (kK 3) = true ∧
    callOk2 [] [] [] (kK 3) (kD 3) 51 wKK3.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 3).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 3) (kD 3) 51) = true ∧
    wKK3.S0.reg .rsp = some (.ptr 0 0) ∧ wKK3.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 3) wKK3.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 3) wKK3.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 3) wKK3.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 3) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 3) 6, keccakPlacedRs placeB (outHiRs 3) 7,
        constant 0] ++ [(24, prod 1 12 3)] } : GRecs).recs.all fun q => untouched wKK3.S0 0 q.1 q.2) = true ∧
    wKK3.S0.reg .rsi = some (.ptr 0 56) ∧ wKK3.S0.reg .rdx = some (.lit (List.length [82])) ∧
    (natsW 0 56 [82]).all (hasWord (kK 3) wKK3.S0) = true ∧
    wKK3.S0.reg .rcx = some (.ptr 0 24) ∧ wKK3.S0.reg .r9 = some (.ptr 0 88) ∧
    wKK3.S0.reg .r8 = some (.lit 126) := by
  decide +kernel

sym_walk wKD3 := run code jt cutsBOut (kD 3).i (kD 3).S

theorem KD3_ok : Std0 (kD 3) = true ∧ Std0 (kX 3) = true ∧ BornG (kD 3) = true ∧ LabsOk (kD 3) = true ∧
    callOk2 [] [] [] (kD 3) (kX 3) 51 wKD3.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 3).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 3) (kX 3) 51) = true ∧
    wKD3.S0.reg .rsp = some (.ptr 0 0) ∧ wKD3.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD3.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 3) 6, keccakPlacedRs placeB (outHiRs 3) 7, constant 0]))) ∧
    (({ { (rBKz 3) with
        fl := some (((flOut 3).memoryIfAny [82]
            (prod 1 12 3) 126 #v[keccakPlacedRs placeB (outLoRs 3) 6, keccakPlacedRs placeB (outHiRs 3) 7,
                constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 3) 6, keccakPlacedRs placeB
                (outHiRs 3) 7, constant 0] } : GRecs).recs.all fun q => untouched wKD3.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKX3 := run code jt cutsBOut (kX 3).i (kX 3).S

theorem KX3_ok : edgeOk2 [] (kX 3) (kH 4) 51 wKX3.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX3.S0 [(0, 0, 2064)] = true ∧
    ((kX 3).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kX 3) (kH 4) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBK 4) with fs := [] } : GRecs).recs.all fun q => untouched wKX3.S0 0 q.1 q.2) = true ∧
    Std0 (kX 3) = true ∧ Std0 (kH 4) = true ∧ LabsOk (kX 3) = true := by
  decide +kernel

theorem flOut3_succ : (flOut 3).memoryIfAny [82]
    (prod 1 12 3) 126 #v[keccakPlacedRs placeB (outLoRs 3) 6, keccakPlacedRs placeB (outHiRs 3) 7,
        constant 0] = flOut 4 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 3**, from the loop's head `kH 3` to `kH 4`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 4`. -/
theorem out3_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmia : MemoryIfAnySpec rt Sm) (hSm : memoryIfAnyStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 3) (FS rt σ0 m0 (rBK 3) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 4) (FS rt σ0 m0 (rBK 4) [] kBl (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH3_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 3) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH3 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL13_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 3 with hz := [848] }) (fs := [(848, outLoRs 3)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL13 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL23_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 3) (r0 := { rBK 3 with hz := [848, 824] })
    (fs := [(848, outLoRs 3), (824, outHiRs 3)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL23 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 3 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 3), (824, outHiRs 3), (24, prod 1 12 3)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP3_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 3 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 3)
    (fs := [(824, outHiRs 3), (24, prod 1 12 3)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP3 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ13_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 3 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 3)
    (fs := [(24, prod 1 12 3), (56, keccakPlacedRs placeB (outLoRs 3) 6)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ13 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 3)
      [(24, prod 1 12 3), (56, keccakPlacedRs placeB (outLoRs 3) 6), (1032, keccakPlacedRs placeB (outHiRs 3) 7)] kBl
          (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ23_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 3)
      (fs := [(24, prod 1 12 3), (56, keccakPlacedRs placeB (outLoRs 3) 6),
          (1032, keccakPlacedRs placeB (outHiRs 3) 7)]) (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
              (p := 51) hp hpre hS wKQ23
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV3_ok
  refine Eventually.bind (f_malL (r0 := rBKz 3)
      (fs := [(24, prod 1 12 3), (280, keccakPlacedRs placeB (outLoRs 3) 6),
          (1032, keccakPlacedRs placeB (outHiRs 3) 7)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV3 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM3_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM3 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB3_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 3)
      (fs := [(24, prod 1 12 3), (280, keccakPlacedRs placeB (outLoRs 3) 6),
          (1032, keccakPlacedRs placeB (outHiRs 3) 7)]) (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
              (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB3 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 3)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 3) 6, keccakPlacedRs placeB (outHiRs 3) 7, constant 0] ++
          [(24, prod 1 12 3)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rdx, flw, rcx, r9, r8⟩ := KK3_ok
  refine Eventually.bind (f_memIfAnyB (c := 12) (r0 := rBKz 3)
      (vs := #v[keccakPlacedRs placeB (outLoRs 3) 6, keccakPlacedRs placeB (outHiRs 3) 7, constant 0])
          (fA := prod 1 12 3) (ov := 88) (oa := 24)
    (cnt := 126) (fl := [82]) (ofl := 56) (j1 := 130) (j2 := 131) (p := 51) hp hmia hSm hpre wKK3 rfl a0 b0 dg lg
    bn al (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi
    rdx flw rcx r9 r8 (by decide) v1 v2 v3 un (by decide) (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD3_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 3) with
        fl := some
          (((flOut 3).memoryIfAny [82] (prod 1 12 3) 126 #v[keccakPlacedRs placeB (outLoRs 3) 6, keccakPlacedRs placeB
              (outHiRs 3) 7, constant 0])), fs := [] })
                  (fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 3) 6, keccakPlacedRs placeB (outHiRs 3) 7,
                      constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD3 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut3_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := KX3_ok
  exact (f_edgeL (r0 := rBK 4) (fs := []) (Q := fun _ => True) hp hpre hS wKX3 x6 x7 (by decide) rfl rfl rfl x4 x1
    x2 x3 x5 (by decide) (hA.reP ⟨hF, trivial⟩) rfl x8).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
