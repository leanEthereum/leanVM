module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 2

The walks of output cell 2's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 2` to
`kH 3`; KECCAK's `Flushes` `flOut 3`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH2 := run code jt cutsBOut (kH 2).i (kH 2).S

theorem KH2_ok : Std0 (kH 2) = true ∧ Std0 (kL1 2) = true ∧ DirtyG (kH 2) = true ∧
    LimG (kH 2) [(0, 0, 2064)] = true ∧ BornG (kH 2) = true ∧ LabsOk (kH 2) = true ∧
    callOk2 [] [] [] (kH 2) (kL1 2) 51 wKH2.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 2).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 2) (kL1 2) 51) = true ∧
    wKH2.S0.reg .rsp = some (.ptr 0 0) ∧ wKH2.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH2.S0 .rsi .rdx (((keccakCellLanesRs false).getD 2 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH2.S0 .rcx .r8 (((keccakCellLanesRs true).getD 2 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH2.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 2) wKH2.S0 ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 2) with fs := [] } : GRecs).recs.all fun q => untouched wKH2.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL12 := run code jt cutsBOut (kL1 2).i (kL1 2).S

theorem KL12_ok : Std0 (kL1 2) = true ∧ Std0 (kL2 2) = true ∧ DirtyG (kL1 2) = true ∧
    LimG (kL1 2) [(0, 0, 2064)] = true ∧ BornG (kL1 2) = true ∧ LabsOk (kL1 2) = true ∧
    callOk2 [] [] [] (kL1 2) (kL2 2) 51 wKL12.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 2).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 2) (kL2 2) 51) = true ∧
    wKL12.S0.reg .rsp = some (.ptr 0 0) ∧ wKL12.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL12.S0 .rsi .rdx (((keccakCellLanesRs false).getD 2 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL12.S0 .rcx .r8 (((keccakCellLanesRs true).getD 2 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL12.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 2) wKL12.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 2) with fs := [(848, outLoRs 2)] } : GRecs).recs.all fun q => untouched wKL12.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL22 := run code jt cutsBOut (kL2 2).i (kL2 2).S

theorem KL22_ok : Std0 (kL2 2) = true ∧ Std0 (kP 2) = true ∧ DirtyG (kL2 2) = true ∧
    LimG (kL2 2) [(0, 0, 2064)] = true ∧ BornG (kL2 2) = true ∧ LabsOk (kL2 2) = true ∧
    callOk2 [] [] [] (kL2 2) (kP 2) 51 wKL22.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 2).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 2) (kP 2) 51) = true ∧
    wKL22.S0.reg .rsp = some (.ptr 0 0) ∧ wKL22.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL22.S0.reg .rsi = some (.var 32) ∧ wKL22.S0.reg .rdx = some (.var 42) ∧
    wKL22.S0.reg .rcx = some (.lit 2) ∧
        (({ (rBK 2) with fs := [(848, outLoRs 2), (824, outHiRs 2)] } :
            GRecs).recs.all fun q => untouched wKL22.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP2 := run code jt cutsBOut (kP 2).i (kP 2).S

theorem KP2_ok : Std0 (kP 2) = true ∧ Std0 (kQ1 2) = true ∧ DirtyG (kP 2) = true ∧
    LimG (kP 2) [(0, 0, 2064)] = true ∧ BornG (kP 2) = true ∧ LabsOk (kP 2) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 2) (kQ1 2) 51 wKP2.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 2).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 2) (kQ1 2) 51) = true ∧
    wKP2.S0.reg .rsp = some (.ptr 0 0) ∧ wKP2.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP2.S0.reg .rsi = some (.ptr 0 920) ∧ wKP2.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP2.S0.reg .rcx = some (.lit 4) ∧ (natsW 0 920 placeB).all (hasWord (kP 2) wKP2.S0) = true ∧
    (({ (rBKz 2) with fs := [] } : GRecs).recs.all fun q => untouched wKP2.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 2), (24, prod 1 12 2)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 2) wKP2.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ12 := run code jt cutsBOut (kQ1 2).i (kQ1 2).S

theorem KQ12_ok : Std0 (kQ1 2) = true ∧ Std0 (kQ2 2) = true ∧ DirtyG (kQ1 2) = true ∧
    LimG (kQ1 2) [(0, 0, 2064)] = true ∧ BornG (kQ1 2) = true ∧ LabsOk (kQ1 2) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 2) (kQ2 2) 51 wKQ12.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 2).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 2) (kQ2 2) 51) = true ∧
    wKQ12.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ12.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ12.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ12.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ12.S0.reg .rcx = some (.lit 5) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 2) wKQ12.S0) = true ∧
    (({ (rBKz 2) with fs := [] } : GRecs).recs.all fun q => untouched wKQ12.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 2), (56, keccakPlacedRs placeB (outLoRs 2) 4)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 2) wKQ12.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ22 := run code jt cutsBOut (kQ2 2).i (kQ2 2).S

theorem KQ22_ok : edgeOk2 [] (kQ2 2) (kV 2) 51 wKQ22.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ22.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 2).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 2) (kV 2) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 2) with fs := [] } : GRecs).recs.all fun q => untouched wKQ22.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 2), (56, keccakPlacedRs placeB (outLoRs 2) 4), (1032, keccakPlacedRs placeB (outHiRs 2) 5)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kQ2 2) wKQ22.S0 o
            ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 2) = true ∧ Std0 (kV 2) = true ∧ LabsOk (kQ2 2) = true := by
  decide +kernel

sym_walk wKV2 := run code jt cutsBOut (kV 2).i (kV 2).S

theorem KV2_ok : wKV2.S0.reg .rsp = some (.ptr 0 0) ∧ wKV2.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 2) (kM 2) (kV 2).rs.length wKV2.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 2).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 2) (kM 2) (kV 2).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 2) with fs := [] } : GRecs).recs.all fun q => untouched wKV2.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 2), (280, keccakPlacedRs placeB (outLoRs 2) 4), (1032, keccakPlacedRs placeB (outHiRs 2) 5)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kV 2) wKV2.S0 o o) = true ∧
    Std0 (kV 2) = true ∧ Std0 (kM 2) = true ∧ BornG (kV 2) = true ∧ LabsOk (kV 2) = true := by
  decide +kernel

sym_walk wKM2 := run code jt cutsBOut (kM 2).i (kM 2).S

theorem KM2_ok : edgeOk2 [] (kM 2) (kB 2) (kM 2).rs.length wKM2.S1 [] = true ∧
    writesWithin wKM2.S1 [] = true ∧ Std0 (kM 2) = true ∧ Std0 (kB 2) = true ∧
    BornG (kM 2) = true ∧ (kM 2).rs.length ∈ (kB 2).born ∧
    (∀ q ∈ (kM 2).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 2).dirty, q ∈ (kB 2).dirty) ∧
    LabsOk (kM 2) = true := by
  decide +kernel

sym_walk wKB2 := run code jt cutsBOut (kB 2).i (kB 2).S

theorem KB2_ok : edgeOk2 [] (kB 2) (kK 2) 51 wKB2.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB2.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 2).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 2) (kK 2) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 2) with fs := [] } : GRecs).recs.all fun q => untouched wKB2.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 2), (280, keccakPlacedRs placeB (outLoRs 2) 4), (1032, keccakPlacedRs placeB (outHiRs 2) 5)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kB 2) wKB2.S0 o
            ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 2) wKB2.S0) = true ∧ wroteLen wKB2.S0 51 = true ∧
    Std0 (kB 2) = true ∧ Std0 (kK 2) = true ∧ LabsOk (kB 2) = true := by
  decide +kernel

sym_walk wKK2 := run code jt cutsBOut (kK 2).i (kK 2).S

theorem KK2_ok : Std0 (kK 2) = true ∧ Std0 (kD 2) = true ∧ DirtyG (kK 2) = true ∧
    LimG (kK 2) [(0, 0, 2064)] = true ∧ BornG (kK 2) = true ∧ LabsOk (kK 2) = true ∧
    callOk2 [] [] [] (kK 2) (kD 2) 51 wKK2.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 2).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 2) (kD 2) 51) = true ∧
    wKK2.S0.reg .rsp = some (.ptr 0 0) ∧ wKK2.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 2) wKK2.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 2) wKK2.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 2) wKK2.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 2) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 2) 4, keccakPlacedRs placeB (outHiRs 2) 5,
        constant 0] ++ [(24, prod 1 12 2)] } : GRecs).recs.all fun q => untouched wKK2.S0 0 q.1 q.2) = true ∧
    wKK2.S0.reg .rsi = some (.ptr 50 0) ∧ wKK2.S0.reg .rdx = some (.lit (List.length [82, 91])) ∧
    (natsW 50 0 [82, 91]).all (hasWord (kK 2) wKK2.S0) = true ∧
    wKK2.S0.reg .rcx = some (.ptr 0 24) ∧ wKK2.S0.reg .r9 = some (.ptr 0 88) ∧
    wKK2.S0.reg .r8 = some (.lit 125) := by
  decide +kernel

sym_walk wKD2 := run code jt cutsBOut (kD 2).i (kD 2).S

theorem KD2_ok : Std0 (kD 2) = true ∧ Std0 (kX 2) = true ∧ BornG (kD 2) = true ∧ LabsOk (kD 2) = true ∧
    callOk2 [] [] [] (kD 2) (kX 2) 51 wKD2.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 2).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 2) (kX 2) 51) = true ∧
    wKD2.S0.reg .rsp = some (.ptr 0 0) ∧ wKD2.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD2.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 2) 4, keccakPlacedRs placeB (outHiRs 2) 5, constant 0]))) ∧
    (({ { (rBKz 2) with
        fl := some (((flOut 2).memoryIfAny [82, 91]
            (prod 1 12 2) 125 #v[keccakPlacedRs placeB (outLoRs 2) 4, keccakPlacedRs placeB (outHiRs 2) 5,
                constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 2) 4, keccakPlacedRs placeB
                (outHiRs 2) 5, constant 0] } : GRecs).recs.all fun q => untouched wKD2.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKX2 := run code jt cutsBOut (kX 2).i (kX 2).S

theorem KX2_ok : edgeOk2 [] (kX 2) (kH 3) 51 wKX2.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX2.S0 [(0, 0, 2064)] = true ∧
    ((kX 2).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kX 2) (kH 3) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBK 3) with fs := [] } : GRecs).recs.all fun q => untouched wKX2.S0 0 q.1 q.2) = true ∧
    Std0 (kX 2) = true ∧ Std0 (kH 3) = true ∧ LabsOk (kX 2) = true := by
  decide +kernel

theorem flOut2_succ : (flOut 2).memoryIfAny [82, 91]
    (prod 1 12 2) 125 #v[keccakPlacedRs placeB (outLoRs 2) 4, keccakPlacedRs placeB (outHiRs 2) 5,
        constant 0] = flOut 3 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 2**, from the loop's head `kH 2` to `kH 3`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 3`. -/
theorem out2_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmia : MemoryIfAnySpec rt Sm) (hSm : memoryIfAnyStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 2) (FS rt σ0 m0 (rBK 2) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 3) (FS rt σ0 m0 (rBK 3) [] kBl (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH2_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 2) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH2 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL12_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 2 with hz := [848] }) (fs := [(848, outLoRs 2)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL12 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL22_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 2) (r0 := { rBK 2 with hz := [848, 824] })
    (fs := [(848, outLoRs 2), (824, outHiRs 2)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL22 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 2 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 2), (824, outHiRs 2), (24, prod 1 12 2)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP2_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 2 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 2)
    (fs := [(824, outHiRs 2), (24, prod 1 12 2)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP2 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ12_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 2 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 2)
    (fs := [(24, prod 1 12 2), (56, keccakPlacedRs placeB (outLoRs 2) 4)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ12 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 2)
      [(24, prod 1 12 2), (56, keccakPlacedRs placeB (outLoRs 2) 4), (1032, keccakPlacedRs placeB (outHiRs 2) 5)] kBl
          (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ22_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 2)
      (fs := [(24, prod 1 12 2), (56, keccakPlacedRs placeB (outLoRs 2) 4),
          (1032, keccakPlacedRs placeB (outHiRs 2) 5)]) (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
              (p := 51) hp hpre hS wKQ22
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV2_ok
  refine Eventually.bind (f_malL (r0 := rBKz 2)
      (fs := [(24, prod 1 12 2), (280, keccakPlacedRs placeB (outLoRs 2) 4),
          (1032, keccakPlacedRs placeB (outHiRs 2) 5)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV2 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM2_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM2 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB2_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 2)
      (fs := [(24, prod 1 12 2), (280, keccakPlacedRs placeB (outLoRs 2) 4),
          (1032, keccakPlacedRs placeB (outHiRs 2) 5)]) (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
              (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB2 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 2)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 2) 4, keccakPlacedRs placeB (outHiRs 2) 5, constant 0] ++
          [(24, prod 1 12 2)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rdx, flw, rcx, r9, r8⟩ := KK2_ok
  refine Eventually.bind (f_memIfAnyH (c := 12) (r0 := rBKz 2)
      (vs := #v[keccakPlacedRs placeB (outLoRs 2) 4, keccakPlacedRs placeB (outHiRs 2) 5, constant 0])
          (fA := prod 1 12 2) (ov := 88) (oa := 24)
    (cnt := 125) (fl := [82, 91]) (rf := 50) (jb := 120) (nb := 32) (j1 := 130) (j2 := 131) (p := 51) hp hmia hSm hpre
    wKK2 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) ok cv rsp rdi rsi rdx flw rcx r9 r8 (by decide) v1
    v2 v3 un (by decide) (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD2_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 2) with
        fl := some
          (((flOut 2).memoryIfAny [82, 91]
              (prod 1 12 2) 125 #v[keccakPlacedRs placeB (outLoRs 2) 4, keccakPlacedRs placeB (outHiRs 2) 5,
                  constant 0])), fs := [] }) (fs :=
                      memVals 88 #v[keccakPlacedRs placeB (outLoRs 2) 4, keccakPlacedRs placeB (outHiRs 2) 5,
                          constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD2 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut2_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := KX2_ok
  exact (f_edgeL (r0 := rBK 3) (fs := []) (Q := fun _ => True) hp hpre hS wKX2 x6 x7 (by decide) rfl rfl rfl x4 x1
    x2 x3 x5 (by decide) (hA.reP ⟨hF, trivial⟩) rfl x8).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
