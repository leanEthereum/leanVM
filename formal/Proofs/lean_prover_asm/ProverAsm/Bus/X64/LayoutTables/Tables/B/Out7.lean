module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 7

The walks of output cell 7's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 7` to
`kH 8`; KECCAK's `Flushes` `flOut 8`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH7 := run code jt cutsBOut (kH 7).i (kH 7).S

theorem KH7_ok : Std0 (kH 7) = true ∧ Std0 (kL1 7) = true ∧ DirtyG (kH 7) = true ∧
    LimG (kH 7) [(0, 0, 2064)] = true ∧ BornG (kH 7) = true ∧ LabsOk (kH 7) = true ∧
    callOk2 [] [] [] (kH 7) (kL1 7) 51 wKH7.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 7).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 7) (kL1 7) 51) = true ∧
    wKH7.S0.reg .rsp = some (.ptr 0 0) ∧ wKH7.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH7.S0 .rsi .rdx (((keccakCellLanesRs false).getD 7 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH7.S0 .rcx .r8 (((keccakCellLanesRs true).getD 7 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH7.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 7) wKH7.S0 ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 7) with fs := [] } : GRecs).recs.all fun q => untouched wKH7.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL17 := run code jt cutsBOut (kL1 7).i (kL1 7).S

theorem KL17_ok : Std0 (kL1 7) = true ∧ Std0 (kL2 7) = true ∧ DirtyG (kL1 7) = true ∧
    LimG (kL1 7) [(0, 0, 2064)] = true ∧ BornG (kL1 7) = true ∧ LabsOk (kL1 7) = true ∧
    callOk2 [] [] [] (kL1 7) (kL2 7) 51 wKL17.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 7).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 7) (kL2 7) 51) = true ∧
    wKL17.S0.reg .rsp = some (.ptr 0 0) ∧ wKL17.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL17.S0 .rsi .rdx (((keccakCellLanesRs false).getD 7 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL17.S0 .rcx .r8 (((keccakCellLanesRs true).getD 7 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL17.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 7) wKL17.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 7) with fs := [(848, outLoRs 7)] } : GRecs).recs.all fun q => untouched wKL17.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL27 := run code jt cutsBOut (kL2 7).i (kL2 7).S

theorem KL27_ok : Std0 (kL2 7) = true ∧ Std0 (kP 7) = true ∧ DirtyG (kL2 7) = true ∧
    LimG (kL2 7) [(0, 0, 2064)] = true ∧ BornG (kL2 7) = true ∧ LabsOk (kL2 7) = true ∧
    callOk2 [] [] [] (kL2 7) (kP 7) 51 wKL27.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 7).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 7) (kP 7) 51) = true ∧
    wKL27.S0.reg .rsp = some (.ptr 0 0) ∧ wKL27.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL27.S0.reg .rsi = some (.var 32) ∧ wKL27.S0.reg .rdx = some (.var 42) ∧
    wKL27.S0.reg .rcx = some (.lit 7) ∧
        (({ (rBK 7) with fs := [(848, outLoRs 7), (824, outHiRs 7)] } :
            GRecs).recs.all fun q => untouched wKL27.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP7 := run code jt cutsBOut (kP 7).i (kP 7).S

theorem KP7_ok : Std0 (kP 7) = true ∧ Std0 (kQ1 7) = true ∧ DirtyG (kP 7) = true ∧
    LimG (kP 7) [(0, 0, 2064)] = true ∧ BornG (kP 7) = true ∧ LabsOk (kP 7) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 7) (kQ1 7) 51 wKP7.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 7).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 7) (kQ1 7) 51) = true ∧
    wKP7.S0.reg .rsp = some (.ptr 0 0) ∧ wKP7.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP7.S0.reg .rsi = some (.ptr 0 920) ∧ wKP7.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP7.S0.reg .rcx = some (.lit 14) ∧ (natsW 0 920 placeB).all (hasWord (kP 7) wKP7.S0) = true ∧
    (({ (rBKz 7) with fs := [] } : GRecs).recs.all fun q => untouched wKP7.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 7), (24, prod 1 12 7)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 7) wKP7.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ17 := run code jt cutsBOut (kQ1 7).i (kQ1 7).S

theorem KQ17_ok : Std0 (kQ1 7) = true ∧ Std0 (kQ2 7) = true ∧ DirtyG (kQ1 7) = true ∧
    LimG (kQ1 7) [(0, 0, 2064)] = true ∧ BornG (kQ1 7) = true ∧ LabsOk (kQ1 7) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 7) (kQ2 7) 51 wKQ17.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 7).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 7) (kQ2 7) 51) = true ∧
    wKQ17.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ17.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ17.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ17.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ17.S0.reg .rcx = some (.lit 15) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 7) wKQ17.S0) = true ∧
    (({ (rBKz 7) with fs := [] } : GRecs).recs.all fun q => untouched wKQ17.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 7), (56, keccakPlacedRs placeB (outLoRs 7) 14)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 7) wKQ17.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ27 := run code jt cutsBOut (kQ2 7).i (kQ2 7).S

theorem KQ27_ok : edgeOk2 [] (kQ2 7) (kV 7) 51 wKQ27.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ27.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 7).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 7) (kV 7) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 7) with fs := [] } : GRecs).recs.all fun q => untouched wKQ27.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 7), (56, keccakPlacedRs placeB (outLoRs 7) 14), (1032, keccakPlacedRs placeB (outHiRs 7) 15)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kQ2 7) wKQ27.S0 o
            ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 7) = true ∧ Std0 (kV 7) = true ∧ LabsOk (kQ2 7) = true := by
  decide +kernel

sym_walk wKV7 := run code jt cutsBOut (kV 7).i (kV 7).S

theorem KV7_ok : wKV7.S0.reg .rsp = some (.ptr 0 0) ∧ wKV7.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 7) (kM 7) (kV 7).rs.length wKV7.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 7).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 7) (kM 7) (kV 7).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 7) with fs := [] } : GRecs).recs.all fun q => untouched wKV7.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 7), (280, keccakPlacedRs placeB (outLoRs 7) 14), (1032, keccakPlacedRs placeB (outHiRs 7) 15)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kV 7) wKV7.S0 o o) = true ∧
    Std0 (kV 7) = true ∧ Std0 (kM 7) = true ∧ BornG (kV 7) = true ∧ LabsOk (kV 7) = true := by
  decide +kernel

sym_walk wKM7 := run code jt cutsBOut (kM 7).i (kM 7).S

theorem KM7_ok : edgeOk2 [] (kM 7) (kB 7) (kM 7).rs.length wKM7.S1 [] = true ∧
    writesWithin wKM7.S1 [] = true ∧ Std0 (kM 7) = true ∧ Std0 (kB 7) = true ∧
    BornG (kM 7) = true ∧ (kM 7).rs.length ∈ (kB 7).born ∧
    (∀ q ∈ (kM 7).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 7).dirty, q ∈ (kB 7).dirty) ∧
    LabsOk (kM 7) = true := by
  decide +kernel

sym_walk wKB7 := run code jt cutsBOut (kB 7).i (kB 7).S

theorem KB7_ok : edgeOk2 [] (kB 7) (kK 7) 51 wKB7.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB7.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 7).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 7) (kK 7) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 7) with fs := [] } : GRecs).recs.all fun q => untouched wKB7.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 7), (280, keccakPlacedRs placeB (outLoRs 7) 14), (1032, keccakPlacedRs placeB (outHiRs 7) 15)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kB 7) wKB7.S0 o
            ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 7) wKB7.S0) = true ∧ wroteLen wKB7.S0 51 = true ∧
    Std0 (kB 7) = true ∧ Std0 (kK 7) = true ∧ LabsOk (kB 7) = true := by
  decide +kernel

sym_walk wKK7 := run code jt cutsBOut (kK 7).i (kK 7).S

theorem KK7_ok : Std0 (kK 7) = true ∧ Std0 (kD 7) = true ∧ DirtyG (kK 7) = true ∧
    LimG (kK 7) [(0, 0, 2064)] = true ∧ BornG (kK 7) = true ∧ LabsOk (kK 7) = true ∧
    callOk2 [] [] [] (kK 7) (kD 7) 51 wKK7.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 7).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 7) (kD 7) 51) = true ∧
    wKK7.S0.reg .rsp = some (.ptr 0 0) ∧ wKK7.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 7) wKK7.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 7) wKK7.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 7) wKK7.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 7) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 7) 14, keccakPlacedRs placeB (outHiRs 7) 15,
        constant 0] ++ [(24, prod 1 12 7)] } : GRecs).recs.all fun q => untouched wKK7.S0 0 q.1 q.2) = true ∧
    wKK7.S0.reg .rsi = some (.ptr 0 56) ∧ wKK7.S0.reg .rdx = some (.lit (List.length [82])) ∧
    (natsW 0 56 [82]).all (hasWord (kK 7) wKK7.S0) = true ∧
    wKK7.S0.reg .rcx = some (.ptr 0 24) ∧ wKK7.S0.reg .r9 = some (.ptr 0 88) ∧
    wKK7.S0.reg .r8 = some (.lit 130) := by
  decide +kernel

sym_walk wKD7 := run code jt cutsBOut (kD 7).i (kD 7).S

theorem KD7_ok : Std0 (kD 7) = true ∧ Std0 (kX 7) = true ∧ BornG (kD 7) = true ∧ LabsOk (kD 7) = true ∧
    callOk2 [] [] [] (kD 7) (kX 7) 51 wKD7.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 7).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 7) (kX 7) 51) = true ∧
    wKD7.S0.reg .rsp = some (.ptr 0 0) ∧ wKD7.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD7.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 7) 14, keccakPlacedRs placeB (outHiRs 7) 15, constant 0]))) ∧
    (({ { (rBKz 7) with
        fl := some (((flOut 7).memoryIfAny [82]
            (prod 1 12 7) 130 #v[keccakPlacedRs placeB (outLoRs 7) 14, keccakPlacedRs placeB (outHiRs 7) 15,
                constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 7) 14, keccakPlacedRs placeB
                (outHiRs 7) 15, constant 0] } : GRecs).recs.all fun q => untouched wKD7.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKX7 := run code jt cutsBOut (kX 7).i (kX 7).S

theorem KX7_ok : edgeOk2 [] (kX 7) (kH 8) 51 wKX7.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX7.S0 [(0, 0, 2064)] = true ∧
    ((kX 7).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kX 7) (kH 8) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBK 8) with fs := [] } : GRecs).recs.all fun q => untouched wKX7.S0 0 q.1 q.2) = true ∧
    Std0 (kX 7) = true ∧ Std0 (kH 8) = true ∧ LabsOk (kX 7) = true := by
  decide +kernel

theorem flOut7_succ : (flOut 7).memoryIfAny [82]
    (prod 1 12 7) 130 #v[keccakPlacedRs placeB (outLoRs 7) 14, keccakPlacedRs placeB (outHiRs 7) 15,
        constant 0] = flOut 8 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 7**, from the loop's head `kH 7` to `kH 8`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 8`. -/
theorem out7_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmia : MemoryIfAnySpec rt Sm) (hSm : memoryIfAnyStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 7) (FS rt σ0 m0 (rBK 7) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 8) (FS rt σ0 m0 (rBK 8) [] kBl (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH7_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 7) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH7 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL17_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 7 with hz := [848] }) (fs := [(848, outLoRs 7)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL17 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL27_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 7) (r0 := { rBK 7 with hz := [848, 824] })
    (fs := [(848, outLoRs 7), (824, outHiRs 7)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL27 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 7 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 7), (824, outHiRs 7), (24, prod 1 12 7)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP7_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 7 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 7)
    (fs := [(824, outHiRs 7), (24, prod 1 12 7)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP7 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ17_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 7 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 7)
    (fs := [(24, prod 1 12 7), (56, keccakPlacedRs placeB (outLoRs 7) 14)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ17 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 7)
      [(24, prod 1 12 7), (56, keccakPlacedRs placeB (outLoRs 7) 14), (1032, keccakPlacedRs placeB (outHiRs 7) 15)] kBl
          (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ27_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 7)
      (fs := [(24, prod 1 12 7), (56, keccakPlacedRs placeB (outLoRs 7) 14),
          (1032, keccakPlacedRs placeB (outHiRs 7) 15)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (p := 51) hp hpre hS wKQ27
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV7_ok
  refine Eventually.bind (f_malL (r0 := rBKz 7)
      (fs := [(24, prod 1 12 7), (280, keccakPlacedRs placeB (outLoRs 7) 14),
          (1032, keccakPlacedRs placeB (outHiRs 7) 15)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV7 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM7_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM7 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB7_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 7)
      (fs := [(24, prod 1 12 7), (280, keccakPlacedRs placeB (outLoRs 7) 14),
          (1032, keccakPlacedRs placeB (outHiRs 7) 15)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB7 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 7)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 7) 14, keccakPlacedRs placeB (outHiRs 7) 15, constant 0] ++
          [(24, prod 1 12 7)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rdx, flw, rcx, r9, r8⟩ := KK7_ok
  refine Eventually.bind (f_memIfAnyB (c := 12) (r0 := rBKz 7)
      (vs := #v[keccakPlacedRs placeB (outLoRs 7) 14, keccakPlacedRs placeB (outHiRs 7) 15, constant 0])
          (fA := prod 1 12 7) (ov := 88) (oa := 24)
    (cnt := 130) (fl := [82]) (ofl := 56) (j1 := 130) (j2 := 131) (p := 51) hp hmia hSm hpre wKK7 rfl a0 b0 dg lg
    bn al (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi
    rdx flw rcx r9 r8 (by decide) v1 v2 v3 un (by decide) (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD7_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 7) with
        fl := some
          (((flOut 7).memoryIfAny [82] (prod 1 12 7) 130 #v[keccakPlacedRs placeB (outLoRs 7) 14, keccakPlacedRs placeB
              (outHiRs 7) 15, constant 0])), fs := [] })
                  (fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 7) 14, keccakPlacedRs placeB (outHiRs 7) 15,
                      constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD7 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut7_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := KX7_ok
  exact (f_edgeL (r0 := rBK 8) (fs := []) (Q := fun _ => True) hp hpre hS wKX7 x6 x7 (by decide) rfl rfl rfl x4 x1
    x2 x3 x5 (by decide) (hA.reP ⟨hF, trivial⟩) rfl x8).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
