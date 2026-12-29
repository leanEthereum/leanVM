module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 12

The walks of output cell 12's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 12` to
`kX 12`; KECCAK's `Flushes` `flOut 13`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH12 := run code jt cutsBOut (kH 12).i (kH 12).S

theorem KH12_ok : Std0 (kH 12) = true ∧ Std0 (kL1 12) = true ∧ DirtyG (kH 12) = true ∧
    LimG (kH 12) [(0, 0, 2064)] = true ∧ BornG (kH 12) = true ∧ LabsOk (kH 12) = true ∧
    callOk2 [] [] [] (kH 12) (kL1 12) 51 wKH12.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 12).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 12) (kL1 12) 51) = true ∧
    wKH12.S0.reg .rsp = some (.ptr 0 0) ∧ wKH12.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH12.S0 .rsi .rdx (((keccakCellLanesRs false).getD 12 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH12.S0 .rcx .r8 (((keccakCellLanesRs true).getD 12 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH12.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 12) wKH12.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 12) with fs := [] } : GRecs).recs.all fun q => untouched wKH12.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL112 := run code jt cutsBOut (kL1 12).i (kL1 12).S

theorem KL112_ok : Std0 (kL1 12) = true ∧ Std0 (kL2 12) = true ∧ DirtyG (kL1 12) = true ∧
    LimG (kL1 12) [(0, 0, 2064)] = true ∧ BornG (kL1 12) = true ∧ LabsOk (kL1 12) = true ∧
    callOk2 [] [] [] (kL1 12) (kL2 12) 51 wKL112.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 12).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 12) (kL2 12) 51) = true ∧
    wKL112.S0.reg .rsp = some (.ptr 0 0) ∧ wKL112.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL112.S0 .rsi .rdx (((keccakCellLanesRs false).getD 12
        (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL112.S0 .rcx .r8 (((keccakCellLanesRs true).getD 12 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL112.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 12) wKL112.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 12) with fs := [(848, outLoRs 12)] } : GRecs).recs.all fun q => untouched wKL112.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL212 := run code jt cutsBOut (kL2 12).i (kL2 12).S

theorem KL212_ok : Std0 (kL2 12) = true ∧ Std0 (kP 12) = true ∧ DirtyG (kL2 12) = true ∧
    LimG (kL2 12) [(0, 0, 2064)] = true ∧ BornG (kL2 12) = true ∧ LabsOk (kL2 12) = true ∧
    callOk2 [] [] [] (kL2 12) (kP 12) 51 wKL212.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 12).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 12) (kP 12) 51) = true ∧
    wKL212.S0.reg .rsp = some (.ptr 0 0) ∧ wKL212.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL212.S0.reg .rsi = some (.var 32) ∧ wKL212.S0.reg .rdx = some (.var 42) ∧
    wKL212.S0.reg .rcx = some (.lit 12) ∧
        (({ (rBK 12) with fs := [(848, outLoRs 12), (824, outHiRs 12)] } :
            GRecs).recs.all fun q => untouched wKL212.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP12 := run code jt cutsBOut (kP 12).i (kP 12).S

theorem KP12_ok : Std0 (kP 12) = true ∧ Std0 (kQ1 12) = true ∧ DirtyG (kP 12) = true ∧
    LimG (kP 12) [(0, 0, 2064)] = true ∧ BornG (kP 12) = true ∧ LabsOk (kP 12) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 12) (kQ1 12) 51 wKP12.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 12).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 12) (kQ1 12) 51) = true ∧
    wKP12.S0.reg .rsp = some (.ptr 0 0) ∧ wKP12.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP12.S0.reg .rsi = some (.ptr 0 920) ∧ wKP12.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP12.S0.reg .rcx = some (.lit 24) ∧ (natsW 0 920 placeB).all (hasWord (kP 12) wKP12.S0) = true ∧
    (({ (rBKz 12) with fs := [] } : GRecs).recs.all fun q => untouched wKP12.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 12), (24, prod 1 12 12)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 12) wKP12.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ112 := run code jt cutsBOut (kQ1 12).i (kQ1 12).S

theorem KQ112_ok : Std0 (kQ1 12) = true ∧ Std0 (kQ2 12) = true ∧ DirtyG (kQ1 12) = true ∧
    LimG (kQ1 12) [(0, 0, 2064)] = true ∧ BornG (kQ1 12) = true ∧ LabsOk (kQ1 12) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 12) (kQ2 12) 51 wKQ112.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 12).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 12) (kQ2 12) 51) = true ∧
    wKQ112.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ112.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ112.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ112.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ112.S0.reg .rcx = some (.lit 25) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 12) wKQ112.S0) = true ∧
    (({ (rBKz 12) with fs := [] } : GRecs).recs.all fun q => untouched wKQ112.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 12), (56, keccakPlacedRs placeB (outLoRs 12) 24)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 12) wKQ112.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ212 := run code jt cutsBOut (kQ2 12).i (kQ2 12).S

theorem KQ212_ok : edgeOk2 [] (kQ2 12) (kV 12) 51 wKQ212.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ212.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 12).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 12) (kV 12) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 12) with fs := [] } : GRecs).recs.all fun q => untouched wKQ212.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 12), (56, keccakPlacedRs placeB (outLoRs 12) 24),
        (1032, keccakPlacedRs placeB (outHiRs 12) 25)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
            (kQ2 12) wKQ212.S0 o ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 12) = true ∧ Std0 (kV 12) = true ∧ LabsOk (kQ2 12) = true := by
  decide +kernel

sym_walk wKV12 := run code jt cutsBOut (kV 12).i (kV 12).S

theorem KV12_ok : wKV12.S0.reg .rsp = some (.ptr 0 0) ∧ wKV12.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 12) (kM 12) (kV 12).rs.length wKV12.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 12).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 12) (kM 12) (kV 12).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 12) with fs := [] } : GRecs).recs.all fun q => untouched wKV12.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 12), (280, keccakPlacedRs placeB (outLoRs 12) 24),
        (1032, keccakPlacedRs placeB (outHiRs 12) 25)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
            (kV 12) wKV12.S0 o o) = true ∧
    Std0 (kV 12) = true ∧ Std0 (kM 12) = true ∧ BornG (kV 12) = true ∧ LabsOk (kV 12) = true := by
  decide +kernel

sym_walk wKM12 := run code jt cutsBOut (kM 12).i (kM 12).S

theorem KM12_ok : edgeOk2 [] (kM 12) (kB 12) (kM 12).rs.length wKM12.S1 [] = true ∧
    writesWithin wKM12.S1 [] = true ∧ Std0 (kM 12) = true ∧ Std0 (kB 12) = true ∧
    BornG (kM 12) = true ∧ (kM 12).rs.length ∈ (kB 12).born ∧
    (∀ q ∈ (kM 12).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 12).dirty, q ∈ (kB 12).dirty) ∧
    LabsOk (kM 12) = true := by
  decide +kernel

sym_walk wKB12 := run code jt cutsBOut (kB 12).i (kB 12).S

theorem KB12_ok : edgeOk2 [] (kB 12) (kK 12) 51 wKB12.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB12.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 12).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 12) (kK 12) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 12) with fs := [] } : GRecs).recs.all fun q => untouched wKB12.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 12), (280, keccakPlacedRs placeB (outLoRs 12) 24),
        (1032, keccakPlacedRs placeB (outHiRs 12) 25)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
            (kB 12) wKB12.S0 o ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 12) wKB12.S0) = true ∧ wroteLen wKB12.S0 51 = true ∧
    Std0 (kB 12) = true ∧ Std0 (kK 12) = true ∧ LabsOk (kB 12) = true := by
  decide +kernel

sym_walk wKK12 := run code jt cutsBOut (kK 12).i (kK 12).S

theorem KK12_ok : Std0 (kK 12) = true ∧ Std0 (kD 12) = true ∧ DirtyG (kK 12) = true ∧
    LimG (kK 12) [(0, 0, 2064)] = true ∧ BornG (kK 12) = true ∧ LabsOk (kK 12) = true ∧
    callOk2 [] [] [] (kK 12) (kD 12) 51 wKK12.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 12).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 12) (kD 12) 51) = true ∧
    wKK12.S0.reg .rsp = some (.ptr 0 0) ∧ wKK12.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 12) wKK12.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 12) wKK12.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 12) wKK12.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 12) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 12) 24, keccakPlacedRs placeB (outHiRs 12) 25,
        constant 0] ++ [(24, prod 1 12 12)] } : GRecs).recs.all fun q => untouched wKK12.S0 0 q.1 q.2) = true ∧
    wKK12.S0.reg .rsi = some (.ptr 0 56) ∧ wKK12.S0.reg .rdx = some (.lit (List.length [82])) ∧
    (natsW 0 56 [82]).all (hasWord (kK 12) wKK12.S0) = true ∧
    wKK12.S0.reg .rcx = some (.ptr 0 24) ∧ wKK12.S0.reg .r9 = some (.ptr 0 88) ∧
    wKK12.S0.reg .r8 = some (.lit 135) := by
  decide +kernel

sym_walk wKD12 := run code jt cutsBOut (kD 12).i (kD 12).S

theorem KD12_ok : Std0 (kD 12) = true ∧ Std0 (kX 12) = true ∧ BornG (kD 12) = true ∧ LabsOk (kD 12) = true ∧
    callOk2 [] [] [] (kD 12) (kX 12) 51 wKD12.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 12).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 12) (kX 12) 51) = true ∧
    wKD12.S0.reg .rsp = some (.ptr 0 0) ∧ wKD12.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD12.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 12) 24, keccakPlacedRs placeB (outHiRs 12) 25, constant 0]))) ∧
    (({ { (rBKz 12) with
        fl := some (((flOut 12).memoryIfAny [82]
            (prod 1 12 12) 135 #v[keccakPlacedRs placeB (outLoRs 12) 24, keccakPlacedRs placeB
            (outHiRs 12) 25, constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 12) 24, keccakPlacedRs placeB (outHiRs 12) 25,
                    constant 0] } : GRecs).recs.all fun q => untouched wKD12.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem flOut12_succ : (flOut 12).memoryIfAny [82]
    (prod 1 12 12) 135 #v[keccakPlacedRs placeB (outLoRs 12) 24, keccakPlacedRs placeB (outHiRs 12) 25,
        constant 0] = flOut 13 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 12**, from the loop's head `kH 12` to `kX 12`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 13`. -/
theorem out12_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmia : MemoryIfAnySpec rt Sm) (hSm : memoryIfAnyStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 12) (FS rt σ0 m0 (rBK 12) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kX 12) (fun g d => GFacts rt σ0 m0 12 (rBK 13) (blksAt kBl g) g d) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH12_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 12) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH12 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL112_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 12 with hz := [848] }) (fs := [(848, outLoRs 12)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL112 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL212_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 12) (r0 := { rBK 12 with hz := [848, 824] })
    (fs := [(848, outLoRs 12), (824, outHiRs 12)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL212 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 12 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 12), (824, outHiRs 12), (24, prod 1 12 12)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP12_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 12 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 12)
    (fs := [(824, outHiRs 12), (24, prod 1 12 12)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP12 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ112_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 12 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 12)
    (fs := [(24, prod 1 12 12), (56, keccakPlacedRs placeB (outLoRs 12) 24)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ112 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 12)
      [(24, prod 1 12 12), (56, keccakPlacedRs placeB (outLoRs 12) 24),
          (1032, keccakPlacedRs placeB (outHiRs 12) 25)] kBl
              (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ212_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 12)
      (fs := [(24, prod 1 12 12), (56, keccakPlacedRs placeB (outLoRs 12) 24),
          (1032, keccakPlacedRs placeB (outHiRs 12) 25)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (p := 51) hp hpre hS wKQ212
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV12_ok
  refine Eventually.bind (f_malL (r0 := rBKz 12)
      (fs := [(24, prod 1 12 12), (280, keccakPlacedRs placeB (outLoRs 12) 24),
          (1032, keccakPlacedRs placeB (outHiRs 12) 25)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV12 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM12_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM12 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB12_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 12)
      (fs := [(24, prod 1 12 12), (280, keccakPlacedRs placeB (outLoRs 12) 24),
          (1032, keccakPlacedRs placeB (outHiRs 12) 25)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB12 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 12)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 12) 24, keccakPlacedRs placeB (outHiRs 12) 25, constant 0] ++
          [(24, prod 1 12 12)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rdx, flw, rcx, r9, r8⟩ := KK12_ok
  refine Eventually.bind (f_memIfAnyB (c := 12) (r0 := rBKz 12)
      (vs := #v[keccakPlacedRs placeB (outLoRs 12) 24, keccakPlacedRs placeB (outHiRs 12) 25, constant 0])
          (fA := prod 1 12 12) (ov := 88) (oa := 24)
    (cnt := 135) (fl := [82]) (ofl := 56) (j1 := 130) (j2 := 131) (p := 51) hp hmia hSm hpre wKK12 rfl a0 b0 dg lg
    bn al (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi
    rdx flw rcx r9 r8 (by decide) v1 v2 v3 un (by decide) (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD12_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 12) with
        fl := some
          (((flOut 12).memoryIfAny [82] (prod 1 12 12) 135 #v[keccakPlacedRs placeB (outLoRs 12) 24,
              keccakPlacedRs placeB (outHiRs 12) 25, constant 0])), fs := [] })
                  (fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 12) 24, keccakPlacedRs placeB (outHiRs 12) 25,
                      constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD12 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut12_succ] at hF
  exact .done _ (.inr ⟨g, hA.reP hF⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
