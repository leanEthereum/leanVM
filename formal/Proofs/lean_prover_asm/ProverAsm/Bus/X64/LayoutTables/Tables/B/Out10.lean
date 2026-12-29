module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 10

The walks of output cell 10's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 10` to
`kH 11`; KECCAK's `Flushes` `flOut 11`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH10 := run code jt cutsBOut (kH 10).i (kH 10).S

theorem KH10_ok : Std0 (kH 10) = true ∧ Std0 (kL1 10) = true ∧ DirtyG (kH 10) = true ∧
    LimG (kH 10) [(0, 0, 2064)] = true ∧ BornG (kH 10) = true ∧ LabsOk (kH 10) = true ∧
    callOk2 [] [] [] (kH 10) (kL1 10) 51 wKH10.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 10).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 10) (kL1 10) 51) = true ∧
    wKH10.S0.reg .rsp = some (.ptr 0 0) ∧ wKH10.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH10.S0 .rsi .rdx (((keccakCellLanesRs false).getD 10 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH10.S0 .rcx .r8 (((keccakCellLanesRs true).getD 10 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH10.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 10) wKH10.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 10) with fs := [] } : GRecs).recs.all fun q => untouched wKH10.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL110 := run code jt cutsBOut (kL1 10).i (kL1 10).S

theorem KL110_ok : Std0 (kL1 10) = true ∧ Std0 (kL2 10) = true ∧ DirtyG (kL1 10) = true ∧
    LimG (kL1 10) [(0, 0, 2064)] = true ∧ BornG (kL1 10) = true ∧ LabsOk (kL1 10) = true ∧
    callOk2 [] [] [] (kL1 10) (kL2 10) 51 wKL110.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 10).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 10) (kL2 10) 51) = true ∧
    wKL110.S0.reg .rsp = some (.ptr 0 0) ∧ wKL110.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL110.S0 .rsi .rdx (((keccakCellLanesRs false).getD 10
        (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL110.S0 .rcx .r8 (((keccakCellLanesRs true).getD 10 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL110.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 10) wKL110.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 10) with fs := [(848, outLoRs 10)] } : GRecs).recs.all fun q => untouched wKL110.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL210 := run code jt cutsBOut (kL2 10).i (kL2 10).S

theorem KL210_ok : Std0 (kL2 10) = true ∧ Std0 (kP 10) = true ∧ DirtyG (kL2 10) = true ∧
    LimG (kL2 10) [(0, 0, 2064)] = true ∧ BornG (kL2 10) = true ∧ LabsOk (kL2 10) = true ∧
    callOk2 [] [] [] (kL2 10) (kP 10) 51 wKL210.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 10).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 10) (kP 10) 51) = true ∧
    wKL210.S0.reg .rsp = some (.ptr 0 0) ∧ wKL210.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL210.S0.reg .rsi = some (.var 32) ∧ wKL210.S0.reg .rdx = some (.var 42) ∧
    wKL210.S0.reg .rcx = some (.lit 10) ∧
        (({ (rBK 10) with fs := [(848, outLoRs 10), (824, outHiRs 10)] } :
            GRecs).recs.all fun q => untouched wKL210.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP10 := run code jt cutsBOut (kP 10).i (kP 10).S

theorem KP10_ok : Std0 (kP 10) = true ∧ Std0 (kQ1 10) = true ∧ DirtyG (kP 10) = true ∧
    LimG (kP 10) [(0, 0, 2064)] = true ∧ BornG (kP 10) = true ∧ LabsOk (kP 10) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 10) (kQ1 10) 51 wKP10.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 10).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 10) (kQ1 10) 51) = true ∧
    wKP10.S0.reg .rsp = some (.ptr 0 0) ∧ wKP10.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP10.S0.reg .rsi = some (.ptr 0 920) ∧ wKP10.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP10.S0.reg .rcx = some (.lit 20) ∧ (natsW 0 920 placeB).all (hasWord (kP 10) wKP10.S0) = true ∧
    (({ (rBKz 10) with fs := [] } : GRecs).recs.all fun q => untouched wKP10.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 10), (24, prod 1 12 10)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 10) wKP10.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ110 := run code jt cutsBOut (kQ1 10).i (kQ1 10).S

theorem KQ110_ok : Std0 (kQ1 10) = true ∧ Std0 (kQ2 10) = true ∧ DirtyG (kQ1 10) = true ∧
    LimG (kQ1 10) [(0, 0, 2064)] = true ∧ BornG (kQ1 10) = true ∧ LabsOk (kQ1 10) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 10) (kQ2 10) 51 wKQ110.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 10).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 10) (kQ2 10) 51) = true ∧
    wKQ110.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ110.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ110.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ110.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ110.S0.reg .rcx = some (.lit 21) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 10) wKQ110.S0) = true ∧
    (({ (rBKz 10) with fs := [] } : GRecs).recs.all fun q => untouched wKQ110.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 10), (56, keccakPlacedRs placeB (outLoRs 10) 20)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 10) wKQ110.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ210 := run code jt cutsBOut (kQ2 10).i (kQ2 10).S

theorem KQ210_ok : edgeOk2 [] (kQ2 10) (kV 10) 51 wKQ210.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ210.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 10).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 10) (kV 10) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 10) with fs := [] } : GRecs).recs.all fun q => untouched wKQ210.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 10), (56, keccakPlacedRs placeB (outLoRs 10) 20),
        (1032, keccakPlacedRs placeB (outHiRs 10) 21)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
            (kQ2 10) wKQ210.S0 o ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 10) = true ∧ Std0 (kV 10) = true ∧ LabsOk (kQ2 10) = true := by
  decide +kernel

sym_walk wKV10 := run code jt cutsBOut (kV 10).i (kV 10).S

theorem KV10_ok : wKV10.S0.reg .rsp = some (.ptr 0 0) ∧ wKV10.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 10) (kM 10) (kV 10).rs.length wKV10.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 10).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 10) (kM 10) (kV 10).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 10) with fs := [] } : GRecs).recs.all fun q => untouched wKV10.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 10), (280, keccakPlacedRs placeB (outLoRs 10) 20),
        (1032, keccakPlacedRs placeB (outHiRs 10) 21)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
            (kV 10) wKV10.S0 o o) = true ∧
    Std0 (kV 10) = true ∧ Std0 (kM 10) = true ∧ BornG (kV 10) = true ∧ LabsOk (kV 10) = true := by
  decide +kernel

sym_walk wKM10 := run code jt cutsBOut (kM 10).i (kM 10).S

theorem KM10_ok : edgeOk2 [] (kM 10) (kB 10) (kM 10).rs.length wKM10.S1 [] = true ∧
    writesWithin wKM10.S1 [] = true ∧ Std0 (kM 10) = true ∧ Std0 (kB 10) = true ∧
    BornG (kM 10) = true ∧ (kM 10).rs.length ∈ (kB 10).born ∧
    (∀ q ∈ (kM 10).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 10).dirty, q ∈ (kB 10).dirty) ∧
    LabsOk (kM 10) = true := by
  decide +kernel

sym_walk wKB10 := run code jt cutsBOut (kB 10).i (kB 10).S

theorem KB10_ok : edgeOk2 [] (kB 10) (kK 10) 51 wKB10.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB10.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 10).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 10) (kK 10) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 10) with fs := [] } : GRecs).recs.all fun q => untouched wKB10.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 10), (280, keccakPlacedRs placeB (outLoRs 10) 20),
        (1032, keccakPlacedRs placeB (outHiRs 10) 21)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
            (kB 10) wKB10.S0 o ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 10) wKB10.S0) = true ∧ wroteLen wKB10.S0 51 = true ∧
    Std0 (kB 10) = true ∧ Std0 (kK 10) = true ∧ LabsOk (kB 10) = true := by
  decide +kernel

sym_walk wKK10 := run code jt cutsBOut (kK 10).i (kK 10).S

theorem KK10_ok : Std0 (kK 10) = true ∧ Std0 (kD 10) = true ∧ DirtyG (kK 10) = true ∧
    LimG (kK 10) [(0, 0, 2064)] = true ∧ BornG (kK 10) = true ∧ LabsOk (kK 10) = true ∧
    callOk2 [] [] [] (kK 10) (kD 10) 51 wKK10.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 10).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 10) (kD 10) 51) = true ∧
    wKK10.S0.reg .rsp = some (.ptr 0 0) ∧ wKK10.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 10) wKK10.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 10) wKK10.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 10) wKK10.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 10) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 10) 20, keccakPlacedRs placeB (outHiRs 10) 21,
        constant 0] ++ [(24, prod 1 12 10)] } : GRecs).recs.all fun q => untouched wKK10.S0 0 q.1 q.2) = true ∧
    wKK10.S0.reg .rsi = some (.ptr 0 56) ∧ wKK10.S0.reg .rdx = some (.lit (List.length [82])) ∧
    (natsW 0 56 [82]).all (hasWord (kK 10) wKK10.S0) = true ∧
    wKK10.S0.reg .rcx = some (.ptr 0 24) ∧ wKK10.S0.reg .r9 = some (.ptr 0 88) ∧
    wKK10.S0.reg .r8 = some (.lit 133) := by
  decide +kernel

sym_walk wKD10 := run code jt cutsBOut (kD 10).i (kD 10).S

theorem KD10_ok : Std0 (kD 10) = true ∧ Std0 (kX 10) = true ∧ BornG (kD 10) = true ∧ LabsOk (kD 10) = true ∧
    callOk2 [] [] [] (kD 10) (kX 10) 51 wKD10.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 10).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 10) (kX 10) 51) = true ∧
    wKD10.S0.reg .rsp = some (.ptr 0 0) ∧ wKD10.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD10.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 10) 20, keccakPlacedRs placeB (outHiRs 10) 21, constant 0]))) ∧
    (({ { (rBKz 10) with
        fl := some (((flOut 10).memoryIfAny [82]
            (prod 1 12 10) 133 #v[keccakPlacedRs placeB (outLoRs 10) 20, keccakPlacedRs placeB
            (outHiRs 10) 21, constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 10) 20, keccakPlacedRs placeB (outHiRs 10) 21,
                    constant 0] } : GRecs).recs.all fun q => untouched wKD10.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKX10 := run code jt cutsBOut (kX 10).i (kX 10).S

theorem KX10_ok : edgeOk2 [] (kX 10) (kH 11) 51 wKX10.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX10.S0 [(0, 0, 2064)] = true ∧
    ((kX 10).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kX 10) (kH 11) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBK 11) with fs := [] } : GRecs).recs.all fun q => untouched wKX10.S0 0 q.1 q.2) = true ∧
    Std0 (kX 10) = true ∧ Std0 (kH 11) = true ∧ LabsOk (kX 10) = true := by
  decide +kernel

theorem flOut10_succ : (flOut 10).memoryIfAny [82]
    (prod 1 12 10) 133 #v[keccakPlacedRs placeB (outLoRs 10) 20, keccakPlacedRs placeB (outHiRs 10) 21,
        constant 0] = flOut 11 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 10**, from the loop's head `kH 10` to `kH 11`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 11`. -/
theorem out10_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmia : MemoryIfAnySpec rt Sm) (hSm : memoryIfAnyStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 10) (FS rt σ0 m0 (rBK 10) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 11) (FS rt σ0 m0 (rBK 11) [] kBl (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH10_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 10) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH10 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL110_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 10 with hz := [848] }) (fs := [(848, outLoRs 10)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL110 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL210_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 10) (r0 := { rBK 10 with hz := [848, 824] })
    (fs := [(848, outLoRs 10), (824, outHiRs 10)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL210 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 10 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 10), (824, outHiRs 10), (24, prod 1 12 10)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP10_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 10 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 10)
    (fs := [(824, outHiRs 10), (24, prod 1 12 10)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP10 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ110_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 10 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 10)
    (fs := [(24, prod 1 12 10), (56, keccakPlacedRs placeB (outLoRs 10) 20)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ110 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 10)
      [(24, prod 1 12 10), (56, keccakPlacedRs placeB (outLoRs 10) 20),
          (1032, keccakPlacedRs placeB (outHiRs 10) 21)] kBl
              (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ210_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 10)
      (fs := [(24, prod 1 12 10), (56, keccakPlacedRs placeB (outLoRs 10) 20),
          (1032, keccakPlacedRs placeB (outHiRs 10) 21)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (p := 51) hp hpre hS wKQ210
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV10_ok
  refine Eventually.bind (f_malL (r0 := rBKz 10)
      (fs := [(24, prod 1 12 10), (280, keccakPlacedRs placeB (outLoRs 10) 20),
          (1032, keccakPlacedRs placeB (outHiRs 10) 21)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV10 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM10_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM10 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB10_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 10)
      (fs := [(24, prod 1 12 10), (280, keccakPlacedRs placeB (outLoRs 10) 20),
          (1032, keccakPlacedRs placeB (outHiRs 10) 21)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB10 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 10)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 10) 20, keccakPlacedRs placeB (outHiRs 10) 21, constant 0] ++
          [(24, prod 1 12 10)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rdx, flw, rcx, r9, r8⟩ := KK10_ok
  refine Eventually.bind (f_memIfAnyB (c := 12) (r0 := rBKz 10)
      (vs := #v[keccakPlacedRs placeB (outLoRs 10) 20, keccakPlacedRs placeB (outHiRs 10) 21, constant 0])
          (fA := prod 1 12 10) (ov := 88) (oa := 24)
    (cnt := 133) (fl := [82]) (ofl := 56) (j1 := 130) (j2 := 131) (p := 51) hp hmia hSm hpre wKK10 rfl a0 b0 dg lg
    bn al (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi
    rdx flw rcx r9 r8 (by decide) v1 v2 v3 un (by decide) (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD10_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 10) with
        fl := some
          (((flOut 10).memoryIfAny [82] (prod 1 12 10) 133 #v[keccakPlacedRs placeB (outLoRs 10) 20,
              keccakPlacedRs placeB (outHiRs 10) 21, constant 0])), fs := [] })
                  (fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 10) 20, keccakPlacedRs placeB (outHiRs 10) 21,
                      constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD10 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut10_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := KX10_ok
  exact (f_edgeL (r0 := rBK 11) (fs := []) (Q := fun _ => True) hp hpre hS wKX10 x6 x7 (by decide) rfl rfl rfl x4 x1
    x2 x3 x5 (by decide) (hA.reP ⟨hF, trivial⟩) rfl x8).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
