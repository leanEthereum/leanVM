module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 5

The walks of output cell 5's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 5` to
`kH 6`; KECCAK's `Flushes` `flOut 6`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH5 := run code jt cutsBOut (kH 5).i (kH 5).S

theorem KH5_ok : Std0 (kH 5) = true ∧ Std0 (kL1 5) = true ∧ DirtyG (kH 5) = true ∧
    LimG (kH 5) [(0, 0, 2064)] = true ∧ BornG (kH 5) = true ∧ LabsOk (kH 5) = true ∧
    callOk2 [] [] [] (kH 5) (kL1 5) 51 wKH5.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 5).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 5) (kL1 5) 51) = true ∧
    wKH5.S0.reg .rsp = some (.ptr 0 0) ∧ wKH5.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH5.S0 .rsi .rdx (((keccakCellLanesRs false).getD 5 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH5.S0 .rcx .r8 (((keccakCellLanesRs true).getD 5 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH5.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 5) wKH5.S0 ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 5) with fs := [] } : GRecs).recs.all fun q => untouched wKH5.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL15 := run code jt cutsBOut (kL1 5).i (kL1 5).S

theorem KL15_ok : Std0 (kL1 5) = true ∧ Std0 (kL2 5) = true ∧ DirtyG (kL1 5) = true ∧
    LimG (kL1 5) [(0, 0, 2064)] = true ∧ BornG (kL1 5) = true ∧ LabsOk (kL1 5) = true ∧
    callOk2 [] [] [] (kL1 5) (kL2 5) 51 wKL15.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 5).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 5) (kL2 5) 51) = true ∧
    wKL15.S0.reg .rsp = some (.ptr 0 0) ∧ wKL15.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL15.S0 .rsi .rdx (((keccakCellLanesRs false).getD 5 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL15.S0 .rcx .r8 (((keccakCellLanesRs true).getD 5 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL15.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 5) wKL15.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 5) with fs := [(848, outLoRs 5)] } : GRecs).recs.all fun q => untouched wKL15.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL25 := run code jt cutsBOut (kL2 5).i (kL2 5).S

theorem KL25_ok : Std0 (kL2 5) = true ∧ Std0 (kP 5) = true ∧ DirtyG (kL2 5) = true ∧
    LimG (kL2 5) [(0, 0, 2064)] = true ∧ BornG (kL2 5) = true ∧ LabsOk (kL2 5) = true ∧
    callOk2 [] [] [] (kL2 5) (kP 5) 51 wKL25.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 5).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 5) (kP 5) 51) = true ∧
    wKL25.S0.reg .rsp = some (.ptr 0 0) ∧ wKL25.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL25.S0.reg .rsi = some (.var 32) ∧ wKL25.S0.reg .rdx = some (.var 42) ∧
    wKL25.S0.reg .rcx = some (.lit 5) ∧
        (({ (rBK 5) with fs := [(848, outLoRs 5), (824, outHiRs 5)] } :
            GRecs).recs.all fun q => untouched wKL25.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP5 := run code jt cutsBOut (kP 5).i (kP 5).S

theorem KP5_ok : Std0 (kP 5) = true ∧ Std0 (kQ1 5) = true ∧ DirtyG (kP 5) = true ∧
    LimG (kP 5) [(0, 0, 2064)] = true ∧ BornG (kP 5) = true ∧ LabsOk (kP 5) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 5) (kQ1 5) 51 wKP5.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 5).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 5) (kQ1 5) 51) = true ∧
    wKP5.S0.reg .rsp = some (.ptr 0 0) ∧ wKP5.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP5.S0.reg .rsi = some (.ptr 0 920) ∧ wKP5.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP5.S0.reg .rcx = some (.lit 10) ∧ (natsW 0 920 placeB).all (hasWord (kP 5) wKP5.S0) = true ∧
    (({ (rBKz 5) with fs := [] } : GRecs).recs.all fun q => untouched wKP5.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 5), (24, prod 1 12 5)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 5) wKP5.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ15 := run code jt cutsBOut (kQ1 5).i (kQ1 5).S

theorem KQ15_ok : Std0 (kQ1 5) = true ∧ Std0 (kQ2 5) = true ∧ DirtyG (kQ1 5) = true ∧
    LimG (kQ1 5) [(0, 0, 2064)] = true ∧ BornG (kQ1 5) = true ∧ LabsOk (kQ1 5) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 5) (kQ2 5) 51 wKQ15.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 5).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 5) (kQ2 5) 51) = true ∧
    wKQ15.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ15.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ15.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ15.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ15.S0.reg .rcx = some (.lit 11) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 5) wKQ15.S0) = true ∧
    (({ (rBKz 5) with fs := [] } : GRecs).recs.all fun q => untouched wKQ15.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 5), (56, keccakPlacedRs placeB (outLoRs 5) 10)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 5) wKQ15.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ25 := run code jt cutsBOut (kQ2 5).i (kQ2 5).S

theorem KQ25_ok : edgeOk2 [] (kQ2 5) (kV 5) 51 wKQ25.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ25.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 5).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 5) (kV 5) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 5) with fs := [] } : GRecs).recs.all fun q => untouched wKQ25.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 5), (56, keccakPlacedRs placeB (outLoRs 5) 10), (1032, keccakPlacedRs placeB (outHiRs 5) 11)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kQ2 5) wKQ25.S0 o
            ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 5) = true ∧ Std0 (kV 5) = true ∧ LabsOk (kQ2 5) = true := by
  decide +kernel

sym_walk wKV5 := run code jt cutsBOut (kV 5).i (kV 5).S

theorem KV5_ok : wKV5.S0.reg .rsp = some (.ptr 0 0) ∧ wKV5.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 5) (kM 5) (kV 5).rs.length wKV5.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 5).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 5) (kM 5) (kV 5).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 5) with fs := [] } : GRecs).recs.all fun q => untouched wKV5.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 5), (280, keccakPlacedRs placeB (outLoRs 5) 10), (1032, keccakPlacedRs placeB (outHiRs 5) 11)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kV 5) wKV5.S0 o o) = true ∧
    Std0 (kV 5) = true ∧ Std0 (kM 5) = true ∧ BornG (kV 5) = true ∧ LabsOk (kV 5) = true := by
  decide +kernel

sym_walk wKM5 := run code jt cutsBOut (kM 5).i (kM 5).S

theorem KM5_ok : edgeOk2 [] (kM 5) (kB 5) (kM 5).rs.length wKM5.S1 [] = true ∧
    writesWithin wKM5.S1 [] = true ∧ Std0 (kM 5) = true ∧ Std0 (kB 5) = true ∧
    BornG (kM 5) = true ∧ (kM 5).rs.length ∈ (kB 5).born ∧
    (∀ q ∈ (kM 5).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 5).dirty, q ∈ (kB 5).dirty) ∧
    LabsOk (kM 5) = true := by
  decide +kernel

sym_walk wKB5 := run code jt cutsBOut (kB 5).i (kB 5).S

theorem KB5_ok : edgeOk2 [] (kB 5) (kK 5) 51 wKB5.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB5.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 5).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 5) (kK 5) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 5) with fs := [] } : GRecs).recs.all fun q => untouched wKB5.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 5), (280, keccakPlacedRs placeB (outLoRs 5) 10), (1032, keccakPlacedRs placeB (outHiRs 5) 11)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kB 5) wKB5.S0 o
            ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 5) wKB5.S0) = true ∧ wroteLen wKB5.S0 51 = true ∧
    Std0 (kB 5) = true ∧ Std0 (kK 5) = true ∧ LabsOk (kB 5) = true := by
  decide +kernel

sym_walk wKK5 := run code jt cutsBOut (kK 5).i (kK 5).S

theorem KK5_ok : Std0 (kK 5) = true ∧ Std0 (kD 5) = true ∧ DirtyG (kK 5) = true ∧
    LimG (kK 5) [(0, 0, 2064)] = true ∧ BornG (kK 5) = true ∧ LabsOk (kK 5) = true ∧
    callOk2 [] [] [] (kK 5) (kD 5) 51 wKK5.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 5).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 5) (kD 5) 51) = true ∧
    wKK5.S0.reg .rsp = some (.ptr 0 0) ∧ wKK5.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 5) wKK5.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 5) wKK5.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 5) wKK5.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 5) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 5) 10, keccakPlacedRs placeB (outHiRs 5) 11,
        constant 0] ++ [(24, prod 1 12 5)] } : GRecs).recs.all fun q => untouched wKK5.S0 0 q.1 q.2) = true ∧
    wKK5.S0.reg .rsi = some (.ptr 0 56) ∧ wKK5.S0.reg .rdx = some (.lit (List.length [82])) ∧
    (natsW 0 56 [82]).all (hasWord (kK 5) wKK5.S0) = true ∧
    wKK5.S0.reg .rcx = some (.ptr 0 24) ∧ wKK5.S0.reg .r9 = some (.ptr 0 88) ∧
    wKK5.S0.reg .r8 = some (.lit 128) := by
  decide +kernel

sym_walk wKD5 := run code jt cutsBOut (kD 5).i (kD 5).S

theorem KD5_ok : Std0 (kD 5) = true ∧ Std0 (kX 5) = true ∧ BornG (kD 5) = true ∧ LabsOk (kD 5) = true ∧
    callOk2 [] [] [] (kD 5) (kX 5) 51 wKD5.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 5).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 5) (kX 5) 51) = true ∧
    wKD5.S0.reg .rsp = some (.ptr 0 0) ∧ wKD5.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD5.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 5) 10, keccakPlacedRs placeB (outHiRs 5) 11, constant 0]))) ∧
    (({ { (rBKz 5) with
        fl := some (((flOut 5).memoryIfAny [82]
            (prod 1 12 5) 128 #v[keccakPlacedRs placeB (outLoRs 5) 10, keccakPlacedRs placeB (outHiRs 5) 11,
                constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 5) 10, keccakPlacedRs placeB
                (outHiRs 5) 11, constant 0] } : GRecs).recs.all fun q => untouched wKD5.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKX5 := run code jt cutsBOut (kX 5).i (kX 5).S

theorem KX5_ok : edgeOk2 [] (kX 5) (kH 6) 51 wKX5.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX5.S0 [(0, 0, 2064)] = true ∧
    ((kX 5).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kX 5) (kH 6) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBK 6) with fs := [] } : GRecs).recs.all fun q => untouched wKX5.S0 0 q.1 q.2) = true ∧
    Std0 (kX 5) = true ∧ Std0 (kH 6) = true ∧ LabsOk (kX 5) = true := by
  decide +kernel

theorem flOut5_succ : (flOut 5).memoryIfAny [82]
    (prod 1 12 5) 128 #v[keccakPlacedRs placeB (outLoRs 5) 10, keccakPlacedRs placeB (outHiRs 5) 11,
        constant 0] = flOut 6 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 5**, from the loop's head `kH 5` to `kH 6`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 6`. -/
theorem out5_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmia : MemoryIfAnySpec rt Sm) (hSm : memoryIfAnyStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 5) (FS rt σ0 m0 (rBK 5) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 6) (FS rt σ0 m0 (rBK 6) [] kBl (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH5_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 5) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH5 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL15_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 5 with hz := [848] }) (fs := [(848, outLoRs 5)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL15 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL25_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 5) (r0 := { rBK 5 with hz := [848, 824] })
    (fs := [(848, outLoRs 5), (824, outHiRs 5)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL25 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 5 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 5), (824, outHiRs 5), (24, prod 1 12 5)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP5_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 5 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 5)
    (fs := [(824, outHiRs 5), (24, prod 1 12 5)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP5 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ15_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 5 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 5)
    (fs := [(24, prod 1 12 5), (56, keccakPlacedRs placeB (outLoRs 5) 10)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ15 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 5)
      [(24, prod 1 12 5), (56, keccakPlacedRs placeB (outLoRs 5) 10), (1032, keccakPlacedRs placeB (outHiRs 5) 11)] kBl
          (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ25_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 5)
      (fs := [(24, prod 1 12 5), (56, keccakPlacedRs placeB (outLoRs 5) 10),
          (1032, keccakPlacedRs placeB (outHiRs 5) 11)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (p := 51) hp hpre hS wKQ25
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV5_ok
  refine Eventually.bind (f_malL (r0 := rBKz 5)
      (fs := [(24, prod 1 12 5), (280, keccakPlacedRs placeB (outLoRs 5) 10),
          (1032, keccakPlacedRs placeB (outHiRs 5) 11)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV5 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM5_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM5 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB5_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 5)
      (fs := [(24, prod 1 12 5), (280, keccakPlacedRs placeB (outLoRs 5) 10),
          (1032, keccakPlacedRs placeB (outHiRs 5) 11)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB5 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 5)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 5) 10, keccakPlacedRs placeB (outHiRs 5) 11, constant 0] ++
          [(24, prod 1 12 5)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rdx, flw, rcx, r9, r8⟩ := KK5_ok
  refine Eventually.bind (f_memIfAnyB (c := 12) (r0 := rBKz 5)
      (vs := #v[keccakPlacedRs placeB (outLoRs 5) 10, keccakPlacedRs placeB (outHiRs 5) 11, constant 0])
          (fA := prod 1 12 5) (ov := 88) (oa := 24)
    (cnt := 128) (fl := [82]) (ofl := 56) (j1 := 130) (j2 := 131) (p := 51) hp hmia hSm hpre wKK5 rfl a0 b0 dg lg
    bn al (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi
    rdx flw rcx r9 r8 (by decide) v1 v2 v3 un (by decide) (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD5_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 5) with
        fl := some
          (((flOut 5).memoryIfAny [82] (prod 1 12 5) 128 #v[keccakPlacedRs placeB (outLoRs 5) 10, keccakPlacedRs placeB
              (outHiRs 5) 11, constant 0])), fs := [] })
                  (fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 5) 10, keccakPlacedRs placeB (outHiRs 5) 11,
                      constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD5 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut5_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := KX5_ok
  exact (f_edgeL (r0 := rBK 6) (fs := []) (Q := fun _ => True) hp hpre hS wKX5 x6 x7 (by decide) rfl rfl rfl x4 x1
    x2 x3 x5 (by decide) (hA.reP ⟨hF, trivial⟩) rfl x8).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
