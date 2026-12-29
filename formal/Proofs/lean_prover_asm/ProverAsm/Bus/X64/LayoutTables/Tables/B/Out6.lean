module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 6

The walks of output cell 6's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 6` to
`kH 7`; KECCAK's `Flushes` `flOut 7`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH6 := run code jt cutsBOut (kH 6).i (kH 6).S

theorem KH6_ok : Std0 (kH 6) = true ∧ Std0 (kL1 6) = true ∧ DirtyG (kH 6) = true ∧
    LimG (kH 6) [(0, 0, 2064)] = true ∧ BornG (kH 6) = true ∧ LabsOk (kH 6) = true ∧
    callOk2 [] [] [] (kH 6) (kL1 6) 51 wKH6.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 6).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 6) (kL1 6) 51) = true ∧
    wKH6.S0.reg .rsp = some (.ptr 0 0) ∧ wKH6.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH6.S0 .rsi .rdx (((keccakCellLanesRs false).getD 6 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH6.S0 .rcx .r8 (((keccakCellLanesRs true).getD 6 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH6.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 6) wKH6.S0 ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 6) with fs := [] } : GRecs).recs.all fun q => untouched wKH6.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL16 := run code jt cutsBOut (kL1 6).i (kL1 6).S

theorem KL16_ok : Std0 (kL1 6) = true ∧ Std0 (kL2 6) = true ∧ DirtyG (kL1 6) = true ∧
    LimG (kL1 6) [(0, 0, 2064)] = true ∧ BornG (kL1 6) = true ∧ LabsOk (kL1 6) = true ∧
    callOk2 [] [] [] (kL1 6) (kL2 6) 51 wKL16.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 6).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 6) (kL2 6) 51) = true ∧
    wKL16.S0.reg .rsp = some (.ptr 0 0) ∧ wKL16.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL16.S0 .rsi .rdx (((keccakCellLanesRs false).getD 6 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL16.S0 .rcx .r8 (((keccakCellLanesRs true).getD 6 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL16.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 6) wKL16.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 6) with fs := [(848, outLoRs 6)] } : GRecs).recs.all fun q => untouched wKL16.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL26 := run code jt cutsBOut (kL2 6).i (kL2 6).S

theorem KL26_ok : Std0 (kL2 6) = true ∧ Std0 (kP 6) = true ∧ DirtyG (kL2 6) = true ∧
    LimG (kL2 6) [(0, 0, 2064)] = true ∧ BornG (kL2 6) = true ∧ LabsOk (kL2 6) = true ∧
    callOk2 [] [] [] (kL2 6) (kP 6) 51 wKL26.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 6).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 6) (kP 6) 51) = true ∧
    wKL26.S0.reg .rsp = some (.ptr 0 0) ∧ wKL26.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL26.S0.reg .rsi = some (.var 32) ∧ wKL26.S0.reg .rdx = some (.var 42) ∧
    wKL26.S0.reg .rcx = some (.lit 6) ∧
        (({ (rBK 6) with fs := [(848, outLoRs 6), (824, outHiRs 6)] } :
            GRecs).recs.all fun q => untouched wKL26.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP6 := run code jt cutsBOut (kP 6).i (kP 6).S

theorem KP6_ok : Std0 (kP 6) = true ∧ Std0 (kQ1 6) = true ∧ DirtyG (kP 6) = true ∧
    LimG (kP 6) [(0, 0, 2064)] = true ∧ BornG (kP 6) = true ∧ LabsOk (kP 6) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 6) (kQ1 6) 51 wKP6.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 6).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 6) (kQ1 6) 51) = true ∧
    wKP6.S0.reg .rsp = some (.ptr 0 0) ∧ wKP6.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP6.S0.reg .rsi = some (.ptr 0 920) ∧ wKP6.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP6.S0.reg .rcx = some (.lit 12) ∧ (natsW 0 920 placeB).all (hasWord (kP 6) wKP6.S0) = true ∧
    (({ (rBKz 6) with fs := [] } : GRecs).recs.all fun q => untouched wKP6.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 6), (24, prod 1 12 6)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 6) wKP6.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ16 := run code jt cutsBOut (kQ1 6).i (kQ1 6).S

theorem KQ16_ok : Std0 (kQ1 6) = true ∧ Std0 (kQ2 6) = true ∧ DirtyG (kQ1 6) = true ∧
    LimG (kQ1 6) [(0, 0, 2064)] = true ∧ BornG (kQ1 6) = true ∧ LabsOk (kQ1 6) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 6) (kQ2 6) 51 wKQ16.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 6).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 6) (kQ2 6) 51) = true ∧
    wKQ16.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ16.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ16.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ16.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ16.S0.reg .rcx = some (.lit 13) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 6) wKQ16.S0) = true ∧
    (({ (rBKz 6) with fs := [] } : GRecs).recs.all fun q => untouched wKQ16.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 6), (56, keccakPlacedRs placeB (outLoRs 6) 12)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 6) wKQ16.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ26 := run code jt cutsBOut (kQ2 6).i (kQ2 6).S

theorem KQ26_ok : edgeOk2 [] (kQ2 6) (kV 6) 51 wKQ26.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ26.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 6).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 6) (kV 6) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 6) with fs := [] } : GRecs).recs.all fun q => untouched wKQ26.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 6), (56, keccakPlacedRs placeB (outLoRs 6) 12), (1032, keccakPlacedRs placeB (outHiRs 6) 13)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kQ2 6) wKQ26.S0 o
            ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 6) = true ∧ Std0 (kV 6) = true ∧ LabsOk (kQ2 6) = true := by
  decide +kernel

sym_walk wKV6 := run code jt cutsBOut (kV 6).i (kV 6).S

theorem KV6_ok : wKV6.S0.reg .rsp = some (.ptr 0 0) ∧ wKV6.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 6) (kM 6) (kV 6).rs.length wKV6.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 6).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 6) (kM 6) (kV 6).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 6) with fs := [] } : GRecs).recs.all fun q => untouched wKV6.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 6), (280, keccakPlacedRs placeB (outLoRs 6) 12), (1032, keccakPlacedRs placeB (outHiRs 6) 13)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kV 6) wKV6.S0 o o) = true ∧
    Std0 (kV 6) = true ∧ Std0 (kM 6) = true ∧ BornG (kV 6) = true ∧ LabsOk (kV 6) = true := by
  decide +kernel

sym_walk wKM6 := run code jt cutsBOut (kM 6).i (kM 6).S

theorem KM6_ok : edgeOk2 [] (kM 6) (kB 6) (kM 6).rs.length wKM6.S1 [] = true ∧
    writesWithin wKM6.S1 [] = true ∧ Std0 (kM 6) = true ∧ Std0 (kB 6) = true ∧
    BornG (kM 6) = true ∧ (kM 6).rs.length ∈ (kB 6).born ∧
    (∀ q ∈ (kM 6).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 6).dirty, q ∈ (kB 6).dirty) ∧
    LabsOk (kM 6) = true := by
  decide +kernel

sym_walk wKB6 := run code jt cutsBOut (kB 6).i (kB 6).S

theorem KB6_ok : edgeOk2 [] (kB 6) (kK 6) 51 wKB6.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB6.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 6).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 6) (kK 6) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 6) with fs := [] } : GRecs).recs.all fun q => untouched wKB6.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 6), (280, keccakPlacedRs placeB (outLoRs 6) 12), (1032, keccakPlacedRs placeB (outHiRs 6) 13)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kB 6) wKB6.S0 o
            ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 6) wKB6.S0) = true ∧ wroteLen wKB6.S0 51 = true ∧
    Std0 (kB 6) = true ∧ Std0 (kK 6) = true ∧ LabsOk (kB 6) = true := by
  decide +kernel

sym_walk wKK6 := run code jt cutsBOut (kK 6).i (kK 6).S

theorem KK6_ok : Std0 (kK 6) = true ∧ Std0 (kD 6) = true ∧ DirtyG (kK 6) = true ∧
    LimG (kK 6) [(0, 0, 2064)] = true ∧ BornG (kK 6) = true ∧ LabsOk (kK 6) = true ∧
    callOk2 [] [] [] (kK 6) (kD 6) 51 wKK6.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 6).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 6) (kD 6) 51) = true ∧
    wKK6.S0.reg .rsp = some (.ptr 0 0) ∧ wKK6.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 6) wKK6.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 6) wKK6.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 6) wKK6.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 6) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 6) 12, keccakPlacedRs placeB (outHiRs 6) 13,
        constant 0] ++ [(24, prod 1 12 6)] } : GRecs).recs.all fun q => untouched wKK6.S0 0 q.1 q.2) = true ∧
    wKK6.S0.reg .rsi = some (.ptr 0 56) ∧ wKK6.S0.reg .rdx = some (.lit (List.length [82])) ∧
    (natsW 0 56 [82]).all (hasWord (kK 6) wKK6.S0) = true ∧
    wKK6.S0.reg .rcx = some (.ptr 0 24) ∧ wKK6.S0.reg .r9 = some (.ptr 0 88) ∧
    wKK6.S0.reg .r8 = some (.lit 129) := by
  decide +kernel

sym_walk wKD6 := run code jt cutsBOut (kD 6).i (kD 6).S

theorem KD6_ok : Std0 (kD 6) = true ∧ Std0 (kX 6) = true ∧ BornG (kD 6) = true ∧ LabsOk (kD 6) = true ∧
    callOk2 [] [] [] (kD 6) (kX 6) 51 wKD6.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 6).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 6) (kX 6) 51) = true ∧
    wKD6.S0.reg .rsp = some (.ptr 0 0) ∧ wKD6.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD6.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 6) 12, keccakPlacedRs placeB (outHiRs 6) 13, constant 0]))) ∧
    (({ { (rBKz 6) with
        fl := some (((flOut 6).memoryIfAny [82]
            (prod 1 12 6) 129 #v[keccakPlacedRs placeB (outLoRs 6) 12, keccakPlacedRs placeB (outHiRs 6) 13,
                constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 6) 12, keccakPlacedRs placeB
                (outHiRs 6) 13, constant 0] } : GRecs).recs.all fun q => untouched wKD6.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKX6 := run code jt cutsBOut (kX 6).i (kX 6).S

theorem KX6_ok : edgeOk2 [] (kX 6) (kH 7) 51 wKX6.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX6.S0 [(0, 0, 2064)] = true ∧
    ((kX 6).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kX 6) (kH 7) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBK 7) with fs := [] } : GRecs).recs.all fun q => untouched wKX6.S0 0 q.1 q.2) = true ∧
    Std0 (kX 6) = true ∧ Std0 (kH 7) = true ∧ LabsOk (kX 6) = true := by
  decide +kernel

theorem flOut6_succ : (flOut 6).memoryIfAny [82]
    (prod 1 12 6) 129 #v[keccakPlacedRs placeB (outLoRs 6) 12, keccakPlacedRs placeB (outHiRs 6) 13,
        constant 0] = flOut 7 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 6**, from the loop's head `kH 6` to `kH 7`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 7`. -/
theorem out6_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmia : MemoryIfAnySpec rt Sm) (hSm : memoryIfAnyStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 6) (FS rt σ0 m0 (rBK 6) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 7) (FS rt σ0 m0 (rBK 7) [] kBl (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH6_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 6) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH6 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL16_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 6 with hz := [848] }) (fs := [(848, outLoRs 6)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL16 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL26_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 6) (r0 := { rBK 6 with hz := [848, 824] })
    (fs := [(848, outLoRs 6), (824, outHiRs 6)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL26 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 6 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 6), (824, outHiRs 6), (24, prod 1 12 6)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP6_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 6 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 6)
    (fs := [(824, outHiRs 6), (24, prod 1 12 6)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP6 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ16_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 6 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 6)
    (fs := [(24, prod 1 12 6), (56, keccakPlacedRs placeB (outLoRs 6) 12)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ16 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 6)
      [(24, prod 1 12 6), (56, keccakPlacedRs placeB (outLoRs 6) 12), (1032, keccakPlacedRs placeB (outHiRs 6) 13)] kBl
          (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ26_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 6)
      (fs := [(24, prod 1 12 6), (56, keccakPlacedRs placeB (outLoRs 6) 12),
          (1032, keccakPlacedRs placeB (outHiRs 6) 13)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (p := 51) hp hpre hS wKQ26
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV6_ok
  refine Eventually.bind (f_malL (r0 := rBKz 6)
      (fs := [(24, prod 1 12 6), (280, keccakPlacedRs placeB (outLoRs 6) 12),
          (1032, keccakPlacedRs placeB (outHiRs 6) 13)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV6 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM6_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM6 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB6_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 6)
      (fs := [(24, prod 1 12 6), (280, keccakPlacedRs placeB (outLoRs 6) 12),
          (1032, keccakPlacedRs placeB (outHiRs 6) 13)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB6 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 6)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 6) 12, keccakPlacedRs placeB (outHiRs 6) 13, constant 0] ++
          [(24, prod 1 12 6)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rdx, flw, rcx, r9, r8⟩ := KK6_ok
  refine Eventually.bind (f_memIfAnyB (c := 12) (r0 := rBKz 6)
      (vs := #v[keccakPlacedRs placeB (outLoRs 6) 12, keccakPlacedRs placeB (outHiRs 6) 13, constant 0])
          (fA := prod 1 12 6) (ov := 88) (oa := 24)
    (cnt := 129) (fl := [82]) (ofl := 56) (j1 := 130) (j2 := 131) (p := 51) hp hmia hSm hpre wKK6 rfl a0 b0 dg lg
    bn al (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi
    rdx flw rcx r9 r8 (by decide) v1 v2 v3 un (by decide) (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD6_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 6) with
        fl := some
          (((flOut 6).memoryIfAny [82] (prod 1 12 6) 129 #v[keccakPlacedRs placeB (outLoRs 6) 12, keccakPlacedRs placeB
              (outHiRs 6) 13, constant 0])), fs := [] })
                  (fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 6) 12, keccakPlacedRs placeB (outHiRs 6) 13,
                      constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD6 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut6_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := KX6_ok
  exact (f_edgeL (r0 := rBK 7) (fs := []) (Q := fun _ => True) hp hpre hS wKX6 x6 x7 (by decide) rfl rfl rfl x4 x1
    x2 x3 x5 (by decide) (hA.reP ⟨hF, trivial⟩) rfl x8).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
