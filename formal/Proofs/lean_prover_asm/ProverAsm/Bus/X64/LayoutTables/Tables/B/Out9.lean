module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 9

The walks of output cell 9's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 9` to
`kH 10`; KECCAK's `Flushes` `flOut 10`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH9 := run code jt cutsBOut (kH 9).i (kH 9).S

theorem KH9_ok : Std0 (kH 9) = true ∧ Std0 (kL1 9) = true ∧ DirtyG (kH 9) = true ∧
    LimG (kH 9) [(0, 0, 2064)] = true ∧ BornG (kH 9) = true ∧ LabsOk (kH 9) = true ∧
    callOk2 [] [] [] (kH 9) (kL1 9) 51 wKH9.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 9).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 9) (kL1 9) 51) = true ∧
    wKH9.S0.reg .rsp = some (.ptr 0 0) ∧ wKH9.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH9.S0 .rsi .rdx (((keccakCellLanesRs false).getD 9 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH9.S0 .rcx .r8 (((keccakCellLanesRs true).getD 9 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH9.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 9) wKH9.S0 ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 9) with fs := [] } : GRecs).recs.all fun q => untouched wKH9.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL19 := run code jt cutsBOut (kL1 9).i (kL1 9).S

theorem KL19_ok : Std0 (kL1 9) = true ∧ Std0 (kL2 9) = true ∧ DirtyG (kL1 9) = true ∧
    LimG (kL1 9) [(0, 0, 2064)] = true ∧ BornG (kL1 9) = true ∧ LabsOk (kL1 9) = true ∧
    callOk2 [] [] [] (kL1 9) (kL2 9) 51 wKL19.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 9).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 9) (kL2 9) 51) = true ∧
    wKL19.S0.reg .rsp = some (.ptr 0 0) ∧ wKL19.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL19.S0 .rsi .rdx (((keccakCellLanesRs false).getD 9 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL19.S0 .rcx .r8 (((keccakCellLanesRs true).getD 9 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL19.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 9) wKL19.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 9) with fs := [(848, outLoRs 9)] } : GRecs).recs.all fun q => untouched wKL19.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL29 := run code jt cutsBOut (kL2 9).i (kL2 9).S

theorem KL29_ok : Std0 (kL2 9) = true ∧ Std0 (kP 9) = true ∧ DirtyG (kL2 9) = true ∧
    LimG (kL2 9) [(0, 0, 2064)] = true ∧ BornG (kL2 9) = true ∧ LabsOk (kL2 9) = true ∧
    callOk2 [] [] [] (kL2 9) (kP 9) 51 wKL29.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 9).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 9) (kP 9) 51) = true ∧
    wKL29.S0.reg .rsp = some (.ptr 0 0) ∧ wKL29.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL29.S0.reg .rsi = some (.var 32) ∧ wKL29.S0.reg .rdx = some (.var 42) ∧
    wKL29.S0.reg .rcx = some (.lit 9) ∧
        (({ (rBK 9) with fs := [(848, outLoRs 9), (824, outHiRs 9)] } :
            GRecs).recs.all fun q => untouched wKL29.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP9 := run code jt cutsBOut (kP 9).i (kP 9).S

theorem KP9_ok : Std0 (kP 9) = true ∧ Std0 (kQ1 9) = true ∧ DirtyG (kP 9) = true ∧
    LimG (kP 9) [(0, 0, 2064)] = true ∧ BornG (kP 9) = true ∧ LabsOk (kP 9) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 9) (kQ1 9) 51 wKP9.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 9).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 9) (kQ1 9) 51) = true ∧
    wKP9.S0.reg .rsp = some (.ptr 0 0) ∧ wKP9.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP9.S0.reg .rsi = some (.ptr 0 920) ∧ wKP9.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP9.S0.reg .rcx = some (.lit 18) ∧ (natsW 0 920 placeB).all (hasWord (kP 9) wKP9.S0) = true ∧
    (({ (rBKz 9) with fs := [] } : GRecs).recs.all fun q => untouched wKP9.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 9), (24, prod 1 12 9)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 9) wKP9.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ19 := run code jt cutsBOut (kQ1 9).i (kQ1 9).S

theorem KQ19_ok : Std0 (kQ1 9) = true ∧ Std0 (kQ2 9) = true ∧ DirtyG (kQ1 9) = true ∧
    LimG (kQ1 9) [(0, 0, 2064)] = true ∧ BornG (kQ1 9) = true ∧ LabsOk (kQ1 9) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 9) (kQ2 9) 51 wKQ19.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 9).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 9) (kQ2 9) 51) = true ∧
    wKQ19.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ19.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ19.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ19.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ19.S0.reg .rcx = some (.lit 19) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 9) wKQ19.S0) = true ∧
    (({ (rBKz 9) with fs := [] } : GRecs).recs.all fun q => untouched wKQ19.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 9), (56, keccakPlacedRs placeB (outLoRs 9) 18)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 9) wKQ19.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ29 := run code jt cutsBOut (kQ2 9).i (kQ2 9).S

theorem KQ29_ok : edgeOk2 [] (kQ2 9) (kV 9) 51 wKQ29.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ29.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 9).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 9) (kV 9) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 9) with fs := [] } : GRecs).recs.all fun q => untouched wKQ29.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 9), (56, keccakPlacedRs placeB (outLoRs 9) 18), (1032, keccakPlacedRs placeB (outHiRs 9) 19)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kQ2 9) wKQ29.S0 o
            ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 9) = true ∧ Std0 (kV 9) = true ∧ LabsOk (kQ2 9) = true := by
  decide +kernel

sym_walk wKV9 := run code jt cutsBOut (kV 9).i (kV 9).S

theorem KV9_ok : wKV9.S0.reg .rsp = some (.ptr 0 0) ∧ wKV9.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 9) (kM 9) (kV 9).rs.length wKV9.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 9).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 9) (kM 9) (kV 9).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 9) with fs := [] } : GRecs).recs.all fun q => untouched wKV9.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 9), (280, keccakPlacedRs placeB (outLoRs 9) 18), (1032, keccakPlacedRs placeB (outHiRs 9) 19)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kV 9) wKV9.S0 o o) = true ∧
    Std0 (kV 9) = true ∧ Std0 (kM 9) = true ∧ BornG (kV 9) = true ∧ LabsOk (kV 9) = true := by
  decide +kernel

sym_walk wKM9 := run code jt cutsBOut (kM 9).i (kM 9).S

theorem KM9_ok : edgeOk2 [] (kM 9) (kB 9) (kM 9).rs.length wKM9.S1 [] = true ∧
    writesWithin wKM9.S1 [] = true ∧ Std0 (kM 9) = true ∧ Std0 (kB 9) = true ∧
    BornG (kM 9) = true ∧ (kM 9).rs.length ∈ (kB 9).born ∧
    (∀ q ∈ (kM 9).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 9).dirty, q ∈ (kB 9).dirty) ∧
    LabsOk (kM 9) = true := by
  decide +kernel

sym_walk wKB9 := run code jt cutsBOut (kB 9).i (kB 9).S

theorem KB9_ok : edgeOk2 [] (kB 9) (kK 9) 51 wKB9.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB9.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 9).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 9) (kK 9) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 9) with fs := [] } : GRecs).recs.all fun q => untouched wKB9.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 9), (280, keccakPlacedRs placeB (outLoRs 9) 18), (1032, keccakPlacedRs placeB (outHiRs 9) 19)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kB 9) wKB9.S0 o
            ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 9) wKB9.S0) = true ∧ wroteLen wKB9.S0 51 = true ∧
    Std0 (kB 9) = true ∧ Std0 (kK 9) = true ∧ LabsOk (kB 9) = true := by
  decide +kernel

sym_walk wKK9 := run code jt cutsBOut (kK 9).i (kK 9).S

theorem KK9_ok : Std0 (kK 9) = true ∧ Std0 (kD 9) = true ∧ DirtyG (kK 9) = true ∧
    LimG (kK 9) [(0, 0, 2064)] = true ∧ BornG (kK 9) = true ∧ LabsOk (kK 9) = true ∧
    callOk2 [] [] [] (kK 9) (kD 9) 51 wKK9.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 9).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 9) (kD 9) 51) = true ∧
    wKK9.S0.reg .rsp = some (.ptr 0 0) ∧ wKK9.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 9) wKK9.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 9) wKK9.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 9) wKK9.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 9) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 9) 18, keccakPlacedRs placeB (outHiRs 9) 19,
        constant 0] ++ [(24, prod 1 12 9)] } : GRecs).recs.all fun q => untouched wKK9.S0 0 q.1 q.2) = true ∧
    wKK9.S0.reg .rsi = some (.ptr 0 56) ∧ wKK9.S0.reg .rdx = some (.lit (List.length [82])) ∧
    (natsW 0 56 [82]).all (hasWord (kK 9) wKK9.S0) = true ∧
    wKK9.S0.reg .rcx = some (.ptr 0 24) ∧ wKK9.S0.reg .r9 = some (.ptr 0 88) ∧
    wKK9.S0.reg .r8 = some (.lit 132) := by
  decide +kernel

sym_walk wKD9 := run code jt cutsBOut (kD 9).i (kD 9).S

theorem KD9_ok : Std0 (kD 9) = true ∧ Std0 (kX 9) = true ∧ BornG (kD 9) = true ∧ LabsOk (kD 9) = true ∧
    callOk2 [] [] [] (kD 9) (kX 9) 51 wKD9.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 9).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 9) (kX 9) 51) = true ∧
    wKD9.S0.reg .rsp = some (.ptr 0 0) ∧ wKD9.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD9.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 9) 18, keccakPlacedRs placeB (outHiRs 9) 19, constant 0]))) ∧
    (({ { (rBKz 9) with
        fl := some (((flOut 9).memoryIfAny [82]
            (prod 1 12 9) 132 #v[keccakPlacedRs placeB (outLoRs 9) 18, keccakPlacedRs placeB (outHiRs 9) 19,
                constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 9) 18, keccakPlacedRs placeB
                (outHiRs 9) 19, constant 0] } : GRecs).recs.all fun q => untouched wKD9.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKX9 := run code jt cutsBOut (kX 9).i (kX 9).S

theorem KX9_ok : edgeOk2 [] (kX 9) (kH 10) 51 wKX9.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX9.S0 [(0, 0, 2064)] = true ∧
    ((kX 9).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kX 9) (kH 10) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBK 10) with fs := [] } : GRecs).recs.all fun q => untouched wKX9.S0 0 q.1 q.2) = true ∧
    Std0 (kX 9) = true ∧ Std0 (kH 10) = true ∧ LabsOk (kX 9) = true := by
  decide +kernel

theorem flOut9_succ : (flOut 9).memoryIfAny [82]
    (prod 1 12 9) 132 #v[keccakPlacedRs placeB (outLoRs 9) 18, keccakPlacedRs placeB (outHiRs 9) 19,
        constant 0] = flOut 10 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 9**, from the loop's head `kH 9` to `kH 10`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 10`. -/
theorem out9_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmia : MemoryIfAnySpec rt Sm) (hSm : memoryIfAnyStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 9) (FS rt σ0 m0 (rBK 9) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 10) (FS rt σ0 m0 (rBK 10) [] kBl (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH9_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 9) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH9 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL19_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 9 with hz := [848] }) (fs := [(848, outLoRs 9)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL19 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL29_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 9) (r0 := { rBK 9 with hz := [848, 824] })
    (fs := [(848, outLoRs 9), (824, outHiRs 9)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL29 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 9 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 9), (824, outHiRs 9), (24, prod 1 12 9)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP9_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 9 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 9)
    (fs := [(824, outHiRs 9), (24, prod 1 12 9)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP9 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ19_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 9 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 9)
    (fs := [(24, prod 1 12 9), (56, keccakPlacedRs placeB (outLoRs 9) 18)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ19 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 9)
      [(24, prod 1 12 9), (56, keccakPlacedRs placeB (outLoRs 9) 18), (1032, keccakPlacedRs placeB (outHiRs 9) 19)] kBl
          (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ29_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 9)
      (fs := [(24, prod 1 12 9), (56, keccakPlacedRs placeB (outLoRs 9) 18),
          (1032, keccakPlacedRs placeB (outHiRs 9) 19)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (p := 51) hp hpre hS wKQ29
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV9_ok
  refine Eventually.bind (f_malL (r0 := rBKz 9)
      (fs := [(24, prod 1 12 9), (280, keccakPlacedRs placeB (outLoRs 9) 18),
          (1032, keccakPlacedRs placeB (outHiRs 9) 19)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV9 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM9_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM9 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB9_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 9)
      (fs := [(24, prod 1 12 9), (280, keccakPlacedRs placeB (outLoRs 9) 18),
          (1032, keccakPlacedRs placeB (outHiRs 9) 19)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB9 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 9)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 9) 18, keccakPlacedRs placeB (outHiRs 9) 19, constant 0] ++
          [(24, prod 1 12 9)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rdx, flw, rcx, r9, r8⟩ := KK9_ok
  refine Eventually.bind (f_memIfAnyB (c := 12) (r0 := rBKz 9)
      (vs := #v[keccakPlacedRs placeB (outLoRs 9) 18, keccakPlacedRs placeB (outHiRs 9) 19, constant 0])
          (fA := prod 1 12 9) (ov := 88) (oa := 24)
    (cnt := 132) (fl := [82]) (ofl := 56) (j1 := 130) (j2 := 131) (p := 51) hp hmia hSm hpre wKK9 rfl a0 b0 dg lg
    bn al (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi
    rdx flw rcx r9 r8 (by decide) v1 v2 v3 un (by decide) (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD9_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 9) with
        fl := some
          (((flOut 9).memoryIfAny [82] (prod 1 12 9) 132 #v[keccakPlacedRs placeB (outLoRs 9) 18, keccakPlacedRs placeB
              (outHiRs 9) 19, constant 0])), fs := [] })
                  (fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 9) 18, keccakPlacedRs placeB (outHiRs 9) 19,
                      constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD9 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut9_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := KX9_ok
  exact (f_edgeL (r0 := rBK 10) (fs := []) (Q := fun _ => True) hp hpre hS wKX9 x6 x7 (by decide) rfl rfl rfl x4 x1
    x2 x3 x5 (by decide) (hA.reP ⟨hF, trivial⟩) rfl x8).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
