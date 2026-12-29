module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 0

The walks of output cell 0's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 0` to
`kH 1`; KECCAK's `Flushes` `flOut 1`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH0 := run code jt cutsBOut (kH 0).i (kH 0).S

theorem KH0_ok : Std0 (kH 0) = true ∧ Std0 (kL1 0) = true ∧ DirtyG (kH 0) = true ∧
    LimG (kH 0) [(0, 0, 2064)] = true ∧ BornG (kH 0) = true ∧ LabsOk (kH 0) = true ∧
    callOk2 [] [] [] (kH 0) (kL1 0) 51 wKH0.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 0).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 0) (kL1 0) 51) = true ∧
    wKH0.S0.reg .rsp = some (.ptr 0 0) ∧ wKH0.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH0.S0 .rsi .rdx (((keccakCellLanesRs false).getD 0 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH0.S0 .rcx .r8 (((keccakCellLanesRs true).getD 0 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH0.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 0) wKH0.S0 ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 0) with fs := [] } : GRecs).recs.all fun q => untouched wKH0.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL10 := run code jt cutsBOut (kL1 0).i (kL1 0).S

theorem KL10_ok : Std0 (kL1 0) = true ∧ Std0 (kL2 0) = true ∧ DirtyG (kL1 0) = true ∧
    LimG (kL1 0) [(0, 0, 2064)] = true ∧ BornG (kL1 0) = true ∧ LabsOk (kL1 0) = true ∧
    callOk2 [] [] [] (kL1 0) (kL2 0) 51 wKL10.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 0).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 0) (kL2 0) 51) = true ∧
    wKL10.S0.reg .rsp = some (.ptr 0 0) ∧ wKL10.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL10.S0 .rsi .rdx (((keccakCellLanesRs false).getD 0 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL10.S0 .rcx .r8 (((keccakCellLanesRs true).getD 0 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL10.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 0) wKL10.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 0) with fs := [(848, outLoRs 0)] } : GRecs).recs.all fun q => untouched wKL10.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL20 := run code jt cutsBOut (kL2 0).i (kL2 0).S

theorem KL20_ok : Std0 (kL2 0) = true ∧ Std0 (kP 0) = true ∧ DirtyG (kL2 0) = true ∧
    LimG (kL2 0) [(0, 0, 2064)] = true ∧ BornG (kL2 0) = true ∧ LabsOk (kL2 0) = true ∧
    callOk2 [] [] [] (kL2 0) (kP 0) 51 wKL20.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 0).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 0) (kP 0) 51) = true ∧
    wKL20.S0.reg .rsp = some (.ptr 0 0) ∧ wKL20.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL20.S0.reg .rsi = some (.var 32) ∧ wKL20.S0.reg .rdx = some (.var 42) ∧
    wKL20.S0.reg .rcx = some (.lit 0) ∧
        (({ (rBK 0) with fs := [(848, outLoRs 0), (824, outHiRs 0)] } :
            GRecs).recs.all fun q => untouched wKL20.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP0 := run code jt cutsBOut (kP 0).i (kP 0).S

theorem KP0_ok : Std0 (kP 0) = true ∧ Std0 (kQ1 0) = true ∧ DirtyG (kP 0) = true ∧
    LimG (kP 0) [(0, 0, 2064)] = true ∧ BornG (kP 0) = true ∧ LabsOk (kP 0) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 0) (kQ1 0) 51 wKP0.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 0).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 0) (kQ1 0) 51) = true ∧
    wKP0.S0.reg .rsp = some (.ptr 0 0) ∧ wKP0.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP0.S0.reg .rsi = some (.ptr 0 920) ∧ wKP0.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP0.S0.reg .rcx = some (.lit 0) ∧ (natsW 0 920 placeB).all (hasWord (kP 0) wKP0.S0) = true ∧
    (({ (rBKz 0) with fs := [] } : GRecs).recs.all fun q => untouched wKP0.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 0), (24, prod 1 12 0)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 0) wKP0.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ10 := run code jt cutsBOut (kQ1 0).i (kQ1 0).S

theorem KQ10_ok : Std0 (kQ1 0) = true ∧ Std0 (kQ2 0) = true ∧ DirtyG (kQ1 0) = true ∧
    LimG (kQ1 0) [(0, 0, 2064)] = true ∧ BornG (kQ1 0) = true ∧ LabsOk (kQ1 0) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 0) (kQ2 0) 51 wKQ10.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 0).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 0) (kQ2 0) 51) = true ∧
    wKQ10.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ10.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ10.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ10.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ10.S0.reg .rcx = some (.lit 1) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 0) wKQ10.S0) = true ∧
    (({ (rBKz 0) with fs := [] } : GRecs).recs.all fun q => untouched wKQ10.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 0), (56, keccakPlacedRs placeB (outLoRs 0) 0)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 0) wKQ10.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ20 := run code jt cutsBOut (kQ2 0).i (kQ2 0).S

theorem KQ20_ok : edgeOk2 [] (kQ2 0) (kV 0) 51 wKQ20.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ20.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 0).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 0) (kV 0) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 0) with fs := [] } : GRecs).recs.all fun q => untouched wKQ20.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 0), (56, keccakPlacedRs placeB (outLoRs 0) 0), (1032, keccakPlacedRs placeB (outHiRs 0) 1)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kQ2 0) wKQ20.S0 o
            ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 0) = true ∧ Std0 (kV 0) = true ∧ LabsOk (kQ2 0) = true := by
  decide +kernel

sym_walk wKV0 := run code jt cutsBOut (kV 0).i (kV 0).S

theorem KV0_ok : wKV0.S0.reg .rsp = some (.ptr 0 0) ∧ wKV0.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 0) (kM 0) (kV 0).rs.length wKV0.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 0).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 0) (kM 0) (kV 0).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 0) with fs := [] } : GRecs).recs.all fun q => untouched wKV0.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 0), (280, keccakPlacedRs placeB (outLoRs 0) 0), (1032, keccakPlacedRs placeB (outHiRs 0) 1)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kV 0) wKV0.S0 o o) = true ∧
    Std0 (kV 0) = true ∧ Std0 (kM 0) = true ∧ BornG (kV 0) = true ∧ LabsOk (kV 0) = true := by
  decide +kernel

sym_walk wKM0 := run code jt cutsBOut (kM 0).i (kM 0).S

theorem KM0_ok : edgeOk2 [] (kM 0) (kB 0) (kM 0).rs.length wKM0.S1 [] = true ∧
    writesWithin wKM0.S1 [] = true ∧ Std0 (kM 0) = true ∧ Std0 (kB 0) = true ∧
    BornG (kM 0) = true ∧ (kM 0).rs.length ∈ (kB 0).born ∧
    (∀ q ∈ (kM 0).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 0).dirty, q ∈ (kB 0).dirty) ∧
    LabsOk (kM 0) = true := by
  decide +kernel

sym_walk wKB0 := run code jt cutsBOut (kB 0).i (kB 0).S

theorem KB0_ok : edgeOk2 [] (kB 0) (kK 0) 51 wKB0.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB0.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 0).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 0) (kK 0) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 0) with fs := [] } : GRecs).recs.all fun q => untouched wKB0.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 0), (280, keccakPlacedRs placeB (outLoRs 0) 0), (1032, keccakPlacedRs placeB (outHiRs 0) 1)] :
        List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2 (kB 0) wKB0.S0 o
            ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 0) wKB0.S0) = true ∧ wroteLen wKB0.S0 51 = true ∧
    Std0 (kB 0) = true ∧ Std0 (kK 0) = true ∧ LabsOk (kB 0) = true := by
  decide +kernel

sym_walk wKK0 := run code jt cutsBOut (kK 0).i (kK 0).S

theorem KK0_ok : Std0 (kK 0) = true ∧ Std0 (kD 0) = true ∧ DirtyG (kK 0) = true ∧
    LimG (kK 0) [(0, 0, 2064)] = true ∧ BornG (kK 0) = true ∧ LabsOk (kK 0) = true ∧
    callOk2 [] [] [] (kK 0) (kD 0) 51 wKK0.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 0).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 0) (kD 0) 51) = true ∧
    wKK0.S0.reg .rsp = some (.ptr 0 0) ∧ wKK0.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 0) wKK0.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 0) wKK0.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 0) wKK0.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 0) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 0) 0, keccakPlacedRs placeB (outHiRs 0) 1,
        constant 0] ++ [(24, prod 1 12 0)] } : GRecs).recs.all fun q => untouched wKK0.S0 0 q.1 q.2) = true ∧
    wKK0.S0.reg .rsi = some (.ptr 0 24) ∧ wKK0.S0.reg .rcx = some (.ptr 0 88) ∧
    wKK0.S0.reg .rdx = some (.lit 123) := by
  decide +kernel

sym_walk wKD0 := run code jt cutsBOut (kD 0).i (kD 0).S

theorem KD0_ok : Std0 (kD 0) = true ∧ Std0 (kX 0) = true ∧ BornG (kD 0) = true ∧ LabsOk (kD 0) = true ∧
    callOk2 [] [] [] (kD 0) (kX 0) 51 wKD0.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 0).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 0) (kX 0) 51) = true ∧
    wKD0.S0.reg .rsp = some (.ptr 0 0) ∧ wKD0.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD0.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 0) 0, keccakPlacedRs placeB (outHiRs 0) 1, constant 0]))) ∧
    (({ { (rBKz 0) with
        fl := some (((flOut 0).memory
            (prod 1 12 0) 123 #v[keccakPlacedRs placeB (outLoRs 0) 0, keccakPlacedRs placeB (outHiRs 0) 1,
                constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 0) 0, keccakPlacedRs placeB
                (outHiRs 0) 1, constant 0] } : GRecs).recs.all fun q => untouched wKD0.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKX0 := run code jt cutsBOut (kX 0).i (kX 0).S

theorem KX0_ok : edgeOk2 [] (kX 0) (kH 1) 51 wKX0.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX0.S0 [(0, 0, 2064)] = true ∧
    ((kX 0).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kX 0) (kH 1) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBK 1) with fs := [] } : GRecs).recs.all fun q => untouched wKX0.S0 0 q.1 q.2) = true ∧
    Std0 (kX 0) = true ∧ Std0 (kH 1) = true ∧ LabsOk (kX 0) = true := by
  decide +kernel

theorem flOut0_succ : (flOut 0).memory
    (prod 1 12 0) 123 #v[keccakPlacedRs placeB (outLoRs 0) 0, keccakPlacedRs placeB (outHiRs 0) 1,
        constant 0] = flOut 1 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 0**, from the loop's head `kH 0` to `kH 1`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 1`. -/
theorem out0_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 0) (FS rt σ0 m0 (rBK 0) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 1) (FS rt σ0 m0 (rBK 1) [] kBl (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH0_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 0) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH0 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL10_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 0 with hz := [848] }) (fs := [(848, outLoRs 0)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL10 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL20_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 0) (r0 := { rBK 0 with hz := [848, 824] })
    (fs := [(848, outLoRs 0), (824, outHiRs 0)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL20 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 0 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 0), (824, outHiRs 0), (24, prod 1 12 0)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP0_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 0 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 0)
    (fs := [(824, outHiRs 0), (24, prod 1 12 0)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP0 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ10_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 0 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 0)
    (fs := [(24, prod 1 12 0), (56, keccakPlacedRs placeB (outLoRs 0) 0)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ10 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 0)
      [(24, prod 1 12 0), (56, keccakPlacedRs placeB (outLoRs 0) 0), (1032, keccakPlacedRs placeB (outHiRs 0) 1)] kBl
          (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ20_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 0)
      (fs := [(24, prod 1 12 0), (56, keccakPlacedRs placeB (outLoRs 0) 0),
          (1032, keccakPlacedRs placeB (outHiRs 0) 1)]) (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
              (p := 51) hp hpre hS wKQ20
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV0_ok
  refine Eventually.bind (f_malL (r0 := rBKz 0)
      (fs := [(24, prod 1 12 0), (280, keccakPlacedRs placeB (outLoRs 0) 0),
          (1032, keccakPlacedRs placeB (outHiRs 0) 1)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV0 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM0_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM0 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB0_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 0)
      (fs := [(24, prod 1 12 0), (280, keccakPlacedRs placeB (outLoRs 0) 0),
          (1032, keccakPlacedRs placeB (outHiRs 0) 1)]) (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
              (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB0 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 0)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 0) 0, keccakPlacedRs placeB (outHiRs 0) 1, constant 0] ++
          [(24, prod 1 12 0)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rcx, rdx⟩ := KK0_ok
  refine Eventually.bind (f_memB (c := 12) (r0 := rBKz 0)
      (vs := #v[keccakPlacedRs placeB (outLoRs 0) 0, keccakPlacedRs placeB (outHiRs 0) 1, constant 0])
          (fA := prod 1 12 0) (ov := 88) (oa := 24)
    (cnt := 123) (j1 := 130) (j2 := 131) (p := 51) hp hmem hSm hpre wKK0 rfl a0 b0 dg lg bn al (by decide) rfl rfl
    rfl rfl (by decide) (by decide) (by decide) ok cv rsp rdi rsi rcx rdx (by decide) v1 v2 v3 un (by decide)
    (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD0_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 0) with
        fl := some
          (((flOut 0).memory (prod 1 12 0) 123 #v[keccakPlacedRs placeB (outLoRs 0) 0, keccakPlacedRs placeB
              (outHiRs 0) 1, constant 0])), fs := [] })
                  (fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 0) 0, keccakPlacedRs placeB (outHiRs 0) 1,
                      constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD0 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut0_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := KX0_ok
  exact (f_edgeL (r0 := rBK 1) (fs := []) (Q := fun _ => True) hp hpre hS wKX0 x6 x7 (by decide) rfl rfl rfl x4 x1
    x2 x3 x5 (by decide) (hA.reP ⟨hF, trivial⟩) rfl x8).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
