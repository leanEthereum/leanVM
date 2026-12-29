module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.KCuts

/-!
# `tables`' phase B: output cell 11

The walks of output cell 11's body (`KCuts`) and its steps (`OKit`, `OKit2`), from the loop's head `kH 11` to
`kH 12`; KECCAK's `Flushes` `flOut 12`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKH11 := run code jt cutsBOut (kH 11).i (kH 11).S

theorem KH11_ok : Std0 (kH 11) = true ∧ Std0 (kL1 11) = true ∧ DirtyG (kH 11) = true ∧
    LimG (kH 11) [(0, 0, 2064)] = true ∧ BornG (kH 11) = true ∧ LabsOk (kH 11) = true ∧
    callOk2 [] [] [] (kH 11) (kL1 11) 51 wKH11.S0 [(0, 0, 2064)] [(0, 848, 848 + 24)] [] = true ∧
    ((kH 11).dirty ++ [(0, 0, 2064)] ++ [(0, 848, 848 + 24)]).all
      (coveredP [] (exOf [] []) (kH 11) (kL1 11) 51) = true ∧
    wKH11.S0.reg .rsp = some (.ptr 0 0) ∧ wKH11.S0.reg .rdi = some (.ptr 0 848) ∧
    laneOk wKH11.S0 .rsi .rdx (((keccakCellLanesRs false).getD 11 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    laneOk wKH11.S0 .rcx .r8 (((keccakCellLanesRs true).getD 11 (none, none)).1.map fun w => keccakOutRs + w) = true ∧
    wKH11.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kH 11) wKH11.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 11) with fs := [] } : GRecs).recs.all fun q => untouched wKH11.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL111 := run code jt cutsBOut (kL1 11).i (kL1 11).S

theorem KL111_ok : Std0 (kL1 11) = true ∧ Std0 (kL2 11) = true ∧ DirtyG (kL1 11) = true ∧
    LimG (kL1 11) [(0, 0, 2064)] = true ∧ BornG (kL1 11) = true ∧ LabsOk (kL1 11) = true ∧
    callOk2 [] [] [] (kL1 11) (kL2 11) 51 wKL111.S0 [(0, 0, 2064)] [(0, 824, 824 + 24)] [] = true ∧
    ((kL1 11).dirty ++ [(0, 0, 2064)] ++ [(0, 824, 824 + 24)]).all
      (coveredP [] (exOf [] []) (kL1 11) (kL2 11) 51) = true ∧
    wKL111.S0.reg .rsp = some (.ptr 0 0) ∧ wKL111.S0.reg .rdi = some (.ptr 0 824) ∧
    laneOk wKL111.S0 .rsi .rdx (((keccakCellLanesRs false).getD 11
        (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    laneOk wKL111.S0 .rcx .r8 (((keccakCellLanesRs true).getD 11 (none, none)).2.map fun w => keccakOutRs + w) = true ∧
    wKL111.S0.reg .r9 = some (.lit (keccakInwRs + keccakFlagOutOddRs)) ∧ hasWord (kL1 11) wKL111.S0
        ⟨0, 8, 8, .lit 0⟩ = true ∧
    (({ (rBK 11) with fs := [(848, outLoRs 11)] } : GRecs).recs.all fun q => untouched wKL111.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKL211 := run code jt cutsBOut (kL2 11).i (kL2 11).S

theorem KL211_ok : Std0 (kL2 11) = true ∧ Std0 (kP 11) = true ∧ DirtyG (kL2 11) = true ∧
    LimG (kL2 11) [(0, 0, 2064)] = true ∧ BornG (kL2 11) = true ∧ LabsOk (kL2 11) = true ∧
    callOk2 [] [] [] (kL2 11) (kP 11) 51 wKL211.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] [] = true ∧
    ((kL2 11).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
      (coveredP [] (exOf [] []) (kL2 11) (kP 11) 51) = true ∧
    wKL211.S0.reg .rsp = some (.ptr 0 0) ∧ wKL211.S0.reg .rdi = some (.ptr 0 24) ∧
    wKL211.S0.reg .rsi = some (.var 32) ∧ wKL211.S0.reg .rdx = some (.var 42) ∧
    wKL211.S0.reg .rcx = some (.lit 11) ∧
        (({ (rBK 11) with fs := [(848, outLoRs 11), (824, outHiRs 11)] } :
            GRecs).recs.all fun q => untouched wKL211.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKP11 := run code jt cutsBOut (kP 11).i (kP 11).S

theorem KP11_ok : Std0 (kP 11) = true ∧ Std0 (kQ1 11) = true ∧ DirtyG (kP 11) = true ∧
    LimG (kP 11) [(0, 0, 2064)] = true ∧ BornG (kP 11) = true ∧ LabsOk (kP 11) = true ∧
    callOk2 [] [] [(0, 56 + 8, 130)] (kP 11) (kQ1 11) 51 wKP11.S0 [(0, 0, 2064)]
      ([(56, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kP 11).dirty ++ [(0, 0, 2064)] ++ [(56, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 56 + 8, 130)]) (kP 11) (kQ1 11) 51) = true ∧
    wKP11.S0.reg .rsp = some (.ptr 0 0) ∧ wKP11.S0.reg .rdi = some (.ptr 0 56) ∧
    wKP11.S0.reg .rsi = some (.ptr 0 920) ∧ wKP11.S0.reg .rdx = some (.ptr 0 88) ∧
    wKP11.S0.reg .rcx = some (.lit 22) ∧ (natsW 0 920 placeB).all (hasWord (kP 11) wKP11.S0) = true ∧
    (({ (rBKz 11) with fs := [] } : GRecs).recs.all fun q => untouched wKP11.S0 0 q.1 q.2) = true ∧
    (((((848, 0) :: [(824, outHiRs 11), (24, prod 1 12 11)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kP 11) wKP11.S0 o' (if o' = 848 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ111 := run code jt cutsBOut (kQ1 11).i (kQ1 11).S

theorem KQ111_ok : Std0 (kQ1 11) = true ∧ Std0 (kQ2 11) = true ∧ DirtyG (kQ1 11) = true ∧
    LimG (kQ1 11) [(0, 0, 2064)] = true ∧ BornG (kQ1 11) = true ∧ LabsOk (kQ1 11) = true ∧
    callOk2 [] [] [(0, 1032 + 8, 131)] (kQ1 11) (kQ2 11) 51 wKQ111.S0 [(0, 0, 2064)]
      ([(1032, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kQ1 11).dirty ++ [(0, 0, 2064)] ++ [(1032, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, 1032 + 8, 131)]) (kQ1 11) (kQ2 11) 51) = true ∧
    wKQ111.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ111.S0.reg .rdi = some (.ptr 0 1032) ∧
    wKQ111.S0.reg .rsi = some (.ptr 0 920) ∧ wKQ111.S0.reg .rdx = some (.ptr 0 88) ∧
    wKQ111.S0.reg .rcx = some (.lit 23) ∧ (natsW 0 920 placeB).all (hasWord (kQ1 11) wKQ111.S0) = true ∧
    (({ (rBKz 11) with fs := [] } : GRecs).recs.all fun q => untouched wKQ111.S0 0 q.1 q.2) = true ∧
    (((((824, 0) :: [(24, prod 1 12 11), (56, keccakPlacedRs placeB (outLoRs 11) 22)].map fun q => (q.1, 0)) :
        List (Nat × Nat)).map Prod.fst).all fun o' =>
      movedOk2 (kQ1 11) wKQ111.S0 o' (if o' = 824 then 88 else o')) = true := by
  decide +kernel

sym_walk wKQ211 := run code jt cutsBOut (kQ2 11).i (kQ2 11).S

theorem KQ211_ok : edgeOk2 [] (kQ2 11) (kV 11) 51 wKQ211.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKQ211.S0 [(0, 0, 2064)] = true ∧
    ((kQ2 11).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kQ2 11) (kV 11) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 11) with fs := [] } : GRecs).recs.all fun q => untouched wKQ211.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 11), (56, keccakPlacedRs placeB (outLoRs 11) 22),
        (1032, keccakPlacedRs placeB (outHiRs 11) 23)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
            (kQ2 11) wKQ211.S0 o ((fun o => if o = 56 then 280 else o) o)) = true ∧
    Std0 (kQ2 11) = true ∧ Std0 (kV 11) = true ∧ LabsOk (kQ2 11) = true := by
  decide +kernel

sym_walk wKV11 := run code jt cutsBOut (kV 11).i (kV 11).S

theorem KV11_ok : wKV11.S0.reg .rsp = some (.ptr 0 0) ∧ wKV11.S0.reg .rdi = some (.lit 544) ∧
    callOk2 [] [(.rax, 132)] [] (kV 11) (kM 11) (kV 11).rs.length wKV11.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kV 11).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [(.rax, 132)] []) (kV 11) (kM 11) (kV 11).rs.length) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBKz 11) with fs := [] } : GRecs).recs.all fun q => untouched wKV11.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 11), (280, keccakPlacedRs placeB (outLoRs 11) 22),
        (1032, keccakPlacedRs placeB (outHiRs 11) 23)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
            (kV 11) wKV11.S0 o o) = true ∧
    Std0 (kV 11) = true ∧ Std0 (kM 11) = true ∧ BornG (kV 11) = true ∧ LabsOk (kV 11) = true := by
  decide +kernel

sym_walk wKM11 := run code jt cutsBOut (kM 11).i (kM 11).S

theorem KM11_ok : edgeOk2 [] (kM 11) (kB 11) (kM 11).rs.length wKM11.S1 [] = true ∧
    writesWithin wKM11.S1 [] = true ∧ Std0 (kM 11) = true ∧ Std0 (kB 11) = true ∧
    BornG (kM 11) = true ∧ (kM 11).rs.length ∈ (kB 11).born ∧
    (∀ q ∈ (kM 11).rs, 0 < q.2 ∨ q = (22, 0)) ∧ (∀ q ∈ (kM 11).dirty, q ∈ (kB 11).dirty) ∧
    LabsOk (kM 11) = true := by
  decide +kernel

sym_walk wKB11 := run code jt cutsBOut (kB 11).i (kB 11).S

theorem KB11_ok : edgeOk2 [] (kB 11) (kK 11) 51 wKB11.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    writesWithin wKB11.S0 [(0, 0, 2064), (51, 0, 544)] = true ∧
    ((kB 11).dirty ++ [(0, 0, 2064), (51, 0, 544)]).all (coveredP [] [] (kB 11) (kK 11) 51) = true ∧
    limG (kBl ++ [(132, 544)]) [(0, 0, 2064), (51, 0, 544)] labsB.length = true ∧
    (({ (rBKz 11) with fs := [] } : GRecs).recs.all fun q => untouched wKB11.S0 0 q.1 q.2) = true ∧
    ((([(24, prod 1 12 11), (280, keccakPlacedRs placeB (outLoRs 11) 22),
        (1032, keccakPlacedRs placeB (outHiRs 11) 23)] : List (Nat × FormRs)).map Prod.fst).all fun o => movedOk2
            (kB 11) wKB11.S0 o ((fun o => if o = 280 then 88 else if o = 1032 then 112 else o) o)) = true ∧
    (formWr 0 136 51 ++ constW 51).all (hasWord (kB 11) wKB11.S0) = true ∧ wroteLen wKB11.S0 51 = true ∧
    Std0 (kB 11) = true ∧ Std0 (kK 11) = true ∧ LabsOk (kB 11) = true := by
  decide +kernel

sym_walk wKK11 := run code jt cutsBOut (kK 11).i (kK 11).S

theorem KK11_ok : Std0 (kK 11) = true ∧ Std0 (kD 11) = true ∧ DirtyG (kK 11) = true ∧
    LimG (kK 11) [(0, 0, 2064)] = true ∧ BornG (kK 11) = true ∧ LabsOk (kK 11) = true ∧
    callOk2 [] [] [] (kK 11) (kD 11) 51 wKK11.S0 [(0, 0, 2064)]
      ([(1176, 48), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true ∧
    ((kK 11).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (24, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (kK 11) (kD 11) 51) = true ∧
    wKK11.S0.reg .rsp = some (.ptr 0 0) ∧ wKK11.S0.reg .rdi = some (.ptr 0 1176) ∧
    hasWord (kK 11) wKK11.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (kK 11) wKK11.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (kK 11) wKK11.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true ∧
    (({ (rBKz 11) with fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 11) 22, keccakPlacedRs placeB (outHiRs 11) 23,
        constant 0] ++ [(24, prod 1 12 11)] } : GRecs).recs.all fun q => untouched wKK11.S0 0 q.1 q.2) = true ∧
    wKK11.S0.reg .rsi = some (.ptr 0 56) ∧ wKK11.S0.reg .rdx = some (.lit (List.length [82])) ∧
    (natsW 0 56 [82]).all (hasWord (kK 11) wKK11.S0) = true ∧
    wKK11.S0.reg .rcx = some (.ptr 0 24) ∧ wKK11.S0.reg .r9 = some (.ptr 0 88) ∧
    wKK11.S0.reg .r8 = some (.lit 134) := by
  decide +kernel

sym_walk wKD11 := run code jt cutsBOut (kD 11).i (kD 11).S

theorem KD11_ok : Std0 (kD 11) = true ∧ Std0 (kX 11) = true ∧ BornG (kD 11) = true ∧ LabsOk (kD 11) = true ∧
    callOk2 [] [] [] (kD 11) (kX 11) 51 wKD11.S0 [(0, 0, 2064)] [] [] = true ∧
    ((kD 11).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (kD 11) (kX 11) 51) = true ∧
    wKD11.S0.reg .rsp = some (.ptr 0 0) ∧ wKD11.S0.reg .rdi = some (.ptr 0 88) ∧
    wKD11.S0.reg .rsi = some (.lit (List.length
        (memVals 88 #v[keccakPlacedRs placeB (outLoRs 11) 22, keccakPlacedRs placeB (outHiRs 11) 23, constant 0]))) ∧
    (({ { (rBKz 11) with
        fl := some (((flOut 11).memoryIfAny [82]
            (prod 1 12 11) 134 #v[keccakPlacedRs placeB (outLoRs 11) 22, keccakPlacedRs placeB
            (outHiRs 11) 23, constant 0])),
        fs := [] } with
        fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 11) 22, keccakPlacedRs placeB (outHiRs 11) 23,
                    constant 0] } : GRecs).recs.all fun q => untouched wKD11.S0 0 q.1 q.2) = true := by
  decide +kernel

sym_walk wKX11 := run code jt cutsBOut (kX 11).i (kX 11).S

theorem KX11_ok : edgeOk2 [] (kX 11) (kH 12) 51 wKX11.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX11.S0 [(0, 0, 2064)] = true ∧
    ((kX 11).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (kX 11) (kH 12) 51) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ (rBK 12) with fs := [] } : GRecs).recs.all fun q => untouched wKX11.S0 0 q.1 q.2) = true ∧
    Std0 (kX 11) = true ∧ Std0 (kH 12) = true ∧ LabsOk (kX 11) = true := by
  decide +kernel

theorem flOut11_succ : (flOut 11).memoryIfAny [82]
    (prod 1 12 11) 134 #v[keccakPlacedRs placeB (outLoRs 11) 22, keccakPlacedRs placeB (outHiRs 11) 23,
        constant 0] = flOut 12 := by
  rw [flOut_succ]
  rfl

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Output cell 11**, from the loop's head `kH 11` to `kH 12`: its two limbs, its address, the two `placed`
results, `constant(0)`, the row and the values dropped; KECCAK's `Flushes` `flOut 12`. -/
theorem out11_step (hp : Placed code k) {Sl Sp Sq Sr Sm Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hmia : MemoryIfAnySpec rt Sm) (hSm : memoryIfAnyStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 11) (FS rt σ0 m0 (rBK 11) [] kBl (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 12) (FS rt σ0 m0 (rBK 12) [] kBl (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KH11_ok
  refine Eventually.bind (f_layoutLimbB (o := 848) (r0 := rBK 11) (fs := []) (Q := fun _ => True) (p := 51) hp hll
    hSl hpre wKH11 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) ok cv rsp rdi e1 e2 r9
    (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, e1, e2, r9, tg, un⟩ := KL111_ok
  refine Eventually.bind (f_layoutLimbB (o := 824) (r0 := { rBK 11 with hz := [848] }) (fs := [(848, outLoRs 11)])
    (Q := fun _ => True) (p := 51) hp hll hSl hpre wKL111 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi e1 e2 r9 (by decide) tg un (by decide) (by decide) (by decide) (by decide) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, un⟩ := KL211_ok
  refine Eventually.bind (f_prodB (o := 24) (a := 1) (b := 12) (e := 11) (r0 := { rBK 11 with hz := [848, 824] })
    (fs := [(848, outLoRs 11), (824, outHiRs 11)])
    (Q := fun _ => True) (p := 51) hp hprod hSp hpre wKL211 rfl a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide)
    (by decide) ok cv rsp rdi rsi rdx rcx
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 11) hP (by decide) (by decide), rfl⟩) un
    (by decide) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 { rBK 11 with hz := [848, 824, 24, 88] }
      [(848, outLoRs 11), (824, outHiRs 11), (24, prod 1 12 11)] kBl (fun _ => True) 12)
    ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KP11_ok
  refine Eventually.bind (f_placedB (o := 56) (jh := 130) (r0 := { rBK 11 with hz := [848, 824, 24, 88] }) (ob := 848)
      (fb := outLoRs 11)
    (fs := [(824, outHiRs 11), (24, prod 1 12 11)]) (Q := fun _ => True)
        (p := 51) hp hpl hSq hpre wKP11 rfl a0 b0 dg lg bn al
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx rcx (by decide) plw
    (fun o => if o = 848 then 88 else o) rfl un mv (by decide) (by decide) (by decide) (by decide)
    (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ h => h))
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, rsi, rdx, rcx, plw, un, mv⟩ := KQ111_ok
  refine Eventually.bind (f_placedB (o := 1032) (jh := 131) (r0 := { rBK 11 with hz := [848, 824, 24, 88] }) (ob := 824)
      (fb := outHiRs 11)
    (fs := [(24, prod 1 12 11), (56, keccakPlacedRs placeB (outLoRs 11) 22)]) (Q := fun g => True ∧ (g 130).toNat ≤ 1)
        (p := 51) hp hpl hSq hpre wKQ111 rfl
    a0 b0 dg lg bn al (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi rdx
    rcx (by decide) plw (fun o => if o = 824 then 88 else o) rfl un mv (by decide) (by decide) (by decide)
    (by decide) (layoutLimbRs_sorted _ _ _ _) (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 11)
      [(24, prod 1 12 11), (56, keccakPlacedRs placeB (outLoRs 11) 22),
          (1032, keccakPlacedRs placeB (outHiRs 11) 23)] kBl
              (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12) ⟨hA.p.1.setHz (by decide), hA.p.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := KQ211_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := rBKz 11)
      (fs := [(24, prod 1 12 11), (56, keccakPlacedRs placeB (outLoRs 11) 22),
          (1032, keccakPlacedRs placeB (outHiRs 11) 23)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (p := 51) hp hpre hS wKQ211
    (by exact e7) (by exact e8) (by decide) rfl rfl rfl e4 e1 e2 e3 (fun o => if o = 56 then 280 else o) e5
        (by decide) e6 (by decide) (by decide) hA
    rfl (by exact e9)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, l1, un, mv, a0, b0, bn, al⟩ := KV11_ok
  refine Eventually.bind (f_malL (r0 := rBKz 11)
      (fs := [(24, prod 1 12 11), (280, keccakPlacedRs placeB (outLoRs 11) 22),
          (1032, keccakPlacedRs placeB (outHiRs 11) 23)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr hpre wKV11 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id l1 un mv (by decide) ok cv rsp rdi (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl
        (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := KM11_ok
  refine Eventually.bind (f_blkL hp hpre hS wKM11 (by simp [stopEntries]) (by exact m3) (by exact m4)
    (by exact m5) rfl (by exact m6) rfl rfl (by exact m7) (by decide) (by exact m8) m1 m2 hA rfl
        (by exact m9)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := KB11_ok
  refine Eventually.bind (f_constB (c := 12) (r0 := rBKz 11)
      (fs := [(24, prod 1 12 11), (280, keccakPlacedRs placeB (outLoRs 11) 22),
          (1032, keccakPlacedRs placeB (outHiRs 11) 23)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) (rl := 51) (oc := 136) (p := 51)
    hp hpre hS wKB11 b9 b10 (by decide) rfl rfl rfl b11 b4 b1 b2 b3
        (fun o => if o = 280 then 88 else if o = 1032 then 112 else o) b5 (by decide) b6 (by decide)
    (by decide) (fun _ => rfl) (by decide) b7 b8 hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBKz 11)
      (memVals 88 #v[keccakPlacedRs placeB (outLoRs 11) 22, keccakPlacedRs placeB (outHiRs 11) 23, constant 0] ++
          [(24, prod 1 12 11)]) kBl (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1) 12)
    ⟨GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm, hA.p.2⟩
  obtain ⟨a0, b0, dg, lg, bn, al, ok, cv, rsp, rdi, v1, v2, v3, un, rsi, rdx, flw, rcx, r9, r8⟩ := KK11_ok
  refine Eventually.bind (f_memIfAnyB (c := 12) (r0 := rBKz 11)
      (vs := #v[keccakPlacedRs placeB (outLoRs 11) 22, keccakPlacedRs placeB (outHiRs 11) 23, constant 0])
          (fA := prod 1 12 11) (ov := 88) (oa := 24)
    (cnt := 134) (fl := [82]) (ofl := 56) (j1 := 130) (j2 := 131) (p := 51) hp hmia hSm hpre wKK11 rfl a0 b0 dg lg
    bn al (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) ok cv rsp rdi rsi
    rdx flw rcx r9 r8 (by decide) v1 v2 v3 un (by decide) (by decide) (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨a0, b0, bn, al, ok, cv, rsp, rdi, rsi, un⟩ := KD11_ok
  refine Eventually.bind (f_dropB (c := 12)
      (r0 := { (rBKz 11) with
        fl := some
          (((flOut 11).memoryIfAny [82] (prod 1 12 11) 134 #v[keccakPlacedRs placeB (outLoRs 11) 22,
              keccakPlacedRs placeB (outHiRs 11) 23, constant 0])), fs := [] })
                  (fs := memVals 88 #v[keccakPlacedRs placeB (outLoRs 11) 22, keccakPlacedRs placeB (outHiRs 11) 23,
                      constant 0]) (o := 88) (p := 51) hp hdrop hSd hpre
    wKD11 rfl a0 b0 bn al (by decide) rfl rfl rfl rfl
        (fun i h => by simp only [memVals, List.length_cons, List.length_nil] at h; interval_cases i <;> rfl)
            (by decide) ok cv rsp
    rdi rsi un (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flOut11_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := KX11_ok
  exact (f_edgeL (r0 := rBK 12) (fs := []) (Q := fun _ => True) hp hpre hS wKX11 x6 x7 (by decide) rfl rfl rfl x4 x1
    x2 x3 x5 (by decide) (hA.reP ⟨hF, trivial⟩) rfl x8).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
