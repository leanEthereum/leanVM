module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 12

The walks of cell 12's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 12` to the value slot cells'
loop head `slotH 0`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH12 := run code jt cutsBK (mH 12).i (mH 12).S

theorem mH12_ok : wMH12.S0.reg .rsp = some (.ptr 0 0) ∧ wMH12.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH12.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH12.S0 .rdx .rcx (some 23) = true ∧
    laneOk wMH12.S0 .r8 .r9 (some 23) = true ∧ (limbW 12).all (hasWord (mH 12) wMH12.S0) = true ∧
    findWrite 0 8 wMH12.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH12_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 12) (mL1 12) 50 wMH12.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH12_cov : ((mH 12).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 12) (mL1 12) 50) = true := by decide +kernel

theorem mH12_cut : Std0 (mH 12) = true ∧ DirtyG (mH 12) = true ∧ LimG (mH 12) [(0, 0, 2064)] = true ∧
    BornG (mH 12) = true ∧ LabsOk (mH 12) = true ∧ Std0 (mL1 12) = true := by decide +kernel

sym_walk wML112 := run code jt cutsBK (mL1 12).i (mL1 12).S

theorem mL112_ok : wML112.S0.reg .rsp = some (.ptr 0 0) ∧ wML112.S0.reg .rdi = some (.ptr 0 280) ∧
    wML112.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML112.S0 .rdx .rcx (some 24) = true ∧
    laneOk wML112.S0 .r8 .r9 (some 24) = true ∧ (limbW 12).all (hasWord (mL1 12) wML112.S0) = true ∧
    findWrite 0 8 wML112.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL112_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 12) (mL2 12) 50 wML112.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL112_cov : ((mL1 12).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 12) (mL2 12) 50) = true := by decide +kernel

theorem mL112_cut : Std0 (mL1 12) = true ∧ DirtyG (mL1 12) = true ∧ LimG (mL1 12) [(0, 0, 2064)] = true ∧
    BornG (mL1 12) = true ∧ LabsOk (mL1 12) = true ∧ Std0 (mL2 12) = true := by decide +kernel

sym_walk wML212 := run code jt cutsBK (mL2 12).i (mL2 12).S

theorem mL212_ok : wML212.S0.reg .rsp = some (.ptr 0 0) ∧ wML212.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL212_call : callOk2 [] [(.rax, 132)] [] (mL2 12) (mM 12) (mL2 12).rs.length wML212.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL212_cov : ((mL2 12).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 12) (mM 12) (mL2 12).rs.length) = true := by decide +kernel

theorem mL212_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 12 with fs := [] } : GRecs).recs.all fun q => untouched wML212.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 12) wML212.S0 o o) = true) := by decide +kernel

sym_walk wMM12 := run code jt cutsBK (mM 12).i (mM 12).S

theorem mM12_edge : edgeOk2 [] (mM 12) (mB 12) (mM 12).rs.length wMM12.S1 [] = true := by decide +kernel

theorem mM12_within : writesWithin wMM12.S1 [] = true := by decide +kernel

sym_walk wMB12 := run code jt cutsBK (mB 12).i (mB 12).S

/-- The ranges the walk from `mB 12` writes: the frame, the constant's leaf. -/
theorem mB12_edge : edgeOk2 [] (mB 12) (mK 12) 50 wMB12.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB12_chk : writesWithin wMB12.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 12).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 12) (mK 12) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 12 with fs := [] } : GRecs).recs.all fun q => untouched wMB12.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 12) wMB12.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 12) wMB12.S0) = true ∧ wroteLen wMB12.S0 50 = true ∧
    Std0 (mB 12) = true ∧ Std0 (mK 12) = true ∧ LabsOk (mB 12) = true := by decide +kernel

sym_walk wMK12 := run code jt cutsBK (mK 12).i (mK 12).S

theorem mK12_ok : wMK12.S0.reg .rsp = some (.ptr 0 0) ∧ wMK12.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK12.S0.reg .rsi = some (.var 32) ∧ wMK12.S0.reg .rdx = some (.var 41) ∧
    wMK12.S0.reg .rcx = some (.lit 3) := by decide +kernel

theorem mK12_call : callOk2 [] [] [] (mK 12) (mP 12) 50 wMK12.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK12_cov : ((mK 12).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 12) (mP 12) 50) = true := by decide +kernel

theorem mK12_cut : Std0 (mK 12) = true ∧ DirtyG (mK 12) = true ∧ LimG (mK 12) [(0, 0, 2064)] = true ∧
    BornG (mK 12) = true ∧ LabsOk (mK 12) = true ∧ Std0 (mP 12) = true := by decide +kernel

sym_walk wMP12 := run code jt cutsBK (mP 12).i (mP 12).S

theorem mP12_ok : wMP12.S0.reg .rsp = some (.ptr 0 0) ∧ wMP12.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP12.S0.reg .rsi = some (.ptr 0 280) ∧ wMP12.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP12.S0.reg .rdx = some (.lit 118) ∧ hasWord (mP 12) wMP12.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 12) wMP12.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 12) wMP12.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP12_call : callOk2 [] [] [] (mP 12) (mD 12) 50 wMP12.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP12_cov : ((mP 12).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 12) (mD 12) 50) = true := by decide +kernel

theorem mP12_cut : Std0 (mP 12) = true ∧ DirtyG (mP 12) = true ∧ LimG (mP 12) [(0, 0, 2064)] = true ∧
    BornG (mP 12) = true ∧ LabsOk (mP 12) = true ∧ Std0 (mD 12) = true := by decide +kernel

sym_walk wMD12 := run code jt cutsBK (mD 12).i (mD 12).S

theorem mD12_ok : wMD12.S0.reg .rsp = some (.ptr 0 0) ∧ wMD12.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD12.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD12_call : callOk2 [] [] [] (mD 12) (mX 12) 50 wMD12.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD12_cov : ((mD 12).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 12) (mX 12) 50) = true :=
    by
  decide +kernel

theorem mD12_cut : Std0 (mD 12) = true ∧ BornG (mD 12) = true ∧ LabsOk (mD 12) = true ∧ Std0 (mX 12) = true := by
  decide +kernel

sym_walk wMX12 := run code jt cutsBK (mX 12).i (mX 12).S

theorem mX12_edge : edgeOk2 [] (mX 12) (slotH 0) 50 wMX12.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX12_chk : writesWithin wMX12.S0 [(0, 0, 2064)] = true ∧
    ((mX 12).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 12) (slotH 0) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX12.S0 0 q.1 q.2) = true) ∧ Std0 (mX 12) = true ∧
    Std0 (slotH 0) = true ∧ LabsOk (mX 12) = true := by decide +kernel

theorem flMsg12_succ : (flMsg 12).memory
    (prod 1 11 3) 118 #v[keccakLimbRs 12 79 81 15 (some 23) (some 23) false, keccakLimbRs 12 79 81 15 (some 24)
        (some 24) true, constant 0] = flMsg 13 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 12**, from the loop's head `mH 12` to the value slot cells' loop head `slotH 0`: its two limbs,
`constant(0)`, its address, `memory` and the values dropped; KECCAK's `Flushes` `flMsg 13`. -/
theorem msg12_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 12) (GFacts rt σ0 m0 12 (rBM 12) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (slotH 0) (GFacts rt σ0 m0 12 (rBM 13) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH12_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH12_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 12) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH12 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH12_call mH12_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL112_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL112_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 12)
      (fs := [(24, keccakLimbRs 12 79 81 15 (some 23) (some 23) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML112 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL112_call mL112_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL212_chk
  refine Eventually.bind (f_malL (r0 := rBM 12)
      (fs := [(24, keccakLimbRs 12 79 81 15 (some 23) (some 23) false),
          (280, keccakLimbRs 12 79 81 15 (some 24) (some 24) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML212 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL212_call mL212_cov mL212_ok.1 mL212_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM12 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM12_edge
    mM12_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB12_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 12)
      (fs := [(24, keccakLimbRs 12 79 81 15 (some 23) (some 23) false),
          (280, keccakLimbRs 12 79 81 15 (some 24) (some 24) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB12 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB12_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK12_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK12_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 11) (e := 3) (r0 := rBM 12)
      (fs := memVals 88 #v[keccakLimbRs 12 79 81 15 (some 23) (some 23) false, keccakLimbRs 12 79 81 15 (some 24)
          (some 24) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK12 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK12_call mK12_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 10) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP12_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP12_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 12))
      (vs := #v[keccakLimbRs 12 79 81 15 (some 23) (some 23) false, keccakLimbRs 12 79 81 15 (some 24) (some 24) true,
          constant 0]) (fA := prod 1 11 3) (ov := 88) (oa := 280) (cnt := 118)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP12 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP12_call mP12_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD12_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD12_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 12 with
        fl := some
          ((flMsg 12).memory (prod 1 11 3) 118 #v[keccakLimbRs 12 79 81 15 (some 23) (some 23) false,
              keccakLimbRs 12 79 81 15 (some 24) (some 24) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 12 79 81 15 (some 23) (some 23) false, keccakLimbRs 12 79 81 15
                      (some 24) (some 24) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD12 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD12_call mD12_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg12_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX12_chk
  exact (f_edgeL (r0 := rBM 13) (fs := []) (Q := fun _ => True) hp hpre hS wMX12 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX12_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
