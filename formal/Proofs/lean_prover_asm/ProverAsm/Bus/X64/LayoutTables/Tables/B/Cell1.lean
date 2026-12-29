module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 1

The walks of cell 1's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 1` to `mH 2`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH1 := run code jt cutsBK (mH 1).i (mH 1).S

theorem mH1_ok : wMH1.S0.reg .rsp = some (.ptr 0 0) ∧ wMH1.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH1.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH1.S0 .rdx .rcx (some 2) = true ∧
    laneOk wMH1.S0 .r8 .r9 (some 1) = true ∧ (limbW 1).all (hasWord (mH 1) wMH1.S0) = true ∧
    findWrite 0 8 wMH1.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH1_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 1) (mL1 1) 50 wMH1.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH1_cov : ((mH 1).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 1) (mL1 1) 50) = true := by decide +kernel

theorem mH1_cut : Std0 (mH 1) = true ∧ DirtyG (mH 1) = true ∧ LimG (mH 1) [(0, 0, 2064)] = true ∧
    BornG (mH 1) = true ∧ LabsOk (mH 1) = true ∧ Std0 (mL1 1) = true := by decide +kernel

sym_walk wML11 := run code jt cutsBK (mL1 1).i (mL1 1).S

theorem mL11_ok : wML11.S0.reg .rsp = some (.ptr 0 0) ∧ wML11.S0.reg .rdi = some (.ptr 0 280) ∧
    wML11.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML11.S0 .rdx .rcx (some 3) = true ∧
    laneOk wML11.S0 .r8 .r9 (some 2) = true ∧ (limbW 1).all (hasWord (mL1 1) wML11.S0) = true ∧
    findWrite 0 8 wML11.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL11_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 1) (mL2 1) 50 wML11.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL11_cov : ((mL1 1).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 1) (mL2 1) 50) = true := by decide +kernel

theorem mL11_cut : Std0 (mL1 1) = true ∧ DirtyG (mL1 1) = true ∧ LimG (mL1 1) [(0, 0, 2064)] = true ∧
    BornG (mL1 1) = true ∧ LabsOk (mL1 1) = true ∧ Std0 (mL2 1) = true := by decide +kernel

sym_walk wML21 := run code jt cutsBK (mL2 1).i (mL2 1).S

theorem mL21_ok : wML21.S0.reg .rsp = some (.ptr 0 0) ∧ wML21.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL21_call : callOk2 [] [(.rax, 132)] [] (mL2 1) (mM 1) (mL2 1).rs.length wML21.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL21_cov : ((mL2 1).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 1) (mM 1) (mL2 1).rs.length) = true := by decide +kernel

theorem mL21_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 1 with fs := [] } : GRecs).recs.all fun q => untouched wML21.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 1) wML21.S0 o o) = true) := by decide +kernel

sym_walk wMM1 := run code jt cutsBK (mM 1).i (mM 1).S

theorem mM1_edge : edgeOk2 [] (mM 1) (mB 1) (mM 1).rs.length wMM1.S1 [] = true := by decide +kernel

theorem mM1_within : writesWithin wMM1.S1 [] = true := by decide +kernel

sym_walk wMB1 := run code jt cutsBK (mB 1).i (mB 1).S

/-- The ranges the walk from `mB 1` writes: the frame, the constant's leaf. -/
theorem mB1_edge : edgeOk2 [] (mB 1) (mK 1) 50 wMB1.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB1_chk : writesWithin wMB1.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 1).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 1) (mK 1) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 1 with fs := [] } : GRecs).recs.all fun q => untouched wMB1.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 1) wMB1.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 1) wMB1.S0) = true ∧ wroteLen wMB1.S0 50 = true ∧
    Std0 (mB 1) = true ∧ Std0 (mK 1) = true ∧ LabsOk (mB 1) = true := by decide +kernel

sym_walk wMK1 := run code jt cutsBK (mK 1).i (mK 1).S

theorem mK1_ok : wMK1.S0.reg .rsp = some (.ptr 0 0) ∧ wMK1.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK1.S0.reg .rsi = some (.var 32) ∧ wMK1.S0.reg .rdx = some (.var 36) ∧
    wMK1.S0.reg .rcx = some (.lit 0) := by decide +kernel

theorem mK1_call : callOk2 [] [] [] (mK 1) (mP 1) 50 wMK1.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK1_cov : ((mK 1).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 1) (mP 1) 50) = true := by decide +kernel

theorem mK1_cut : Std0 (mK 1) = true ∧ DirtyG (mK 1) = true ∧ LimG (mK 1) [(0, 0, 2064)] = true ∧
    BornG (mK 1) = true ∧ LabsOk (mK 1) = true ∧ Std0 (mP 1) = true := by decide +kernel

sym_walk wMP1 := run code jt cutsBK (mP 1).i (mP 1).S

theorem mP1_ok : wMP1.S0.reg .rsp = some (.ptr 0 0) ∧ wMP1.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP1.S0.reg .rsi = some (.ptr 0 280) ∧ wMP1.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP1.S0.reg .rdx = some (.lit 107) ∧ hasWord (mP 1) wMP1.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 1) wMP1.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 1) wMP1.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP1_call : callOk2 [] [] [] (mP 1) (mD 1) 50 wMP1.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP1_cov : ((mP 1).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 1) (mD 1) 50) = true := by decide +kernel

theorem mP1_cut : Std0 (mP 1) = true ∧ DirtyG (mP 1) = true ∧ LimG (mP 1) [(0, 0, 2064)] = true ∧
    BornG (mP 1) = true ∧ LabsOk (mP 1) = true ∧ Std0 (mD 1) = true := by decide +kernel

sym_walk wMD1 := run code jt cutsBK (mD 1).i (mD 1).S

theorem mD1_ok : wMD1.S0.reg .rsp = some (.ptr 0 0) ∧ wMD1.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD1.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD1_call : callOk2 [] [] [] (mD 1) (mX 1) 50 wMD1.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD1_cov : ((mD 1).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 1) (mX 1) 50) = true := by
  decide +kernel

theorem mD1_cut : Std0 (mD 1) = true ∧ BornG (mD 1) = true ∧ LabsOk (mD 1) = true ∧ Std0 (mX 1) = true := by
  decide +kernel

sym_walk wMX1 := run code jt cutsBK (mX 1).i (mX 1).S

theorem mX1_edge : edgeOk2 [] (mX 1) (mH 2) 50 wMX1.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX1_chk : writesWithin wMX1.S0 [(0, 0, 2064)] = true ∧
    ((mX 1).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 1) (mH 2) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX1.S0 0 q.1 q.2) = true) ∧ Std0 (mX 1) = true ∧
    Std0 (mH 2) = true ∧ LabsOk (mX 1) = true := by decide +kernel

theorem flMsg1_succ : (flMsg 1).memory
    (prod 1 6 0) 107 #v[keccakLimbRs 1 79 81 15 (some 2) (some 1) false, keccakLimbRs 1 79 81 15 (some 3) (some 2) true,
        constant 0] = flMsg 2 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 1**, from the loop's head `mH 1` to `mH 2`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 2`. -/
theorem msg1_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 1) (GFacts rt σ0 m0 12 (rBM 1) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 2) (GFacts rt σ0 m0 12 (rBM 2) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH1_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH1_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 1) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH1 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH1_call mH1_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL11_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL11_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 1)
      (fs := [(24, keccakLimbRs 1 79 81 15 (some 2) (some 1) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML11 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL11_call mL11_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL21_chk
  refine Eventually.bind (f_malL (r0 := rBM 1)
      (fs := [(24, keccakLimbRs 1 79 81 15 (some 2) (some 1) false),
          (280, keccakLimbRs 1 79 81 15 (some 3) (some 2) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML21 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL21_call mL21_cov mL21_ok.1 mL21_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM1 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM1_edge
    mM1_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB1_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 1)
      (fs := [(24, keccakLimbRs 1 79 81 15 (some 2) (some 1) false),
          (280, keccakLimbRs 1 79 81 15 (some 3) (some 2) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB1 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB1_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK1_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK1_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 6) (e := 0) (r0 := rBM 1)
      (fs := memVals 88 #v[keccakLimbRs 1 79 81 15 (some 2) (some 1) false, keccakLimbRs 1 79 81 15 (some 3)
          (some 2) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK1 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK1_call mK1_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 5) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP1_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP1_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 1))
      (vs := #v[keccakLimbRs 1 79 81 15 (some 2) (some 1) false, keccakLimbRs 1 79 81 15 (some 3) (some 2) true,
          constant 0]) (fA := prod 1 6 0) (ov := 88) (oa := 280) (cnt := 107)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP1 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP1_call mP1_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD1_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD1_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 1 with
        fl := some
          ((flMsg 1).memory (prod 1 6 0) 107 #v[keccakLimbRs 1 79 81 15 (some 2) (some 1) false, keccakLimbRs 1 79 81 15
              (some 3) (some 2) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 1 79 81 15 (some 2) (some 1) false, keccakLimbRs 1 79 81 15 (some 3)
                      (some 2) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD1 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD1_call mD1_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg1_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX1_chk
  exact (f_edgeL (r0 := rBM 2) (fs := []) (Q := fun _ => True) hp hpre hS wMX1 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX1_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
