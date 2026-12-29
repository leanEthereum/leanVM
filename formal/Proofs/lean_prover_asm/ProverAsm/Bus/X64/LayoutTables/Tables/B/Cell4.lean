module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 4

The walks of cell 4's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 4` to `mH 5`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH4 := run code jt cutsBK (mH 4).i (mH 4).S

theorem mH4_ok : wMH4.S0.reg .rsp = some (.ptr 0 0) ∧ wMH4.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH4.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH4.S0 .rdx .rcx (some 8) = true ∧
    laneOk wMH4.S0 .r8 .r9 (some 7) = true ∧ (limbW 4).all (hasWord (mH 4) wMH4.S0) = true ∧
    findWrite 0 8 wMH4.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH4_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 4) (mL1 4) 50 wMH4.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH4_cov : ((mH 4).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 4) (mL1 4) 50) = true := by decide +kernel

theorem mH4_cut : Std0 (mH 4) = true ∧ DirtyG (mH 4) = true ∧ LimG (mH 4) [(0, 0, 2064)] = true ∧
    BornG (mH 4) = true ∧ LabsOk (mH 4) = true ∧ Std0 (mL1 4) = true := by decide +kernel

sym_walk wML14 := run code jt cutsBK (mL1 4).i (mL1 4).S

theorem mL14_ok : wML14.S0.reg .rsp = some (.ptr 0 0) ∧ wML14.S0.reg .rdi = some (.ptr 0 280) ∧
    wML14.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML14.S0 .rdx .rcx (some 9) = true ∧
    laneOk wML14.S0 .r8 .r9 (some 8) = true ∧ (limbW 4).all (hasWord (mL1 4) wML14.S0) = true ∧
    findWrite 0 8 wML14.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL14_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 4) (mL2 4) 50 wML14.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL14_cov : ((mL1 4).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 4) (mL2 4) 50) = true := by decide +kernel

theorem mL14_cut : Std0 (mL1 4) = true ∧ DirtyG (mL1 4) = true ∧ LimG (mL1 4) [(0, 0, 2064)] = true ∧
    BornG (mL1 4) = true ∧ LabsOk (mL1 4) = true ∧ Std0 (mL2 4) = true := by decide +kernel

sym_walk wML24 := run code jt cutsBK (mL2 4).i (mL2 4).S

theorem mL24_ok : wML24.S0.reg .rsp = some (.ptr 0 0) ∧ wML24.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL24_call : callOk2 [] [(.rax, 132)] [] (mL2 4) (mM 4) (mL2 4).rs.length wML24.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL24_cov : ((mL2 4).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 4) (mM 4) (mL2 4).rs.length) = true := by decide +kernel

theorem mL24_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 4 with fs := [] } : GRecs).recs.all fun q => untouched wML24.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 4) wML24.S0 o o) = true) := by decide +kernel

sym_walk wMM4 := run code jt cutsBK (mM 4).i (mM 4).S

theorem mM4_edge : edgeOk2 [] (mM 4) (mB 4) (mM 4).rs.length wMM4.S1 [] = true := by decide +kernel

theorem mM4_within : writesWithin wMM4.S1 [] = true := by decide +kernel

sym_walk wMB4 := run code jt cutsBK (mB 4).i (mB 4).S

/-- The ranges the walk from `mB 4` writes: the frame, the constant's leaf. -/
theorem mB4_edge : edgeOk2 [] (mB 4) (mK 4) 50 wMB4.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB4_chk : writesWithin wMB4.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 4).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 4) (mK 4) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 4 with fs := [] } : GRecs).recs.all fun q => untouched wMB4.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 4) wMB4.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 4) wMB4.S0) = true ∧ wroteLen wMB4.S0 50 = true ∧
    Std0 (mB 4) = true ∧ Std0 (mK 4) = true ∧ LabsOk (mB 4) = true := by decide +kernel

sym_walk wMK4 := run code jt cutsBK (mK 4).i (mK 4).S

theorem mK4_ok : wMK4.S0.reg .rsp = some (.ptr 0 0) ∧ wMK4.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK4.S0.reg .rsi = some (.var 32) ∧ wMK4.S0.reg .rdx = some (.var 39) ∧
    wMK4.S0.reg .rcx = some (.lit 0) := by decide +kernel

theorem mK4_call : callOk2 [] [] [] (mK 4) (mP 4) 50 wMK4.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK4_cov : ((mK 4).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 4) (mP 4) 50) = true := by decide +kernel

theorem mK4_cut : Std0 (mK 4) = true ∧ DirtyG (mK 4) = true ∧ LimG (mK 4) [(0, 0, 2064)] = true ∧
    BornG (mK 4) = true ∧ LabsOk (mK 4) = true ∧ Std0 (mP 4) = true := by decide +kernel

sym_walk wMP4 := run code jt cutsBK (mP 4).i (mP 4).S

theorem mP4_ok : wMP4.S0.reg .rsp = some (.ptr 0 0) ∧ wMP4.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP4.S0.reg .rsi = some (.ptr 0 280) ∧ wMP4.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP4.S0.reg .rdx = some (.lit 110) ∧ hasWord (mP 4) wMP4.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 4) wMP4.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 4) wMP4.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP4_call : callOk2 [] [] [] (mP 4) (mD 4) 50 wMP4.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP4_cov : ((mP 4).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 4) (mD 4) 50) = true := by decide +kernel

theorem mP4_cut : Std0 (mP 4) = true ∧ DirtyG (mP 4) = true ∧ LimG (mP 4) [(0, 0, 2064)] = true ∧
    BornG (mP 4) = true ∧ LabsOk (mP 4) = true ∧ Std0 (mD 4) = true := by decide +kernel

sym_walk wMD4 := run code jt cutsBK (mD 4).i (mD 4).S

theorem mD4_ok : wMD4.S0.reg .rsp = some (.ptr 0 0) ∧ wMD4.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD4.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD4_call : callOk2 [] [] [] (mD 4) (mX 4) 50 wMD4.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD4_cov : ((mD 4).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 4) (mX 4) 50) = true := by
  decide +kernel

theorem mD4_cut : Std0 (mD 4) = true ∧ BornG (mD 4) = true ∧ LabsOk (mD 4) = true ∧ Std0 (mX 4) = true := by
  decide +kernel

sym_walk wMX4 := run code jt cutsBK (mX 4).i (mX 4).S

theorem mX4_edge : edgeOk2 [] (mX 4) (mH 5) 50 wMX4.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX4_chk : writesWithin wMX4.S0 [(0, 0, 2064)] = true ∧
    ((mX 4).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 4) (mH 5) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX4.S0 0 q.1 q.2) = true) ∧ Std0 (mX 4) = true ∧
    Std0 (mH 5) = true ∧ LabsOk (mX 4) = true := by decide +kernel

theorem flMsg4_succ : (flMsg 4).memory
    (prod 1 9 0) 110 #v[keccakLimbRs 4 79 81 15 (some 8) (some 7) false, keccakLimbRs 4 79 81 15 (some 9) (some 8) true,
        constant 0] = flMsg 5 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 4**, from the loop's head `mH 4` to `mH 5`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 5`. -/
theorem msg4_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 4) (GFacts rt σ0 m0 12 (rBM 4) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 5) (GFacts rt σ0 m0 12 (rBM 5) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH4_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH4_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 4) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH4 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH4_call mH4_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL14_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL14_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 4)
      (fs := [(24, keccakLimbRs 4 79 81 15 (some 8) (some 7) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML14 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL14_call mL14_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL24_chk
  refine Eventually.bind (f_malL (r0 := rBM 4)
      (fs := [(24, keccakLimbRs 4 79 81 15 (some 8) (some 7) false),
          (280, keccakLimbRs 4 79 81 15 (some 9) (some 8) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML24 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL24_call mL24_cov mL24_ok.1 mL24_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM4 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM4_edge
    mM4_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB4_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 4)
      (fs := [(24, keccakLimbRs 4 79 81 15 (some 8) (some 7) false),
          (280, keccakLimbRs 4 79 81 15 (some 9) (some 8) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB4 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB4_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK4_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK4_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 9) (e := 0) (r0 := rBM 4)
      (fs := memVals 88 #v[keccakLimbRs 4 79 81 15 (some 8) (some 7) false, keccakLimbRs 4 79 81 15 (some 9)
          (some 8) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK4 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK4_call mK4_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 8) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP4_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP4_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 4))
      (vs := #v[keccakLimbRs 4 79 81 15 (some 8) (some 7) false, keccakLimbRs 4 79 81 15 (some 9) (some 8) true,
          constant 0]) (fA := prod 1 9 0) (ov := 88) (oa := 280) (cnt := 110)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP4 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP4_call mP4_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD4_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD4_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 4 with
        fl := some
          ((flMsg 4).memory (prod 1 9 0) 110 #v[keccakLimbRs 4 79 81 15 (some 8) (some 7) false, keccakLimbRs 4 79 81 15
              (some 9) (some 8) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 4 79 81 15 (some 8) (some 7) false, keccakLimbRs 4 79 81 15 (some 9)
                      (some 8) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD4 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD4_call mD4_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg4_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX4_chk
  exact (f_edgeL (r0 := rBM 5) (fs := []) (Q := fun _ => True) hp hpre hS wMX4 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX4_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
