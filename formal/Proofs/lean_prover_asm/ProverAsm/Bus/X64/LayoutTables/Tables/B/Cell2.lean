module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 2

The walks of cell 2's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 2` to `mH 3`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH2 := run code jt cutsBK (mH 2).i (mH 2).S

theorem mH2_ok : wMH2.S0.reg .rsp = some (.ptr 0 0) ∧ wMH2.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH2.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH2.S0 .rdx .rcx (some 4) = true ∧
    laneOk wMH2.S0 .r8 .r9 (some 3) = true ∧ (limbW 2).all (hasWord (mH 2) wMH2.S0) = true ∧
    findWrite 0 8 wMH2.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH2_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 2) (mL1 2) 50 wMH2.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH2_cov : ((mH 2).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 2) (mL1 2) 50) = true := by decide +kernel

theorem mH2_cut : Std0 (mH 2) = true ∧ DirtyG (mH 2) = true ∧ LimG (mH 2) [(0, 0, 2064)] = true ∧
    BornG (mH 2) = true ∧ LabsOk (mH 2) = true ∧ Std0 (mL1 2) = true := by decide +kernel

sym_walk wML12 := run code jt cutsBK (mL1 2).i (mL1 2).S

theorem mL12_ok : wML12.S0.reg .rsp = some (.ptr 0 0) ∧ wML12.S0.reg .rdi = some (.ptr 0 280) ∧
    wML12.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML12.S0 .rdx .rcx (some 5) = true ∧
    laneOk wML12.S0 .r8 .r9 (some 4) = true ∧ (limbW 2).all (hasWord (mL1 2) wML12.S0) = true ∧
    findWrite 0 8 wML12.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL12_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 2) (mL2 2) 50 wML12.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL12_cov : ((mL1 2).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 2) (mL2 2) 50) = true := by decide +kernel

theorem mL12_cut : Std0 (mL1 2) = true ∧ DirtyG (mL1 2) = true ∧ LimG (mL1 2) [(0, 0, 2064)] = true ∧
    BornG (mL1 2) = true ∧ LabsOk (mL1 2) = true ∧ Std0 (mL2 2) = true := by decide +kernel

sym_walk wML22 := run code jt cutsBK (mL2 2).i (mL2 2).S

theorem mL22_ok : wML22.S0.reg .rsp = some (.ptr 0 0) ∧ wML22.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL22_call : callOk2 [] [(.rax, 132)] [] (mL2 2) (mM 2) (mL2 2).rs.length wML22.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL22_cov : ((mL2 2).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 2) (mM 2) (mL2 2).rs.length) = true := by decide +kernel

theorem mL22_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 2 with fs := [] } : GRecs).recs.all fun q => untouched wML22.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 2) wML22.S0 o o) = true) := by decide +kernel

sym_walk wMM2 := run code jt cutsBK (mM 2).i (mM 2).S

theorem mM2_edge : edgeOk2 [] (mM 2) (mB 2) (mM 2).rs.length wMM2.S1 [] = true := by decide +kernel

theorem mM2_within : writesWithin wMM2.S1 [] = true := by decide +kernel

sym_walk wMB2 := run code jt cutsBK (mB 2).i (mB 2).S

/-- The ranges the walk from `mB 2` writes: the frame, the constant's leaf. -/
theorem mB2_edge : edgeOk2 [] (mB 2) (mK 2) 50 wMB2.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB2_chk : writesWithin wMB2.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 2).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 2) (mK 2) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 2 with fs := [] } : GRecs).recs.all fun q => untouched wMB2.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 2) wMB2.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 2) wMB2.S0) = true ∧ wroteLen wMB2.S0 50 = true ∧
    Std0 (mB 2) = true ∧ Std0 (mK 2) = true ∧ LabsOk (mB 2) = true := by decide +kernel

sym_walk wMK2 := run code jt cutsBK (mK 2).i (mK 2).S

theorem mK2_ok : wMK2.S0.reg .rsp = some (.ptr 0 0) ∧ wMK2.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK2.S0.reg .rsi = some (.var 32) ∧ wMK2.S0.reg .rdx = some (.var 37) ∧
    wMK2.S0.reg .rcx = some (.lit 0) := by decide +kernel

theorem mK2_call : callOk2 [] [] [] (mK 2) (mP 2) 50 wMK2.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK2_cov : ((mK 2).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 2) (mP 2) 50) = true := by decide +kernel

theorem mK2_cut : Std0 (mK 2) = true ∧ DirtyG (mK 2) = true ∧ LimG (mK 2) [(0, 0, 2064)] = true ∧
    BornG (mK 2) = true ∧ LabsOk (mK 2) = true ∧ Std0 (mP 2) = true := by decide +kernel

sym_walk wMP2 := run code jt cutsBK (mP 2).i (mP 2).S

theorem mP2_ok : wMP2.S0.reg .rsp = some (.ptr 0 0) ∧ wMP2.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP2.S0.reg .rsi = some (.ptr 0 280) ∧ wMP2.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP2.S0.reg .rdx = some (.lit 108) ∧ hasWord (mP 2) wMP2.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 2) wMP2.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 2) wMP2.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP2_call : callOk2 [] [] [] (mP 2) (mD 2) 50 wMP2.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP2_cov : ((mP 2).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 2) (mD 2) 50) = true := by decide +kernel

theorem mP2_cut : Std0 (mP 2) = true ∧ DirtyG (mP 2) = true ∧ LimG (mP 2) [(0, 0, 2064)] = true ∧
    BornG (mP 2) = true ∧ LabsOk (mP 2) = true ∧ Std0 (mD 2) = true := by decide +kernel

sym_walk wMD2 := run code jt cutsBK (mD 2).i (mD 2).S

theorem mD2_ok : wMD2.S0.reg .rsp = some (.ptr 0 0) ∧ wMD2.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD2.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD2_call : callOk2 [] [] [] (mD 2) (mX 2) 50 wMD2.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD2_cov : ((mD 2).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 2) (mX 2) 50) = true := by
  decide +kernel

theorem mD2_cut : Std0 (mD 2) = true ∧ BornG (mD 2) = true ∧ LabsOk (mD 2) = true ∧ Std0 (mX 2) = true := by
  decide +kernel

sym_walk wMX2 := run code jt cutsBK (mX 2).i (mX 2).S

theorem mX2_edge : edgeOk2 [] (mX 2) (mH 3) 50 wMX2.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX2_chk : writesWithin wMX2.S0 [(0, 0, 2064)] = true ∧
    ((mX 2).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 2) (mH 3) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX2.S0 0 q.1 q.2) = true) ∧ Std0 (mX 2) = true ∧
    Std0 (mH 3) = true ∧ LabsOk (mX 2) = true := by decide +kernel

theorem flMsg2_succ : (flMsg 2).memory
    (prod 1 7 0) 108 #v[keccakLimbRs 2 79 81 15 (some 4) (some 3) false, keccakLimbRs 2 79 81 15 (some 5) (some 4) true,
        constant 0] = flMsg 3 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 2**, from the loop's head `mH 2` to `mH 3`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 3`. -/
theorem msg2_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 2) (GFacts rt σ0 m0 12 (rBM 2) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 3) (GFacts rt σ0 m0 12 (rBM 3) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH2_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH2_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 2) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH2 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH2_call mH2_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL12_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL12_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 2)
      (fs := [(24, keccakLimbRs 2 79 81 15 (some 4) (some 3) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML12 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL12_call mL12_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL22_chk
  refine Eventually.bind (f_malL (r0 := rBM 2)
      (fs := [(24, keccakLimbRs 2 79 81 15 (some 4) (some 3) false),
          (280, keccakLimbRs 2 79 81 15 (some 5) (some 4) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML22 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL22_call mL22_cov mL22_ok.1 mL22_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM2 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM2_edge
    mM2_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB2_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 2)
      (fs := [(24, keccakLimbRs 2 79 81 15 (some 4) (some 3) false),
          (280, keccakLimbRs 2 79 81 15 (some 5) (some 4) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB2 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB2_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK2_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK2_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 7) (e := 0) (r0 := rBM 2)
      (fs := memVals 88 #v[keccakLimbRs 2 79 81 15 (some 4) (some 3) false, keccakLimbRs 2 79 81 15 (some 5)
          (some 4) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK2 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK2_call mK2_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 6) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP2_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP2_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 2))
      (vs := #v[keccakLimbRs 2 79 81 15 (some 4) (some 3) false, keccakLimbRs 2 79 81 15 (some 5) (some 4) true,
          constant 0]) (fA := prod 1 7 0) (ov := 88) (oa := 280) (cnt := 108)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP2 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP2_call mP2_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD2_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD2_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 2 with
        fl := some
          ((flMsg 2).memory (prod 1 7 0) 108 #v[keccakLimbRs 2 79 81 15 (some 4) (some 3) false, keccakLimbRs 2 79 81 15
              (some 5) (some 4) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 2 79 81 15 (some 4) (some 3) false, keccakLimbRs 2 79 81 15 (some 5)
                      (some 4) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD2 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD2_call mD2_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg2_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX2_chk
  exact (f_edgeL (r0 := rBM 3) (fs := []) (Q := fun _ => True) hp hpre hS wMX2 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX2_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
