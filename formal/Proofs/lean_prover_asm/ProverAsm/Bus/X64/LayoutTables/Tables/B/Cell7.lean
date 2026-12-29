module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 7

The walks of cell 7's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 7` to `mH 8`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH7 := run code jt cutsBK (mH 7).i (mH 7).S

theorem mH7_ok : wMH7.S0.reg .rsp = some (.ptr 0 0) ∧ wMH7.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH7.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH7.S0 .rdx .rcx (some 14) = true ∧
    laneOk wMH7.S0 .r8 .r9 (some 13) = true ∧ (limbW 7).all (hasWord (mH 7) wMH7.S0) = true ∧
    findWrite 0 8 wMH7.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH7_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 7) (mL1 7) 50 wMH7.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH7_cov : ((mH 7).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 7) (mL1 7) 50) = true := by decide +kernel

theorem mH7_cut : Std0 (mH 7) = true ∧ DirtyG (mH 7) = true ∧ LimG (mH 7) [(0, 0, 2064)] = true ∧
    BornG (mH 7) = true ∧ LabsOk (mH 7) = true ∧ Std0 (mL1 7) = true := by decide +kernel

sym_walk wML17 := run code jt cutsBK (mL1 7).i (mL1 7).S

theorem mL17_ok : wML17.S0.reg .rsp = some (.ptr 0 0) ∧ wML17.S0.reg .rdi = some (.ptr 0 280) ∧
    wML17.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML17.S0 .rdx .rcx (some 15) = true ∧
    laneOk wML17.S0 .r8 .r9 (some 14) = true ∧ (limbW 7).all (hasWord (mL1 7) wML17.S0) = true ∧
    findWrite 0 8 wML17.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL17_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 7) (mL2 7) 50 wML17.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL17_cov : ((mL1 7).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 7) (mL2 7) 50) = true := by decide +kernel

theorem mL17_cut : Std0 (mL1 7) = true ∧ DirtyG (mL1 7) = true ∧ LimG (mL1 7) [(0, 0, 2064)] = true ∧
    BornG (mL1 7) = true ∧ LabsOk (mL1 7) = true ∧ Std0 (mL2 7) = true := by decide +kernel

sym_walk wML27 := run code jt cutsBK (mL2 7).i (mL2 7).S

theorem mL27_ok : wML27.S0.reg .rsp = some (.ptr 0 0) ∧ wML27.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL27_call : callOk2 [] [(.rax, 132)] [] (mL2 7) (mM 7) (mL2 7).rs.length wML27.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL27_cov : ((mL2 7).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 7) (mM 7) (mL2 7).rs.length) = true := by decide +kernel

theorem mL27_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 7 with fs := [] } : GRecs).recs.all fun q => untouched wML27.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 7) wML27.S0 o o) = true) := by decide +kernel

sym_walk wMM7 := run code jt cutsBK (mM 7).i (mM 7).S

theorem mM7_edge : edgeOk2 [] (mM 7) (mB 7) (mM 7).rs.length wMM7.S1 [] = true := by decide +kernel

theorem mM7_within : writesWithin wMM7.S1 [] = true := by decide +kernel

sym_walk wMB7 := run code jt cutsBK (mB 7).i (mB 7).S

/-- The ranges the walk from `mB 7` writes: the frame, the constant's leaf. -/
theorem mB7_edge : edgeOk2 [] (mB 7) (mK 7) 50 wMB7.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB7_chk : writesWithin wMB7.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 7).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 7) (mK 7) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 7 with fs := [] } : GRecs).recs.all fun q => untouched wMB7.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 7) wMB7.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 7) wMB7.S0) = true ∧ wroteLen wMB7.S0 50 = true ∧
    Std0 (mB 7) = true ∧ Std0 (mK 7) = true ∧ LabsOk (mB 7) = true := by decide +kernel

sym_walk wMK7 := run code jt cutsBK (mK 7).i (mK 7).S

theorem mK7_ok : wMK7.S0.reg .rsp = some (.ptr 0 0) ∧ wMK7.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK7.S0.reg .rsi = some (.var 32) ∧ wMK7.S0.reg .rdx = some (.var 39) ∧
    wMK7.S0.reg .rcx = some (.lit 3) := by decide +kernel

theorem mK7_call : callOk2 [] [] [] (mK 7) (mP 7) 50 wMK7.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK7_cov : ((mK 7).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 7) (mP 7) 50) = true := by decide +kernel

theorem mK7_cut : Std0 (mK 7) = true ∧ DirtyG (mK 7) = true ∧ LimG (mK 7) [(0, 0, 2064)] = true ∧
    BornG (mK 7) = true ∧ LabsOk (mK 7) = true ∧ Std0 (mP 7) = true := by decide +kernel

sym_walk wMP7 := run code jt cutsBK (mP 7).i (mP 7).S

theorem mP7_ok : wMP7.S0.reg .rsp = some (.ptr 0 0) ∧ wMP7.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP7.S0.reg .rsi = some (.ptr 0 280) ∧ wMP7.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP7.S0.reg .rdx = some (.lit 113) ∧ hasWord (mP 7) wMP7.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 7) wMP7.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 7) wMP7.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP7_call : callOk2 [] [] [] (mP 7) (mD 7) 50 wMP7.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP7_cov : ((mP 7).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 7) (mD 7) 50) = true := by decide +kernel

theorem mP7_cut : Std0 (mP 7) = true ∧ DirtyG (mP 7) = true ∧ LimG (mP 7) [(0, 0, 2064)] = true ∧
    BornG (mP 7) = true ∧ LabsOk (mP 7) = true ∧ Std0 (mD 7) = true := by decide +kernel

sym_walk wMD7 := run code jt cutsBK (mD 7).i (mD 7).S

theorem mD7_ok : wMD7.S0.reg .rsp = some (.ptr 0 0) ∧ wMD7.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD7.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD7_call : callOk2 [] [] [] (mD 7) (mX 7) 50 wMD7.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD7_cov : ((mD 7).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 7) (mX 7) 50) = true := by
  decide +kernel

theorem mD7_cut : Std0 (mD 7) = true ∧ BornG (mD 7) = true ∧ LabsOk (mD 7) = true ∧ Std0 (mX 7) = true := by
  decide +kernel

sym_walk wMX7 := run code jt cutsBK (mX 7).i (mX 7).S

theorem mX7_edge : edgeOk2 [] (mX 7) (mH 8) 50 wMX7.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX7_chk : writesWithin wMX7.S0 [(0, 0, 2064)] = true ∧
    ((mX 7).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 7) (mH 8) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX7.S0 0 q.1 q.2) = true) ∧ Std0 (mX 7) = true ∧
    Std0 (mH 8) = true ∧ LabsOk (mX 7) = true := by decide +kernel

theorem flMsg7_succ : (flMsg 7).memory
    (prod 1 9 3) 113 #v[keccakLimbRs 7 79 81 15 (some 14) (some 13) false, keccakLimbRs 7 79 81 15 (some 15)
        (some 14) true, constant 0] = flMsg 8 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 7**, from the loop's head `mH 7` to `mH 8`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 8`. -/
theorem msg7_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 7) (GFacts rt σ0 m0 12 (rBM 7) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 8) (GFacts rt σ0 m0 12 (rBM 8) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH7_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH7_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 7) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH7 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH7_call mH7_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL17_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL17_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 7)
      (fs := [(24, keccakLimbRs 7 79 81 15 (some 14) (some 13) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML17 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL17_call mL17_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL27_chk
  refine Eventually.bind (f_malL (r0 := rBM 7)
      (fs := [(24, keccakLimbRs 7 79 81 15 (some 14) (some 13) false),
          (280, keccakLimbRs 7 79 81 15 (some 15) (some 14) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML27 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL27_call mL27_cov mL27_ok.1 mL27_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM7 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM7_edge
    mM7_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB7_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 7)
      (fs := [(24, keccakLimbRs 7 79 81 15 (some 14) (some 13) false),
          (280, keccakLimbRs 7 79 81 15 (some 15) (some 14) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB7 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB7_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK7_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK7_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 9) (e := 3) (r0 := rBM 7)
      (fs := memVals 88 #v[keccakLimbRs 7 79 81 15 (some 14) (some 13) false, keccakLimbRs 7 79 81 15 (some 15)
          (some 14) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK7 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK7_call mK7_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 8) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP7_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP7_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 7))
      (vs := #v[keccakLimbRs 7 79 81 15 (some 14) (some 13) false, keccakLimbRs 7 79 81 15 (some 15) (some 14) true,
          constant 0]) (fA := prod 1 9 3) (ov := 88) (oa := 280) (cnt := 113)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP7 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP7_call mP7_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD7_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD7_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 7 with
        fl := some
          ((flMsg 7).memory (prod 1 9 3) 113 #v[keccakLimbRs 7 79 81 15 (some 14) (some 13) false,
              keccakLimbRs 7 79 81 15 (some 15) (some 14) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 7 79 81 15 (some 14) (some 13) false, keccakLimbRs 7 79 81 15
                      (some 15) (some 14) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD7 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD7_call mD7_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg7_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX7_chk
  exact (f_edgeL (r0 := rBM 8) (fs := []) (Q := fun _ => True) hp hpre hS wMX7 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX7_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
