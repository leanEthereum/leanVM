module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 3

The walks of cell 3's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 3` to `mH 4`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH3 := run code jt cutsBK (mH 3).i (mH 3).S

theorem mH3_ok : wMH3.S0.reg .rsp = some (.ptr 0 0) ∧ wMH3.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH3.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH3.S0 .rdx .rcx (some 6) = true ∧
    laneOk wMH3.S0 .r8 .r9 (some 5) = true ∧ (limbW 3).all (hasWord (mH 3) wMH3.S0) = true ∧
    findWrite 0 8 wMH3.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH3_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 3) (mL1 3) 50 wMH3.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH3_cov : ((mH 3).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 3) (mL1 3) 50) = true := by decide +kernel

theorem mH3_cut : Std0 (mH 3) = true ∧ DirtyG (mH 3) = true ∧ LimG (mH 3) [(0, 0, 2064)] = true ∧
    BornG (mH 3) = true ∧ LabsOk (mH 3) = true ∧ Std0 (mL1 3) = true := by decide +kernel

sym_walk wML13 := run code jt cutsBK (mL1 3).i (mL1 3).S

theorem mL13_ok : wML13.S0.reg .rsp = some (.ptr 0 0) ∧ wML13.S0.reg .rdi = some (.ptr 0 280) ∧
    wML13.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML13.S0 .rdx .rcx (some 7) = true ∧
    laneOk wML13.S0 .r8 .r9 (some 6) = true ∧ (limbW 3).all (hasWord (mL1 3) wML13.S0) = true ∧
    findWrite 0 8 wML13.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL13_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 3) (mL2 3) 50 wML13.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL13_cov : ((mL1 3).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 3) (mL2 3) 50) = true := by decide +kernel

theorem mL13_cut : Std0 (mL1 3) = true ∧ DirtyG (mL1 3) = true ∧ LimG (mL1 3) [(0, 0, 2064)] = true ∧
    BornG (mL1 3) = true ∧ LabsOk (mL1 3) = true ∧ Std0 (mL2 3) = true := by decide +kernel

sym_walk wML23 := run code jt cutsBK (mL2 3).i (mL2 3).S

theorem mL23_ok : wML23.S0.reg .rsp = some (.ptr 0 0) ∧ wML23.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL23_call : callOk2 [] [(.rax, 132)] [] (mL2 3) (mM 3) (mL2 3).rs.length wML23.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL23_cov : ((mL2 3).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 3) (mM 3) (mL2 3).rs.length) = true := by decide +kernel

theorem mL23_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 3 with fs := [] } : GRecs).recs.all fun q => untouched wML23.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 3) wML23.S0 o o) = true) := by decide +kernel

sym_walk wMM3 := run code jt cutsBK (mM 3).i (mM 3).S

theorem mM3_edge : edgeOk2 [] (mM 3) (mB 3) (mM 3).rs.length wMM3.S1 [] = true := by decide +kernel

theorem mM3_within : writesWithin wMM3.S1 [] = true := by decide +kernel

sym_walk wMB3 := run code jt cutsBK (mB 3).i (mB 3).S

/-- The ranges the walk from `mB 3` writes: the frame, the constant's leaf. -/
theorem mB3_edge : edgeOk2 [] (mB 3) (mK 3) 50 wMB3.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB3_chk : writesWithin wMB3.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 3).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 3) (mK 3) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 3 with fs := [] } : GRecs).recs.all fun q => untouched wMB3.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 3) wMB3.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 3) wMB3.S0) = true ∧ wroteLen wMB3.S0 50 = true ∧
    Std0 (mB 3) = true ∧ Std0 (mK 3) = true ∧ LabsOk (mB 3) = true := by decide +kernel

sym_walk wMK3 := run code jt cutsBK (mK 3).i (mK 3).S

theorem mK3_ok : wMK3.S0.reg .rsp = some (.ptr 0 0) ∧ wMK3.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK3.S0.reg .rsi = some (.var 32) ∧ wMK3.S0.reg .rdx = some (.var 38) ∧
    wMK3.S0.reg .rcx = some (.lit 0) := by decide +kernel

theorem mK3_call : callOk2 [] [] [] (mK 3) (mP 3) 50 wMK3.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK3_cov : ((mK 3).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 3) (mP 3) 50) = true := by decide +kernel

theorem mK3_cut : Std0 (mK 3) = true ∧ DirtyG (mK 3) = true ∧ LimG (mK 3) [(0, 0, 2064)] = true ∧
    BornG (mK 3) = true ∧ LabsOk (mK 3) = true ∧ Std0 (mP 3) = true := by decide +kernel

sym_walk wMP3 := run code jt cutsBK (mP 3).i (mP 3).S

theorem mP3_ok : wMP3.S0.reg .rsp = some (.ptr 0 0) ∧ wMP3.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP3.S0.reg .rsi = some (.ptr 0 280) ∧ wMP3.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP3.S0.reg .rdx = some (.lit 109) ∧ hasWord (mP 3) wMP3.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 3) wMP3.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 3) wMP3.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP3_call : callOk2 [] [] [] (mP 3) (mD 3) 50 wMP3.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP3_cov : ((mP 3).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 3) (mD 3) 50) = true := by decide +kernel

theorem mP3_cut : Std0 (mP 3) = true ∧ DirtyG (mP 3) = true ∧ LimG (mP 3) [(0, 0, 2064)] = true ∧
    BornG (mP 3) = true ∧ LabsOk (mP 3) = true ∧ Std0 (mD 3) = true := by decide +kernel

sym_walk wMD3 := run code jt cutsBK (mD 3).i (mD 3).S

theorem mD3_ok : wMD3.S0.reg .rsp = some (.ptr 0 0) ∧ wMD3.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD3.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD3_call : callOk2 [] [] [] (mD 3) (mX 3) 50 wMD3.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD3_cov : ((mD 3).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 3) (mX 3) 50) = true := by
  decide +kernel

theorem mD3_cut : Std0 (mD 3) = true ∧ BornG (mD 3) = true ∧ LabsOk (mD 3) = true ∧ Std0 (mX 3) = true := by
  decide +kernel

sym_walk wMX3 := run code jt cutsBK (mX 3).i (mX 3).S

theorem mX3_edge : edgeOk2 [] (mX 3) (mH 4) 50 wMX3.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX3_chk : writesWithin wMX3.S0 [(0, 0, 2064)] = true ∧
    ((mX 3).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 3) (mH 4) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX3.S0 0 q.1 q.2) = true) ∧ Std0 (mX 3) = true ∧
    Std0 (mH 4) = true ∧ LabsOk (mX 3) = true := by decide +kernel

theorem flMsg3_succ : (flMsg 3).memory
    (prod 1 8 0) 109 #v[keccakLimbRs 3 79 81 15 (some 6) (some 5) false, keccakLimbRs 3 79 81 15 (some 7) (some 6) true,
        constant 0] = flMsg 4 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 3**, from the loop's head `mH 3` to `mH 4`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 4`. -/
theorem msg3_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 3) (GFacts rt σ0 m0 12 (rBM 3) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 4) (GFacts rt σ0 m0 12 (rBM 4) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH3_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH3_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 3) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH3 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH3_call mH3_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL13_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL13_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 3)
      (fs := [(24, keccakLimbRs 3 79 81 15 (some 6) (some 5) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML13 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL13_call mL13_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL23_chk
  refine Eventually.bind (f_malL (r0 := rBM 3)
      (fs := [(24, keccakLimbRs 3 79 81 15 (some 6) (some 5) false),
          (280, keccakLimbRs 3 79 81 15 (some 7) (some 6) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML23 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL23_call mL23_cov mL23_ok.1 mL23_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM3 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM3_edge
    mM3_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB3_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 3)
      (fs := [(24, keccakLimbRs 3 79 81 15 (some 6) (some 5) false),
          (280, keccakLimbRs 3 79 81 15 (some 7) (some 6) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB3 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB3_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK3_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK3_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 8) (e := 0) (r0 := rBM 3)
      (fs := memVals 88 #v[keccakLimbRs 3 79 81 15 (some 6) (some 5) false, keccakLimbRs 3 79 81 15 (some 7)
          (some 6) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK3 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK3_call mK3_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 7) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP3_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP3_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 3))
      (vs := #v[keccakLimbRs 3 79 81 15 (some 6) (some 5) false, keccakLimbRs 3 79 81 15 (some 7) (some 6) true,
          constant 0]) (fA := prod 1 8 0) (ov := 88) (oa := 280) (cnt := 109)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP3 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP3_call mP3_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD3_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD3_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 3 with
        fl := some
          ((flMsg 3).memory (prod 1 8 0) 109 #v[keccakLimbRs 3 79 81 15 (some 6) (some 5) false, keccakLimbRs 3 79 81 15
              (some 7) (some 6) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 3 79 81 15 (some 6) (some 5) false, keccakLimbRs 3 79 81 15 (some 7)
                      (some 6) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD3 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD3_call mD3_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg3_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX3_chk
  exact (f_edgeL (r0 := rBM 4) (fs := []) (Q := fun _ => True) hp hpre hS wMX3 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX3_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
