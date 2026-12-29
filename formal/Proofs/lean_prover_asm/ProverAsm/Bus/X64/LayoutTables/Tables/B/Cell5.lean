module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 5

The walks of cell 5's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 5` to `mH 6`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH5 := run code jt cutsBK (mH 5).i (mH 5).S

theorem mH5_ok : wMH5.S0.reg .rsp = some (.ptr 0 0) ∧ wMH5.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH5.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH5.S0 .rdx .rcx (some 10) = true ∧
    laneOk wMH5.S0 .r8 .r9 (some 9) = true ∧ (limbW 5).all (hasWord (mH 5) wMH5.S0) = true ∧
    findWrite 0 8 wMH5.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH5_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 5) (mL1 5) 50 wMH5.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH5_cov : ((mH 5).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 5) (mL1 5) 50) = true := by decide +kernel

theorem mH5_cut : Std0 (mH 5) = true ∧ DirtyG (mH 5) = true ∧ LimG (mH 5) [(0, 0, 2064)] = true ∧
    BornG (mH 5) = true ∧ LabsOk (mH 5) = true ∧ Std0 (mL1 5) = true := by decide +kernel

sym_walk wML15 := run code jt cutsBK (mL1 5).i (mL1 5).S

theorem mL15_ok : wML15.S0.reg .rsp = some (.ptr 0 0) ∧ wML15.S0.reg .rdi = some (.ptr 0 280) ∧
    wML15.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML15.S0 .rdx .rcx (some 11) = true ∧
    laneOk wML15.S0 .r8 .r9 (some 10) = true ∧ (limbW 5).all (hasWord (mL1 5) wML15.S0) = true ∧
    findWrite 0 8 wML15.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL15_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 5) (mL2 5) 50 wML15.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL15_cov : ((mL1 5).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 5) (mL2 5) 50) = true := by decide +kernel

theorem mL15_cut : Std0 (mL1 5) = true ∧ DirtyG (mL1 5) = true ∧ LimG (mL1 5) [(0, 0, 2064)] = true ∧
    BornG (mL1 5) = true ∧ LabsOk (mL1 5) = true ∧ Std0 (mL2 5) = true := by decide +kernel

sym_walk wML25 := run code jt cutsBK (mL2 5).i (mL2 5).S

theorem mL25_ok : wML25.S0.reg .rsp = some (.ptr 0 0) ∧ wML25.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL25_call : callOk2 [] [(.rax, 132)] [] (mL2 5) (mM 5) (mL2 5).rs.length wML25.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL25_cov : ((mL2 5).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 5) (mM 5) (mL2 5).rs.length) = true := by decide +kernel

theorem mL25_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 5 with fs := [] } : GRecs).recs.all fun q => untouched wML25.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 5) wML25.S0 o o) = true) := by decide +kernel

sym_walk wMM5 := run code jt cutsBK (mM 5).i (mM 5).S

theorem mM5_edge : edgeOk2 [] (mM 5) (mB 5) (mM 5).rs.length wMM5.S1 [] = true := by decide +kernel

theorem mM5_within : writesWithin wMM5.S1 [] = true := by decide +kernel

sym_walk wMB5 := run code jt cutsBK (mB 5).i (mB 5).S

/-- The ranges the walk from `mB 5` writes: the frame, the constant's leaf. -/
theorem mB5_edge : edgeOk2 [] (mB 5) (mK 5) 50 wMB5.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB5_chk : writesWithin wMB5.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 5).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 5) (mK 5) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 5 with fs := [] } : GRecs).recs.all fun q => untouched wMB5.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 5) wMB5.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 5) wMB5.S0) = true ∧ wroteLen wMB5.S0 50 = true ∧
    Std0 (mB 5) = true ∧ Std0 (mK 5) = true ∧ LabsOk (mB 5) = true := by decide +kernel

sym_walk wMK5 := run code jt cutsBK (mK 5).i (mK 5).S

theorem mK5_ok : wMK5.S0.reg .rsp = some (.ptr 0 0) ∧ wMK5.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK5.S0.reg .rsi = some (.var 32) ∧ wMK5.S0.reg .rdx = some (.var 39) ∧
    wMK5.S0.reg .rcx = some (.lit 1) := by decide +kernel

theorem mK5_call : callOk2 [] [] [] (mK 5) (mP 5) 50 wMK5.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK5_cov : ((mK 5).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 5) (mP 5) 50) = true := by decide +kernel

theorem mK5_cut : Std0 (mK 5) = true ∧ DirtyG (mK 5) = true ∧ LimG (mK 5) [(0, 0, 2064)] = true ∧
    BornG (mK 5) = true ∧ LabsOk (mK 5) = true ∧ Std0 (mP 5) = true := by decide +kernel

sym_walk wMP5 := run code jt cutsBK (mP 5).i (mP 5).S

theorem mP5_ok : wMP5.S0.reg .rsp = some (.ptr 0 0) ∧ wMP5.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP5.S0.reg .rsi = some (.ptr 0 280) ∧ wMP5.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP5.S0.reg .rdx = some (.lit 111) ∧ hasWord (mP 5) wMP5.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 5) wMP5.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 5) wMP5.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP5_call : callOk2 [] [] [] (mP 5) (mD 5) 50 wMP5.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP5_cov : ((mP 5).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 5) (mD 5) 50) = true := by decide +kernel

theorem mP5_cut : Std0 (mP 5) = true ∧ DirtyG (mP 5) = true ∧ LimG (mP 5) [(0, 0, 2064)] = true ∧
    BornG (mP 5) = true ∧ LabsOk (mP 5) = true ∧ Std0 (mD 5) = true := by decide +kernel

sym_walk wMD5 := run code jt cutsBK (mD 5).i (mD 5).S

theorem mD5_ok : wMD5.S0.reg .rsp = some (.ptr 0 0) ∧ wMD5.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD5.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD5_call : callOk2 [] [] [] (mD 5) (mX 5) 50 wMD5.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD5_cov : ((mD 5).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 5) (mX 5) 50) = true := by
  decide +kernel

theorem mD5_cut : Std0 (mD 5) = true ∧ BornG (mD 5) = true ∧ LabsOk (mD 5) = true ∧ Std0 (mX 5) = true := by
  decide +kernel

sym_walk wMX5 := run code jt cutsBK (mX 5).i (mX 5).S

theorem mX5_edge : edgeOk2 [] (mX 5) (mH 6) 50 wMX5.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX5_chk : writesWithin wMX5.S0 [(0, 0, 2064)] = true ∧
    ((mX 5).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 5) (mH 6) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX5.S0 0 q.1 q.2) = true) ∧ Std0 (mX 5) = true ∧
    Std0 (mH 6) = true ∧ LabsOk (mX 5) = true := by decide +kernel

theorem flMsg5_succ : (flMsg 5).memory
    (prod 1 9 1) 111 #v[keccakLimbRs 5 79 81 15 (some 10) (some 9) false, keccakLimbRs 5 79 81 15 (some 11)
        (some 10) true, constant 0] = flMsg 6 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 5**, from the loop's head `mH 5` to `mH 6`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 6`. -/
theorem msg5_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 5) (GFacts rt σ0 m0 12 (rBM 5) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 6) (GFacts rt σ0 m0 12 (rBM 6) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH5_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH5_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 5) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH5 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH5_call mH5_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL15_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL15_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 5)
      (fs := [(24, keccakLimbRs 5 79 81 15 (some 10) (some 9) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML15 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL15_call mL15_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL25_chk
  refine Eventually.bind (f_malL (r0 := rBM 5)
      (fs := [(24, keccakLimbRs 5 79 81 15 (some 10) (some 9) false),
          (280, keccakLimbRs 5 79 81 15 (some 11) (some 10) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML25 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL25_call mL25_cov mL25_ok.1 mL25_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM5 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM5_edge
    mM5_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB5_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 5)
      (fs := [(24, keccakLimbRs 5 79 81 15 (some 10) (some 9) false),
          (280, keccakLimbRs 5 79 81 15 (some 11) (some 10) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB5 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB5_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK5_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK5_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 9) (e := 1) (r0 := rBM 5)
      (fs := memVals 88 #v[keccakLimbRs 5 79 81 15 (some 10) (some 9) false, keccakLimbRs 5 79 81 15 (some 11)
          (some 10) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK5 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK5_call mK5_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 8) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP5_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP5_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 5))
      (vs := #v[keccakLimbRs 5 79 81 15 (some 10) (some 9) false, keccakLimbRs 5 79 81 15 (some 11) (some 10) true,
          constant 0]) (fA := prod 1 9 1) (ov := 88) (oa := 280) (cnt := 111)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP5 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP5_call mP5_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD5_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD5_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 5 with
        fl := some
          ((flMsg 5).memory (prod 1 9 1) 111 #v[keccakLimbRs 5 79 81 15 (some 10) (some 9) false,
              keccakLimbRs 5 79 81 15 (some 11) (some 10) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 5 79 81 15 (some 10) (some 9) false, keccakLimbRs 5 79 81 15
                      (some 11) (some 10) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD5 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD5_call mD5_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg5_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX5_chk
  exact (f_edgeL (r0 := rBM 6) (fs := []) (Q := fun _ => True) hp hpre hS wMX5 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX5_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
