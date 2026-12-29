module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 6

The walks of cell 6's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 6` to `mH 7`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH6 := run code jt cutsBK (mH 6).i (mH 6).S

theorem mH6_ok : wMH6.S0.reg .rsp = some (.ptr 0 0) ∧ wMH6.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH6.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH6.S0 .rdx .rcx (some 12) = true ∧
    laneOk wMH6.S0 .r8 .r9 (some 11) = true ∧ (limbW 6).all (hasWord (mH 6) wMH6.S0) = true ∧
    findWrite 0 8 wMH6.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH6_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 6) (mL1 6) 50 wMH6.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH6_cov : ((mH 6).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 6) (mL1 6) 50) = true := by decide +kernel

theorem mH6_cut : Std0 (mH 6) = true ∧ DirtyG (mH 6) = true ∧ LimG (mH 6) [(0, 0, 2064)] = true ∧
    BornG (mH 6) = true ∧ LabsOk (mH 6) = true ∧ Std0 (mL1 6) = true := by decide +kernel

sym_walk wML16 := run code jt cutsBK (mL1 6).i (mL1 6).S

theorem mL16_ok : wML16.S0.reg .rsp = some (.ptr 0 0) ∧ wML16.S0.reg .rdi = some (.ptr 0 280) ∧
    wML16.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML16.S0 .rdx .rcx (some 13) = true ∧
    laneOk wML16.S0 .r8 .r9 (some 12) = true ∧ (limbW 6).all (hasWord (mL1 6) wML16.S0) = true ∧
    findWrite 0 8 wML16.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL16_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 6) (mL2 6) 50 wML16.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL16_cov : ((mL1 6).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 6) (mL2 6) 50) = true := by decide +kernel

theorem mL16_cut : Std0 (mL1 6) = true ∧ DirtyG (mL1 6) = true ∧ LimG (mL1 6) [(0, 0, 2064)] = true ∧
    BornG (mL1 6) = true ∧ LabsOk (mL1 6) = true ∧ Std0 (mL2 6) = true := by decide +kernel

sym_walk wML26 := run code jt cutsBK (mL2 6).i (mL2 6).S

theorem mL26_ok : wML26.S0.reg .rsp = some (.ptr 0 0) ∧ wML26.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL26_call : callOk2 [] [(.rax, 132)] [] (mL2 6) (mM 6) (mL2 6).rs.length wML26.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL26_cov : ((mL2 6).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 6) (mM 6) (mL2 6).rs.length) = true := by decide +kernel

theorem mL26_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 6 with fs := [] } : GRecs).recs.all fun q => untouched wML26.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 6) wML26.S0 o o) = true) := by decide +kernel

sym_walk wMM6 := run code jt cutsBK (mM 6).i (mM 6).S

theorem mM6_edge : edgeOk2 [] (mM 6) (mB 6) (mM 6).rs.length wMM6.S1 [] = true := by decide +kernel

theorem mM6_within : writesWithin wMM6.S1 [] = true := by decide +kernel

sym_walk wMB6 := run code jt cutsBK (mB 6).i (mB 6).S

/-- The ranges the walk from `mB 6` writes: the frame, the constant's leaf. -/
theorem mB6_edge : edgeOk2 [] (mB 6) (mK 6) 50 wMB6.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB6_chk : writesWithin wMB6.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 6).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 6) (mK 6) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 6 with fs := [] } : GRecs).recs.all fun q => untouched wMB6.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 6) wMB6.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 6) wMB6.S0) = true ∧ wroteLen wMB6.S0 50 = true ∧
    Std0 (mB 6) = true ∧ Std0 (mK 6) = true ∧ LabsOk (mB 6) = true := by decide +kernel

sym_walk wMK6 := run code jt cutsBK (mK 6).i (mK 6).S

theorem mK6_ok : wMK6.S0.reg .rsp = some (.ptr 0 0) ∧ wMK6.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK6.S0.reg .rsi = some (.var 32) ∧ wMK6.S0.reg .rdx = some (.var 39) ∧
    wMK6.S0.reg .rcx = some (.lit 2) := by decide +kernel

theorem mK6_call : callOk2 [] [] [] (mK 6) (mP 6) 50 wMK6.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK6_cov : ((mK 6).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 6) (mP 6) 50) = true := by decide +kernel

theorem mK6_cut : Std0 (mK 6) = true ∧ DirtyG (mK 6) = true ∧ LimG (mK 6) [(0, 0, 2064)] = true ∧
    BornG (mK 6) = true ∧ LabsOk (mK 6) = true ∧ Std0 (mP 6) = true := by decide +kernel

sym_walk wMP6 := run code jt cutsBK (mP 6).i (mP 6).S

theorem mP6_ok : wMP6.S0.reg .rsp = some (.ptr 0 0) ∧ wMP6.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP6.S0.reg .rsi = some (.ptr 0 280) ∧ wMP6.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP6.S0.reg .rdx = some (.lit 112) ∧ hasWord (mP 6) wMP6.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 6) wMP6.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 6) wMP6.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP6_call : callOk2 [] [] [] (mP 6) (mD 6) 50 wMP6.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP6_cov : ((mP 6).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 6) (mD 6) 50) = true := by decide +kernel

theorem mP6_cut : Std0 (mP 6) = true ∧ DirtyG (mP 6) = true ∧ LimG (mP 6) [(0, 0, 2064)] = true ∧
    BornG (mP 6) = true ∧ LabsOk (mP 6) = true ∧ Std0 (mD 6) = true := by decide +kernel

sym_walk wMD6 := run code jt cutsBK (mD 6).i (mD 6).S

theorem mD6_ok : wMD6.S0.reg .rsp = some (.ptr 0 0) ∧ wMD6.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD6.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD6_call : callOk2 [] [] [] (mD 6) (mX 6) 50 wMD6.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD6_cov : ((mD 6).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 6) (mX 6) 50) = true := by
  decide +kernel

theorem mD6_cut : Std0 (mD 6) = true ∧ BornG (mD 6) = true ∧ LabsOk (mD 6) = true ∧ Std0 (mX 6) = true := by
  decide +kernel

sym_walk wMX6 := run code jt cutsBK (mX 6).i (mX 6).S

theorem mX6_edge : edgeOk2 [] (mX 6) (mH 7) 50 wMX6.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX6_chk : writesWithin wMX6.S0 [(0, 0, 2064)] = true ∧
    ((mX 6).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 6) (mH 7) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX6.S0 0 q.1 q.2) = true) ∧ Std0 (mX 6) = true ∧
    Std0 (mH 7) = true ∧ LabsOk (mX 6) = true := by decide +kernel

theorem flMsg6_succ : (flMsg 6).memory
    (prod 1 9 2) 112 #v[keccakLimbRs 6 79 81 15 (some 12) (some 11) false, keccakLimbRs 6 79 81 15 (some 13)
        (some 12) true, constant 0] = flMsg 7 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 6**, from the loop's head `mH 6` to `mH 7`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 7`. -/
theorem msg6_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 6) (GFacts rt σ0 m0 12 (rBM 6) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 7) (GFacts rt σ0 m0 12 (rBM 7) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH6_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH6_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 6) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH6 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH6_call mH6_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL16_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL16_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 6)
      (fs := [(24, keccakLimbRs 6 79 81 15 (some 12) (some 11) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML16 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL16_call mL16_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL26_chk
  refine Eventually.bind (f_malL (r0 := rBM 6)
      (fs := [(24, keccakLimbRs 6 79 81 15 (some 12) (some 11) false),
          (280, keccakLimbRs 6 79 81 15 (some 13) (some 12) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML26 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL26_call mL26_cov mL26_ok.1 mL26_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM6 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM6_edge
    mM6_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB6_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 6)
      (fs := [(24, keccakLimbRs 6 79 81 15 (some 12) (some 11) false),
          (280, keccakLimbRs 6 79 81 15 (some 13) (some 12) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB6 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB6_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK6_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK6_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 9) (e := 2) (r0 := rBM 6)
      (fs := memVals 88 #v[keccakLimbRs 6 79 81 15 (some 12) (some 11) false, keccakLimbRs 6 79 81 15 (some 13)
          (some 12) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK6 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK6_call mK6_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 8) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP6_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP6_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 6))
      (vs := #v[keccakLimbRs 6 79 81 15 (some 12) (some 11) false, keccakLimbRs 6 79 81 15 (some 13) (some 12) true,
          constant 0]) (fA := prod 1 9 2) (ov := 88) (oa := 280) (cnt := 112)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP6 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP6_call mP6_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD6_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD6_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 6 with
        fl := some
          ((flMsg 6).memory (prod 1 9 2) 112 #v[keccakLimbRs 6 79 81 15 (some 12) (some 11) false,
              keccakLimbRs 6 79 81 15 (some 13) (some 12) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 6 79 81 15 (some 12) (some 11) false, keccakLimbRs 6 79 81 15
                      (some 13) (some 12) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD6 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD6_call mD6_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg6_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX6_chk
  exact (f_edgeL (r0 := rBM 7) (fs := []) (Q := fun _ => True) hp hpre hS wMX6 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX6_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
