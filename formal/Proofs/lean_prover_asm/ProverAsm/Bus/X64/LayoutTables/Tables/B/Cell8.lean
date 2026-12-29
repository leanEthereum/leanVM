module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 8

The walks of cell 8's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 8` to `mH 9`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH8 := run code jt cutsBK (mH 8).i (mH 8).S

theorem mH8_ok : wMH8.S0.reg .rsp = some (.ptr 0 0) ∧ wMH8.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH8.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH8.S0 .rdx .rcx (some 16) = true ∧
    laneOk wMH8.S0 .r8 .r9 (some 15) = true ∧ (limbW 8).all (hasWord (mH 8) wMH8.S0) = true ∧
    findWrite 0 8 wMH8.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH8_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 8) (mL1 8) 50 wMH8.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH8_cov : ((mH 8).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 8) (mL1 8) 50) = true := by decide +kernel

theorem mH8_cut : Std0 (mH 8) = true ∧ DirtyG (mH 8) = true ∧ LimG (mH 8) [(0, 0, 2064)] = true ∧
    BornG (mH 8) = true ∧ LabsOk (mH 8) = true ∧ Std0 (mL1 8) = true := by decide +kernel

sym_walk wML18 := run code jt cutsBK (mL1 8).i (mL1 8).S

theorem mL18_ok : wML18.S0.reg .rsp = some (.ptr 0 0) ∧ wML18.S0.reg .rdi = some (.ptr 0 280) ∧
    wML18.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML18.S0 .rdx .rcx none = true ∧
    laneOk wML18.S0 .r8 .r9 (some 16) = true ∧ (limbW 8).all (hasWord (mL1 8) wML18.S0) = true ∧
    findWrite 0 8 wML18.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL18_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 8) (mL2 8) 50 wML18.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL18_cov : ((mL1 8).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 8) (mL2 8) 50) = true := by decide +kernel

theorem mL18_cut : Std0 (mL1 8) = true ∧ DirtyG (mL1 8) = true ∧ LimG (mL1 8) [(0, 0, 2064)] = true ∧
    BornG (mL1 8) = true ∧ LabsOk (mL1 8) = true ∧ Std0 (mL2 8) = true := by decide +kernel

sym_walk wML28 := run code jt cutsBK (mL2 8).i (mL2 8).S

theorem mL28_ok : wML28.S0.reg .rsp = some (.ptr 0 0) ∧ wML28.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL28_call : callOk2 [] [(.rax, 132)] [] (mL2 8) (mM 8) (mL2 8).rs.length wML28.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL28_cov : ((mL2 8).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 8) (mM 8) (mL2 8).rs.length) = true := by decide +kernel

theorem mL28_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 8 with fs := [] } : GRecs).recs.all fun q => untouched wML28.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 8) wML28.S0 o o) = true) := by decide +kernel

sym_walk wMM8 := run code jt cutsBK (mM 8).i (mM 8).S

theorem mM8_edge : edgeOk2 [] (mM 8) (mB 8) (mM 8).rs.length wMM8.S1 [] = true := by decide +kernel

theorem mM8_within : writesWithin wMM8.S1 [] = true := by decide +kernel

sym_walk wMB8 := run code jt cutsBK (mB 8).i (mB 8).S

/-- The ranges the walk from `mB 8` writes: the frame, the constant's leaf. -/
theorem mB8_edge : edgeOk2 [] (mB 8) (mK 8) 50 wMB8.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB8_chk : writesWithin wMB8.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 8).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 8) (mK 8) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 8 with fs := [] } : GRecs).recs.all fun q => untouched wMB8.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 8) wMB8.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 8) wMB8.S0) = true ∧ wroteLen wMB8.S0 50 = true ∧
    Std0 (mB 8) = true ∧ Std0 (mK 8) = true ∧ LabsOk (mB 8) = true := by decide +kernel

sym_walk wMK8 := run code jt cutsBK (mK 8).i (mK 8).S

theorem mK8_ok : wMK8.S0.reg .rsp = some (.ptr 0 0) ∧ wMK8.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK8.S0.reg .rsi = some (.var 32) ∧ wMK8.S0.reg .rdx = some (.var 40) ∧
    wMK8.S0.reg .rcx = some (.lit 0) := by decide +kernel

theorem mK8_call : callOk2 [] [] [] (mK 8) (mP 8) 50 wMK8.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK8_cov : ((mK 8).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 8) (mP 8) 50) = true := by decide +kernel

theorem mK8_cut : Std0 (mK 8) = true ∧ DirtyG (mK 8) = true ∧ LimG (mK 8) [(0, 0, 2064)] = true ∧
    BornG (mK 8) = true ∧ LabsOk (mK 8) = true ∧ Std0 (mP 8) = true := by decide +kernel

sym_walk wMP8 := run code jt cutsBK (mP 8).i (mP 8).S

theorem mP8_ok : wMP8.S0.reg .rsp = some (.ptr 0 0) ∧ wMP8.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP8.S0.reg .rsi = some (.ptr 0 280) ∧ wMP8.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP8.S0.reg .rdx = some (.lit 114) ∧ hasWord (mP 8) wMP8.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 8) wMP8.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 8) wMP8.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP8_call : callOk2 [] [] [] (mP 8) (mD 8) 50 wMP8.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP8_cov : ((mP 8).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 8) (mD 8) 50) = true := by decide +kernel

theorem mP8_cut : Std0 (mP 8) = true ∧ DirtyG (mP 8) = true ∧ LimG (mP 8) [(0, 0, 2064)] = true ∧
    BornG (mP 8) = true ∧ LabsOk (mP 8) = true ∧ Std0 (mD 8) = true := by decide +kernel

sym_walk wMD8 := run code jt cutsBK (mD 8).i (mD 8).S

theorem mD8_ok : wMD8.S0.reg .rsp = some (.ptr 0 0) ∧ wMD8.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD8.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD8_call : callOk2 [] [] [] (mD 8) (mX 8) 50 wMD8.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD8_cov : ((mD 8).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 8) (mX 8) 50) = true := by
  decide +kernel

theorem mD8_cut : Std0 (mD 8) = true ∧ BornG (mD 8) = true ∧ LabsOk (mD 8) = true ∧ Std0 (mX 8) = true := by
  decide +kernel

sym_walk wMX8 := run code jt cutsBK (mX 8).i (mX 8).S

theorem mX8_edge : edgeOk2 [] (mX 8) (mH 9) 50 wMX8.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX8_chk : writesWithin wMX8.S0 [(0, 0, 2064)] = true ∧
    ((mX 8).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 8) (mH 9) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX8.S0 0 q.1 q.2) = true) ∧ Std0 (mX 8) = true ∧
    Std0 (mH 9) = true ∧ LabsOk (mX 8) = true := by decide +kernel

theorem flMsg8_succ : (flMsg 8).memory
    (prod 1 10 0) 114 #v[keccakLimbRs 8 79 81 15 (some 16) (some 15) false, keccakLimbRs 8 79 81 15 none (some 16) true,
        constant 0] = flMsg 9 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 8**, from the loop's head `mH 8` to `mH 9`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 9`. -/
theorem msg8_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 8) (GFacts rt σ0 m0 12 (rBM 8) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 9) (GFacts rt σ0 m0 12 (rBM 9) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH8_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH8_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 8) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH8 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH8_call mH8_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL18_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL18_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 8)
      (fs := [(24, keccakLimbRs 8 79 81 15 (some 16) (some 15) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML18 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL18_call mL18_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL28_chk
  refine Eventually.bind (f_malL (r0 := rBM 8)
      (fs := [(24, keccakLimbRs 8 79 81 15 (some 16) (some 15) false),
          (280, keccakLimbRs 8 79 81 15 none (some 16) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML28 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL28_call mL28_cov mL28_ok.1 mL28_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM8 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM8_edge
    mM8_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB8_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 8)
      (fs := [(24, keccakLimbRs 8 79 81 15 (some 16) (some 15) false),
          (280, keccakLimbRs 8 79 81 15 none (some 16) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB8 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB8_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK8_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK8_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 10) (e := 0) (r0 := rBM 8)
      (fs := memVals 88 #v[keccakLimbRs 8 79 81 15 (some 16) (some 15) false, keccakLimbRs 8 79 81 15 none
          (some 16) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK8 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK8_call mK8_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 9) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP8_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP8_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 8))
      (vs := #v[keccakLimbRs 8 79 81 15 (some 16) (some 15) false, keccakLimbRs 8 79 81 15 none (some 16) true,
          constant 0]) (fA := prod 1 10 0) (ov := 88) (oa := 280) (cnt := 114)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP8 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP8_call mP8_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD8_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD8_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 8 with
        fl := some
          ((flMsg 8).memory (prod 1 10 0) 114 #v[keccakLimbRs 8 79 81 15 (some 16) (some 15) false,
              keccakLimbRs 8 79 81 15 none (some 16) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 8 79 81 15 (some 16) (some 15) false, keccakLimbRs 8 79 81 15 none
                      (some 16) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD8 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD8_call mD8_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg8_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX8_chk
  exact (f_edgeL (r0 := rBM 9) (fs := []) (Q := fun _ => True) hp hpre hS wMX8 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX8_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
