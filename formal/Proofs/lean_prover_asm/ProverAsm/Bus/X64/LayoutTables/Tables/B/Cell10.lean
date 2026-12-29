module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 10

The walks of cell 10's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 10` to `mH 11`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH10 := run code jt cutsBK (mH 10).i (mH 10).S

theorem mH10_ok : wMH10.S0.reg .rsp = some (.ptr 0 0) ∧ wMH10.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH10.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH10.S0 .rdx .rcx (some 19) = true ∧
    laneOk wMH10.S0 .r8 .r9 (some 19) = true ∧ (limbW 10).all (hasWord (mH 10) wMH10.S0) = true ∧
    findWrite 0 8 wMH10.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH10_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 10) (mL1 10) 50 wMH10.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH10_cov : ((mH 10).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 10) (mL1 10) 50) = true := by decide +kernel

theorem mH10_cut : Std0 (mH 10) = true ∧ DirtyG (mH 10) = true ∧ LimG (mH 10) [(0, 0, 2064)] = true ∧
    BornG (mH 10) = true ∧ LabsOk (mH 10) = true ∧ Std0 (mL1 10) = true := by decide +kernel

sym_walk wML110 := run code jt cutsBK (mL1 10).i (mL1 10).S

theorem mL110_ok : wML110.S0.reg .rsp = some (.ptr 0 0) ∧ wML110.S0.reg .rdi = some (.ptr 0 280) ∧
    wML110.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML110.S0 .rdx .rcx (some 20) = true ∧
    laneOk wML110.S0 .r8 .r9 (some 20) = true ∧ (limbW 10).all (hasWord (mL1 10) wML110.S0) = true ∧
    findWrite 0 8 wML110.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL110_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 10) (mL2 10) 50 wML110.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL110_cov : ((mL1 10).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 10) (mL2 10) 50) = true := by decide +kernel

theorem mL110_cut : Std0 (mL1 10) = true ∧ DirtyG (mL1 10) = true ∧ LimG (mL1 10) [(0, 0, 2064)] = true ∧
    BornG (mL1 10) = true ∧ LabsOk (mL1 10) = true ∧ Std0 (mL2 10) = true := by decide +kernel

sym_walk wML210 := run code jt cutsBK (mL2 10).i (mL2 10).S

theorem mL210_ok : wML210.S0.reg .rsp = some (.ptr 0 0) ∧ wML210.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL210_call : callOk2 [] [(.rax, 132)] [] (mL2 10) (mM 10) (mL2 10).rs.length wML210.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL210_cov : ((mL2 10).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 10) (mM 10) (mL2 10).rs.length) = true := by decide +kernel

theorem mL210_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 10 with fs := [] } : GRecs).recs.all fun q => untouched wML210.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 10) wML210.S0 o o) = true) := by decide +kernel

sym_walk wMM10 := run code jt cutsBK (mM 10).i (mM 10).S

theorem mM10_edge : edgeOk2 [] (mM 10) (mB 10) (mM 10).rs.length wMM10.S1 [] = true := by decide +kernel

theorem mM10_within : writesWithin wMM10.S1 [] = true := by decide +kernel

sym_walk wMB10 := run code jt cutsBK (mB 10).i (mB 10).S

/-- The ranges the walk from `mB 10` writes: the frame, the constant's leaf. -/
theorem mB10_edge : edgeOk2 [] (mB 10) (mK 10) 50 wMB10.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB10_chk : writesWithin wMB10.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 10).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 10) (mK 10) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 10 with fs := [] } : GRecs).recs.all fun q => untouched wMB10.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 10) wMB10.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 10) wMB10.S0) = true ∧ wroteLen wMB10.S0 50 = true ∧
    Std0 (mB 10) = true ∧ Std0 (mK 10) = true ∧ LabsOk (mB 10) = true := by decide +kernel

sym_walk wMK10 := run code jt cutsBK (mK 10).i (mK 10).S

theorem mK10_ok : wMK10.S0.reg .rsp = some (.ptr 0 0) ∧ wMK10.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK10.S0.reg .rsi = some (.var 32) ∧ wMK10.S0.reg .rdx = some (.var 41) ∧
    wMK10.S0.reg .rcx = some (.lit 1) := by decide +kernel

theorem mK10_call : callOk2 [] [] [] (mK 10) (mP 10) 50 wMK10.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK10_cov : ((mK 10).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 10) (mP 10) 50) = true := by decide +kernel

theorem mK10_cut : Std0 (mK 10) = true ∧ DirtyG (mK 10) = true ∧ LimG (mK 10) [(0, 0, 2064)] = true ∧
    BornG (mK 10) = true ∧ LabsOk (mK 10) = true ∧ Std0 (mP 10) = true := by decide +kernel

sym_walk wMP10 := run code jt cutsBK (mP 10).i (mP 10).S

theorem mP10_ok : wMP10.S0.reg .rsp = some (.ptr 0 0) ∧ wMP10.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP10.S0.reg .rsi = some (.ptr 0 280) ∧ wMP10.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP10.S0.reg .rdx = some (.lit 116) ∧ hasWord (mP 10) wMP10.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 10) wMP10.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 10) wMP10.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP10_call : callOk2 [] [] [] (mP 10) (mD 10) 50 wMP10.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP10_cov : ((mP 10).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 10) (mD 10) 50) = true := by decide +kernel

theorem mP10_cut : Std0 (mP 10) = true ∧ DirtyG (mP 10) = true ∧ LimG (mP 10) [(0, 0, 2064)] = true ∧
    BornG (mP 10) = true ∧ LabsOk (mP 10) = true ∧ Std0 (mD 10) = true := by decide +kernel

sym_walk wMD10 := run code jt cutsBK (mD 10).i (mD 10).S

theorem mD10_ok : wMD10.S0.reg .rsp = some (.ptr 0 0) ∧ wMD10.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD10.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD10_call : callOk2 [] [] [] (mD 10) (mX 10) 50 wMD10.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD10_cov : ((mD 10).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 10) (mX 10) 50) = true :=
    by
  decide +kernel

theorem mD10_cut : Std0 (mD 10) = true ∧ BornG (mD 10) = true ∧ LabsOk (mD 10) = true ∧ Std0 (mX 10) = true := by
  decide +kernel

sym_walk wMX10 := run code jt cutsBK (mX 10).i (mX 10).S

theorem mX10_edge : edgeOk2 [] (mX 10) (mH 11) 50 wMX10.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX10_chk : writesWithin wMX10.S0 [(0, 0, 2064)] = true ∧
    ((mX 10).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 10) (mH 11) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX10.S0 0 q.1 q.2) = true) ∧ Std0 (mX 10) = true ∧
    Std0 (mH 11) = true ∧ LabsOk (mX 10) = true := by decide +kernel

theorem flMsg10_succ : (flMsg 10).memory
    (prod 1 11 1) 116 #v[keccakLimbRs 10 79 81 15 (some 19) (some 19) false, keccakLimbRs 10 79 81 15 (some 20)
        (some 20) true, constant 0] = flMsg 11 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 10**, from the loop's head `mH 10` to `mH 11`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 11`. -/
theorem msg10_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 10) (GFacts rt σ0 m0 12 (rBM 10) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 11) (GFacts rt σ0 m0 12 (rBM 11) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH10_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH10_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 10) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH10 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH10_call mH10_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL110_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL110_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 10)
      (fs := [(24, keccakLimbRs 10 79 81 15 (some 19) (some 19) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML110 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL110_call mL110_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL210_chk
  refine Eventually.bind (f_malL (r0 := rBM 10)
      (fs := [(24, keccakLimbRs 10 79 81 15 (some 19) (some 19) false),
          (280, keccakLimbRs 10 79 81 15 (some 20) (some 20) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML210 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL210_call mL210_cov mL210_ok.1 mL210_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM10 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM10_edge
    mM10_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB10_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 10)
      (fs := [(24, keccakLimbRs 10 79 81 15 (some 19) (some 19) false),
          (280, keccakLimbRs 10 79 81 15 (some 20) (some 20) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB10 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB10_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK10_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK10_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 11) (e := 1) (r0 := rBM 10)
      (fs := memVals 88 #v[keccakLimbRs 10 79 81 15 (some 19) (some 19) false, keccakLimbRs 10 79 81 15 (some 20)
          (some 20) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK10 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK10_call mK10_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 10) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP10_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP10_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 10))
      (vs := #v[keccakLimbRs 10 79 81 15 (some 19) (some 19) false, keccakLimbRs 10 79 81 15 (some 20) (some 20) true,
          constant 0]) (fA := prod 1 11 1) (ov := 88) (oa := 280) (cnt := 116)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP10 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP10_call mP10_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD10_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD10_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 10 with
        fl := some
          ((flMsg 10).memory (prod 1 11 1) 116 #v[keccakLimbRs 10 79 81 15 (some 19) (some 19) false,
              keccakLimbRs 10 79 81 15 (some 20) (some 20) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 10 79 81 15 (some 19) (some 19) false, keccakLimbRs 10 79 81 15
                      (some 20) (some 20) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD10 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD10_call mD10_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg10_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX10_chk
  exact (f_edgeL (r0 := rBM 11) (fs := []) (Q := fun _ => True) hp hpre hS wMX10 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX10_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
