module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 0

The walks of cell 0's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 0` to `mH 1`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH0 := run code jt cutsBK (mH 0).i (mH 0).S

theorem mH0_ok : wMH0.S0.reg .rsp = some (.ptr 0 0) ∧ wMH0.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH0.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH0.S0 .rdx .rcx (some 0) = true ∧
    laneOk wMH0.S0 .r8 .r9 none = true ∧ (limbW 0).all (hasWord (mH 0) wMH0.S0) = true ∧
    findWrite 0 8 wMH0.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH0_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 0) (mL1 0) 50 wMH0.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH0_cov : ((mH 0).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 0) (mL1 0) 50) = true := by decide +kernel

theorem mH0_cut : Std0 (mH 0) = true ∧ DirtyG (mH 0) = true ∧ LimG (mH 0) [(0, 0, 2064)] = true ∧
    BornG (mH 0) = true ∧ LabsOk (mH 0) = true ∧ Std0 (mL1 0) = true := by decide +kernel

sym_walk wML10 := run code jt cutsBK (mL1 0).i (mL1 0).S

theorem mL10_ok : wML10.S0.reg .rsp = some (.ptr 0 0) ∧ wML10.S0.reg .rdi = some (.ptr 0 280) ∧
    wML10.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML10.S0 .rdx .rcx (some 1) = true ∧
    laneOk wML10.S0 .r8 .r9 (some 0) = true ∧ (limbW 0).all (hasWord (mL1 0) wML10.S0) = true ∧
    findWrite 0 8 wML10.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL10_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 0) (mL2 0) 50 wML10.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL10_cov : ((mL1 0).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 0) (mL2 0) 50) = true := by decide +kernel

theorem mL10_cut : Std0 (mL1 0) = true ∧ DirtyG (mL1 0) = true ∧ LimG (mL1 0) [(0, 0, 2064)] = true ∧
    BornG (mL1 0) = true ∧ LabsOk (mL1 0) = true ∧ Std0 (mL2 0) = true := by decide +kernel

sym_walk wML20 := run code jt cutsBK (mL2 0).i (mL2 0).S

theorem mL20_ok : wML20.S0.reg .rsp = some (.ptr 0 0) ∧ wML20.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL20_call : callOk2 [] [(.rax, 132)] [] (mL2 0) (mM 0) (mL2 0).rs.length wML20.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL20_cov : ((mL2 0).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 0) (mM 0) (mL2 0).rs.length) = true := by decide +kernel

theorem mL20_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 0 with fs := [] } : GRecs).recs.all fun q => untouched wML20.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 0) wML20.S0 o o) = true) := by decide +kernel

sym_walk wMM0 := run code jt cutsBK (mM 0).i (mM 0).S

theorem mM0_edge : edgeOk2 [] (mM 0) (mB 0) (mM 0).rs.length wMM0.S1 [] = true := by decide +kernel

theorem mM0_within : writesWithin wMM0.S1 [] = true := by decide +kernel

sym_walk wMB0 := run code jt cutsBK (mB 0).i (mB 0).S

/-- The ranges the walk from `mB 0` writes: the frame, the constant's leaf. -/
theorem mB0_edge : edgeOk2 [] (mB 0) (mK 0) 50 wMB0.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB0_chk : writesWithin wMB0.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 0).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 0) (mK 0) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 0 with fs := [] } : GRecs).recs.all fun q => untouched wMB0.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 0) wMB0.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 0) wMB0.S0) = true ∧ wroteLen wMB0.S0 50 = true ∧
    Std0 (mB 0) = true ∧ Std0 (mK 0) = true ∧ LabsOk (mB 0) = true := by decide +kernel

sym_walk wMK0 := run code jt cutsBK (mK 0).i (mK 0).S

theorem mK0_ok : wMK0.S0.reg .rsp = some (.ptr 0 0) ∧ wMK0.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK0.S0.reg .rsi = some (.var 32) ∧ wMK0.S0.reg .rdx = some (.var 35) ∧
    wMK0.S0.reg .rcx = some (.lit 0) := by decide +kernel

theorem mK0_call : callOk2 [] [] [] (mK 0) (mP 0) 50 wMK0.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK0_cov : ((mK 0).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 0) (mP 0) 50) = true := by decide +kernel

theorem mK0_cut : Std0 (mK 0) = true ∧ DirtyG (mK 0) = true ∧ LimG (mK 0) [(0, 0, 2064)] = true ∧
    BornG (mK 0) = true ∧ LabsOk (mK 0) = true ∧ Std0 (mP 0) = true := by decide +kernel

sym_walk wMP0 := run code jt cutsBK (mP 0).i (mP 0).S

theorem mP0_ok : wMP0.S0.reg .rsp = some (.ptr 0 0) ∧ wMP0.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP0.S0.reg .rsi = some (.ptr 0 280) ∧ wMP0.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP0.S0.reg .rdx = some (.lit 106) ∧ hasWord (mP 0) wMP0.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 0) wMP0.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 0) wMP0.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP0_call : callOk2 [] [] [] (mP 0) (mD 0) 50 wMP0.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP0_cov : ((mP 0).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 0) (mD 0) 50) = true := by decide +kernel

theorem mP0_cut : Std0 (mP 0) = true ∧ DirtyG (mP 0) = true ∧ LimG (mP 0) [(0, 0, 2064)] = true ∧
    BornG (mP 0) = true ∧ LabsOk (mP 0) = true ∧ Std0 (mD 0) = true := by decide +kernel

sym_walk wMD0 := run code jt cutsBK (mD 0).i (mD 0).S

theorem mD0_ok : wMD0.S0.reg .rsp = some (.ptr 0 0) ∧ wMD0.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD0.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD0_call : callOk2 [] [] [] (mD 0) (mX 0) 50 wMD0.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD0_cov : ((mD 0).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 0) (mX 0) 50) = true := by
  decide +kernel

theorem mD0_cut : Std0 (mD 0) = true ∧ BornG (mD 0) = true ∧ LabsOk (mD 0) = true ∧ Std0 (mX 0) = true := by
  decide +kernel

sym_walk wMX0 := run code jt cutsBK (mX 0).i (mX 0).S

theorem mX0_edge : edgeOk2 [] (mX 0) (mH 1) 50 wMX0.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX0_chk : writesWithin wMX0.S0 [(0, 0, 2064)] = true ∧
    ((mX 0).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 0) (mH 1) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX0.S0 0 q.1 q.2) = true) ∧ Std0 (mX 0) = true ∧
    Std0 (mH 1) = true ∧ LabsOk (mX 0) = true := by decide +kernel

theorem flMsg0_succ : (flMsg 0).memory
    (prod 1 5 0) 106 #v[keccakLimbRs 0 79 81 15 (some 0) none false, keccakLimbRs 0 79 81 15 (some 1) (some 0) true,
        constant 0] = flMsg 1 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 0**, from the loop's head `mH 0` to `mH 1`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 1`. -/
theorem msg0_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 0) (GFacts rt σ0 m0 12 (rBM 0) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 1) (GFacts rt σ0 m0 12 (rBM 1) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH0_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH0_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 0) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH0 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH0_call mH0_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL10_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL10_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 0)
      (fs := [(24, keccakLimbRs 0 79 81 15 (some 0) none false)]) (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML10 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL10_call mL10_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL20_chk
  refine Eventually.bind (f_malL (r0 := rBM 0)
      (fs := [(24, keccakLimbRs 0 79 81 15 (some 0) none false), (280, keccakLimbRs 0 79 81 15 (some 1) (some 0) true)])
          (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML20 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL20_call mL20_cov mL20_ok.1 mL20_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM0 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM0_edge
    mM0_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB0_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 0)
      (fs := [(24, keccakLimbRs 0 79 81 15 (some 0) none false), (280, keccakLimbRs 0 79 81 15 (some 1) (some 0) true)])
          (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB0 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB0_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK0_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK0_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 5) (e := 0) (r0 := rBM 0)
      (fs := memVals 88 #v[keccakLimbRs 0 79 81 15 (some 0) none false, keccakLimbRs 0 79 81 15 (some 1) (some 0) true,
          constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK0 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK0_call mK0_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 4) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP0_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP0_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 0))
      (vs := #v[keccakLimbRs 0 79 81 15 (some 0) none false, keccakLimbRs 0 79 81 15 (some 1) (some 0) true,
          constant 0]) (fA := prod 1 5 0) (ov := 88) (oa := 280) (cnt := 106)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP0 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP0_call mP0_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD0_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD0_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 0 with
        fl := some
          ((flMsg 0).memory (prod 1 5 0) 106 #v[keccakLimbRs 0 79 81 15 (some 0) none false, keccakLimbRs 0 79 81 15
              (some 1) (some 0) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 0 79 81 15 (some 0) none false, keccakLimbRs 0 79 81 15 (some 1)
                      (some 0) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD0 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD0_call mD0_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg0_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX0_chk
  exact (f_edgeL (r0 := rBM 1) (fs := []) (Q := fun _ => True) hp hpre hS wMX0 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX0_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
