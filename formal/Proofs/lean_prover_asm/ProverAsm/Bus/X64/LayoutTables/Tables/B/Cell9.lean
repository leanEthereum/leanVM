module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 9

The walks of cell 9's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 9` to `mH 10`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH9 := run code jt cutsBK (mH 9).i (mH 9).S

theorem mH9_ok : wMH9.S0.reg .rsp = some (.ptr 0 0) ∧ wMH9.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH9.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH9.S0 .rdx .rcx (some 17) = true ∧
    laneOk wMH9.S0 .r8 .r9 (some 17) = true ∧ (limbW 9).all (hasWord (mH 9) wMH9.S0) = true ∧
    findWrite 0 8 wMH9.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH9_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 9) (mL1 9) 50 wMH9.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH9_cov : ((mH 9).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 9) (mL1 9) 50) = true := by decide +kernel

theorem mH9_cut : Std0 (mH 9) = true ∧ DirtyG (mH 9) = true ∧ LimG (mH 9) [(0, 0, 2064)] = true ∧
    BornG (mH 9) = true ∧ LabsOk (mH 9) = true ∧ Std0 (mL1 9) = true := by decide +kernel

sym_walk wML19 := run code jt cutsBK (mL1 9).i (mL1 9).S

theorem mL19_ok : wML19.S0.reg .rsp = some (.ptr 0 0) ∧ wML19.S0.reg .rdi = some (.ptr 0 280) ∧
    wML19.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML19.S0 .rdx .rcx (some 18) = true ∧
    laneOk wML19.S0 .r8 .r9 (some 18) = true ∧ (limbW 9).all (hasWord (mL1 9) wML19.S0) = true ∧
    findWrite 0 8 wML19.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL19_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 9) (mL2 9) 50 wML19.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL19_cov : ((mL1 9).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 9) (mL2 9) 50) = true := by decide +kernel

theorem mL19_cut : Std0 (mL1 9) = true ∧ DirtyG (mL1 9) = true ∧ LimG (mL1 9) [(0, 0, 2064)] = true ∧
    BornG (mL1 9) = true ∧ LabsOk (mL1 9) = true ∧ Std0 (mL2 9) = true := by decide +kernel

sym_walk wML29 := run code jt cutsBK (mL2 9).i (mL2 9).S

theorem mL29_ok : wML29.S0.reg .rsp = some (.ptr 0 0) ∧ wML29.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL29_call : callOk2 [] [(.rax, 132)] [] (mL2 9) (mM 9) (mL2 9).rs.length wML29.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL29_cov : ((mL2 9).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 9) (mM 9) (mL2 9).rs.length) = true := by decide +kernel

theorem mL29_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 9 with fs := [] } : GRecs).recs.all fun q => untouched wML29.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 9) wML29.S0 o o) = true) := by decide +kernel

sym_walk wMM9 := run code jt cutsBK (mM 9).i (mM 9).S

theorem mM9_edge : edgeOk2 [] (mM 9) (mB 9) (mM 9).rs.length wMM9.S1 [] = true := by decide +kernel

theorem mM9_within : writesWithin wMM9.S1 [] = true := by decide +kernel

sym_walk wMB9 := run code jt cutsBK (mB 9).i (mB 9).S

/-- The ranges the walk from `mB 9` writes: the frame, the constant's leaf. -/
theorem mB9_edge : edgeOk2 [] (mB 9) (mK 9) 50 wMB9.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB9_chk : writesWithin wMB9.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 9).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 9) (mK 9) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 9 with fs := [] } : GRecs).recs.all fun q => untouched wMB9.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 9) wMB9.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 9) wMB9.S0) = true ∧ wroteLen wMB9.S0 50 = true ∧
    Std0 (mB 9) = true ∧ Std0 (mK 9) = true ∧ LabsOk (mB 9) = true := by decide +kernel

sym_walk wMK9 := run code jt cutsBK (mK 9).i (mK 9).S

theorem mK9_ok : wMK9.S0.reg .rsp = some (.ptr 0 0) ∧ wMK9.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK9.S0.reg .rsi = some (.var 32) ∧ wMK9.S0.reg .rdx = some (.var 41) ∧
    wMK9.S0.reg .rcx = some (.lit 0) := by decide +kernel

theorem mK9_call : callOk2 [] [] [] (mK 9) (mP 9) 50 wMK9.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK9_cov : ((mK 9).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 9) (mP 9) 50) = true := by decide +kernel

theorem mK9_cut : Std0 (mK 9) = true ∧ DirtyG (mK 9) = true ∧ LimG (mK 9) [(0, 0, 2064)] = true ∧
    BornG (mK 9) = true ∧ LabsOk (mK 9) = true ∧ Std0 (mP 9) = true := by decide +kernel

sym_walk wMP9 := run code jt cutsBK (mP 9).i (mP 9).S

theorem mP9_ok : wMP9.S0.reg .rsp = some (.ptr 0 0) ∧ wMP9.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP9.S0.reg .rsi = some (.ptr 0 280) ∧ wMP9.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP9.S0.reg .rdx = some (.lit 115) ∧ hasWord (mP 9) wMP9.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 9) wMP9.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 9) wMP9.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP9_call : callOk2 [] [] [] (mP 9) (mD 9) 50 wMP9.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP9_cov : ((mP 9).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 9) (mD 9) 50) = true := by decide +kernel

theorem mP9_cut : Std0 (mP 9) = true ∧ DirtyG (mP 9) = true ∧ LimG (mP 9) [(0, 0, 2064)] = true ∧
    BornG (mP 9) = true ∧ LabsOk (mP 9) = true ∧ Std0 (mD 9) = true := by decide +kernel

sym_walk wMD9 := run code jt cutsBK (mD 9).i (mD 9).S

theorem mD9_ok : wMD9.S0.reg .rsp = some (.ptr 0 0) ∧ wMD9.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD9.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD9_call : callOk2 [] [] [] (mD 9) (mX 9) 50 wMD9.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD9_cov : ((mD 9).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 9) (mX 9) 50) = true := by
  decide +kernel

theorem mD9_cut : Std0 (mD 9) = true ∧ BornG (mD 9) = true ∧ LabsOk (mD 9) = true ∧ Std0 (mX 9) = true := by
  decide +kernel

sym_walk wMX9 := run code jt cutsBK (mX 9).i (mX 9).S

theorem mX9_edge : edgeOk2 [] (mX 9) (mH 10) 50 wMX9.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX9_chk : writesWithin wMX9.S0 [(0, 0, 2064)] = true ∧
    ((mX 9).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 9) (mH 10) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX9.S0 0 q.1 q.2) = true) ∧ Std0 (mX 9) = true ∧
    Std0 (mH 10) = true ∧ LabsOk (mX 9) = true := by decide +kernel

theorem flMsg9_succ : (flMsg 9).memory
    (prod 1 11 0) 115 #v[keccakLimbRs 9 79 81 15 (some 17) (some 17) false, keccakLimbRs 9 79 81 15 (some 18)
        (some 18) true, constant 0] = flMsg 10 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 9**, from the loop's head `mH 9` to `mH 10`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 10`. -/
theorem msg9_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 9) (GFacts rt σ0 m0 12 (rBM 9) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 10) (GFacts rt σ0 m0 12 (rBM 10) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH9_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH9_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 9) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH9 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH9_call mH9_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL19_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL19_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 9)
      (fs := [(24, keccakLimbRs 9 79 81 15 (some 17) (some 17) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML19 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL19_call mL19_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL29_chk
  refine Eventually.bind (f_malL (r0 := rBM 9)
      (fs := [(24, keccakLimbRs 9 79 81 15 (some 17) (some 17) false),
          (280, keccakLimbRs 9 79 81 15 (some 18) (some 18) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML29 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL29_call mL29_cov mL29_ok.1 mL29_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM9 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM9_edge
    mM9_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB9_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 9)
      (fs := [(24, keccakLimbRs 9 79 81 15 (some 17) (some 17) false),
          (280, keccakLimbRs 9 79 81 15 (some 18) (some 18) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB9 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB9_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK9_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK9_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 11) (e := 0) (r0 := rBM 9)
      (fs := memVals 88 #v[keccakLimbRs 9 79 81 15 (some 17) (some 17) false, keccakLimbRs 9 79 81 15 (some 18)
          (some 18) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK9 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK9_call mK9_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 10) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP9_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP9_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 9))
      (vs := #v[keccakLimbRs 9 79 81 15 (some 17) (some 17) false, keccakLimbRs 9 79 81 15 (some 18) (some 18) true,
          constant 0]) (fA := prod 1 11 0) (ov := 88) (oa := 280) (cnt := 115)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP9 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP9_call mP9_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD9_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD9_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 9 with
        fl := some
          ((flMsg 9).memory (prod 1 11 0) 115 #v[keccakLimbRs 9 79 81 15 (some 17) (some 17) false,
              keccakLimbRs 9 79 81 15 (some 18) (some 18) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 9 79 81 15 (some 17) (some 17) false, keccakLimbRs 9 79 81 15
                      (some 18) (some 18) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD9 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD9_call mD9_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg9_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX9_chk
  exact (f_edgeL (r0 := rBM 10) (fs := []) (Q := fun _ => True) hp hpre hS wMX9 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX9_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
