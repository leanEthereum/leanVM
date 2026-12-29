module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: message cell 11

The walks of cell 11's body (`MsgCuts`) and its steps (`MsgKit`), from the loop's head `mH 11` to `mH 12`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wMH11 := run code jt cutsBK (mH 11).i (mH 11).S

theorem mH11_ok : wMH11.S0.reg .rsp = some (.ptr 0 0) ∧ wMH11.S0.reg .rdi = some (.ptr 0 24) ∧
    wMH11.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wMH11.S0 .rdx .rcx (some 21) = true ∧
    laneOk wMH11.S0 .r8 .r9 (some 21) = true ∧ (limbW 11).all (hasWord (mH 11) wMH11.S0) = true ∧
    findWrite 0 8 wMH11.S0.mem = some (.lit (Bool.toNat false), 0) := by decide +kernel

theorem mH11_call : callOk2 [] [] [(0, 24 + 8, 130)] (mH 11) (mL1 11) 50 wMH11.S0 [(0, 0, 2064)] [(0, 24, 24 + 24)] []
    = true := by decide +kernel

theorem mH11_cov : ((mH 11).dirty ++ [(0, 0, 2064)] ++ [(0, 24, 24 + 24)]).all
    (coveredP [] (exOf [] [(0, 24 + 8, 130)]) (mH 11) (mL1 11) 50) = true := by decide +kernel

theorem mH11_cut : Std0 (mH 11) = true ∧ DirtyG (mH 11) = true ∧ LimG (mH 11) [(0, 0, 2064)] = true ∧
    BornG (mH 11) = true ∧ LabsOk (mH 11) = true ∧ Std0 (mL1 11) = true := by decide +kernel

sym_walk wML111 := run code jt cutsBK (mL1 11).i (mL1 11).S

theorem mL111_ok : wML111.S0.reg .rsp = some (.ptr 0 0) ∧ wML111.S0.reg .rdi = some (.ptr 0 280) ∧
    wML111.S0.reg .rsi = some (.ptr 0 1032) ∧ laneOk wML111.S0 .rdx .rcx (some 22) = true ∧
    laneOk wML111.S0 .r8 .r9 (some 22) = true ∧ (limbW 11).all (hasWord (mL1 11) wML111.S0) = true ∧
    findWrite 0 8 wML111.S0.mem = some (.lit (Bool.toNat true), 0) := by decide +kernel

theorem mL111_call : callOk2 [] [] [(0, 280 + 8, 131)] (mL1 11) (mL2 11) 50 wML111.S0 [(0, 0, 2064)]
    [(0, 280, 280 + 24)] [] = true := by decide +kernel

theorem mL111_cov : ((mL1 11).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] [(0, 280 + 8, 131)]) (mL1 11) (mL2 11) 50) = true := by decide +kernel

theorem mL111_cut : Std0 (mL1 11) = true ∧ DirtyG (mL1 11) = true ∧ LimG (mL1 11) [(0, 0, 2064)] = true ∧
    BornG (mL1 11) = true ∧ LabsOk (mL1 11) = true ∧ Std0 (mL2 11) = true := by decide +kernel

sym_walk wML211 := run code jt cutsBK (mL2 11).i (mL2 11).S

theorem mL211_ok : wML211.S0.reg .rsp = some (.ptr 0 0) ∧ wML211.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem mL211_call : callOk2 [] [(.rax, 132)] [] (mL2 11) (mM 11) (mL2 11).rs.length wML211.S0 [(0, 0, 2064)] [] []
    = true := by decide +kernel

theorem mL211_cov : ((mL2 11).dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 132)] []) (mL2 11) (mM 11) (mL2 11).rs.length) = true := by decide +kernel

theorem mL211_chk : limG [] [(0, 0, 2064)] labsB.length = true ∧
    ((({ rBM 11 with fs := [] } : GRecs).recs.all fun q => untouched wML211.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mL2 11) wML211.S0 o o) = true) := by decide +kernel

sym_walk wMM11 := run code jt cutsBK (mM 11).i (mM 11).S

theorem mM11_edge : edgeOk2 [] (mM 11) (mB 11) (mM 11).rs.length wMM11.S1 [] = true := by decide +kernel

theorem mM11_within : writesWithin wMM11.S1 [] = true := by decide +kernel

sym_walk wMB11 := run code jt cutsBK (mB 11).i (mB 11).S

/-- The ranges the walk from `mB 11` writes: the frame, the constant's leaf. -/
theorem mB11_edge : edgeOk2 [] (mB 11) (mK 11) 50 wMB11.S0 [(0, 0, 2064), (50, 0, 544)] = true := by decide +kernel

theorem mB11_chk : writesWithin wMB11.S0 [(0, 0, 2064), (50, 0, 544)] = true ∧
    ((mB 11).dirty ++ [(0, 0, 2064), (50, 0, 544)]).all (coveredP [] [] (mB 11) (mK 11) 50) = true ∧
    limG [(132, 544)] [(0, 0, 2064), (50, 0, 544)] labsB.length = true ∧
    ((({ rBM 11 with fs := [] } : GRecs).recs.all fun q => untouched wMB11.S0 0 q.1 q.2) = true) ∧
    (([24, 280].all fun o => movedOk2 (mB 11) wMB11.S0 o (if o = 24 then 88 else 112)) = true) ∧
    (formWr 0 136 50 ++ constW 50).all (hasWord (mB 11) wMB11.S0) = true ∧ wroteLen wMB11.S0 50 = true ∧
    Std0 (mB 11) = true ∧ Std0 (mK 11) = true ∧ LabsOk (mB 11) = true := by decide +kernel

sym_walk wMK11 := run code jt cutsBK (mK 11).i (mK 11).S

theorem mK11_ok : wMK11.S0.reg .rsp = some (.ptr 0 0) ∧ wMK11.S0.reg .rdi = some (.ptr 0 280) ∧
    wMK11.S0.reg .rsi = some (.var 32) ∧ wMK11.S0.reg .rdx = some (.var 41) ∧
    wMK11.S0.reg .rcx = some (.lit 2) := by decide +kernel

theorem mK11_call : callOk2 [] [] [] (mK 11) (mP 11) 50 wMK11.S0 [(0, 0, 2064)] [(0, 280, 280 + 24)] [] = true := by
  decide +kernel

theorem mK11_cov : ((mK 11).dirty ++ [(0, 0, 2064)] ++ [(0, 280, 280 + 24)]).all
    (coveredP [] (exOf [] []) (mK 11) (mP 11) 50) = true := by decide +kernel

theorem mK11_cut : Std0 (mK 11) = true ∧ DirtyG (mK 11) = true ∧ LimG (mK 11) [(0, 0, 2064)] = true ∧
    BornG (mK 11) = true ∧ LabsOk (mK 11) = true ∧ Std0 (mP 11) = true := by decide +kernel

sym_walk wMP11 := run code jt cutsBK (mP 11).i (mP 11).S

theorem mP11_ok : wMP11.S0.reg .rsp = some (.ptr 0 0) ∧ wMP11.S0.reg .rdi = some (.ptr 0 1176) ∧
    wMP11.S0.reg .rsi = some (.ptr 0 280) ∧ wMP11.S0.reg .rcx = some (.ptr 0 88) ∧
    wMP11.S0.reg .rdx = some (.lit 117) ∧ hasWord (mP 11) wMP11.S0 ⟨0, 88 + 8, 8, .var 130⟩ = true ∧
    hasWord (mP 11) wMP11.S0 ⟨0, 88 + 32, 8, .var 131⟩ = true ∧
    hasWord (mP 11) wMP11.S0 ⟨0, 88 + 56, 8, .lit 0⟩ = true := by decide +kernel

theorem mP11_call : callOk2 [] [] [] (mP 11) (mD 11) 50 wMP11.S0 [(0, 0, 2064)]
    ([(1176, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by decide +kernel

theorem mP11_cov : ((mP 11).dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (280, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (mP 11) (mD 11) 50) = true := by decide +kernel

theorem mP11_cut : Std0 (mP 11) = true ∧ DirtyG (mP 11) = true ∧ LimG (mP 11) [(0, 0, 2064)] = true ∧
    BornG (mP 11) = true ∧ LabsOk (mP 11) = true ∧ Std0 (mD 11) = true := by decide +kernel

sym_walk wMD11 := run code jt cutsBK (mD 11).i (mD 11).S

theorem mD11_ok : wMD11.S0.reg .rsp = some (.ptr 0 0) ∧ wMD11.S0.reg .rdi = some (.ptr 0 88) ∧
    wMD11.S0.reg .rsi = some (.lit 3) := by decide +kernel

theorem mD11_call : callOk2 [] [] [] (mD 11) (mX 11) 50 wMD11.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem mD11_cov : ((mD 11).dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) (mD 11) (mX 11) 50) = true :=
    by
  decide +kernel

theorem mD11_cut : Std0 (mD 11) = true ∧ BornG (mD 11) = true ∧ LabsOk (mD 11) = true ∧ Std0 (mX 11) = true := by
  decide +kernel

sym_walk wMX11 := run code jt cutsBK (mX 11).i (mX 11).S

theorem mX11_edge : edgeOk2 [] (mX 11) (mH 12) 50 wMX11.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem mX11_chk : writesWithin wMX11.S0 [(0, 0, 2064)] = true ∧
    ((mX 11).dirty ++ [(0, 0, 2064)]).all (coveredP [] [] (mX 11) (mH 12) 50) = true ∧
    ((rBSt.recs.all fun q => untouched wMX11.S0 0 q.1 q.2) = true) ∧ Std0 (mX 11) = true ∧
    Std0 (mH 12) = true ∧ LabsOk (mX 11) = true := by decide +kernel

theorem flMsg11_succ : (flMsg 11).memory
    (prod 1 11 2) 117 #v[keccakLimbRs 11 79 81 15 (some 21) (some 21) false, keccakLimbRs 11 79 81 15 (some 22)
        (some 22) true, constant 0] = flMsg 12 := by
  rw [flMsg_succ]
  rfl

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Message cell 11**, from the loop's head `mH 11` to `mH 12`: its two limbs, `constant(0)`, its address,
`memory` and the values dropped; KECCAK's `Flushes` `flMsg 12`. -/
theorem msg11_step (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 11) (GFacts rt σ0 m0 12 (rBM 11) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (mH 12) (GFacts rt σ0 m0 12 (rBM 12) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mH11_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mH11_cut
  refine Eventually.bind (g_limbL (o := 24) (jh := 130) (r0 := rBM 11) (fs := []) (Q := fun _ => True) hp hlimb hSl
    hpre wMH11 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inl rfl) mH11_call mH11_cov h1 h2 h3 h4 h5 (by decide) h6 h7 rfl
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (hA.reP ⟨hA.p, trivial⟩) keepG
        (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mL111_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mL111_cut
  refine Eventually.bind (g_limbL (o := 280) (jh := 131) (r0 := rBM 11)
      (fs := [(24, keccakLimbRs 11 79 81 15 (some 21) (some 21) false)])
          (Q := (fun g => True ∧ (g 130).toNat ≤ 1)) hp hlimb
    hSl hpre wML111 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (.inr rfl) mL111_call mL111_cov h1 h2 h3 h4 h5 (by decide) h6
    h7 rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨l1, l2, l3⟩ := mL211_chk
  refine Eventually.bind (f_malL (r0 := rBM 11)
      (fs := [(24, keccakLimbRs 11 79 81 15 (some 21) (some 21) false),
          (280, keccakLimbRs 11 79 81 15 (some 22) (some 22) true)])
              (Q0 := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
                  (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1)) hp hmal hSr
    hpre wML211 rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) id l1 l2 l3 (by decide)
    mL211_call mL211_cov mL211_ok.1 mL211_ok.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) (fun _ => hA.p.2) (by decide) (by decide) rfl (by decide +kernel)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f_blkL hp hpre hS wMM11 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) mM11_edge
    mM11_within hA rfl (by decide +kernel)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mB11_chk
  refine Eventually.bind (f_constL (c := 12) (r0 := rBM 11)
      (fs := [(24, keccakLimbRs 11 79 81 15 (some 21) (some 21) false),
          (280, keccakLimbRs 11 79 81 15 (some 22) (some 22) true)])
              (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧ (g 131).toNat ≤ 1))
    (rl := 50) (oc := 136) hp hpre hS wMB11 b8 b9 (by decide) rfl rfl rfl b10 b3
    mB11_edge b1 b2 (fun o => if o = 24 then 88 else 112) b4 (by decide) b5 (by decide) (by decide)
    (fun _ => rfl) (by decide) b6 b7 hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := mK11_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mK11_cut
  refine Eventually.bind (f_prodL (c := 12) (o := 280) (a := 1) (b := 11) (e := 2) (r0 := rBM 11)
      (fs := memVals 88 #v[keccakLimbRs 11 79 81 15 (some 21) (some 21) false, keccakLimbRs 11 79 81 15 (some 22)
          (some 22) true, constant 0])
    (Q := (fun g => (True ∧ (g 130).toNat ≤ 1) ∧
        (g 131).toNat ≤ 1)) hp hprod hSp hpre wMK11 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (by decide)
            (by decide) mK11_call mK11_cov
    h1 h2 h3 h4 h5 (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), gB_col (i := 10) hP (by decide) (by decide),
      rfl⟩) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3, h4, h5, v1, v2, v3⟩ := mP11_ok
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mP11_cut
  refine Eventually.bind (f_memL (c := 12) (r0 := (rBMz 11))
      (vs := #v[keccakLimbRs 11 79 81 15 (some 21) (some 21) false, keccakLimbRs 11 79 81 15 (some 22) (some 22) true,
          constant 0]) (fA := prod 1 11 2) (ov := 88) (oa := 280) (cnt := 117)
    (j1 := 130) (j2 := 131) hp hmem hSm hpre wMP11 rfl c1 c6 c2 c3 c4 c5 rfl rfl rfl (fun _ => rfl) rfl (by decide)
    (by decide) (by decide) mP11_call mP11_cov h1 h2 h3 h4 h5 rfl v1 v2 v3 (by decide +kernel) (by decide) (by decide)
    (by decide) (fun h => ⟨h.1.2, h.2⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨h1, h2, h3⟩ := mD11_ok
  obtain ⟨c1, c2, c3, c4⟩ := mD11_cut
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { rBMz 11 with
        fl := some
          ((flMsg 11).memory (prod 1 11 2) 117 #v[keccakLimbRs 11 79 81 15 (some 21) (some 21) false,
              keccakLimbRs 11 79 81 15 (some 22) (some 22) true, constant 0]), fs := [] })
                  (fs := memVals 88 #v[keccakLimbRs 11 79 81 15 (some 21) (some 21) false, keccakLimbRs 11 79 81 15
                      (some 22) (some 22) true, constant 0])
    (o := 88) hp hdrop hSd hpre wMD11 rfl c1 c4 c2 c3 rfl rfl rfl (fun _ => rfl) rfl (by decide) (by decide)
    mD11_call mD11_cov h1 h2 h3 (by decide +kernel) (by decide) (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flMsg11_succ] at hF
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := mX11_chk
  exact (f_edgeL (r0 := rBM 12) (fs := []) (Q := fun _ => True) hp hpre hS wMX11 x4 x5 (by decide) rfl rfl rfl
    (by decide +kernel) mX11_edge x1 x2 (by decide +kernel) (by decide) (hA.reP ⟨hF, trivial⟩) rfl x6).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
