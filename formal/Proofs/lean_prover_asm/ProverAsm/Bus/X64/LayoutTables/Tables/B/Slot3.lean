module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SlotW3
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SlotKit

/-!
# `tables`' phase B: value slot cell 3's step

From the loop's head `slotH 3` to `vM`: two `value_column` calls, the limbs `prod 81 99 0` and
`constant 0`, the address `prod 1 14 1`, `memory` and the values dropped; KECCAK's `Flushes` `flSlot 4`. The walks are
`SlotW3`'s.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Value slot cell 3**, from `slotH 3`: KECCAK's `Flushes` `flSlot 4`. -/
theorem slot3_step (hp : Placed code k) {Sv Sr Sf Sp Sm Sd : Nat} (hvc : ValueColumnSpec Sv) (hSv : Sv + 2064 ≤ S)
    (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (slotH 3) (GFacts rt σ0 m0 12 (rBQ 3) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 vM
        (FM rt σ0 m0 (rBK 0) [] [] 120 32 (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨rsp, rdi, rsi, rdx, ok, cv, a0, b0, un⟩ := sH3_ok
  refine Eventually.bind (f_valColL (c := 12) (r0 := (rBQ 3)) (fs := []) (ja := 140) (jd := 141) (ws := valueAtW)
      (v := sCol 3 0) hp hvc hSv
    hpre (fun w hw => (List.mem_filter.mp hw).1) wSH3 rfl (by exact a0) (by exact b0) (by exact ok) (by exact cv)
        (by exact rsp) (by exact rdi) (by exact rsi) (by exact rdx) (by decide) (by unfold ValueColumnArgs; decide)
    (by decide) (by decide) (by exact un) (by decide) rfl (hA.reP ⟨hA.p, trivial⟩) keepG) fun st
        (⟨g, hA⟩ : ∃ g', AtT k S σ0 m0 (sV1 3) (FS rt σ0 m0 (rBQ 3) [] [] (fun _ => True) 12) g' st) => ?_
  obtain ⟨rsp, rdi, rsi, rdx, ok, cv, a0, b0, un⟩ := sV13_ok
  refine Eventually.bind (f_valColL (c := 12) (r0 := (rBQ 3)) (fs := []) (ja := 142) (jd := 143) (ws := [])
      (v := sCol 3 1) hp hvc hSv hpre
    (fun w hw => nomatch hw) wSV13 rfl (by exact a0) (by exact b0) (by exact ok) (by exact cv) (by exact rsp)
        (by exact rdi) (by exact rsi) (by exact rdx) (by decide) (by unfold ValueColumnArgs; decide) (by decide)
            (by decide) (by exact un)
    (by decide) rfl hA keepG) fun st
        (⟨g, hA⟩ : ∃ g', AtT k S σ0 m0 (sV2 3) (FS rt σ0 m0 (rBQ 3) [] [] (fun _ => True) 12) g' st) => ?_
  obtain ⟨rsp, rdi, ok, cv, lg, un, mv, a0, b0, bn, al⟩ := SV23_ok
  refine Eventually.bind (f_malL (c := 12) (r0 := (rBQ 3)) (fs := []) (Q0 := (fun _ => True)) (Q := (fun _ => True))
      (B := sM1 3) (j := 144) (sz := 544) hp hmal hSr hpre wSV23 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id (by exact lg) (by exact un) (by exact mv) (by decide)
        (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide) (by decide) hA keepG
            (fun _ => rfl)
    (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SM13_ok
  refine Eventually.bind (f_blkL (c := 12) (r0 := (rBQ 3)) (fs := []) (Q := (fun _ => True)) (B := sB1 3) (j := 144)
      (sz := 544) hp hpre hS wSM13
    (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl (by exact bb) rfl rfl (by exact ps)
        (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨ok, wi, cv, lg, un, a0, b0, al⟩ := SB13_ok
  refine Eventually.bind (f_edgeS (c := 12) (r0 := (rBQ 3)) (fs := []) (Q := (fun _ => True)) (B := sC1c 3) (p := 50)
      (bl := [(144, 544)]) (j := 144) (rj := 50) hp hpre hS
    wSB13 (by exact a0) (by exact b0) (by decide) rfl rfl rfl (by exact lg) (fun _ => rfl) (by exact ok) (by exact wi)
        (by exact cv) (by exact un) (by decide) hA rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, lg, un, a0, b0, bn, al⟩ := SC13_ok
  refine Eventually.bind (f_malH (c := 12) (r0 := (rBQ 3)) (fs := []) (Q := (fun _ => True)) (B := sK1 3)
      (hid := [(144, 544)]) (bl := []) (j := 48)
    (sz := 16) hp hmal hSr hpre wSC13 rfl (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) (by exact lg)
        (by exact un) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SK13_ok
  refine Eventually.bind (f_blkH (c := 12) (r0 := (rBQ 3)) (fs := []) (Q := (fun _ => True)) (B := sY1 3)
      (hid := [(144, 544)]) (bl := []) (j := 48)
    (sz := 16) hp hpre hS wSK13 (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl
        (by exact bb) rfl rfl (by exact ps) (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl
            (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨rsp, rdi, ok, cv, lg, un, a0, b0, bn, al⟩ := SY13_ok
  refine Eventually.bind (f_malH (c := 12) (r0 := (rBQ 3)) (fs := []) (Q := (fun _ => True)) (B := sL1 3)
      (hid := [(144, 544)]) (bl := [(48, 16)]) (j := 49)
    (sz := 544) hp hmal hSr hpre wSY13 rfl (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) (by exact lg)
        (by exact un) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SL13_ok
  refine Eventually.bind (f_blkH (c := 12) (r0 := (rBQ 3)) (fs := []) (Q := (fun _ => True)) (B := sZ1 3)
      (hid := [(144, 544)]) (bl := [(48, 16)]) (j := 49)
    (sz := 544) hp hpre hS wSL13 (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl
        (by exact bb) rfl rfl (by exact ps) (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl
            (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨rsp, rdi, ok, cv, lg, un, a0, b0, bn, al⟩ := SZ13_ok
  refine Eventually.bind (f_freeH (c := 12) (r0 := (rBQ 3)) (fs := []) (Q := (fun _ => True)) (B := sF1 3)
      (bl := [(48, 16), (49, 544)]) (jf := 144) (nf := 544) hp hfree
    hSf hpre wSZ13 rfl (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) (by exact lg) (by exact ok) (by exact cv)
        (by exact rsp) (by exact rdi) (by exact un) (by decide) hA rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, cv, lg, un, il, ln, a0, b0, al⟩ := SF13_ok
  refine Eventually.bind (f_recK (c := 12) (B := sR1 3) (p := 50) (n := 2) (bl0 := []) (r0 := (rBQ 3)) (fs := [])
      (rk := 50) (rl := 51) (o := 88)
    (ks := [.lit 81, .lit 99]) (ns := [81, 99]) (Q := (fun _ => True)) hp hpre hS wSF13 (by exact a0) (by exact b0)
        (by decide) rfl rfl rfl (by exact lg) (by exact ok) (by exact wi)
    (by exact cv) (by exact un) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
        (by exact il) (by exact ln)
    (slotLimb_term 99 (by decide)) hA (fun _ _ => rfl) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, lg, un, mv, a0, b0, bn, al⟩ := SR13_ok
  refine Eventually.bind (f_malL (c := 12) (r0 := (rBQ 3)) (fs := [(88, prod 81 99 0)]) (Q0 := (fun _ => True))
      (Q := (fun _ => True)) (B := sM2 3) (j := 145) (sz := 544) hp hmal hSr hpre wSR13 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id (by exact lg) (by exact un) (by exact mv) (by decide)
        (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide) (by decide) hA keepG
            (fun _ => rfl)
    (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SM23_ok
  refine Eventually.bind (f_blkL (c := 12) (r0 := (rBQ 3)) (fs := [(88, prod 81 99 0)]) (Q := (fun _ => True))
      (B := sB2 3) (j := 145) (sz := 544) hp hpre hS wSM23
    (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl (by exact bb) rfl rfl (by exact ps)
        (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨ok, wi, cv, lg, un, mv, il, ln, a0, b0, al⟩ := SB23_ok
  refine Eventually.bind (f_constL (c := 12) (r0 := (rBQ 3)) (fs := [(88, prod 81 99 0)]) (Q := (fun _ => True))
      (B := sR2 3) (p := 50) (rl := 50) (oc := 112) hp hpre hS
    wSB23 (by exact a0) (by exact b0) (by decide) rfl rfl rfl (by exact al) (by exact lg) (by exact ok) (by exact wi)
        (by exact cv) id (by exact un) (by decide) (by exact mv) (by decide) (by decide) (fun _ => rfl)
    (by decide) (by exact il) (by exact ln) hA) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, cv, lg, un, mv, a0, b0, al⟩ := SR23_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := (rBQ 3)) (fs := [(88, prod 81 99 0), (112, constant 0)])
      (Q := (fun _ => True)) (B := sP 3) (p := 50) hp hpre hS wSR23 (by exact a0) (by exact b0) (by decide) rfl rfl
    rfl (by exact lg) (by exact ok) (by exact wi) (by exact cv) (fun o => if o = 88 then 872 else 1144) (by exact un)
        (by decide) (by exact mv) (by decide) (by decide) hA rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, rsi, rdx, rcx, ok, cv, un, a0, dg, lg, bn, al, b0⟩ := SP3_ok
  refine Eventually.bind (f_prodL (c := 12) (o := 1936) (a := 1) (b := 14) (e := 1) (r0 := (rBQ 3))
    (fs := [(872, prod 81 99 0), (1144, constant 0)]) (Q := (fun _ => True)) (B := sPd 3) hp hprod hSp hpre wSP3 rfl
        (by exact a0) (by exact b0) (by exact dg) (by exact lg) (by exact bn) (by exact al) rfl rfl rfl
    (by decide) (by decide) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by exact rsi) (by exact rdx)
        (by exact rcx)
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), rfl, rfl⟩) (by exact un) (by decide) (by decide) (by decide)
    (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨rsp, rdi, ok, cv, lg, un, mv, a0, b0, bn, al⟩ := SPd3_ok
  refine Eventually.bind (f_malL (c := 12) (r0 := (rBQz 3))
      (fs := [(872, prod 81 99 0), (1144, constant 0), (1936, prod 1 14 1)]) (Q0 := (fun _ => True))
          (Q := (fun _ => True)) (B := sM3 3) (j := 146) (sz := 544) hp hmal hSr hpre wSPd3 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id (by exact lg) (by exact un) (by exact mv) (by decide)
        (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide) (by decide) hA keepG
            (fun _ => rfl)
    (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SM33_ok
  refine Eventually.bind (f_blkL (c := 12) (r0 := (rBQz 3))
      (fs := [(872, prod 81 99 0), (1144, constant 0), (1936, prod 1 14 1)]) (Q := (fun _ => True)) (B := sB3 3)
          (j := 146) (sz := 544) hp hpre hS wSM33
    (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl (by exact bb) rfl rfl (by exact ps)
        (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨ok, wi, cv, lg, un, mv, il, ln, a0, b0, al⟩ := SB33_ok
  refine Eventually.bind (f_constL (c := 12) (r0 := (rBQz 3))
      (fs := [(872, prod 81 99 0), (1144, constant 0), (1936, prod 1 14 1)]) (Q := (fun _ => True)) (B := sK3 3)
          (p := 50) (rl := 50) (oc := 136) hp hpre hS
    wSB33 (by exact a0) (by exact b0) (by decide) rfl rfl rfl (by exact al) (by exact lg) (by exact ok) (by exact wi)
        (by exact cv) (fun o => if o = 872 then 88 else if o = 1144 then 112 else o) (by exact un) (by decide)
            (by exact mv) (by decide) (by decide)
    (fun _ => rfl) (by decide) (by exact il) (by exact ln) hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBQz 3)
      (memVals 88 #v[prod 81 99 0, constant 0, constant 0] ++ [(1936, prod 1 14 1)]) [] (fun _ => True) 12)
    ⟨hA.p.1.perm (show List.Perm [(88, prod 81 99 0), (112, constant 0), (1936, prod 1 14 1), (136, constant 0)] _ from
      ((List.Perm.swap (136, constant 0) (1936, prod 1 14 1) []).cons _).cons _), trivial⟩
  obtain ⟨rsp, rdi, rsi, rcx, rdx, v1, v2, v3, ok, cv, un, a0, dg, lg, bn, al, b0⟩ := SK33_ok
  refine Eventually.bind (f_memS (c := 12) (r0 := (rBQz 3)) (vs := #v[prod 81 99 0, constant 0, constant 0])
      (fA := prod 1 14 1) (ov := 88) (oa := 1936)
    (cnt := 122) (s1 := .lit 0) (s2 := .lit 0) (Q := (fun _ => True)) (B := sDr 3) hp hmem hSm hpre wSK33 rfl
        (by exact a0) (by exact b0) (by exact dg) (by exact lg) (by exact bn) (by exact al) rfl rfl rfl
            (fun _ => rfl) rfl
    (by decide) (by decide) (by decide) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by exact rsi)
        (by exact rcx) (by exact rdx) rfl (by exact v1) (by exact v2) (by exact v3) (by exact un) (by decide)
            (by decide) (by decide)
    (fun _ => ⟨(by decide : (BitVec.ofNat 64 0).toNat ≤ 1),
        (by decide : (BitVec.ofNat 64 0).toNat ≤ 1)⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨rsp, rdi, rsi, ok, cv, un, a0, bn, al, b0⟩ := SD3_ok
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { (rBQz 3) with
          fl := some ((flSlot 3).memory (prod 1 14 1) 122 #v[prod 81 99 0, constant 0, constant 0]),
          fs := [] }) (fs := memVals 88 #v[prod 81 99 0, constant 0, constant 0]) (o := 88)
              (B := sX 3) hp hdrop hSd hpre
    wSD3 rfl (by exact a0) (by exact b0) (by exact bn) (by exact al) rfl rfl rfl (fun _ => rfl) rfl (by decide)
        (by decide) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by exact rsi) (by exact un) (by decide)
    (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flSlot3_succ] at hF
  obtain ⟨rsp, rdi, ok, cv, lg, un, a0, b0, bn, al⟩ := SX3_ok
  exact (f_malL (c := 12) (r0 := rBK 0) (fs := []) (Q0 := (fun _ => True)) (Q := (fun _ => True)) (B := vM) (j := 120)
      (sz := 32) hp hmal hSr hpre wSX3 rfl a0 b0 rfl
    rfl rfl bn id lg un rfl (by decide) ok cv rsp rdi (by decide) (by decide) (by decide) (hA.reP ⟨hF, trivial⟩)
    keepG (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl al).mono fun _ h => .inr h

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
