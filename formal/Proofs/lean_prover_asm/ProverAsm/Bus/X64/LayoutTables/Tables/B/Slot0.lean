module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SlotW0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SlotKit

/-!
# `tables`' phase B: value slot cell 0's step

From the loop's head `slotH 0` to `slotH 1`: two `value_column` calls, the limbs `prod 81 94 0` and
`prod 81 95 0`, the address `prod 1 13 0`, `memory` and the values dropped; KECCAK's `Flushes` `flSlot 1`. The walks are
`SlotW0`'s.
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

/-- **Value slot cell 0**, from `slotH 0`: KECCAK's `Flushes` `flSlot 1`. -/
theorem slot0_step (hp : Placed code k) {Sv Sr Sf Sp Sm Sd : Nat} (hvc : ValueColumnSpec Sv) (hSv : Sv + 2064 ≤ S)
    (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (slotH 0) (GFacts rt σ0 m0 12 (rBQ 0) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (slotH 1)
        (GFacts rt σ0 m0 12 (rBQ 1) []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨rsp, rdi, rsi, rdx, ok, cv, a0, b0, un⟩ := sH0_ok
  refine Eventually.bind (f_valColL (c := 12) (r0 := (rBQ 0)) (fs := []) (ja := 140) (jd := 141) (ws := valueAtW)
      (v := sCol 0 0) hp hvc hSv
    hpre (fun w hw => (List.mem_filter.mp hw).1) wSH0 rfl (by exact a0) (by exact b0) (by exact ok) (by exact cv)
        (by exact rsp) (by exact rdi) (by exact rsi) (by exact rdx) (by decide) (by unfold ValueColumnArgs; decide)
    (by decide) (by decide) (by exact un) (by decide) rfl (hA.reP ⟨hA.p, trivial⟩) keepG) fun st
        (⟨g, hA⟩ : ∃ g', AtT k S σ0 m0 (sV1 0) (FS rt σ0 m0 (rBQ 0) [] [] (fun _ => True) 12) g' st) => ?_
  obtain ⟨rsp, rdi, rsi, rdx, ok, cv, a0, b0, un⟩ := sV10_ok
  refine Eventually.bind (f_valColL (c := 12) (r0 := (rBQ 0)) (fs := []) (ja := 142) (jd := 143) (ws := [])
      (v := sCol 0 1) hp hvc hSv hpre
    (fun w hw => nomatch hw) wSV10 rfl (by exact a0) (by exact b0) (by exact ok) (by exact cv) (by exact rsp)
        (by exact rdi) (by exact rsi) (by exact rdx) (by decide) (by unfold ValueColumnArgs; decide) (by decide)
            (by decide) (by exact un)
    (by decide) rfl hA keepG) fun st
        (⟨g, hA⟩ : ∃ g', AtT k S σ0 m0 (sV2 0) (FS rt σ0 m0 (rBQ 0) [] [] (fun _ => True) 12) g' st) => ?_
  obtain ⟨rsp, rdi, ok, cv, lg, un, mv, a0, b0, bn, al⟩ := SV20_ok
  refine Eventually.bind (f_malL (c := 12) (r0 := (rBQ 0)) (fs := []) (Q0 := (fun _ => True)) (Q := (fun _ => True))
      (B := sM1 0) (j := 144) (sz := 544) hp hmal hSr hpre wSV20 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id (by exact lg) (by exact un) (by exact mv) (by decide)
        (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide) (by decide) hA keepG
            (fun _ => rfl)
    (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SM10_ok
  refine Eventually.bind (f_blkL (c := 12) (r0 := (rBQ 0)) (fs := []) (Q := (fun _ => True)) (B := sB1 0) (j := 144)
      (sz := 544) hp hpre hS wSM10
    (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl (by exact bb) rfl rfl (by exact ps)
        (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨ok, wi, cv, lg, un, a0, b0, al⟩ := SB10_ok
  refine Eventually.bind (f_edgeS (c := 12) (r0 := (rBQ 0)) (fs := []) (Q := (fun _ => True)) (B := sC1c 0) (p := 50)
      (bl := [(144, 544)]) (j := 144) (rj := 50) hp hpre hS
    wSB10 (by exact a0) (by exact b0) (by decide) rfl rfl rfl (by exact lg) (fun _ => rfl) (by exact ok) (by exact wi)
        (by exact cv) (by exact un) (by decide) hA rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, lg, un, a0, b0, bn, al⟩ := SC10_ok
  refine Eventually.bind (f_malH (c := 12) (r0 := (rBQ 0)) (fs := []) (Q := (fun _ => True)) (B := sK1 0)
      (hid := [(144, 544)]) (bl := []) (j := 48)
    (sz := 16) hp hmal hSr hpre wSC10 rfl (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) (by exact lg)
        (by exact un) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SK10_ok
  refine Eventually.bind (f_blkH (c := 12) (r0 := (rBQ 0)) (fs := []) (Q := (fun _ => True)) (B := sY1 0)
      (hid := [(144, 544)]) (bl := []) (j := 48)
    (sz := 16) hp hpre hS wSK10 (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl
        (by exact bb) rfl rfl (by exact ps) (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl
            (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨rsp, rdi, ok, cv, lg, un, a0, b0, bn, al⟩ := SY10_ok
  refine Eventually.bind (f_malH (c := 12) (r0 := (rBQ 0)) (fs := []) (Q := (fun _ => True)) (B := sL1 0)
      (hid := [(144, 544)]) (bl := [(48, 16)]) (j := 49)
    (sz := 544) hp hmal hSr hpre wSY10 rfl (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) (by exact lg)
        (by exact un) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SL10_ok
  refine Eventually.bind (f_blkH (c := 12) (r0 := (rBQ 0)) (fs := []) (Q := (fun _ => True)) (B := sZ1 0)
      (hid := [(144, 544)]) (bl := [(48, 16)]) (j := 49)
    (sz := 544) hp hpre hS wSL10 (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl
        (by exact bb) rfl rfl (by exact ps) (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl
            (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨rsp, rdi, ok, cv, lg, un, a0, b0, bn, al⟩ := SZ10_ok
  refine Eventually.bind (f_freeH (c := 12) (r0 := (rBQ 0)) (fs := []) (Q := (fun _ => True)) (B := sF1 0)
      (bl := [(48, 16), (49, 544)]) (jf := 144) (nf := 544) hp hfree
    hSf hpre wSZ10 rfl (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) (by exact lg) (by exact ok) (by exact cv)
        (by exact rsp) (by exact rdi) (by exact un) (by decide) hA rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, cv, lg, un, il, ln, a0, b0, al⟩ := SF10_ok
  refine Eventually.bind (f_recK (c := 12) (B := sR1 0) (p := 50) (n := 2) (bl0 := []) (r0 := (rBQ 0)) (fs := [])
      (rk := 50) (rl := 51) (o := 88)
    (ks := [.lit 81, .lit 94]) (ns := [81, 94]) (Q := (fun _ => True)) hp hpre hS wSF10 (by exact a0) (by exact b0)
        (by decide) rfl rfl rfl (by exact lg) (by exact ok) (by exact wi)
    (by exact cv) (by exact un) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
        (by exact il) (by exact ln)
    (slotLimb_term 94 (by decide)) hA (fun _ _ => rfl) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, lg, un, mv, a0, b0, bn, al⟩ := SR10_ok
  refine Eventually.bind (f_malL (c := 12) (r0 := (rBQ 0)) (fs := [(88, prod 81 94 0)]) (Q0 := (fun _ => True))
      (Q := (fun _ => True)) (B := sM2 0) (j := 145) (sz := 544) hp hmal hSr hpre wSR10 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id (by exact lg) (by exact un) (by exact mv) (by decide)
        (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide) (by decide) hA keepG
            (fun _ => rfl)
    (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SM20_ok
  refine Eventually.bind (f_blkL (c := 12) (r0 := (rBQ 0)) (fs := [(88, prod 81 94 0)]) (Q := (fun _ => True))
      (B := sB2 0) (j := 145) (sz := 544) hp hpre hS wSM20
    (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl (by exact bb) rfl rfl (by exact ps)
        (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨ok, wi, cv, lg, un, a0, b0, al⟩ := SB20_ok
  refine Eventually.bind (f_edgeS (c := 12) (r0 := (rBQ 0)) (fs := [(88, prod 81 94 0)]) (Q := (fun _ => True))
      (B := sC2c 0) (p := 50) (bl := [(145, 544)]) (j := 145) (rj := 50) hp hpre hS
    wSB20 (by exact a0) (by exact b0) (by decide) rfl rfl rfl (by exact lg) (fun _ => rfl) (by exact ok) (by exact wi)
        (by exact cv) (by exact un) (by decide) hA rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, ok, cv, lg, un, a0, b0, bn, al⟩ := SC20_ok
  refine Eventually.bind (f_malH (c := 12) (r0 := (rBQ 0)) (fs := [(88, prod 81 94 0)]) (Q := (fun _ => True))
      (B := sK2 0) (hid := [(145, 544)]) (bl := []) (j := 48)
    (sz := 16) hp hmal hSr hpre wSC20 rfl (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) (by exact lg)
        (by exact un) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SK20_ok
  refine Eventually.bind (f_blkH (c := 12) (r0 := (rBQ 0)) (fs := [(88, prod 81 94 0)]) (Q := (fun _ => True))
      (B := sY2 0) (hid := [(145, 544)]) (bl := []) (j := 48)
    (sz := 16) hp hpre hS wSK20 (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl
        (by exact bb) rfl rfl (by exact ps) (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl
            (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨rsp, rdi, ok, cv, lg, un, a0, b0, bn, al⟩ := SY20_ok
  refine Eventually.bind (f_malH (c := 12) (r0 := (rBQ 0)) (fs := [(88, prod 81 94 0)]) (Q := (fun _ => True))
      (B := sL2 0) (hid := [(145, 544)]) (bl := [(48, 16)]) (j := 49)
    (sz := 544) hp hmal hSr hpre wSY20 rfl (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) (by exact lg)
        (by exact un) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide)
    (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SL20_ok
  refine Eventually.bind (f_blkH (c := 12) (r0 := (rBQ 0)) (fs := [(88, prod 81 94 0)]) (Q := (fun _ => True))
      (B := sZ2 0) (hid := [(145, 544)]) (bl := [(48, 16)]) (j := 49)
    (sz := 544) hp hpre hS wSL20 (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl
        (by exact bb) rfl rfl (by exact ps) (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl
            (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨rsp, rdi, ok, cv, lg, un, a0, b0, bn, al⟩ := SZ20_ok
  refine Eventually.bind (f_freeH (c := 12) (r0 := (rBQ 0)) (fs := [(88, prod 81 94 0)]) (Q := (fun _ => True))
      (B := sF2 0) (bl := [(48, 16), (49, 544)]) (jf := 145) (nf := 544) hp hfree
    hSf hpre wSZ20 rfl (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) (by exact lg) (by exact ok) (by exact cv)
        (by exact rsp) (by exact rdi) (by exact un) (by decide) hA rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, cv, lg, un, il, ln, a0, b0, al⟩ := SF20_ok
  refine Eventually.bind (f_recK (c := 12) (B := sR2 0) (p := 50) (n := 2) (bl0 := []) (r0 := (rBQ 0))
      (fs := [(88, prod 81 94 0)]) (rk := 50) (rl := 51) (o := 112)
    (ks := [.lit 81, .lit 95]) (ns := [81, 95]) (Q := (fun _ => True)) hp hpre hS wSF20 (by exact a0) (by exact b0)
        (by decide) rfl rfl rfl (by exact lg) (by exact ok) (by exact wi)
    (by exact cv) (by exact un) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
        (by exact il) (by exact ln)
    (slotLimb_term 95 (by decide)) hA (fun _ _ => rfl) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, cv, lg, un, mv, a0, b0, al⟩ := SR20_ok
  refine Eventually.bind (f_moveL (c := 12) (r0 := (rBQ 0)) (fs := [(88, prod 81 94 0), (112, prod 81 95 0)])
      (Q := (fun _ => True)) (B := sP 0) (p := 50) hp hpre hS wSR20 (by exact a0) (by exact b0) (by decide) rfl rfl
    rfl (by exact lg) (by exact ok) (by exact wi) (by exact cv) (fun o => if o = 88 then 872 else 1144) (by exact un)
        (by decide) (by exact mv) (by decide) (by decide) hA rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨rsp, rdi, rsi, rdx, rcx, ok, cv, un, a0, dg, lg, bn, al, b0⟩ := SP0_ok
  refine Eventually.bind (f_prodL (c := 12) (o := 1936) (a := 1) (b := 13) (e := 0) (r0 := (rBQ 0))
    (fs := [(872, prod 81 94 0), (1144, prod 81 95 0)]) (Q := (fun _ => True)) (B := sPd 0) hp hprod hSp hpre wSP0 rfl
        (by exact a0) (by exact b0) (by exact dg) (by exact lg) (by exact bn) (by exact al) rfl rfl rfl
    (by decide) (by decide) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by exact rsi) (by exact rdx)
        (by exact rcx)
    (fun hP => ⟨gB_col (i := 1) hP (by decide) (by decide), rfl, rfl⟩) (by exact un) (by decide) (by decide) (by decide)
    (by decide) hA keepG (fun _ h => h)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨rsp, rdi, ok, cv, lg, un, mv, a0, b0, bn, al⟩ := SPd0_ok
  refine Eventually.bind (f_malL (c := 12) (r0 := (rBQz 0))
      (fs := [(872, prod 81 94 0), (1144, prod 81 95 0), (1936, prod 1 13 0)]) (Q0 := (fun _ => True))
          (Q := (fun _ => True)) (B := sM3 0) (j := 146) (sz := 544) hp hmal hSr hpre wSPd0 rfl
    (by exact a0) (by exact b0) rfl rfl rfl (by exact bn) id (by exact lg) (by exact un) (by exact mv) (by decide)
        (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by decide) (by decide) (by decide) hA keepG
            (fun _ => rfl)
    (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by exact al)) fun st ⟨g, hA⟩ => ?_
  obtain ⟨ok, wi, a0, b0, bn, bb, ps, bd, al⟩ := SM30_ok
  refine Eventually.bind (f_blkL (c := 12) (r0 := (rBQz 0))
      (fs := [(872, prod 81 94 0), (1144, prod 81 95 0), (1936, prod 1 13 0)]) (Q := (fun _ => True)) (B := sB3 0)
          (j := 146) (sz := 544) hp hpre hS wSM30
    (by simp [stopEntries]) (by exact a0) (by exact b0) (by exact bn) rfl (by exact bb) rfl rfl (by exact ps)
        (by decide) (by exact bd) (by exact ok) (by exact wi) hA rfl (by exact al)) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨ok, wi, cv, lg, un, mv, il, ln, a0, b0, al⟩ := SB30_ok
  refine Eventually.bind (f_constL (c := 12) (r0 := (rBQz 0))
      (fs := [(872, prod 81 94 0), (1144, prod 81 95 0), (1936, prod 1 13 0)]) (Q := (fun _ => True)) (B := sK3 0)
          (p := 50) (rl := 50) (oc := 136) hp hpre hS
    wSB30 (by exact a0) (by exact b0) (by decide) rfl rfl rfl (by exact al) (by exact lg) (by exact ok) (by exact wi)
        (by exact cv) (fun o => if o = 872 then 88 else if o = 1144 then 112 else o) (by exact un) (by decide)
            (by exact mv) (by decide) (by decide)
    (fun _ => rfl) (by decide) (by exact il) (by exact ln) hA) fun st ⟨g, hA⟩ => ?_
  have hA := hA.reP (P' := FS rt σ0 m0 (rBQz 0)
      (memVals 88 #v[prod 81 94 0, prod 81 95 0, constant 0] ++ [(1936, prod 1 13 0)]) [] (fun _ => True) 12)
    ⟨hA.p.1.perm (show List.Perm [(88, prod 81 94 0), (112, prod 81 95 0), (1936, prod 1 13 0),
        (136, constant 0)] _ from
      ((List.Perm.swap (136, constant 0) (1936, prod 1 13 0) []).cons _).cons _), trivial⟩
  obtain ⟨rsp, rdi, rsi, rcx, rdx, v1, v2, v3, ok, cv, un, a0, dg, lg, bn, al, b0⟩ := SK30_ok
  refine Eventually.bind (f_memS (c := 12) (r0 := (rBQz 0)) (vs := #v[prod 81 94 0, prod 81 95 0, constant 0])
      (fA := prod 1 13 0) (ov := 88) (oa := 1936)
    (cnt := 119) (s1 := .lit 0) (s2 := .lit 0) (Q := (fun _ => True)) (B := sDr 0) hp hmem hSm hpre wSK30 rfl
        (by exact a0) (by exact b0) (by exact dg) (by exact lg) (by exact bn) (by exact al) rfl rfl rfl
            (fun _ => rfl) rfl
    (by decide) (by decide) (by decide) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by exact rsi)
        (by exact rcx) (by exact rdx) rfl (by exact v1) (by exact v2) (by exact v3) (by exact un) (by decide)
            (by decide) (by decide)
    (fun _ => ⟨(by decide : (BitVec.ofNat 64 0).toNat ≤ 1),
        (by decide : (BitVec.ofNat 64 0).toNat ≤ 1)⟩) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  obtain ⟨rsp, rdi, rsi, ok, cv, un, a0, bn, al, b0⟩ := SD0_ok
  refine Eventually.bind (f_dropL (c := 12)
      (r0 := { (rBQz 0) with
        fl := some
          ((flSlot 0).memory (prod 1 13 0) 119 #v[prod 81 94 0, prod 81 95 0, constant 0]), fs := [] })
              (fs := memVals 88 #v[prod 81 94 0, prod 81 95 0, constant 0]) (o := 88) (B := sX 0) hp hdrop hSd hpre
    wSD0 rfl (by exact a0) (by exact b0) (by exact bn) (by exact al) rfl rfl rfl (fun _ => rfl) rfl (by decide)
        (by decide) (by exact ok) (by exact cv) (by exact rsp) (by exact rdi) (by exact rsi) (by exact un) (by decide)
    (by decide) (by decide) hA keepG) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  have hF := hA.p.setHz (hz := []) fun _ h => nomatch h
  rw [flSlot0_succ] at hF
  obtain ⟨ok, wi, cv, un, a0, b0, al⟩ := SX0_ok
  exact (f_edgeL (r0 := rBQ 1) (fs := []) (Q := (fun _ => True)) (B := slotH 1) hp hpre hS wSX0 a0 b0
      (by decide) rfl rfl rfl
    (by decide +kernel) ok wi cv un (by decide) (hA.reP ⟨hF, trivial⟩) rfl al).mono
    fun _ ⟨g, h⟩ => .inr ⟨g, h.reP h.p.1⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
