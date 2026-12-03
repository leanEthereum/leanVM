/-
  Rv64mcFaithful.ProofF.Layout.Tables.T11

  **T11 of `tables`** (`GT11`, labels 574 to 598 for cell 0 and 859 to 880 past it, then 881 to 894 and 1088 to
  1092): side 1's prefix dropped after `counted`: `constant(GEN)`'s term 0 monomial and terms' buffer, then the
  address's, each terms' buffer of capacity one.

  ## Main definitions

  * `SB`, `SC`: the state while the constant's blocks are freed, and while the address's are

  ## Main results

  * `gT11`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T9a

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link)

/-- **While the constant's blocks are freed**: the blocks `B`, the registers the rest reads, the constant's terms'
buffer in `s7`, the address's in `s6`, the words kept against `Ms`. -/
def SB (V : Ent) (D c : Nat) (Ms : MachineState) (B : List Hole) (kp ap : Word) (r : Reg → Word) (M : MachineState)
    (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ Alc r ∧ r .x18 = 1#64 ∧ r .x19 = BitVec.ofNat 64 c ∧
    r .x27 = sl V.sp 0x520 ∧ (c ≠ 0 → r .x24 = 2#64 ∧ r .x25 = 8#64) ∧ r .x23 = kp ∧ r .x22 = ap ∧ Kp V lv Ms M

/-- **While the address's blocks are freed**: the loop registers back, the address's terms' buffer in `s6`. -/
def SC (V : Ent) (D c : Nat) (Ms : MachineState) (B : List Hole) (ap : Word) (r : Reg → Word) (M : MachineState)
    (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ LoopRegs V.sp r ∧ r .x19 = BitVec.ofNat 64 c ∧ r .x22 = ap ∧
    Kp V lv Ms M

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 574 to 584**: the constant's term 0 monomial freed where its capacity is not zero. -/
theorem b1z (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {P Q mb : List Hole} {kp ap tp : Word} {tc : Nat}
    (hk1 : 0x20000000 ≤ kp.toNat) (hk2 : kp.toNat + 16 ≤ 0x78000000) (hk3 : kp.toNat % 8 = 0)
    (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SB V D c Ms (P ++ mb ++ Q) kp ap r M g lv) (h0 : M.getMem kp = BitVec.ofNat 64 tc)
    (h8 : M.getMem (kp + 8#64) = tp)
    (k : ∀ r M g lv, SB V D c Ms (P ++ Q) kp ap r M g lv → At V 1170 r M) : At V 1148 r M := by
  obtain ⟨hB, ⟨h9, h8'⟩, h18, h19, h27, h45, rfl, h22, hK⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1170] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (h0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h27, h45, rfl, h22, hK⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [h0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x23) <<< 3).toNat = 8 * tc := by
      rw [h0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h27, h45, rfl, h22, hK2⟩

set_option rv_sym.heap true in
/-- **Labels 859 to 869**: the constant's term 0 monomial freed where its capacity is not zero. -/
theorem b1s (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {P Q mb : List Hole} {kp ap tp : Word} {tc : Nat}
    (hk1 : 0x20000000 ≤ kp.toNat) (hk2 : kp.toNat + 16 ≤ 0x78000000) (hk3 : kp.toNat % 8 = 0)
    (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SB V D c Ms (P ++ mb ++ Q) kp ap r M g lv) (h0 : M.getMem kp = BitVec.ofNat 64 tc)
    (h8 : M.getMem (kp + 8#64) = tp)
    (k : ∀ r M g lv, SB V D c Ms (P ++ Q) kp ap r M g lv → At V 1740 r M) : At V 1718 r M := by
  obtain ⟨hB, ⟨h9, h8'⟩, h18, h19, h27, h45, rfl, h22, hK⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1740] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (h0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h27, h45, rfl, h22, hK⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [h0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x23) <<< 3).toNat = 8 * tc := by
      rw [h0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h27, h45, rfl, h22, hK2⟩

set_option rv_sym.heap true in
/-- **Labels 585 to 598**: the constant's terms' buffer freed, `s8 = 2` and `s9 = 8` set; to the address's
monomial, or past it. -/
theorem b2z (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {P amb : List Hole} {kp ap atp : Word} {atc : Nat}
    (ha1 : 0x20000000 ≤ ap.toNat) (ha2 : ap.toNat + 16 ≤ 0x78000000) (ha3 : ap.toNat % 8 = 0)
    (ha0 : Ms.getMem ap = BitVec.ofNat 64 atc) (hatw : atp.toNat + 8 * atc < 2 ^ 64)
    (hamb : BufH atp (8 * atc) amb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SB V D c Ms (P ++ ⟨kp.toNat, alignSize 40⟩ :: (amb ++ [⟨ap.toNat, alignSize 40⟩])) kp ap r M g lv)
    (kS : ∀ r M g lv, SC V D c Ms (P ++ amb ++ [⟨ap.toNat, alignSize 40⟩]) ap r M g lv →
      r .x13 = BitVec.ofNat 64 atc → atc ≠ 0 → At V 1762 r M)
    (kZ : ∀ r M g lv, SC V D c Ms (P ++ [⟨ap.toNat, alignSize 40⟩]) ap r M g lv → At V 1780 r M) :
    At V 1170 r M := by
  obtain ⟨hB, ⟨h9, h8'⟩, h18, h19, h27, h45, rfl, rfl, hK⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨(r .x23).toNat, alignSize 40⟩
  have hbl : (⟨(r .x23).toNat, alignSize 40⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1762, 1780] with [hL, hnD] using [hFree]
  · exact hB.static
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl
  all_goals
    obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨(r .x23).toNat, alignSize 40⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15
      hret1_17
    have hB3 := base_perm hB2 (erase_mid.trans (by rw [List.append_assoc]))
      (B' := P ++ amb ++ [⟨(r .x22).toNat, alignSize 40⟩])
    have hal := le_alignSize' 40
    have hne : r .x22 ≠ 2684362760#64 := fun h => by
      have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h'; omega
    have hm := (MachineState.getMem_setMem_ne hne).symm.trans
      ((hK2.2 ⟨(r .x22).toNat, alignSize 40⟩ (hB3.heap.2.1.symm.subset (by simp)) (r .x22)
      (by simp only [Hole.Mem, Hole.stop]; omega)).trans ha0)
  · exact kS _ _ _ _ ⟨{ hB3 with hsp := rfl }, ⟨⟨rfl, rfl⟩, h18, rfl, rfl, h27⟩, h19, rfl, hK2⟩ hm
      (fun e => hc (by rw [hm, e]))
  · obtain rfl : atc = 0 := (ofNat_eq (by omega) (by decide)).1 (hm.symm.trans hc)
    rw [show amb = [] from BufH.zero (by simpa using hamb), List.append_nil] at hB3
    exact kZ _ _ _ _ ⟨{ hB3 with hsp := rfl }, ⟨⟨rfl, rfl⟩, h18, rfl, rfl, h27⟩, h19, rfl, hK2⟩


set_option rv_sym.heap true in
/-- **Labels 870 to 880**: the constant's terms' buffer freed; to the address's monomial, or past it. -/
theorem b2s (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {P amb : List Hole} {kp ap atp : Word} {atc : Nat}
    (hc0 : c ≠ 0) (ha1 : 0x20000000 ≤ ap.toNat) (ha2 : ap.toNat + 16 ≤ 0x78000000) (ha3 : ap.toNat % 8 = 0)
    (ha0 : Ms.getMem ap = BitVec.ofNat 64 atc) (hatw : atp.toNat + 8 * atc < 2 ^ 64)
    (hamb : BufH atp (8 * atc) amb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SB V D c Ms (P ++ ⟨kp.toNat, alignSize 40⟩ :: (amb ++ [⟨ap.toNat, alignSize 40⟩])) kp ap r M g lv)
    (kS : ∀ r M g lv, SC V D c Ms (P ++ amb ++ [⟨ap.toNat, alignSize 40⟩]) ap r M g lv →
      r .x13 = BitVec.ofNat 64 atc → atc ≠ 0 → At V 1762 r M)
    (kZ : ∀ r M g lv, SC V D c Ms (P ++ [⟨ap.toNat, alignSize 40⟩]) ap r M g lv → At V 1780 r M) :
    At V 1740 r M := by
  obtain ⟨hB, ⟨h9, h8'⟩, h18, h19, h27, h45, rfl, rfl, hK⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨(r .x23).toNat, alignSize 40⟩
  have hbl : (⟨(r .x23).toNat, alignSize 40⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1762, 1780] with [hL, hnD] using [hFree]
  · exact hB.static
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl
  all_goals
    obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨(r .x23).toNat, alignSize 40⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15
      hret1_17
    have hB3 := base_perm hB2 (erase_mid.trans (by rw [List.append_assoc]))
      (B' := P ++ amb ++ [⟨(r .x22).toNat, alignSize 40⟩])
    have hal := le_alignSize' 40
    have hne : r .x22 ≠ 2684362760#64 := fun h => by
      have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h'; omega
    have hm := (MachineState.getMem_setMem_ne hne).symm.trans
      ((hK2.2 ⟨(r .x22).toNat, alignSize 40⟩ (hB3.heap.2.1.symm.subset (by simp)) (r .x22)
      (by simp only [Hole.Mem, Hole.stop]; omega)).trans ha0)
  · obtain rfl : atc = 0 := (ofNat_eq (by omega) (by decide)).1 (hm.symm.trans hc)
    rw [show amb = [] from BufH.zero (by simpa using hamb), List.append_nil] at hB3
    exact kZ _ _ _ _ ⟨{ hB3 with hsp := rfl }, ⟨⟨rfl, rfl⟩, h18, (h45 hc0).1, (h45 hc0).2, h27⟩, h19, rfl, hK2⟩
  · exact kS _ _ _ _ ⟨{ hB3 with hsp := rfl }, ⟨⟨rfl, rfl⟩, h18, (h45 hc0).1, (h45 hc0).2, h27⟩, h19, rfl, hK2⟩ hm
      (fun e => hc (by rw [hm, e]))


set_option rv_sym.heap true in
/-- **Labels 881 to 889**: the address's term 0 monomial freed, its capacity (not zero) in `a3`. -/
theorem b3 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {P amb : List Hole} {ap atp : Word} {atc : Nat}
    (ha1 : 0x20000000 ≤ ap.toNat) (ha2 : ap.toNat + 16 ≤ 0x78000000) (ha3 : ap.toNat % 8 = 0)
    (ha8 : Ms.getMem (ap + 8#64) = atp) (hatw : atp.toNat + 8 * atc < 2 ^ 64) (hamb : BufH atp (8 * atc) amb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SC V D c Ms (P ++ amb ++ [⟨ap.toNat, alignSize 40⟩]) ap r M g lv) (h13 : r .x13 = BitVec.ofNat 64 atc)
    (hne : atc ≠ 0)
    (k : ∀ r M g lv, SC V D c Ms (P ++ [⟨ap.toNat, alignSize 40⟩]) ap r M g lv → At V 1780 r M) :
    At V 1762 r M := by
  obtain ⟨hB, hLR, h19, rfl, hK⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨atp.toNat, alignSize (8 * atc)⟩
  have hal := le_alignSize' 40
  have h8 : M.getMem (r .x22 + 8#64) = atp := (hK.2 ⟨(r .x22).toNat, alignSize 40⟩
    (hB.heap.2.1.symm.subset (by simp)) _ (by
      simp only [Hole.Mem, Hole.stop]; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)).trans ha8
  have hbb := buf_blk (sz := 8) hamb (by decide) hne
  subst hbb
  have hbl : (⟨atp.toNat, alignSize (8 * atc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
  simp only at b2
  have hal' := le_alignSize' (8 * atc)
  have hsh : (r .x13 <<< 3).toNat = 8 * atc := by
    rw [h13, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1780] with [hL, hnD] using [hFree]
  · exact hB.static
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨atp.toNat, alignSize (8 * atc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨atp.toNat, alignSize (8 * atc)⟩ : Hole)] ++ [⟨(r .x22).toNat, alignSize 40⟩] =
      P ++ ⟨atp.toNat, alignSize (8 * atc)⟩ :: [⟨(r .x22).toNat, alignSize 40⟩] by simp] at hB2
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, rfl, hK2⟩

set_option rv_sym.heap true in
/-- **Labels 890 to 894 and 1088 to 1092**: the address's terms' buffer freed, to `HV`. -/
theorem b4 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF bv : List Hole} (hk : Keep V 1 c Ms bF bv)
    {ap : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SC V D c Ms (bF ++ bv ++ [⟨ap.toNat, alignSize 40⟩]) ap r M g lv) (k : From V (V.on HV D 1 c) 2186) :
    At V 1780 r M := by
  obtain ⟨hB, hLR, h19, rfl, hK⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨(r .x22).toNat, alignSize 40⟩
  have hbl : (⟨(r .x22).toNat, alignSize 40⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2186] with [hL, hnD] using [hFree]
  · exact hB.static
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨(r .x22).toNat, alignSize 40⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show bF ++ bv ++ [(⟨(r .x22).toNat, alignSize 40⟩ : Hole)] =
      (bF ++ bv) ++ ⟨(r .x22).toNat, alignSize 40⟩ :: [] by simp] at hB2
    have hB3 := base_perm hB2 erase_mid
    rw [List.append_nil] at hB3
    generalize m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11) = M2 at hB3 hK2 ⊢
    exact k _ _ _ _ (hv_of hk { hB3 with hsp := rfl } hK2 ⟨⟨rfl, rfl⟩, hLR.2⟩ h19)

/-- **The blocks of `CC1`'s cut, in the order T11 frees them.** -/
theorem perm11 (bF bv mb amb : List Hole) (kb ab : Hole) :
    (bF ++ (bv ++ kb :: mb ++ ab :: amb)).Perm (bF ++ bv ++ mb ++ kb :: (amb ++ [ab])) := by
  rw [List.perm_iff_count]; intro a
  simp only [List.count_append, List.count_cons, List.count_nil]; omega

theorem gT11 : GT11 := by
  intro V L need hO D c k r M g lv hC
  obtain ⟨bv, bk, ba, ⟨hs, hcc, bF, hB, hAlc, h18, h19, hF, hSS, hLT, hST⟩, h27, h45, hV, hk, hk1, h23, ha, ha1,
    h22⟩ := hC
  obtain ⟨kp, tc, tp, mb, hkp, rfl, h0, h8, htw, htb⟩ := one_term hk rfl hk1
  obtain ⟨ap, atc, atp, amb, hap, rfl, ha0, ha8, hatw, hatb⟩ := one_term ha (t := _) rfl ha1
  rw [sl_add8] at hkp hap
  have hal := le_alignSize' 40
  obtain ⟨k1, k2, -, k4⟩ := blk_bd hO hB.heap.1 (b := ⟨kp.toNat, alignSize 40⟩)
    (hB.heap.2.1.symm.subset (by simp))
  obtain ⟨a1, a2, -, a4⟩ := blk_bd hO hB.heap.1 (b := ⟨ap.toNat, alignSize 40⟩)
    (hB.heap.2.1.symm.subset (by simp))
  simp only at k1 k2 k4 a1 a2 a4
  have hK : Keep V 1 c M bF bv := ⟨hs, hcc, hF, hSS, hLT, hST, hV⟩
  have kD : ∀ r' M' g' lv', SC V D c M (bF ++ bv ++ [⟨ap.toNat, alignSize 40⟩]) ap r' M' g' lv' →
      At V 1780 r' M' := fun r' M' g' lv' hS => b4 hO hK hS k
  have kA : ∀ r' M' g' lv', SC V D c M (bF ++ bv ++ amb ++ [⟨ap.toNat, alignSize 40⟩]) ap r' M' g' lv' →
      r' .x13 = BitVec.ofNat 64 atc → atc ≠ 0 → At V 1762 r' M' :=
    fun r' M' g' lv' hS h13 hne => b3 hO a1 (by omega) a4 ha8 hatw hatb hS h13 hne kD
  have hS : SB V D c M (bF ++ bv ++ mb ++ ⟨kp.toNat, alignSize 40⟩ :: (amb ++ [⟨ap.toNat, alignSize 40⟩])) kp ap r
      M g lv := ⟨base_perm hB (perm11 _ _ _ _ _ _), hAlc, h18, h19, h27, h45, h23.trans hkp, h22.trans hap,
        Kp.refl _ _⟩
  by_cases hc0 : c = 0
  · subst hc0
    exact b1z hO k1 (by omega) k4 htw htb hS h0 h8 fun r' M' g' lv' hS' =>
      b2z hO a1 (by omega) a4 ha0 hatw hatb hS' kA kD
  · rw [show cc1Pc c = 1718 by simp [cc1Pc, hc0]]
    exact b1s hO k1 (by omega) k4 htw htb hS h0 h8 fun r' M' g' lv' hS' =>
      b2s hO hc0 a1 (by omega) a4 ha0 hatw hatb hS' kA kD

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT11
