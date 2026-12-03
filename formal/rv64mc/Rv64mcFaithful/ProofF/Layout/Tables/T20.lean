/-
  Rv64mcFaithful.ProofF.Layout.Tables.T20

  **T20 of `tables`** (`GT20`, labels 1647 to 1755): `store[0]`'s second and third summands, `prod(F_PC, V3[0], 0)`
  at `sp + 0x138` and `prod(F_FP, V3[0], 0)` at `sp + 0x150`, each moved to `sp + 0x478`, added into the sum at
  `sp + 0x460` and dropped (`T19.mvStep`), from `CD0` at `k = 1` to `k = 3`.

  ## Main definitions

  * `T20.P20a`, `T20.P20c`, `T20.P20b`: the registers the drops keep
  * `T20.Q`: the state after the second summand

  ## Main results

  * `T20.runsA`, `T20.runsB`: the drops' runs; `T20.tailA`, `T20.tailB`, `T20.segA`, `T20.segB`
  * `gT20`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T19

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

namespace T20

open T19 (SD DJ Runs mvStep mvA osM TK TK.keep TK.regs)

/-- The registers the first drop keeps: the tables' as in `R`, `s8` (the operand's slot), `s9`. -/
def P20a (V : Ent) (R r : Reg → Word) : Prop :=
  r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x24 = sl V.sp 0x478 ∧ r .x25 = sl V.sp 0x150

/-- `P20a` and `s6` (`store[0]`'s fifth summand's slot), from label 1667 on. -/
def P20c (V : Ent) (R r : Reg → Word) : Prop := P20a V R r ∧ r .x22 = sl V.sp 0x520

/-- The registers the second drop keeps (and T21's first): the tables' as in `R`, `s8`, `s6`. -/
def P20b (V : Ent) (R r : Reg → Word) : Prop :=
  r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x24 = sl V.sp 0x478 ∧ r .x22 = sl V.sp 0x520

/-- **After the second summand** (label 1702): the sum of two at `sp + 0x460`, the third to fifth summands at their
slots. -/
def Q (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT bA e2 e3 e4, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bA ++ e2 ++ e3 ++ e4) r M g lv ∧
    TK V r M bK bT ∧ r .x22 = sl V.sp 0x520 ∧ r .x24 = sl V.sp 0x478 ∧ r .x25 = sl V.sp 0x150 ∧
    FormAtH M (sl V.sp 0x460) (formSumRust (dS0.take 2)) bA ∧ FormAtH M (sl V.sp 0x150) (dS0.getD 2 {}) e2 ∧
    FormAtH M (sl V.sp 0x508) (dS0.getD 3 {}) e3 ∧ FormAtH M (sl V.sp 0x520) (dS0.getD 4 {}) e4

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 1665 to 1676**: the summand's length (one) and buffer read, the terms' loop entered. -/
theorem d0A (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h480 : Ms.getMem (sl V.sp 0x480) = ptr)
    (h488 : Ms.getMem (sl V.sp 0x488) = 1#64) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SD V D Ms (P20a V R) B r M g lv)
    (k : ∀ r M g lv, DJ V D Ms (P20c V R) B .x26 .x20 ptr r M g lv → At V 3354 r M) : At V 3330 r M := by
  obtain ⟨hB, ⟨h9, h8⟩, hP, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m480 : M.getMem (V.sp + 1152#64) = ptr := (hK.1 _ (by decide)).trans h480
  have m488 : M.getMem (V.sp + 1160#64) = 1#64 := (hK.1 _ (by decide)).trans h488
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3354, 3378]
  all_goals try exact sl_win hO (by decide)
  · exact absurd (m488.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, ⟨hP, Tactic.rf_get_x22 ..⟩, hK⟩, m480, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m480, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m480, m488, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 1677 to 1688**: the term's monomial freed where its capacity is not zero. -/
theorem d1A (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (P20c V R) (P ++ mb ++ Q) .x26 .x20 ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJ V D Ms (P20c V R) (P ++ Q) .x26 .x20 ptr r M g lv → At V 3350 r M) : At V 3354 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, hP, hK⟩, hrp, h18, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have he0 : r .x18 + 0xfffffffffffffff8#64 = ptr := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h18]; simp only [BitVec.toNat_ofNat]; omega)
  have he8 : r .x18 = ptr + 8#64 := BitVec.eq_of_toNat_eq (by rw [h18, toNat_add_ofNat (by omega)])
  have m0 : M.getMem (r .x18 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 tc := by rw [he0, h0]
  have m8 : M.getMem (r .x18) = tp := by rw [he8, h8]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3350] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (m0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK⟩, hrp, h18, hre⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [m0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x18 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [m0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK2⟩, hrp, h18, hre⟩

set_option rv_sym.heap true in
/-- **Labels 1675 to 1701**: the loop's exit, the terms' buffer freed (its capacity is not zero). -/
theorem d2A (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h478 : Ms.getMem (sl V.sp 0x478) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (P20c V R) (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) .x26 .x20 ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms (P20c V R) (X ++ bn) r M g lv → At V 3404 r M) : At V 3350 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, hP, hK⟩, hrp, h18, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 1144#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h478
  have he : (r .x18 + 40#64).toNat = (r .x20).toNat := by rw [toNat_add_ofNat (by omega), h18, hre]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3354, 3404] with [hL, hnD] using [hFree]
  · exact absurd ((ofNat_eq (by omega) (by decide)).1 (m0.symm.trans hc)) (by omega)
  · exact hB.static
  all_goals
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (M.getMem (V.sp + 1144#64) <<< 5 + M.getMem (V.sp + 1144#64) <<< 3).toNat = 40 * cap := by
      rw [m0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hrp]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hrp])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK2⟩
  · exact absurd (BitVec.eq_of_toNat_eq he) hc

theorem runsA (hO : Ok V L need) (R : Reg → Word) :
    Runs V (P20a V R) (P20c V R) .x26 .x20 3330 3354 3350 3404 :=
  ⟨d0A hO, d1A hO, d2A hO⟩


set_option rv_sym.heap true in
/-- **Labels 1720 to 1730**: the summand's length (one) and buffer read, the terms' loop entered. -/
theorem d0B (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h480 : Ms.getMem (sl V.sp 0x480) = ptr)
    (h488 : Ms.getMem (sl V.sp 0x488) = 1#64) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SD V D Ms (P20b V R) B r M g lv)
    (k : ∀ r M g lv, DJ V D Ms (P20b V R) B .x25 .x20 ptr r M g lv → At V 3462 r M) : At V 3440 r M := by
  obtain ⟨hB, ⟨h9, h8⟩, hP, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m480 : M.getMem (V.sp + 1152#64) = ptr := (hK.1 _ (by decide)).trans h480
  have m488 : M.getMem (V.sp + 1160#64) = 1#64 := (hK.1 _ (by decide)).trans h488
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3462, 3486]
  all_goals try exact sl_win hO (by decide)
  · exact absurd (m488.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK⟩, m480, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m480, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m480, m488, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 1731 to 1742**: the term's monomial freed where its capacity is not zero. -/
theorem d1B (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (P20b V R) (P ++ mb ++ Q) .x25 .x20 ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJ V D Ms (P20b V R) (P ++ Q) .x25 .x20 ptr r M g lv → At V 3458 r M) : At V 3462 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, hP, hK⟩, hrp, h18, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have he0 : r .x18 + 0xfffffffffffffff8#64 = ptr := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h18]; simp only [BitVec.toNat_ofNat]; omega)
  have he8 : r .x18 = ptr + 8#64 := BitVec.eq_of_toNat_eq (by rw [h18, toNat_add_ofNat (by omega)])
  have m0 : M.getMem (r .x18 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 tc := by rw [he0, h0]
  have m8 : M.getMem (r .x18) = tp := by rw [he8, h8]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3458] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (m0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK⟩, hrp, h18, hre⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [m0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x18 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [m0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK2⟩, hrp, h18, hre⟩

set_option rv_sym.heap true in
/-- **Labels 1729 to 1755**: the loop's exit, the terms' buffer freed (its capacity is not zero). -/
theorem d2B (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h478 : Ms.getMem (sl V.sp 0x478) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (P20b V R) (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) .x25 .x20 ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms (P20b V R) (X ++ bn) r M g lv → At V 3512 r M) : At V 3458 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, hP, hK⟩, hrp, h18, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 1144#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h478
  have he : (r .x18 + 40#64).toNat = (r .x20).toNat := by rw [toNat_add_ofNat (by omega), h18, hre]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3462, 3512] with [hL, hnD] using [hFree]
  · exact absurd ((ofNat_eq (by omega) (by decide)).1 (m0.symm.trans hc)) (by omega)
  · exact hB.static
  all_goals
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (M.getMem (V.sp + 1144#64) <<< 5 + M.getMem (V.sp + 1144#64) <<< 3).toNat = 40 * cap := by
      rw [m0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hrp]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hrp])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK2⟩
  · exact absurd (BitVec.eq_of_toNat_eq he) hc

theorem runsB (hO : Ok V L need) (R : Reg → Word) :
    Runs V (P20b V R) (P20b V R) .x25 .x20 3440 3462 3458 3512 :=
  ⟨d0B hO, d1B hO, d2B hO⟩


/-- **Labels 1647 to 1701**: the second summand moved from `sp + 0x138`, added, then dropped, to `Q`. -/
theorem tailA (hO : Ok V L need) {D P : Nat} (hP : D + asP 1 2 ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD0 D 1 r M g lv) {r1 : Reg → Word}
    {M1 : MachineState} (hf : FrameW (SW V osM) M M1) (hcd : M1.code = M.code)
    (a0 : M1.getMem (sl V.sp 0x460) = M.getMem (sl V.sp 0x460))
    (a8 : M1.getMem (sl V.sp 0x468) = M.getMem (sl V.sp 0x468))
    (a16 : M1.getMem (sl V.sp 0x470) = M.getMem (sl V.sp 0x470))
    (h0 : M1.getMem (sl V.sp 0x478) = M.getMem (sl V.sp 0x138))
    (h8 : M1.getMem (sl V.sp 0x480) = M.getMem (sl V.sp 0x140))
    (h16 : M1.getMem (sl V.sp 0x488) = M.getMem (sl V.sp 0x148)) (h2 : r1 .x2 = V.sp) (r8 : r1 .x8 = r .x8)
    (r9 : r1 .x9 = r .x9) (r19 : r1 .x19 = r .x19) (r21 : r1 .x21 = r .x21) (q24 : r1 .x24 = sl V.sp 0x478)
    (r25 : r1 .x25 = r .x25) (h10 : r1 .x10 = sl V.sp 0x460) (h11 : r1 .x11 = sl V.sp 0x478)
    (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx)
    (hpc : pc + 1 = 3330) (k : ∀ r M g lv, Q V (D + asP 1 2) r M g lv → At V 3404 r M) : At V pc r1 M1 := by
  obtain ⟨-, bK, bT, bA, ebs, hB, hAlc, -, h1, -, hKe, hF3, hFa, hlen, hE⟩ := hC
  obtain ⟨e1, e2, e3, e4, rfl⟩ : ∃ e1 e2 e3 e4, ebs = [e1, e2, e3, e4] := by
    match ebs, hlen with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨h25, -⟩ := h1 rfl
  have hF1 : FormAtH M (sl V.sp 0x138) (dS0.getD 1 {}) e1 := hE 0 (by simp)
  have hF2 : FormAtH M (sl V.sp 0x150) (dS0.getD 2 {}) e2 := hE 1 (by simp)
  have hF3' : FormAtH M (sl V.sp 0x508) (dS0.getD 3 {}) e3 := hE 2 (by simp)
  have hF4 : FormAtH M (sl V.sp 0x520) (dS0.getD 4 {}) e4 := hE 3 (by simp)
  have hB' : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bK ++ bT ++ e2 ++ e3 ++ e4) ++ e1 ++ bA) r M g lv :=
    base_perm hB (by t19_perm)
  have hT : TK V r M bK bT := ⟨hAlc, hKe, hF3⟩
  have hA1 : Alc r1 := ⟨r9.trans hAlc.1, r8.trans hAlc.2⟩
  refine mvStep hO (runsA hO r1) (t := ([5, 8], gpowRust (BitVec.ofNat 64 0))) (by decide +kernel) rfl rfl hP hS
    hB' hF1 hf hcd (mvA hO hB.heap.1 hf hFa (fun b hb => hB.heap.2.1.symm.subset (by simp [hb])) a0 a8 a16)
    h0 h8 h16 h2 hA1 h10 h11 h12 h13 hi hc hpc (fun r' h => ?_) fun r' M' g' lv' bufs hB2 hA2 hP2 hF' hK2 => ?_
  · obtain ⟨-, -, -, -, a19, -, a21, -, -, a24, a25, -, -⟩ := h
    exact ⟨a19, a21, a24.trans q24, a25.trans (r25.trans h25)⟩
  obtain ⟨⟨p19, p21, p24, p25⟩, p22⟩ := hP2
  obtain ⟨-, hKe', hF3''⟩ := hT.keep hK2 (by decide) (fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)
    hA2 (p19.trans r19) (p21.trans r21)
  exact k r' M' g' lv' ⟨bK, bT, bufs, e2, e3, e4, base_perm hB2 (by t19_perm), ⟨hA2, hKe', hF3''⟩, p22, p24, p25,
    hF', hK2.form (by decide) (by decide) hF2 fun b hb => by simp only [List.mem_append]; tauto,
    hK2.form (by decide) (by decide) hF3' fun b hb => by simp only [List.mem_append]; tauto,
    hK2.form (by decide) (by decide) hF4 fun b hb => by simp only [List.mem_append]; tauto⟩

/-- **Labels 1702 to 1755**: the third summand moved from `sp + 0x150`, added, then dropped, to `CD0` at
`k = 3`. -/
theorem tailB (hO : Ok V L need) {D P : Nat} (hP : D + asP 2 2 ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q V D r M g lv) {r1 : Reg → Word}
    {M1 : MachineState} (hf : FrameW (SW V osM) M M1) (hcd : M1.code = M.code)
    (a0 : M1.getMem (sl V.sp 0x460) = M.getMem (sl V.sp 0x460))
    (a8 : M1.getMem (sl V.sp 0x468) = M.getMem (sl V.sp 0x468))
    (a16 : M1.getMem (sl V.sp 0x470) = M.getMem (sl V.sp 0x470))
    (h0 : M1.getMem (sl V.sp 0x478) = M.getMem (sl V.sp 0x150))
    (h8 : M1.getMem (sl V.sp 0x480) = M.getMem (sl V.sp 0x158))
    (h16 : M1.getMem (sl V.sp 0x488) = M.getMem (sl V.sp 0x160)) (h2 : r1 .x2 = V.sp) (r8 : r1 .x8 = r .x8)
    (r9 : r1 .x9 = r .x9) (r19 : r1 .x19 = r .x19) (r21 : r1 .x21 = r .x21) (r22 : r1 .x22 = r .x22)
    (q24 : r1 .x24 = sl V.sp 0x478) (h10 : r1 .x10 = sl V.sp 0x460) (h11 : r1 .x11 = sl V.sp 0x478)
    (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx)
    (hpc : pc + 1 = 3440) (k : ∀ r M g lv, V.on CD0 (D + asP 2 2) 3 r M g lv → At V 3512 r M) :
    At V pc r1 M1 := by
  obtain ⟨bK, bT, bA, e2, e3, e4, hB, ⟨hAlc, hKe, hF3⟩, h22, -, -, hFa, hF2, hF3', hF4⟩ := hC
  have hB' : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bK ++ bT ++ e3 ++ e4) ++ e2 ++ bA) r M g lv :=
    base_perm hB (by t19_perm)
  have hT : TK V r M bK bT := ⟨hAlc, hKe, hF3⟩
  have hA1 : Alc r1 := ⟨r9.trans hAlc.1, r8.trans hAlc.2⟩
  refine mvStep hO (runsB hO r1) (t := ([6, 8], gpowRust (BitVec.ofNat 64 0))) (by decide +kernel) rfl rfl hP hS
    hB' hF2 hf hcd (mvA hO hB.heap.1 hf hFa (fun b hb => hB.heap.2.1.symm.subset (by simp [hb])) a0 a8 a16)
    h0 h8 h16 h2 hA1 h10 h11 h12 h13 hi hc hpc (fun r' h => ?_) fun r' M' g' lv' bufs hB2 hA2 hP2 hF' hK2 => ?_
  · obtain ⟨-, -, -, -, a19, -, a21, a22, -, a24, -, -, -⟩ := h
    exact ⟨a19, a21, a24.trans q24, a22.trans (r22.trans h22)⟩
  obtain ⟨p19, p21, p24, p22⟩ := hP2
  obtain ⟨-, hKe', hF3''⟩ := hT.keep hK2 (by decide) (fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)
    hA2 (p19.trans r19) (p21.trans r21)
  refine k r' M' g' lv' ⟨Or.inr (Or.inl rfl), bK, bT, bufs, [e3, e4], base_perm hB2 (by t19_perm), hA2, p24,
    fun h => absurd h (by decide), fun _ => p22, hKe', hF3'', hF', rfl, fun j hj => ?_⟩
  match j, hj with
  | 0, _ => exact hK2.form (by decide) (by decide) hF3' fun b hb => by simp only [List.mem_append]; tauto
  | 1, _ => exact hK2.form (by decide) (by decide) hF4 fun b hb => by simp only [List.mem_append]; tauto
  | j + 2, h => exact absurd h (by simp)

set_option rv_sym.heap true in
/-- **Labels 1647 to 1663**: the second summand's move and `add_scaled`'s arguments. -/
theorem segA (hO : Ok V L need) {D P : Nat} (hP : D + asP 1 2 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD0 D 1 r M g lv)
    (k : ∀ r M g lv, Q V (D + asP 1 2) r M g lv → At V 3404 r M) : At V 3294 r M := by
  obtain ⟨B, hB, h24, h26⟩ : ∃ B, Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ r .x24 = sl V.sp 0x478 ∧
      r .x26 = sl V.sp 0x138 := by
    obtain ⟨-, _, _, _, _, hB, -, h24, h1, -⟩ := hC; exact ⟨_, hB, h24, (h1 rfl).2⟩
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have h24' : r .x24 = V.sp + 1144#64 := h24
  have h26' : r .x26 = V.sp + 312#64 := h26
  have hR := And.intro h2 (And.intro h24' h26')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3329]
  exact tailA hO hP hS hC (by fw_tac) (by simp only [MachineState.code_setMem])
    (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA)
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..)
    (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s101 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1702 to 1718**: the third summand's move and `add_scaled`'s arguments. -/
theorem segB (hO : Ok V L need) {D P : Nat} (hP : D + asP 2 2 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q V D r M g lv)
    (k : ∀ r M g lv, V.on CD0 (D + asP 2 2) 3 r M g lv → At V 3512 r M) : At V 3404 r M := by
  obtain ⟨B, hB, h24, h25⟩ : ∃ B, Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ r .x24 = sl V.sp 0x478 ∧
      r .x25 = sl V.sp 0x150 := by
    obtain ⟨_, _, _, _, _, _, hB, -, -, h24, h25, -⟩ := hC; exact ⟨_, hB, h24, h25⟩
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have h24' : r .x24 = V.sp + 1144#64 := h24
  have h25' : r .x25 = V.sp + 336#64 := h25
  have hR := And.intro h2 (And.intro h24' h25')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3439]
  exact tailB hO hP hS hC (by fw_tac) (by simp only [MachineState.code_setMem])
    (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA)
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..)
    (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s104 (Tactic.rf_get_x1 ..)) rfl k

end T20

open T20 in
theorem gT20 : GT20 := by
  intro V L need hO D hS hk r M g lv hC
  have eD : D + asP 1 2 + asP 2 2 = D + cT20 := by unfold cT20; omega
  refine segA hO (by unfold cT20; omega) hS hC fun r M g lv h => ?_
  refine segB hO (by omega) hS h fun r M g lv h => ?_
  rw [eD] at h
  exact hk r M g lv h

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT20
