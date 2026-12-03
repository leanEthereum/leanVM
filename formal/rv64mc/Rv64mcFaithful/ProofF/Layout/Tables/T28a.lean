/-
  Rv64mcFaithful.ProofF.Layout.Tables.T28a

  **T28's two drops** (labels 2368 to 2403 and 2422 to 2457): the inlined drop of a one-term `Form` at `sp + 0x460`,
  as T27's (its term's monomial freed where its capacity is not zero, then its terms' buffer), stated once over the
  three executor runs and instantiated at both sites.

  ## Main definitions

  * `T28.Runs`: the drop's three runs, from its entry, its term's body and its back-edge

  ## Main results

  * `T28.drop`: a drop of a one-term `Form` at `sp + 0x460`, from its runs
  * `T28.runsA`, `T28.runsB`: the runs at labels 2368 and 2422
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T27

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

namespace T28

open T27

/-- **The drop of the one-term `Form` at `sp + 0x460` as three executor runs** (T27's `d0`, `d1`, `d2`): from the
entry `a` into the terms' loop at `b`, from `b` past the term's monomial to the back-edge `c`, from `c` past the terms'
buffer to `e`. -/
structure Runs (V : Ent) (a b c e : Nat) : Prop where
  d0 : ∀ {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {B : List Hole} {ptr : Word},
    ptr.toNat + 48 < 2 ^ 64 → Ms.getMem (sl V.sp 0x468) = ptr → Ms.getMem (sl V.sp 0x470) = 1#64 →
    ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}, SD V D Ms Rk B r M g lv →
    (∀ r M g lv, DJ V D Ms Rk B ptr r M g lv → At V b r M) → At V a r M
  d1 : ∀ {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {P Q mb : List Hole} {ptr tp : Word} {tc : Nat},
    0x20000000 ≤ ptr.toNat → ptr.toNat + 16 ≤ 0x78000000 → ptr.toNat % 8 = 0 → tp.toNat + 8 * tc < 2 ^ 64 →
    BufH tp (8 * tc) mb → ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole},
    DJ V D Ms Rk (P ++ mb ++ Q) ptr r M g lv → M.getMem ptr = BitVec.ofNat 64 tc → M.getMem (ptr + 8#64) = tp →
    (∀ r M g lv, DJ V D Ms Rk (P ++ Q) ptr r M g lv → At V c r M) → At V b r M
  d2 : ∀ {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {X bn : List Hole} {ptr : Word} {cap : Nat},
    1 ≤ cap → ptr.toNat + 40 * cap < 2 ^ 64 → Ms.getMem (sl V.sp 0x460) = BitVec.ofNat 64 cap →
    ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole},
    DJ V D Ms Rk (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) ptr r M g lv →
    (∀ r M g lv, SD V D Ms Rk (X ++ bn) r M g lv → At V e r M) → At V c r M

variable {V : Ent} {L : Link} {need : Nat}

/-- **A drop of the one-term `Form` at `sp + 0x460`**, its blocks `bs` between `X` and `Y`: `Base` without them,
the allocator's and the tables' registers, the frame and the other blocks' words kept. -/
theorem drop (hO : Ok V L need) {a b c e : Nat} (hR : Runs V a b c e) {D : Nat} {X Y bs : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (X ++ bs ++ Y) r M g lv) (hA : Alc r) {f : Form}
    {t : List Nat × LeanVM.Parameters.E} (hF : FormAtH M (sl V.sp 0x460) f bs) (ht : f.terms = [t])
    (k : ∀ r' M' g' lv', SD V D M r (X ++ Y) r' M' g' lv' → At V e r' M') : At V a r M := by
  obtain ⟨cap, ptr, tc, tp, mb, hc0, hp8, hl1, hc1, hcap, hw, rfl, hm0, hm8, htw, hmb⟩ := one_termG hF ht
  rw [sl_add8] at hp8
  rw [show sl V.sp 0x460 + 16#64 = sl V.sp 0x470 from addN _ _ _] at hl1
  have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨p1', p2', -, p4'⟩ := blk_bd hO hB.heap.1 hbl
  simp only at p1' p2' p4'
  have hal := le_alignSize' (40 * cap)
  refine hR.d0 (by omega) hp8 hl1 ⟨hB, hA, rfl, rfl, rfl, Kp.refl _ _⟩ fun r1 M1 g1 lv1 hJ => ?_
  have hm : ∀ {lv' : List Hole} {M' : MachineState}, Kp V lv' M M' →
      (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv' → ∀ o, o < 40 →
      M'.getMem (ptr + BitVec.ofNat 64 o) = M.getMem (ptr + BitVec.ofNat 64 o) := fun hK hh o ho =>
    hK.2 _ hh _ (by
      have := toNat_add_ofNat (a := ptr) (k := o) (by omega)
      simp only [Hole.Mem, Hole.stop, this]; omega)
  refine hR.d1 (P := X ++ [⟨ptr.toNat, alignSize (40 * cap)⟩]) (Q := Y) p1' (by omega) p4' htw hmb
    (by simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hJ)
    (by rw [← hm0]; simpa using hm hJ.1.2.2.2.2.2 (hJ.1.1.heap.2.1.symm.subset (by simp)) 0 (by decide))
    (by rw [← hm8]; exact hm hJ.1.2.2.2.2.2 (hJ.1.1.heap.2.1.symm.subset (by simp)) 8 (by decide))
    fun r2 M2 g2 lv2 hJ2 => ?_
  exact hR.d2 (X := X) hc1 hw hc0
    (by simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hJ2) k

set_option rv_sym.heap true in
/-- **Labels 2368 to 2376**: the summand's length (one) and buffer read, the terms' loop entered. -/
theorem d0A (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h468 : Ms.getMem (sl V.sp 0x468) = ptr) (h470 : Ms.getMem (sl V.sp 0x470) = 1#64)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hS : SD V D Ms Rk B r M g lv)
    (k : ∀ r M g lv, DJ V D Ms Rk B ptr r M g lv → At V 4758 r M) : At V 4736 r M := by
  obtain ⟨hB, ⟨h9, h8⟩, h18, h19, h21, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m468 : M.getMem (V.sp + 1128#64) = ptr := (hK.1 _ (by decide)).trans h468
  have m470 : M.getMem (V.sp + 1136#64) = 1#64 := (hK.1 _ (by decide)).trans h470
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4758, 4782]
  all_goals try exact sl_win hO (by decide)
  · exact absurd (m470.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK⟩, m468, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m468, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m468, m470, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 2379 to 2390**: the term's monomial freed where its capacity is not zero. -/
theorem d1A (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hS : DJ V D Ms Rk (P ++ mb ++ Q) ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJ V D Ms Rk (P ++ Q) ptr r M g lv → At V 4754 r M) : At V 4758 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have he0 : r .x22 + 0xfffffffffffffff8#64 = ptr := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h22]; simp only [BitVec.toNat_ofNat]; omega)
  have he8 : r .x22 = ptr + 8#64 := BitVec.eq_of_toNat_eq (by rw [h22, toNat_add_ofNat (by omega)])
  have m0 : M.getMem (r .x22 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 tc := by rw [he0, h0]
  have m8 : M.getMem (r .x22) = tp := by rw [he8, h8]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4754] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (m0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [m0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x22 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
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
    exact k _ _ _ _ ⟨⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK2⟩, h20, h22,
      h23⟩

set_option rv_sym.heap true in
/-- **Labels 2377 to 2403**: the loop's exit, the terms' buffer freed (its capacity is not zero), to label 2404. -/
theorem d2A (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h460 : Ms.getMem (sl V.sp 0x460) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms Rk (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms Rk (X ++ bn) r M g lv → At V 4808 r M) : At V 4754 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 1120#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h460
  have he : (r .x22 + 40#64).toNat = (r .x23).toNat := by rw [toNat_add_ofNat (by omega), h22, h23]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4758, 4808] with [hL, hnD] using [hFree]
  · exact absurd ((ofNat_eq (by omega) (by decide)).1 (m0.symm.trans hc)) (by omega)
  · exact hB.static
  all_goals
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (M.getMem (V.sp + 1120#64) <<< 5 + M.getMem (V.sp + 1120#64) <<< 3).toNat = 40 * cap := by
      rw [m0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h20]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h20])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK2⟩
  · exact absurd (BitVec.eq_of_toNat_eq he) hc

set_option rv_sym.heap true in
/-- **Labels 2422 to 2430**: the summand's length (one) and buffer read, the terms' loop entered. -/
theorem d0B (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h468 : Ms.getMem (sl V.sp 0x468) = ptr) (h470 : Ms.getMem (sl V.sp 0x470) = 1#64)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hS : SD V D Ms Rk B r M g lv)
    (k : ∀ r M g lv, DJ V D Ms Rk B ptr r M g lv → At V 4866 r M) : At V 4844 r M := by
  obtain ⟨hB, ⟨h9, h8⟩, h18, h19, h21, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m468 : M.getMem (V.sp + 1128#64) = ptr := (hK.1 _ (by decide)).trans h468
  have m470 : M.getMem (V.sp + 1136#64) = 1#64 := (hK.1 _ (by decide)).trans h470
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4866, 4890]
  all_goals try exact sl_win hO (by decide)
  · exact absurd (m470.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK⟩, m468, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m468, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m468, m470, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 2433 to 2444**: the term's monomial freed where its capacity is not zero. -/
theorem d1B (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hS : DJ V D Ms Rk (P ++ mb ++ Q) ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJ V D Ms Rk (P ++ Q) ptr r M g lv → At V 4862 r M) : At V 4866 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have he0 : r .x22 + 0xfffffffffffffff8#64 = ptr := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h22]; simp only [BitVec.toNat_ofNat]; omega)
  have he8 : r .x22 = ptr + 8#64 := BitVec.eq_of_toNat_eq (by rw [h22, toNat_add_ofNat (by omega)])
  have m0 : M.getMem (r .x22 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 tc := by rw [he0, h0]
  have m8 : M.getMem (r .x22) = tp := by rw [he8, h8]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4862] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (m0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [m0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x22 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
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
    exact k _ _ _ _ ⟨⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK2⟩, h20, h22,
      h23⟩

set_option rv_sym.heap true in
/-- **Labels 2431 to 2457**: the loop's exit, the terms' buffer freed (its capacity is not zero), to `CJ2`. -/
theorem d2B (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h460 : Ms.getMem (sl V.sp 0x460) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms Rk (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms Rk (X ++ bn) r M g lv → At V 4916 r M) : At V 4862 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 1120#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h460
  have he : (r .x22 + 40#64).toNat = (r .x23).toNat := by rw [toNat_add_ofNat (by omega), h22, h23]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4866, 4916] with [hL, hnD] using [hFree]
  · exact absurd ((ofNat_eq (by omega) (by decide)).1 (m0.symm.trans hc)) (by omega)
  · exact hB.static
  all_goals
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (M.getMem (V.sp + 1120#64) <<< 5 + M.getMem (V.sp + 1120#64) <<< 3).toNat = 40 * cap := by
      rw [m0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h20]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h20])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK2⟩
  · exact absurd (BitVec.eq_of_toNat_eq he) hc

theorem runsA (hO : Ok V L need) : Runs V 4736 4758 4754 4808 :=
  ⟨d0A hO, d1A hO, d2A hO⟩

theorem runsB (hO : Ok V L need) : Runs V 4844 4866 4862 4916 :=
  ⟨d0B hO, d1B hO, d2B hO⟩

end T28

end Rv64mc.ProofF.Layout.Tables
