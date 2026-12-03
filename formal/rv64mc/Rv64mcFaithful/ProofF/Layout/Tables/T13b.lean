/-
  Rv64mcFaithful.ProofF.Layout.Tables.T13b

  **T13b of `tables`** (`GT13b`, labels 738 to 805): side 1 past cell 0, `memory_if`'s counter, second `+`: the
  right operand `prod(flag, count, 1)` at `sp + 0x538` dropped (its monomial, then its terms' buffer of 40 bytes),
  `prod(flag, count, 0)` built inline in its place (its monomial `[flag, count]` in 16 bytes, its one-term buffer of
  40 bytes with `E::ONE`, both through the inlined `GlobalAlloc::alloc`, `halt` on `Err`, the part's stop), then
  added into the counter at `sp + 0xf0` (`addScaled_call`), to `CM2`.

  ## Main definitions

  * `T13.DS`: the state while the right operand is dropped
  * `T13.A8`: the state after the new monomial (label 776)

  ## Main results

  * in `T13`: `pre_keep`, `d1`, `d2`, `segE`, `tailB`, `finD`, `segF`
  * `gT13b`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T13a

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T13

/-- The counter after the first `+`. -/
abbrev F1 (c : Nat) : Form := addRust (colRust (kCount 1 c) 0) (prodRust (kFlag c) (kCount 1 c) 1)

/-- **While the right operand is dropped**: its blocks still live in `X`, its terms' buffer in `s7`. -/
def DS (V : Ent) (D c : Nat) (bF bv ba bc X : List Hole) (ap kp : Word) (r : Reg → Word) (M : MachineState)
    (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ (bv ++ ba ++ bc) ++ X) r M g lv ∧ EK V c bF bv ba ap M ∧
    FormAtH M (sl V.sp 0xf0) (F1 c) bc ∧ Alc r ∧ r .x18 = 1#64 ∧ r .x19 = BitVec.ofNat 64 c ∧
    r .x20 = BitVec.ofNat 64 (kCount 1 c) ∧ r .x21 = BitVec.ofNat 64 (kFlag c) ∧ r .x22 = ap ∧ r .x23 = kp ∧
    r .x26 = BitVec.ofNat 64 (kCount 1 c)

/-- **After the new monomial** (label 776): `[flag, count]` in the new block at `s8`, the loop's `s9` and `s11`
set. -/
def A8 (V : Ent) (D c : Nat) (bF bv ba bc : List Hole) (ap : Word) (r : Reg → Word) (M : MachineState)
    (g : LHeap) (lv : List Hole) : Prop :=
  ∃ q : Word, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16)
      (bF ++ (bv ++ ba ++ bc) ++ [] ++ [⟨q.toNat, alignSize 16⟩]) r M g lv ∧
    EK V c bF bv ba ap M ∧ FormAtH M (sl V.sp 0xf0) (F1 c) bc ∧ Alc r ∧ r .x18 = 1#64 ∧
    r .x19 = BitVec.ofNat 64 c ∧ r .x22 = ap ∧ r .x26 = BitVec.ofNat 64 (kCount 1 c) ∧ r .x24 = q ∧
    r .x25 = 8#64 ∧ r .x27 = sl V.sp 0x520 ∧ M.getMem q = BitVec.ofNat 64 (kFlag c) ∧
    M.getMem (q + 8#64) = BitVec.ofNat 64 (kCount 1 c)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The counter after the first `+` has two terms**: `[count]` and `[min, max]` differ in length. -/
theorem f1_len (c : Nat) : (F1 c).terms.length = 2 := by
  show (addTermRust [([kCount 1 c], gpowRust (BitVec.ofNat 64 0))] [min (kFlag c) (kCount 1 c),
    max (kFlag c) (kCount 1 c)] (1 * gpowRust (BitVec.ofNat 64 1))).length = 2
  unfold addTermRust
  have hp := partitionPointRust_le [([kCount 1 c], gpowRust (BitVec.ofNat 64 0))]
    (fun t => decide (t.1 < [min (kFlag c) (kCount 1 c), max (kFlag c) (kCount 1 c)]))
  generalize partitionPointRust _ _ = i at *
  simp only [List.length_cons, List.length_nil] at hp
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp

/-- `E::ONE`'s limbs. -/
theorem limbs_gpow0 : limbs (gpowRust (BitVec.ofNat 64 0)) = (1#64, 0#64) := by
  rw [limbs_gpowRust, ePow, ePowLoop]; exact (ite_eq_left rfl).trans rfl

theorem mem_pre {bF bv ba bc X : List Hole} {b : Hole} (hb : b ∈ bF ++ bv ++ ba) :
    b ∈ bF ++ (bv ++ ba ++ bc) ++ X := by
  simp only [List.mem_append] at hb ⊢; tauto

theorem mem_bc {bF bv ba bc X : List Hole} {b : Hole} (hb : b ∈ bc) : b ∈ bF ++ (bv ++ ba ++ bc) ++ X := by
  simp [hb]

/-- **`EK` and the counter kept** by a free, whose `Kp` keeps the blocks still in use. -/
theorem pre_keep {D c : Nat} {bF bv ba bc X : List Hole} {ap : Word} {r : Reg → Word} {Ms M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ (bv ++ ba ++ bc) ++ X) r M g lv)
    (hK : Kp V lv Ms M) (hE : EK V c bF bv ba ap Ms) {f : Form} (hF : FormAtH Ms (sl V.sp 0xf0) f bc) :
    EK V c bF bv ba ap M ∧ FormAtH M (sl V.sp 0xf0) f bc := by
  have hl : ∀ b ∈ bF ++ (bv ++ ba ++ bc) ++ X, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  exact ⟨hE.keep (hK.kpO 0x538 24) (.inr ⟨le_refl _, by decide⟩) fun b hb => hl b (mem_pre hb),
    (hK.kpO 0x538 24).form (by decide) (by decide) hF fun b hb => hl b (mem_bc hb)⟩

set_option rv_sym.heap true in
/-- **Labels 738 to 748**: the right operand's monomial freed where its capacity is not zero. -/
theorem d1 (hO : Ok V L need) {D c : Nat} {bF bv ba bc mb : List Hole} {ap kp tp : Word} {tc : Nat}
    (hk1 : 0x20000000 ≤ kp.toNat) (hk2 : kp.toNat + 16 ≤ 0x78000000) (hk3 : kp.toNat % 8 = 0)
    (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DS V D c bF bv ba bc ([⟨kp.toNat, alignSize 40⟩] ++ mb) ap kp r M g lv)
    (h0 : M.getMem kp = BitVec.ofNat 64 tc) (h8 : M.getMem (kp + 8#64) = tp)
    (k : ∀ r M g lv, DS V D c bF bv ba bc [⟨kp.toNat, alignSize 40⟩] ap kp r M g lv → At V 1498 r M) :
    At V 1476 r M := by
  obtain ⟨hB, hE, hF, ⟨h9, h8'⟩, h18, h19, h20, h21, h22, rfl, h26⟩ := hS
  rw [← List.append_assoc] at hB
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
  rv_symTH hp stop [1498] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (h0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨{ hB with hsp := rfl }, hE, hF, ⟨rfl, rfl⟩, h18, h19, h20, h21, h22, rfl, h26⟩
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
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) (Kp.refl lv M)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    have hB3 := base_perm hB2 (B' := bF ++ (bv ++ ba ++ bc) ++ [⟨(r .x23).toNat, alignSize 40⟩])
      (erase_mid.trans (.of_eq (List.append_nil _)))
    obtain ⟨hE', hF'⟩ := pre_keep hB3 hK2 hE hF
    exact k _ _ _ _ ⟨{ hB3 with hsp := rfl }, hE', hF', ⟨rfl, rfl⟩, h18, h19, h20, h21, h22, rfl, h26⟩

set_option rv_sym.heap true in
/-- **Labels 749 to 757**: the right operand's terms' buffer freed, 40 bytes. -/
theorem d2 (hO : Ok V L need) {D c : Nat} {bF bv ba bc : List Hole} {ap kp : Word}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DS V D c bF bv ba bc [⟨kp.toNat, alignSize 40⟩] ap kp r M g lv)
    (k : ∀ r M g lv, DS V D c bF bv ba bc [] ap kp r M g lv → At V 1516 r M) : At V 1498 r M := by
  obtain ⟨hB, hE, hF, ⟨h9, h8'⟩, h18, h19, h20, h21, h22, rfl, h26⟩ := hS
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
  rv_symTH hp stop [1516] with [hL, hnD] using [hFree]
  · exact hB.static
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨(r .x23).toNat, alignSize 40⟩) (by simp) (Kp.refl lv M)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15
      hret1_17
    have hB3 := base_perm hB2 (B' := bF ++ (bv ++ ba ++ bc) ++ []) erase_mid
    obtain ⟨hE', hF'⟩ := pre_keep hB3 hK2 hE hF
    exact k _ _ _ _ ⟨{ hB3 with hsp := rfl }, hE', hF', ⟨rfl, rfl⟩, h18, h19, h20, h21, h22, rfl, h26⟩

set_option rv_sym.heap true in
/-- **Labels 758 to 775**: the new monomial's 16 bytes allocated (halting on `Err`, the part's stop), `s11` and
`s9` set, `[flag, count]` stored, to `A8`. -/
theorem segE (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT13b)) {bF bv ba bc : List Hole} {ap kp : Word}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : DS V D c bF bv ba bc [] ap kp r M g lv)
    (k : ∀ r M g lv, A8 V D c bF bv ba bc ap r M g lv → At V 1552 r M) : At V 1516 r M := by
  obtain ⟨hB, hE, hF0, hAlc, h18, h19, h20, h21, h22, -, h26⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1552] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT13b at hr
       rw [show (16#64 : Word).toNat = 16 from rfl]
       omega)
  all_goals (
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1336#64) rfl
    have hD := hN.done (V.sp + 1352#64) e16
    subst hq
    simp only [show (16#64 : Word).toNat = 16 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a16 : alignSize 16 = 16 := by decide
    have x8 : (m1.getMem (V.sp + 1336#64) + 8#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 8 :=
      toNat_add_ofNat (by omega))
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have hu := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hne : m1.getMem (V.sp + 1336#64) + 8#64 ≠ m1.getMem (V.sp + 1336#64) := Tactic.ne_of_toNat (by omega)
  have hf2 := FrameW.refl (fun a => ((m1.getMem (V.sp + 1336#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 1336#64)).toNat + alignSize 16) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64)))
    |>.setMem (a := m1.getMem (V.sp + 1336#64)) (v := r .x21) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 8#64) (v := r .x20) (.inl ⟨by omega, by omega⟩)
  have hst := V.env.static_frameW (V.env.static_setMem hret1_15 (by rw [eA]; omega)) hf2 fun a ha => by
    rcases ha with h | h | h
    · omega
    · unfold FW at h; omega
    · omega
  obtain ⟨hB', hK⟩ := alloc_base hO hB hret1_14 hD hf2 hst (by simp only [MachineState.code_setMem, hret1_17])
    (Tactic.rf_get_x2 ..)
  have hl : ∀ b ∈ bF ++ (bv ++ ba ++ bc) ++ [], b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine k _ _ _ _ ⟨m1.getMem (V.sp + 1336#64), hB', hE.keep hK (.inr ⟨le_refl _, by decide⟩)
      (fun b hb => hl b (mem_pre hb)), hK.form (by decide) (by decide) hF0 (fun b hb => hl b (mem_bc hb)),
    ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19,
    (Tactic.rf_get_x22 ..).trans h22, (Tactic.rf_get_x26 ..).trans h26, Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..,
    Tactic.rf_get_x27 .., ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq, h21]
  · rw [MachineState.getMem_setMem_eq, h20]

/-- **`add_scaled(&mut sp[0xf0], &sp[0x538], ONE)`**: `prod(flag, count, 0)` at `sp + 0x538` (capacity one) added
into the counter at `sp + 0xf0`, to `CM2`. -/
theorem tailB (hO : Ok V L need) {D P c : Nat} (hPe : D + asP 2 2 = P) (hS : Stops V P) (hc0 : 0 < c)
    {bF bv ba bc br : List Hole} {ap : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv ++ ba ++ br ++ bc) r M g lv) (hE : EK V c bF bv ba ap M)
    (hF0 : FormAtH M (sl V.sp 0xf0) (F1 c) bc)
    (hFr : FormAtH M (sl V.sp 0x538) (prodRust (kFlag c) (kCount 1 c) 0) br) (h538 : M.getMem (sl V.sp 0x538) = 1#64)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hA : Alc r1) (h18 : r1 .x18 = 1#64) (h19 : r1 .x19 = BitVec.ofNat 64 c)
    (h22 : r1 .x22 = ap) (h23 : r1 .x23 = M.getMem (sl V.sp 0x540)) (h24 : r1 .x24 = 2#64) (h25 : r1 .x25 = 8#64)
    (h26 : r1 .x26 = BitVec.ofNat 64 (kCount 1 c)) (h27 : r1 .x27 = sl V.sp 0x520)
    (h10 : r1 .x10 = sl V.sp 0xf0) (h11 : r1 .x11 = sl V.sp 0x538) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64)
    {pc pc' : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (hpc : pc + 1 = pc')
    (k : From V (V.on CM2 P c) pc') : At V pc r1 M := by
  subst hpc hPe
  have hkc : kCounter 1 c = addRust (F1 c) (prodRust (kFlag c) (kCount 1 c) 0) := by
    unfold kCounter; rw [ite_eq_right (by omega)]
  refine addScaled_call hO (f := F1 c) (g := prodRust (kFlag c) (kCount 1 c) 0) (lf := 2)
    (deg := 2) (t := ([min (kFlag c) (kCount 1 c), max (kFlag c) (kCount 1 c)], gpowRust (BitVec.ofNat 64 0)))
    (f1_len c) rfl rfl le_rfl hS { hB with hsp := h2 } hi hc (o := 0xf0) (o2 := 0x538) (by decide) (by decide)
    (by decide) (by decide) (by decide) h10 h11 h12 h13 hF0 hFr (fun b hb => List.mem_append_right _ hb)
    fun r' M' g' lv' bufs hB' hF' habi hK => ?_
  obtain ⟨-, a8, a9, a18, a19, -, -, a22, a23, a24, a25, a26, a27⟩ := habi
  obtain ⟨hcc, -, hF, hSS, hLT, hV, hT⟩ :=
    hE.keep hK (.inl ⟨by decide, by decide⟩) fun b hb => List.mem_append_left _ hb
  refine k r' M' g' lv' ⟨hc0, bv, ba, bufs, br, ⟨by decide, hcc, bF, base_perm hB' ?_,
    ⟨a9.trans hA.1, a8.trans hA.2⟩, a18.trans h18, a19.trans h19, hF, hSS, hLT,
    fun t h1 h2 => absurd h2 (by omega)⟩,
    ⟨⟨a9.trans hA.1, a8.trans hA.2⟩, a18.trans h18, a24.trans h24, a25.trans h25, a27.trans h27⟩,
    a26.trans h26, hV, by rw [a22, h22]; exact hT, hkc ▸ hF',
    hK.form (by decide) (by decide) hFr (fun b hb => List.mem_append_right _ hb),
    (hK.1 _ (by decide) (by decide)).trans h538, a23.trans (h23.trans (hK.1 _ (by decide) (by decide)).symm)⟩
  exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega

/-- **`CM2` from labels 776 to 804's run**: the terms' block allocated, the term and the header stored, the
arguments of `add_scaled` set. -/
theorem finD (hO : Ok V L need) {D c : Nat} (hc0 : 0 < c) (hS : Stops V (D + cT13b)) {bF bv ba bc : List Hole}
    {ap q1 : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16)
      (bF ++ (bv ++ ba ++ bc) ++ [] ++ [⟨q1.toNat, alignSize 16⟩]) r M g lv)
    (hE : EK V c bF bv ba ap M) (hF0 : FormAtH M (sl V.sp 0xf0) (F1 c) bc)
    (hm0 : M.getMem q1 = BitVec.ofNat 64 (kFlag c)) (hm8 : M.getMem (q1 + 8#64) = BitVec.ofNat 64 (kCount 1 c))
    {m1 M' : MachineState} {q : Nat} {g' : LHeap} {v : Word}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1336#64 ∨ a = V.sp + 1336#64 + 8 ∨
      a = V.sp + 1336#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + (D + alignSize 16)) 40 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize 40) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hcd : M'.code = M.code) {Q : Word} (hQ : Q.toNat = q)
    (t0 : M'.getMem Q = 2#64) (t8 : M'.getMem (Q + 8#64) = q1) (t16 : M'.getMem (Q + 16#64) = 2#64)
    (t24 : M'.getMem (Q + 24#64) = 1#64) (t32 : M'.getMem (Q + 32#64) = 0#64)
    (s0 : M'.getMem (sl V.sp 0x538) = 1#64) (s8 : M'.getMem (sl V.sp 0x540) = Q)
    (s16 : M'.getMem (sl V.sp 0x548) = 1#64)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hA : Alc r1) (h18 : r1 .x18 = 1#64) (h19 : r1 .x19 = BitVec.ofNat 64 c)
    (h22 : r1 .x22 = ap) (h23 : r1 .x23 = Q) (h24 : r1 .x24 = 2#64) (h25 : r1 .x25 = 8#64)
    (h26 : r1 .x26 = BitVec.ofNat 64 (kCount 1 c)) (h27 : r1 .x27 = sl V.sp 0x520)
    (h10 : r1 .x10 = sl V.sp 0xf0) (h11 : r1 .x11 = sl V.sp 0x538) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64)
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[1611]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (k : From V (V.on CM2 (D + cT13b) c) 1612) :
    At V 1611 r1 M' := by
  subst hQ
  have I := imgFacts hO.fx.hae
  unfold ImgFacts at I
  obtain ⟨hB', hK⟩ := alloc_base hO hB hf1 hD hf2 hst hcd h2
  have a16 : alignSize 16 = 16 := by decide
  have a40 : alignSize 40 = 40 := by decide
  have hlo := hD.lo
  have hhi := hD.hi
  have hfl := flag_lt hE.1
  have hbl1 : (⟨q1.toNat, alignSize 16⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  have hq1 := blk_heap hO hB.heap.1 hbl1
  simp only at hq1
  have hm0' : M'.getMem q1 = BitVec.ofNat 64 (kFlag c) :=
    (hK.2 _ hbl1 q1 (by simp only [Hole.Mem, Hole.stop]; omega)).trans hm0
  have hm8' : M'.getMem (q1 + 8#64) = BitVec.ofNat 64 (kCount 1 c) :=
    (hK.2 _ hbl1 _ (by rw [toNat_add_ofNat (by omega)]; simp only [Hole.Mem, Hole.stop]; omega)).trans hm8
  have hFr : FormAtH M' (sl V.sp 0x538) (prodRust (kFlag c) (kCount 1 c) 0)
      [⟨Q.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩] := by
    rw [a40]
    show FormAtH _ _ ⟨[([min (kFlag c) (kCount 1 c), max (kFlag c) (kCount 1 c)], gpowRust (BitVec.ofNat 64 0))]⟩ _
    refine formAtH_single (q2 := Q) (q1 := q1) rfl rfl rfl (by simp) (by simp; omega) (by omega) s0
      (by rw [sl_add8]; exact s8) (by rw [addN]; exact s16) (by simpa using t0) t8 (by simpa using t16)
      (by rw [limbs_gpow0]; exact t24) (by rw [limbs_gpow0]; exact t32) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 by simp at hj; omega) with rfl | rfl
    · refine ⟨by simp; omega, ?_⟩
      simp only [Nat.mul_zero, List.getElem_cons_zero, Nat.min_eq_left hfl.1.le]
      rw [show q1 + BitVec.ofNat 64 0 = q1 from BitVec.add_zero q1]; exact hm0'
    · refine ⟨by simp; omega, ?_⟩
      simp only [Nat.mul_one, List.getElem_cons_succ, List.getElem_cons_zero, Nat.max_eq_right hfl.1.le]
      exact hm8'
  have hlv : ∀ b ∈ bF ++ (bv ++ ba ++ bc) ++ [], b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  exact tailB hO (D := D + alignSize 16 + alignSize 40) (P := D + cT13b) (by unfold cT13b; omega) hS hc0
    (base_perm hB' (List.perm_iff_count.2 fun a => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega))
    (hE.keep hK (.inr ⟨le_refl _, by decide⟩) fun b hb => hlv b (mem_pre hb))
    (hK.form (by decide) (by decide) hF0 fun b hb => hlv b (mem_bc hb)) hFr s0 h2 hA h18 h19 h22
    (h23.trans s8.symm) h24 h25 h26 h27 h10 h11 h12 h13 hi hc rfl k

set_option rv_sym.heap true in
/-- **Labels 776 to 805**: the terms' 40 bytes allocated (halting on `Err`, the part's stop), the term (the
monomial `(2, q1, 2)`, `E::ONE`) stored in it, the header `(1, buf, 1)` at `sp + 0x538`, `add_scaled`'s
arguments. -/
theorem segF (hO : Ok V L need) {D c : Nat} (hc0 : 0 < c) (hS : Stops V (D + cT13b)) {bF bv ba bc : List Hole}
    {ap : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : A8 V D c bF bv ba bc ap r M g lv) (k : From V (V.on CM2 (D + cT13b) c) 1612) : At V 1552 r M := by
  obtain ⟨q1, hB, hE, hF0, hAlc, h18, h19, h22, h26, h24, h25, h27, hm0, hm8⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1611] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT13b at hr
       rw [show (40#64 : Word).toNat = 40 from rfl]
       omega)
  all_goals (
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1336#64) rfl
    have hD := hN.done (V.sp + 1352#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have x8 : (m1.getMem (V.sp + 1336#64) + 8#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
    have x16 : (m1.getMem (V.sp + 1336#64) + 16#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 16 :=
      toNat_add_ofNat (by omega)
    have x24 : (m1.getMem (V.sp + 1336#64) + 24#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 24 :=
      toNat_add_ofNat (by omega)
    have x32 : (m1.getMem (V.sp + 1336#64) + 32#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 32 :=
      toNat_add_ofNat (by omega))
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have e48 : (V.sp + 1352#64).toNat = V.sp.toNat + 0x548 := by rw [e16, e0]
  have e40 : (V.sp + 1344#64).toNat = V.sp.toNat + 0x540 := by rw [e8, e0]
  have hu := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hA0 : m1.getMem (V.sp + 1336#64) + 32#64 ≠ 2684362760#64 := Tactic.ne_of_toNat (by rw [x32, eA]; omega)
  rw [setMem_comm hA0]
  have hstA : V.env.Static (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64))) :=
    V.env.static_setMem hret1_15 (by rw [eA]; omega)
  have hf2 := FrameW.refl (fun a => ((m1.getMem (V.sp + 1336#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 1336#64)).toNat + alignSize 40) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64)))
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 32#64) (v := 0#64) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64)) (v := 2#64) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 8#64) (v := r .x24) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 16#64) (v := 2#64) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 24#64) (v := r .x18) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := V.sp + 1336#64) (v := r .x18) (.inr (.inl ⟨by omega, by omega⟩))
    |>.setMem (a := V.sp + 1344#64) (v := m1.getMem (V.sp + 1336#64)) (.inr (.inl ⟨by omega, by omega⟩))
    |>.setMem (a := V.sp + 1352#64) (v := r .x18) (.inr (.inl ⟨by omega, by omega⟩))
  have hst := V.env.static_frameW hstA hf2 fun a ha => by
    rcases ha with h | h | h
    · omega
    · unfold FW at h; omega
    · omega
  refine finD hO hc0 hS hB hE hF0 hm0 hm8 hret1_14 hD hf2 hst (by simp only [MachineState.code_setMem, hret1_17]) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x2 ..) ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩
    ((Tactic.rf_get_x18 ..).trans h18) ((Tactic.rf_get_x19 ..).trans h19) ((Tactic.rf_get_x22 ..).trans h22)
    (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) ((Tactic.rf_get_x25 ..).trans h25)
    ((Tactic.rf_get_x26 ..).trans h26) ((Tactic.rf_get_x27 ..).trans h27) (Tactic.rf_get_x10 ..)
    (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s43 (Tactic.rf_get_x1 ..)) k
  all_goals try unfold sl
  all_goals simp (disch := (apply Tactic.ne_of_toNat; (try simp only [x8, x16, x24, x32, e0, e40, e48]); omega))
    only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, h18, h24]

/-- **T13b** (labels 738 to 805): the right operand dropped, `prod(flag, count, 0)` built at `sp + 0x538` and
added into the counter. -/
theorem gT13b : GT13b := by
  intro V L need hO D c hS k r M g lv hC
  obtain ⟨hc0, bv, ba, bc, br, ⟨-, hcl, bF, hB, hAlc, h18, h19, hF, hSS, hLT, -⟩, h20, h21, h26, hV, hT, hF0, hFr,
    h538, h23⟩ := hC
  have hfl := flag_lt hcl
  have hap : (r .x22).toNat + 40 ≤ 0x78000000 := by
    obtain ⟨t, b, bt, -, hba, hbp, hbs, -⟩ := hT
    have hbl : b ∈ lv := hB.heap.2.1.symm.subset
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (hba ▸ List.mem_cons_self ..))))))
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hB.heap.1 hbl
    rw [hbp, hbs, show alignSize 40 = 40 by decide] at b2
    exact b2
  obtain ⟨cap, ptr, tc, tp, mb, hcp, hp8, hl1, hc1, hcap, hw, rfl, hm0, hm8, htw, hmb⟩ := T27.one_termG hFr rfl
  obtain rfl : cap = 1 := (ofNat_eq hcap (by decide)).1 (hcp.symm.trans h538)
  rw [sl_add8] at hp8
  rw [Nat.mul_one] at hB
  have hbl : (⟨ptr.toNat, alignSize 40⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨p1, p2, -, p4⟩ := blk_bd hO hB.heap.1 hbl
  simp only [show alignSize 40 = 40 by decide] at p1 p2 p4
  refine d1 hO (kp := ptr) p1 (by omega) p4 htw hmb
    ⟨base_perm hB (.of_eq (by simp)), ⟨hcl, hap, hF, hSS, hLT, hV, hT⟩,
    hF0, hAlc, h18, h19, h20.trans (by rw [Nat.max_eq_right hfl.1.le]),
    h21.trans (by rw [Nat.min_eq_left hfl.1.le]), rfl, h23.trans hp8, h26⟩ hm0 hm8 fun r M g lv h => ?_
  refine d2 hO h fun r M g lv h => ?_
  exact segE hO hS h fun r M g lv h => segF hO hc0 hS h k

end T13

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.T13.gT13b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Layout.Tables.T13.gT13b
