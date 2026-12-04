/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.M4

  **M4 of `flushes_arith`** (`GM4`, labels 580 to 667): lane 1's `prod(VA[1], VB[0], 0)` built inline (its monomial
  `[6, 7]` in 16 bytes, its one-term buffer of 40 bytes, `halt` on `Err`, the part's stop) at `sp + 0x108`, lane 1's
  sum (capacity `4`, one term) stored from its registers to `sp + 0xf0`, the product added to it (`add_scaled`, no
  regrowth), then dropped, to `C668`.

  ## Main definitions

  * `M4.S1`: the state after the monomial (label 597)
  * `M4.Pa`, `M4.Pb`: the drop's registers

  ## Main results

  * `M4.runs`: the drop's three executor runs (labels 629 to 667)
  * `M4.seg0`, `M4.seg1`: the monomial; the terms' block and the headers
  * `M4.fin`: the product's `Form`, the sum's, `add_scaled` and the drop
  * `gM4`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.M3

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl asP FormRegH)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace M4

variable {V : Ent} {L : Link} {need : Nat}

/-- **After the monomial** (label 597): the monomial `[6, 7]` in a new block of 16 bytes at `s2`; both lanes as at
`C580`. -/
def S1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ (bF b0 b1 : List Hole) (q : Word),
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16) (bF ++ (b0 ++ b1) ++ [⟨q.toNat, alignSize 16⟩]) r M g
      lv ∧
    Alc r ∧ FlushesAtH M (sl V.sp 0x18) (aF3 V.op) bF ∧ r .x18 = q ∧ M.getMem q = 6#64 ∧
    M.getMem (q + 8#64) = 7#64 ∧ r .x21 = 4#64 ∧ r .x27 = sl V.sp 0x108 ∧ L0 V M (r .x24) (r .x23) b0 ∧
    FormRegH M (r .x21) (r .x25) (r .x26) (formSumRust ((mLane 1).take 1)) b1

/-! ## The drop of the product at `sp + 0x108` -/

/-- The drop's registers at its entry: lane 0's pointer and length. -/
def Pa (_V : Ent) (p0 l0 : Word) (r : Reg → Word) (_ : MachineState) : Prop := r .x24 = p0 ∧ r .x23 = l0

/-- The drop's registers in its loop: also lane 1's header (at `sp + 0xf0` in the drop's entry memory) in `s9`,
`s10`, `s11`. -/
def Pb (_V : Ent) (p0 l0 : Word) (r : Reg → Word) (Ms : MachineState) : Prop :=
  r .x25 = Ms.getMem (sl _V.sp 0xf0) ∧ r .x26 = Ms.getMem (sl _V.sp 0xf8) ∧ r .x27 = Ms.getMem (sl _V.sp 0x100) ∧
    r .x24 = p0 ∧ r .x23 = l0

set_option rv_sym.heap true in
/-- **Labels 629 to 640**: the `Form`'s length (one) and buffer read, the terms' loop entered. -/
theorem d0 (hO : Ok V L need) {p0 l0 : Word} {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h8 : Ms.getMem (sl V.sp (0x108 + 8)) = ptr)
    (h16 : Ms.getMem (sl V.sp (0x108 + 16)) = 1#64) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SD V D Ms (Pa V p0 l0) B r M g lv)
    (k : ∀ r M g lv, DJ V D Ms (Pb V p0 l0) B .x20 .x18 .x19 ptr r M g lv → At V 1286 r M) : At V 1258 r M := by
  obtain ⟨hB, ⟨h22, h8'⟩, hP, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m8 : M.getMem (V.sp + 272#64) = ptr := (hK.1 _ (by decide)).trans h8
  have m16 : M.getMem (V.sp + 280#64) = 1#64 := (hK.1 _ (by decide)).trans h16
  have hR := And.intro h2 (And.intro h22 h8')
  unfold At
  rv_introT hR
  rv_symTH hp stop [1286, 1310]
  all_goals try exact Frame.sl_win hO.ctx (by decide)
  · exact absurd (m16.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨fa_base_keep hO hB (FrameW.refl _ _) (lo := 0) (hi := 0) (by decide) rfl rfl
      ((Tactic.rf_get_x9 ..).trans hB.sret), ⟨rfl, rfl⟩, ⟨(Tactic.rf_get_x25 ..).trans (hK.1 _ (by decide)),
      (Tactic.rf_get_x26 ..).trans (hK.1 _ (by decide)), (Tactic.rf_get_x27 ..).trans (hK.1 _ (by decide)),
      (Tactic.rf_get_x24 ..).trans hP.1, (Tactic.rf_get_x23 ..).trans hP.2⟩, hK⟩, m8, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m8, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m8, m16, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 643 to 654**: the term's monomial freed where its capacity is not zero. -/
theorem d1 (hO : Ok V L need) {p0 l0 : Word} {D : Nat} {Ms : MachineState} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (Pb V p0 l0) (P ++ mb ++ Q) .x20 .x18 .x19 ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJ V D Ms (Pb V p0 l0) (P ++ Q) .x20 .x18 .x19 ptr r M g lv → At V 1282 r M) :
    At V 1286 r M := by
  obtain ⟨⟨hB, ⟨h22, h8'⟩, hP, hK⟩, hrp, h19, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have he0 : r .x18 + 0xfffffffffffffff8#64 = ptr := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h19]; simp only [BitVec.toNat_ofNat]; omega)
  have he8 : r .x18 = ptr + 8#64 := BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by omega)])
  have m0 : M.getMem (r .x18 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 tc := by rw [he0, h0]
  have m8 : M.getMem (r .x18) = tp := by rw [he8, h8]
  have hR := And.intro h2 (And.intro h22 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1282] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (m0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨⟨base_regs hO hB rfl hB.sret, ⟨rfl, rfl⟩, hP, hK⟩, hrp, h19, hre⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [m0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := fa_blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize (8 * tc)
    have hsh : (M.getMem (r .x18 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [m0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := fa_free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨⟨fa_base_perm (hB2 _ rfl ((Tactic.rf_get_x9 ..).trans hB.sret)) erase_mid, ⟨rfl, rfl⟩, hP,
      hK2⟩, hrp, h19, hre⟩

set_option rv_sym.heap true in
/-- **Labels 641, 642, 655 to 667**: the loop's exit, the terms' buffer freed (its capacity is not zero). -/
theorem d2 (hO : Ok V L need) {p0 l0 : Word} {D : Nat} {Ms : MachineState} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h0 : Ms.getMem (sl V.sp 0x108) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (Pb V p0 l0) (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) .x20 .x18 .x19 ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms (Pb V p0 l0) (X ++ bn) r M g lv → At V 1336 r M) : At V 1282 r M := by
  obtain ⟨⟨hB, ⟨h22, h8'⟩, hP, hK⟩, hrp, h19, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 264#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h0
  have he : (r .x18 + 40#64).toNat = (r .x19).toNat := by rw [toNat_add_ofNat (by omega), h19, hre]
  have hR := And.intro h2 (And.intro h22 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1286, 1336] with [hL, hnD] using [hFree]
  · exact absurd ((ofNat_eq (by omega) (by decide)).1 (m0.symm.trans hc)) (by omega)
  · exact hB.static
  all_goals
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := fa_blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize (40 * cap)
    have hsh : (M.getMem (V.sp + 264#64) <<< 5 + M.getMem (V.sp + 264#64) <<< 3).toNat = 40 * cap := by
      rw [m0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hrp]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := fa_free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hrp])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    exact k _ _ _ _ ⟨fa_base_perm (hB2 _ rfl ((Tactic.rf_get_x9 ..).trans hB.sret)) erase_mid, ⟨rfl, rfl⟩, hP, hK2⟩
  · exact absurd (BitVec.eq_of_toNat_eq he) hc

theorem runs (hO : Ok V L need) (p0 l0 : Word) :
    Runs V 0x108 (Pa V p0 l0) (Pb V p0 l0) .x20 .x18 .x19 1258 1286 1282 1336 :=
  ⟨d0 hO, d1 hO, d2 hO⟩

/-! ## The product and the sum -/

theorem sum2 : formSumRust ((mLane 1).take 2) = addRust (formSumRust ((mLane 1).take 1)) (prodRust 6 7 0) := rfl

set_option rv_sym.heap true in
/-- **Labels 580 to 596**: the monomial's 16 bytes allocated (halting on `Err`, the part's stop), `[6, 7]` stored
in it. -/
theorem seg0 (hO : Ok V L need) {D : Nat} (hS : Stops V (D + cM)) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on C580 D r M g lv)
    (k : ∀ r M g lv, S1 V D r M g lv → At V 1194 r M) : At V 1160 r M := by
  obtain ⟨-, b0, b1, ⟨bF, hB, hAlc, hF⟩, h21, h27, hL0, hR1⟩ := hC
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
  have e0 : (V.sp + 288#64).toNat = V.sp.toNat + 0x120 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 296#64).toNat = (V.sp + 288#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 304#64).toNat = (V.sp + 288#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1194] with [hL] using [ha, hH]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    have a40 : alignSize 40 = 40 := by decide
    simp only [cM, prodP, GenF.Layouts.VecUsizeE.byteSize] at hr
    rw [show (16#64 : Word).toNat = 16 from rfl]
    omega
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 288#64) rfl
    have hD := hN.done (V.sp + 304#64) e16
    subst hq
    simp only [show (16#64 : Word).toNat = 16 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a16 : alignSize 16 = 16 := by decide
    have x8 : (m1.getMem (V.sp + 288#64) + 8#64).toNat = (m1.getMem (V.sp + 288#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have hne : m1.getMem (V.sp + 288#64) ≠ m1.getMem (V.sp + 288#64) + 8#64 := fun h => by
    have := congrArg BitVec.toNat h; omega
  have hf2 : FrameW (fun a => ((m1.getMem (V.sp + 288#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 288#64)).toNat + alignSize 16) ∨ FW V 0x120 0x120 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat))
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 304#64)))
      (((m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 304#64))).setMem
        (m1.getMem (V.sp + 288#64)) 6#64).setMem (m1.getMem (V.sp + 288#64) + 8#64) 7#64) :=
    ((FrameW.refl _ _).setMem (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩)
  have hstA : V.env.Static (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 304#64))) :=
    V.env.static_setMem hret1_15 (by rw [eA]; omega)
  have hst := V.env.static_frameW hstA hf2 fun a ha => by
    rcases ha with h | h | h
    · omega
    · simp only [FW, Frame.FW] at h; omega
    · omega
  obtain ⟨hB', hK⟩ := fa_allocG hO (lo := 0x120) (hi := 0x138) (o := 0x120) (w0 := 0x120) (w1 := 0x120)
    (by decide) le_rfl (by decide) le_rfl (by decide) hB hret1_14 hD hf2 hst
    (by simp only [MachineState.code_setMem, hret1_17]) (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret)
  have hin : ∀ b ∈ bF ++ (b0 ++ b1), b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine k _ _ _ _ ⟨bF, b0, b1, m1.getMem (V.sp + 288#64), hB', ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x8 ..⟩,
    hK.flushes (by decide) (fun o' h => by omega) hF fun b hb => hin b (List.mem_append_left _ hb),
    Tactic.rf_get_x18 .., ?_, ?_, (Tactic.rf_get_x21 ..).trans h21, (Tactic.rf_get_x27 ..).trans h27, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]
  · rw [Tactic.rf_get_x24 .., Tactic.rf_get_x23 ..]
    exact L0.keep hL0 (hK.1 _ (by decide) (by decide))
      fun b hb a ha => hK.2 b (hin b (List.mem_append_right _ (List.mem_append_left _ hb))) a ha
  · rw [Tactic.rf_get_x21 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..]
    exact Tables.T22.formRegH_keep hR1
      fun b hb a ha => hK.2 b (hin b (List.mem_append_right _ (List.mem_append_right _ hb))) a ha

/-- **`C668` from labels 597 to 627's run**: the terms' block allocated, the term and the two headers stored;
`add_scaled` and the drop. -/
theorem fin (hO : Ok V L need) (hm : V.R0 .x12 ≠ 0#64) {D : Nat} (hS : Stops V (D + cM)) {bF b0 b1 : List Hole}
    {q1 : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16) (bF ++ (b0 ++ b1) ++ [⟨q1.toNat, alignSize 16⟩]) r
      M g lv)
    (hF : FlushesAtH M (sl V.sp 0x18) (aF3 V.op) bF) (hm0 : M.getMem q1 = 6#64)
    (hm8 : M.getMem (q1 + 8#64) = 7#64) {p0 l0 : Word} (hL0 : L0 V M p0 l0 b0) {c1 p1 l1 : Word} (h4 : c1 = 4#64)
    (hR1 : FormRegH M c1 p1 l1 (formSumRust ((mLane 1).take 1)) b1) {m1 M' : MachineState} {q : Nat}
    {g' : LHeap} {v : Word}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = sl V.sp 0x120 ∨ a = sl V.sp 0x120 + 8 ∨
      a = sl V.sp 0x120 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + (D + alignSize 16)) 40 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize 40) ∨ FW V 0xf0 0x120 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hcd : M'.code = M.code) {Q : Word} (hQ : Q.toNat = q)
    (t0 : M'.getMem Q = 2#64) (t8 : M'.getMem (Q + 8#64) = q1) (t16 : M'.getMem (Q + 16#64) = 2#64)
    (t24 : M'.getMem (Q + 24#64) = 1#64) (t32 : M'.getMem (Q + 32#64) = 0#64)
    (s0 : M'.getMem (sl V.sp 0xf0) = c1) (s8 : M'.getMem (sl V.sp 0xf8) = p1)
    (s16 : M'.getMem (sl V.sp 0x100) = l1) (s24 : M'.getMem (sl V.sp 0x108) = 1#64)
    (s32 : M'.getMem (sl V.sp 0x110) = Q) (s40 : M'.getMem (sl V.sp 0x118) = 1#64) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (h9 : r1 .x9 = V.R0 .x10) (hA : Alc r1) (h24 : r1 .x24 = p0) (h23 : r1 .x23 = l0)
    (h10 : r1 .x10 = sl V.sp 0xf0) (h11 : r1 .x11 = sl V.sp 0x108) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64)
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[1257]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (k : From V (V.on C668 (D + cM)) 1336) :
    At V 1257 r1 M' := by
  obtain ⟨hB', hK, hG⟩ := finG hO (x := 6) (y := 7) (e := 0) (by decide) (by decide) hB hm0 hm8 (lo := 0xf0)
    (w0 := 0xf0) (w1 := 0x120) le_rfl le_rfl (by decide) hf1 hD hf2 hst hcd hQ t0 t8 t16
    (by rw [Tables.T13.limbs_gpow0]; exact t24) (by rw [Tables.T13.limbs_gpow0]; exact t32) s24 s32 s40 h2 h9
  have hin : ∀ b ∈ bF ++ (b0 ++ b1), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  have hL0' := hL0.keep (hK.1 _ (by decide) (by decide))
    fun b hb a ha => hK.2 b (hin b (List.mem_append_right _ (List.mem_append_left _ hb))) a ha
  have hR1' := Tables.T22.formRegH_keep hR1
    fun b hb a ha => hK.2 b (hin b (List.mem_append_right _ (List.mem_append_right _ hb))) a ha
  have hF0 : FormAtH M' (sl V.sp 0xf0) (formSumRust ((mLane 1).take 1)) b1 :=
    Tables.T23.formAtH_of_regH hR1' s0 (by rw [show sl V.sp 0xf0 + 8#64 = sl V.sp 0xf8 from addN _ _ _]; exact s8)
      (by rw [show sl V.sp 0xf0 + 16#64 = sl V.sp 0x100 from addN _ _ _]; exact s16)
  have hB0 : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16 + alignSize 40)
      (bF ++ b0 ++ [⟨Q.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩] ++ b1) r1 M' g'
      (⟨Q.toNat, alignSize 40⟩ :: lv) :=
    fa_base_perm hB' (List.perm_iff_count.2 fun a => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega)
  have eD : D + alignSize 16 + alignSize 40 + bufCost 8 2 = D + cM := by
    simp only [cM, prodP, GenF.Layouts.VecUsizeE.byteSize]; omega
  have m4 : memNat M' (sl V.sp 0xf0).toNat = 4 := by
    rw [memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, s0, h4]; rfl
  refine tailG hO (c := bufCost 8 2) eD.le hS (g := prodRust 6 7 0) (t := ([6, 7], gpowRust (BitVec.ofNat 64 0)))
    rfl hB0 hA hF0 hG ?_ (runs hO p0 l0) h10 h11 h12 h13 hi hc rfl
    (fun r' _ habi => ⟨habi.2.2.2.2.2.2.2.2.2.1.trans h24, habi.2.2.2.2.2.2.2.2.1.trans h23⟩)
    fun M1 r2 M2 g2 lv2 bufs hSD hK1 hF1 hcap => ?_
  · intro cap hcap
    rw [← hcap, m4]
    exact addScaledP_room (by rw [M3.sum1, M3.len1]; decide) rfl
  obtain ⟨hB2, hA2, ⟨p25, p26, p27, p24, p23⟩, hK2⟩ := hSD
  rw [eD] at hB2
  have hin2 : ∀ b ∈ bF ++ b0 ++ bufs, b ∈ lv2 := fun b hb =>
    hB2.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hX : ∀ b ∈ bF ++ b0, b ∈ bF ++ b0 ++ [⟨Q.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩] :=
    fun b hb => List.mem_append_left _ hb
  have c4 : M1.getMem (sl V.sp 0xf0) = 4#64 := by
    have hl := addRust_len_le (f := formSumRust ((mLane 1).take 1)) (g := prodRust 6 7 0) rfl
    have h1 : (formSumRust ((mLane 1).take 1)).terms.length = 1 := by rw [M3.sum1, M3.len1]
    rw [m4, capTo_le_eq (by omega)] at hcap
    simp only [memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hcap
    exact BitVec.eq_of_toNat_eq hcap
  have hL0'' := (hL0'.keep (hK1.1 _ (by decide) (.inl (by decide)))
    fun b hb a ha => hK1.2 b (hX b (List.mem_append_right _ hb)) a ha).keep (hK2.1 _ (by decide))
    fun b hb a ha => hK2.2 b (hin2 b (List.mem_append_left _ (List.mem_append_right _ hb))) a ha
  refine k r2 M2 g2 lv2 ⟨hm, b0, bufs, ⟨bF, by simpa only [List.append_assoc] using hB2, hA2,
    hK2.flushes (by decide)
    (hK1.flushes (by decide) (.inl (by decide)) (hK.flushes (by decide) (fun o' h => by omega) hF
      fun b hb => hin b (List.mem_append_left _ hb))
      fun b hb => hX b (List.mem_append_left _ hb))
      fun b hb => hin2 b (List.mem_append_left _ (List.mem_append_left _ hb))⟩,
    p25.trans c4, by rw [p24, p23]; exact hL0'', ?_⟩
  rw [sum2]
  refine Tables.T22.formRegH_of (hK2.form (by decide) hF1 fun b hb => hin2 b (List.mem_append_right _ hb))
    ((hK2.1 _ (by decide)).trans p25.symm) ?_ ?_
  · rw [show sl V.sp 0xf0 + 8#64 = sl V.sp 0xf8 from addN _ _ _]; exact (hK2.1 _ (by decide)).trans p26.symm
  · rw [show sl V.sp 0xf0 + 16#64 = sl V.sp 0x100 from addN _ _ _]; exact (hK2.1 _ (by decide)).trans p27.symm

-- One executor run past an allocator call and a dozen stores, its error branch and its frame bookkeeping.
set_option maxHeartbeats 620000 in -- one executor run: the allocator call and the term's stores
set_option rv_sym.heap true in
/-- **Labels 597 to 627**: the terms' 40 bytes allocated (halting on `Err`, the part's stop), the term (the monomial
`(2, q1, 2)`, `ONE`) stored in it, lane 1's sum's header at `sp + 0xf0`, the product's `(1, buf, 1)` at
`sp + 0x108`, `add_scaled`'s arguments. -/
theorem seg1 (hO : Ok V L need) (hm : V.R0 .x12 ≠ 0#64) {D : Nat} (hS : Stops V (D + cM)) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv)
    (k : From V (V.on C668 (D + cM)) 1336) : At V 1194 r M := by
  obtain ⟨bF, b0, b1, q1, hB, hAlc, hF, h18, hm0, hm8, h21, h27, hL0, hR1⟩ := hC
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
  have e0 : (V.sp + 288#64).toNat = V.sp.toNat + 0x120 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 296#64).toNat = (V.sp + 288#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 304#64).toNat = (V.sp + 288#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1257] with [hL] using [ha, hH]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    have a40 : alignSize 40 = 40 := by decide
    simp only [cM, prodP, GenF.Layouts.VecUsizeE.byteSize] at hr
    rw [show (40#64 : Word).toNat = 40 from rfl]
    omega
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 288#64) rfl
    have hD := hN.done (V.sp + 304#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have x8 : (m1.getMem (V.sp + 288#64) + 8#64).toNat = (m1.getMem (V.sp + 288#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
    have x16 : (m1.getMem (V.sp + 288#64) + 16#64).toNat = (m1.getMem (V.sp + 288#64)).toNat + 16 :=
      toNat_add_ofNat (by omega)
    have x24 : (m1.getMem (V.sp + 288#64) + 24#64).toNat = (m1.getMem (V.sp + 288#64)).toNat + 24 :=
      toNat_add_ofNat (by omega)
    have x32 : (m1.getMem (V.sp + 288#64) + 32#64).toNat = (m1.getMem (V.sp + 288#64)).toNat + 32 :=
      toNat_add_ofNat (by omega)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have hstA : V.env.Static (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 304#64))) :=
    V.env.static_setMem hret1_15 (by rw [eA]; omega)
  have hlay := V.env.layout
  have y0 : (V.sp + 240#64).toNat = V.sp.toNat + 240 := fa_sl_toNat hO (by decide)
  have y8 : (V.sp + 248#64).toNat = V.sp.toNat + 248 := fa_sl_toNat hO (by decide)
  have y16 : (V.sp + 256#64).toNat = V.sp.toNat + 256 := fa_sl_toNat hO (by decide)
  have y24 : (V.sp + 264#64).toNat = V.sp.toNat + 264 := fa_sl_toNat hO (by decide)
  have y32 : (V.sp + 272#64).toNat = V.sp.toNat + 272 := fa_sl_toNat hO (by decide)
  have y40 : (V.sp + 280#64).toNat = V.sp.toNat + 280 := fa_sl_toNat hO (by decide)
  refine fin hO hm hS hB hF hm0 hm8 hL0 h21 hR1 hret1_14 hD ?hf2 (V.env.static_frameW hstA ?hf2 fun a ha => by
      rcases ha with h | h | h
      · omega
      · change V.sp.toNat + _ ≤ a.toNat ∧ a.toNat < V.sp.toNat + _ at h; omega
      · omega)
    (by simp only [MachineState.code_setMem, hret1_17]) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret) ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x8 ..⟩
    (Tactic.rf_get_x24 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x10 ..) ((Tactic.rf_get_x11 ..).trans h27)
    (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at) (callee_site hL.addScaled hL.s41 (Tactic.rf_get_x1 ..))
    k
  case hf2 =>
    iterate 11 refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact .inl ⟨by omega, by omega⟩
      | exact .inr (.inl (fa_fw_sl hO (by decide) (by decide) (by decide)))
  all_goals try unfold sl
  all_goals simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne, h18]

end M4

theorem gM4 : GM4 := by
  intro V L need hO D hS hk r M g lv hC
  exact M4.seg0 hO hS hC fun r M g lv h => M4.seg1 hO hC.1 hS h hk

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.gM4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.gM4
