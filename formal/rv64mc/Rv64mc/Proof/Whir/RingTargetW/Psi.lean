/-
  Rv64mc.Proof.Whir.RingTargetW.Psi

  `RingTargetT.psi` and `fstart` with values: at the images' loop head the block holds the images of the first
  `n - j` elements of `s`, and `s`'s, `f`'s and `g`'s limbs are held in memory, all allocated before the entry, so the
  images' stores (at or above the entry's `NEXT`) and `ring_psi`'s frame keep them. Each pass calls `ring_psi` through
  its value contract (`psiVal`) and pushes the image; after the loop, `fstartW` sets the target and `z` to
  `(ZERO, GEN)`, `acc _ _ 0`'s limbs.

  ## Main definitions

  * `TInvW`, `PInvW`

  ## Main results

  * `elist_store`, `fstartW`, `psiW`
-/

import Rv64mc.Proof.Whir.RingTargetW.Pass

namespace Rv64mc.Proof.Whir.RingTargetW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.RingTargetT (FInv TInv PInv Mem Img call_ok heap_ok)
open Rv64mc.Proof.Multilinear.ReadSliceT (rdList)
open Rv64mc.Gen.Verifier.RingSwitch.RingTarget (Link tmpl)

/-- **A buffer below `b`'s word across a store at or above its end.** -/
theorem elist_store {M : MachineState} {a b v : Word} {es : List (Word × Word)} (h : EListAt M a es)
    (hb : a.toNat + 16 * es.length ≤ b.toNat) : EListAt (M.setMem b v) a es :=
  h.keep (Keeps.setMem fun hc => by unfold InRange at hc; simp only [Layouts.E.byteSize] at hc; omega)

/-- After the images with values: `TInv`; `f`'s eight elements and every image held in memory. -/
def TInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s f g : List E) (q : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  TInv env ret top regs m q R M ∧ EListAt M (regs .x12) (f.map Model.limbs) ∧ EListAt M q ((ims s g).map Model.limbs)

/-- The images' loop head with values, `j` left: `PInv`; `s`'s, `f`'s and `g`'s limbs held in memory, the block
    holding the images of the first `s.len - j` elements. -/
def PInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s f g : List E) (q : Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  PInv env ret top regs m q j R M ∧ EListAt M (regs .x10) (s.map Model.limbs) ∧
    EListAt M (regs .x12) (f.map Model.limbs) ∧ EListAt M (regs .x13) (g.map Model.limbs) ∧
    EListAt M q (((ims s g).take ((regs .x11).toNat - j)).map Model.limbs)

set_option rv_sym.heap true in
/-- **After the images with values** (instruction 57): the passes' registers set, the target and `z` those of
    `(ZERO, GEN)`, then the passes' head with all eight left. -/
theorem fstartW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {s f g : List E} {q : Word} (hwf : InWin env (regs .x12) 128) (hfl : f.length = 8)
    (hsl : s.length = (regs .x11).toNat) (hfm : (regs .x12).toNat + 128 ≤ (env.next m).toNat)
    (hf : ∀ R M, FInvW env ret top regs m (ims s g) f q 8 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TInvW env ret top regs m s f g q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hfe, hime⟩
  obtain ⟨-, -, h9, -, -, hM, hI1⟩ := id hI
  have hwl := hwf.lt
  have hnx := hM.next_le
  have hX : True → _ := fun _ => And.intro hfe hime
  clear hfe hime
  rv_introT hI
  rv_symT hp stop [128]
  obtain ⟨hfe, hime⟩ := hX trivial
  refine hf _ _ ⟨⟨rfl, rfl, h9, ?_, ?_, rfl, rfl, by omega, Nat.le_refl _, hM, hI1⟩, hfl, hfe, by omega,
    by rw [ims, List.length_map, hsl], hime, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Tactic.rf]
  · rfl
  · rw [toNat_add_ofNat (by omega)]
  all_goals simp only [Nat.sub_self, acc, Model.limbs_zero, Model.limbs_gen]; rfl

set_option rv_sym.heap true in
/-- **The images' loop with values**, from its head: `ring_psi(s_i, g)` pushed after the images, then back to the head
    or on after the loop; one image fewer left. -/
theorem psiW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 128 + needR ≤ need) (hrp : Whir.RingPsiOwnT.specT env p L.ringPsi.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {s f g : List E} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) {q : Word} (hws : InWin env (regs .x10) (16 * (regs .x11).toNat))
    (has : (regs .x10).toNat % 8 = 0) (hgl : env.Live m (regs .x13) (16 * (regs .x14).toNat))
    (hg : (regs .x14).toNat = 0 ∨ InWin env (regs .x13) (16 * (regs .x14).toNat) ∧ (regs .x13).toNat % 8 = 0)
    (hsl : s.length = (regs .x11).toNat) (hgn : g.length = (regs .x14).toNat)
    (hsm : (regs .x10).toNat + 16 * (regs .x11).toNat ≤ (env.next m).toNat)
    (hfm : (regs .x12).toNat + 128 ≤ (env.next m).toNat) (hfl : f.length = 8)
    (ht : ∀ R M, TInvW env ret top regs m s f g q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, PInvW env ret top regs m s f g q j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (PInvW env ret top regs m s f g q) fun j R M hIW ih => ?_
  obtain ⟨hI, hsE, hfE, hgE, hqE⟩ := hIW
  have hlay := env.layout
  obtain ⟨⟨-, -, h9, -, -, hM, hI1, hI2⟩, h19, h20, -, hj1, hjn, h23, h21, h24⟩ := id hI
  obtain ⟨hq1, hq2, hq3⟩ := hI2.resolve_left (by omega)
  have hnM := hM.1.2.1
  have hnx := hM.next_le
  have hhe := hW.heapEnd_le
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hwl := hws.lt
  have hglM : env.Live M (regs .x13) (16 * (regs .x14).toNat) := by
    unfold Env.Live at hgl ⊢; omega
  have hsa : (R .x23 + 18446744073709551608#64).toNat = (regs .x10).toNat + 16 * ((regs .x11).toNat - j) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hd0 := hws.dword hW has hsa (by omega) (by omega)
  have hd8 := hws.dword (x := R .x23) (o := 16 * ((regs .x11).toNat - j) + 8) hW has (by omega) (by omega)
    (by omega)
  have hX : True → _ := fun _ => And.intro hsE (And.intro hfE (And.intro hgE hqE))
  clear hsE hfE hgE hqE
  rv_introT hI
  rv_symT hp stop [92, 114] with [hL, hlim] using [psiVal hrp]
  all_goals
    have e8 : (R .x24 + 18446744073709551608#64).toNat = (R .x24).toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hM1, hI1', hn1⟩ := call_ok hlim hM ⟨hI1, hI2⟩ hret1_14 keep1_1 hret1_17 hret1_15
    obtain ⟨hM2, hI2', hn2⟩ := heap_ok (a := R .x24 + 18446744073709551608#64) hlim hM1 hI1' (by rw [e8]; omega)
      (by rw [e8]; omega) (r1 .x10)
    obtain ⟨hM3, hI3', hn3⟩ := heap_ok (a := R .x24) hlim hM2 hI2' (by omega) (by rw [hn2]; omega) (r1 .x11)
  all_goals
    obtain ⟨hsE, hfE, hgE, hqE⟩ := hX trivial
    have hgm := hgl
    unfold Env.Live at hgm
    have hti : (regs .x11).toNat - j < (ims s g).length := by rw [ims, List.length_map, hsl]; omega
    have hpl : (((ims s g).take ((regs .x11).toNat - j)).map Model.limbs).length = (regs .x11).toNat - j := by
      rw [List.length_map, List.length_take]; omega
    have hts : (regs .x11).toNat - j < s.length := by omega
    have e := psiQ hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at e
    have hs0 : M.getMem (R .x23 + 18446744073709551608#64) = (Model.limbs (s[(regs .x11).toNat - j]'hts)).1 := by
      rw [Runtime.EBufW.get0 hsE (k := (regs .x11).toNat - j) (by rw [List.length_map]; omega) hsa,
        List.getElem_map]
    have hs1 : M.getMem (R .x23) = (Model.limbs (s[(regs .x11).toNat - j]'hts)).2 := by
      rw [Runtime.EBufW.get1 hsE (k := (regs .x11).toNat - j) (by rw [List.length_map]; omega) (by omega),
        List.getElem_map]
    rw [hs0, hs1, Prod.mk.eta, Model.ofLimbsW_limbs, ← hgn, rdList_eq hgE] at e
    have hq1 := elist_call hqE hret1_14 hnM (by rw [hpl]; omega)
    have hpush := Runtime.EBufW.push hq1 (r1 .x10, r1 .x11) (b0 := R .x24 + 18446744073709551608#64)
      (b1 := R .x24) (by rw [e8, hpl]; omega) (by rw [hpl]; omega) (by rw [hpl]; omega)
    have hnew : ((ims s g).take ((regs .x11).toNat - j)).map Model.limbs ++ [(r1 .x10, r1 .x11)] =
        ((ims s g).take ((regs .x11).toNat - j + 1)).map Model.limbs := by
      rw [List.take_succ_eq_append_getElem hti, List.map_append, List.map_singleton, e.1, e.2, Prod.mk.eta]
      simp only [ims, List.getElem_map]
    have kp : ∀ {a : Word} {es : List (Word × Word)}, EListAt M a es →
        a.toNat + 16 * es.length ≤ (env.next m).toNat →
        EListAt ((m1.setMem (R .x24 + 18446744073709551608#64) (r1 .x10)).setMem (R .x24) (r1 .x11)) a es :=
      fun h hb => elist_store (elist_store (elist_call h hret1_14 hnM (by omega)) (by rw [e8]; omega))
        (by omega)
    have kS := kp hsE (by rw [List.length_map, hsl]; omega)
    have kF := kp hfE (by rw [List.length_map, hfl]; omega)
    have kG := kp hgE (by rw [List.length_map, hgn]; omega)
  -- back to the head
  · have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, h9, rfl, rfl, hM3, hI3'⟩, rfl, rfl, rfl, by omega, by omega, ?_,
      h21, ?_⟩, kS, kF, kG, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [show (regs .x11).toNat - (j - 1) = (regs .x11).toNat - j + 1 by omega, ← hnew]; exact hpush
  -- the last image: on after the loop
  · have hj : j = 1 := by
      have := congrArg BitVec.toNat hc; rw [toNat_add_ofNat (by omega)] at this; omega
    subst hj
    refine ht _ _ ⟨⟨rfl, rfl, h9, rfl, rfl, hM3, hI3'⟩, kF, ?_⟩
    have := hnew ▸ hpush
    rwa [show (regs .x11).toNat - 1 + 1 = (ims s g).length by rw [ims, List.length_map, hsl]; omega,
      List.take_length] at this

end Rv64mc.Proof.Whir.RingTargetW
