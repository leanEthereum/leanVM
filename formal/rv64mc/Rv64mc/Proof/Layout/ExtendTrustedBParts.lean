/-
  Rv64mc.Proof.Layout.ExtendTrustedBParts

  The budget of `Vec<BusBlock>::extend_trusted` (176) with no abort and the part of its proof that keeps `NEXT`, for
  `ExtendTrustedB`. The budget is read at entry: `reserve`'s charge at its call (`rsvE`, `ReserveB.reserveBudget 48`
  of the header and the count) and each source `Vec<Form>`'s clone (`srcB`, `FormSizeB.cloneFormsBudget` of its
  buffer and length). The clone reads its source after `reserve` and the earlier clones and stores; the frame keeps
  the source's header and footprint (`src_keep`), and the budget reads only there (`formsBudget_congr`), so each
  clone's charge is the entry's `srcB` (`clone_budget`). `PostKB` adds `reserve`'s capacity step to
  `ExtendTrustedKeepT.PostKT` (`exitB`, `ExtendTrustedKeepT.exit` with it). `bodyB` is `ExtendTrustedKeepT.body`
  with a bound `NEXT ≤ N` at its entry passed on to the loop's head.

  ## Main definitions

  * `srcB`, `srcsB`, `rsvE`, `etBudget`, `CapStep`, `PostKB`

  ## Main results

  * `srcsB_succ`, `srcsB_mono`, `formsBudget_congr`, `src_keep`, `clone_budget`, `exitB`, `bodyB`
-/

import Rv64mc.Proof.Layout.ExtendTrustedKeepT
import Rv64mc.Proof.Layout.FormSizeB
import Rv64mc.Proof.Layout.StateDerivedB

namespace Rv64mc.Proof.Layout.ExtendTrustedBParts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.FormSizeB
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.CloneFormsT (es)
open Rv64mc.Proof.Layout.SpecExtendFormT (keepF)
open Rv64mc.Proof.Layout.PairT (Apart)
open Rv64mc.Proof.Layout.ExtendTrustedT (cnt InFoot Args Buf MInv LRegs LInv XRegs OutT bufHi blk_mem
  VecFormT.foot_lt exit_post)
open Rv64mc.Proof.Layout.ExtendTrustedKeepT (KW Kept LInvK PostKT kept_exit)
open Rv64mc.Gen.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 (Link tmpl)

/-! ## The budget -/

/-- **The clone of the `Vec<Form>` at `s`**: `cloneFormsBudget` of its buffer and length. -/
def srcB (m : MachineState) (s : Word) : Nat :=
  24 * (vecLen m s).toNat + 7 + formsBudget m (vecPtr m s) (vecLen m s).toNat

/-- The clones of the `n` source `Vec<Form>`s from `b`, 24 bytes apart. -/
def srcsB (m : MachineState) (b : Word) (n : Nat) : Nat :=
  ((List.range n).map fun i => srcB m (b + BitVec.ofNat 64 (24 * i))).sum

/-- `reserve`'s charge at its call: `reserveBudget 48` of the header `a0` and the count. -/
def rsvE (regs : Reg → Word) (m : MachineState) : Nat :=
  (2 * (vecCap m (regs .x10)).toNat + (vecLen m (regs .x10)).toNat + cnt regs m + 8) * 48 + 7

/-- **`extend_trusted`'s budget**: `reserve`'s charge and the sources' clones, read at entry. -/
def etBudget (regs : Reg → Word) (m : MachineState) : Nat := rsvE regs m + srcsB m (m.getMem (regs .x11)) (cnt regs m)

/-- **`reserve`'s capacity step** (`ReserveB.ReservePostB`'s bound) at the header `a0`: the capacity `c` after the
    call at most twice the entry's, the entry's length and the count, or `8`. -/
def CapStep (regs : Reg → Word) (m : MachineState) (c : Word) : Prop :=
  c.toNat ≤ 2 * (vecCap m (regs .x10)).toNat ∨ c.toNat ≤ (vecLen m (regs .x10)).toNat + cnt regs m ∨ c.toNat ≤ 8

/-- **The postcondition with no abort**: `ExtendTrustedKeepT.PostKT` and the capacity at return `reserve`'s step of
    the entry's (the loop writes in place: the buffer `reserve` left is the final one). -/
def PostKB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostKT env regs m r' m' ∧ CapStep regs m (vecCap m' (regs .x10))

theorem srcsB_zero (m : MachineState) (b : Word) : srcsB m b 0 = 0 := by simp [srcsB]

theorem srcsB_succ (m : MachineState) (b : Word) (n : Nat) :
    srcsB m b (n + 1) = srcsB m b n + srcB m (b + BitVec.ofNat 64 (24 * n)) := by
  simp [srcsB, List.range_succ]

theorem srcsB_mono (m : MachineState) (b : Word) {j n : Nat} (h : j ≤ n) : srcsB m b j ≤ srcsB m b n := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ n _ ih => rw [srcsB_succ]; omega

/-! ## The clone's charge is the entry's -/

variable {env : Env}

/-- **The clones' budget of a `Vec<Form>`'s `Form`s** is read in its footprint only. -/
theorem formsBudget_congr {m M : MachineState} {s : Word} (hv : VecFormT env m s)
    (hk : ∀ x : Word, InFoot m s x → M.getMem x = m.getMem x) :
    formsBudget M (vecPtr m s) (vecLen m s).toNat = formsBudget m (vecPtr m s) (vecLen m s).toNat := by
  unfold formsBudget
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hn := (env.next m).isLt
  have hb := (StateDerivedB.elems_below hv.1).resolve_left (by omega)
  have ea : (vecPtr m s + BitVec.ofNat 64 (24 * i)).toNat = (vecPtr m s).toNat + 24 * i :=
    toNat_add_ofNat (by omega)
  have e8 : (vecPtr m s + BitVec.ofNat 64 (24 * i) + 8#64).toNat = (vecPtr m s).toNat + 24 * i + 8 := by
    rw [toNat_add_ofNat (by omega), ea]
  have e16 : (vecPtr m s + BitVec.ofNat 64 (24 * i) + 16#64).toNat = (vecPtr m s).toNat + 24 * i + 16 := by
    rw [toNat_add_ofNat (by omega), ea]
  have hp : vecPtr M (vecPtr m s + BitVec.ofNat 64 (24 * i)) = vecPtr m (vecPtr m s + BitVec.ofNat 64 (24 * i)) :=
    hk (vecPtr m s + BitVec.ofNat 64 (24 * i) + 8#64) (.inl ⟨by rw [e8]; omega, by rw [e8]; omega⟩)
  have hl : vecLen M (vecPtr m s + BitVec.ofNat 64 (24 * i)) = vecLen m (vecPtr m s + BitVec.ofNat 64 (24 * i)) :=
    hk (vecPtr m s + BitVec.ofNat 64 (24 * i) + 16#64) (.inl ⟨by rw [e16]; omega, by rw [e16]; omega⟩)
  unfold formBudget
  rw [hp, hl]
  congr 1
  unfold termsBudget
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  have hF := hv.2 i hi
  obtain ⟨-, hP2, -⟩ := hF.foot.resolve_left (by omega)
  have et : (vecPtr m (vecPtr m s + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (40 * t)).toNat =
      (vecPtr m (vecPtr m s + BitVec.ofNat 64 (24 * i))).toNat + 40 * t := toNat_add_ofNat (by omega)
  have et16 : (vecPtr m (vecPtr m s + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (40 * t) + 16#64).toNat =
      (vecPtr m (vecPtr m s + BitVec.ofNat 64 (24 * i))).toNat + 40 * t + 16 := by
    rw [toNat_add_ofNat (by omega), et]
  unfold monoBudget
  generalize vecPtr m (vecPtr m s + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (40 * t) = X at et16 ⊢
  rw [show vecLen M X = vecLen m X from hk (X + 16#64) (.inr ⟨i, hi, by rw [et16]; omega, by rw [et16]; omega⟩)]

/-- **The source `Vec<Form>` `j` kept** by a memory the frame keeps: its header and its footprint. -/
theorem src_keep {m M : MachineState} {top : Word} {regs : Reg → Word} (hA : Args env m top regs)
    {j : Nat} (hj : j < cnt regs m) (hF : env.Frame top (OutT regs m) m M) :
    (∀ b : Word, (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)).toNat ≤ b.toNat →
      b.toNat < (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)).toNat + 24 → M.getMem b = m.getMem b) ∧
    ∀ x : Word, InFoot m (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)) x → M.getMem x = m.getMem x := by
  have hlay := env.layout
  obtain ⟨hstk, hW, -, h2, -, -, -, -, -, -, h1, h11, hsr, hsrc, -⟩ := id hA
  obtain ⟨hhd1, hhd2⟩ := hA.hdr
  have hsl := hA.src_lt (by omega)
  obtain ⟨hoff, hnx, hsp, hap⟩ := hsr.resolve_left (by omega)
  obtain ⟨hv, hfa⟩ := hsrc j hj
  have e : (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)).toNat = (m.getMem (regs .x11)).toNat + 24 * j :=
    toNat_add_ofNat (by omega)
  have hw := hv.1.1
  unfold InWin at hw
  simp only [Layouts.Vec.byteSize, e] at hw
  unfold OffStack at hoff
  rw [h2] at hoff
  unfold Apart at hap
  have hbuf := hA.buf
  have hnm := hF.1
  have hnM := hF.2.1
  refine ⟨fun b h3 h4 => keepF hF (by omega) ?_ ?_, fun x hx => keepF hF (by omega) ?_ ?_⟩
  · rw [e] at h3 h4
    rcases hw with ⟨h', h⟩ | ⟨h', h⟩ <;> rcases hnx with h5 | h5 <;> rcases hoff with h6 | h6 <;> omega
  · rw [e] at h3 h4
    rintro (h | ⟨h5, h6⟩)
    · unfold InRange at h; simp only [Layouts.Vec.byteSize] at h; omega
    · unfold bufHi at *; rcases hsp with h7 | h7 <;> omega
  · exact .inl (VecFormT.foot_lt hv hx)
  · have hlt := VecFormT.foot_lt hv hx
    rintro (h | ⟨h5, h6⟩)
    · unfold InRange at h; simp only [Layouts.Vec.byteSize] at h; have := hW.heapEnd_le; omega
    · rcases hfa x hx with h7 | h7 <;> omega

/-- **The clone's charge at the call** is the entry's `srcB` of source `j`: the clone reads the source's buffer and
    length in `M`, which keeps its header and footprint. -/
theorem clone_budget {m M : MachineState} {top : Word} {regs : Reg → Word} (hA : Args env m top regs)
    {j : Nat} (hj : j < cnt regs m) (hF : env.Frame top (OutT regs m) m M) :
    24 * (M.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j) + 16#64)).toNat + 7 +
      formsBudget M (M.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j) + 8#64))
        (M.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j) + 16#64)).toNat =
      srcB m (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)) := by
  obtain ⟨hh, hf⟩ := src_keep hA hj hF
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsrc, -⟩ := id hA
  have hv := (hsrc j hj).1
  generalize m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j) = s at hh hf hv ⊢
  have hlt := vecT_lt hv.1
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have k8 : M.getMem (s + 8#64) = m.getMem (s + 8#64) := hh _ (by omega) (by omega)
  have k16 : M.getMem (s + 16#64) = m.getMem (s + 16#64) := hh _ (by omega) (by omega)
  have hc := formsBudget_congr hv hf
  rw [vecPtr_eq, vecLen_eq] at hc
  rw [k8, k16, hc]
  rfl

/-! ## The part that keeps `NEXT` -/

set_option rv_sym.heap true in
/-- **The return** (`ExtendTrustedKeepT.exit`) with the capacity step: the header's capacity word is `C1`, the
    buffer `reserve` left. -/
theorem exitB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {P1 C1 : Word} {N1 : Nat}
    (hB : Buf env m regs P1 C1 N1) (hcs : CapStep regs m C1) :
    ∀ R M, XRegs top regs R → (R .x19).toNat = (vecLen m (regs .x10)).toNat + cnt regs m →
      MInv env m top ret regs P1 C1 N1 (cnt regs m) M → KW m (regs .x10) P1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h19 hM hK
  have hlay := env.layout
  obtain ⟨hPost, hF', hS', hBlk, hHi, hFr⟩ := exit_post (r := fun _ => 0#64) hA hB h19 hM
  have hKp : ∀ v, Kept m (M.setMem (regs .x10 + 16#64) v) (regs .x10) := fun v => kept_exit hA hB hM hK
  obtain ⟨-, hroom, -, -, hkf⟩ := id hB
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  obtain ⟨hhd1, hhd2⟩ := hA.hdr
  obtain ⟨⟨hsl, -, -, hc0⟩, c0, c8, -⟩ := hM
  have hCap : True → (M.getMem (regs .x10)).toNat ≤ 2 * (m.getMem (regs .x10)).toNat ∨
      (M.getMem (regs .x10)).toNat ≤ (m.getMem (regs .x10 + 16#64)).toNat + cnt regs m ∨
      (M.getMem (regs .x10)).toNat ≤ 8 := fun _ => by
    have h := hcs
    unfold CapStep at h
    rw [vecCap_eq, vecLen_eq] at h
    rw [c0]; exact h
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := hsl
  have := hW.nextAddr_ge
  have w16 : inWindow (regs .x10 + 16#64) 8 = true := by
    rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  clear hK
  rv_introT hR
  rv_symT hp with [_hL]
  all_goals first
    | (rw [c8, c0]; rw [vecCap_eq] at hkf; exact hkf)
    | (rw [c8, hHi, h19]; exact hBlk)
    | (rw [c8]; exact hFr)
    | exact hKp _
    | exact hCap trivial

set_option rv_sym.heap true in
/-- **After the clone** (`ExtendTrustedKeepT.body`), its continuation at the loop's head given `NEXT ≤ N`. -/
theorem bodyB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {P1 C1 : Word}
    {N1 j k N : Nat} (hB : Buf env m regs P1 C1 N1) (hcs : CapStep regs m C1)
    (h78 : 0 < k → ∀ R M, LInvK env m top ret regs P1 C1 N1 (k - 1) R M → (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LRegs top regs m R → j + k + 1 = cnt regs m →
      (R .x22).toNat = (m.getMem (regs .x11)).toNat + 16 + 24 * j →
      (R .x23).toNat = P1.toNat + 48 * ((vecLen m (regs .x10)).toNat + j) → MInv env m top ret regs P1 C1 N1 j M →
      KW m (regs .x10) P1 M →
      VecFormT env M (top + 18446744073709551480#64) →
      ExtendTrustedT.FootIn M (top + 18446744073709551480#64) N1 (env.next M).toNat → (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hjk h22 h23 hM hK hS hSf hN
  have hlay := env.layout
  have hex := exitB hp hL hk hA hB hcs
  clear hcs hk
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  have := hW.nextAddr_ge
  have h144 : 144 ≤ top.toNat := by omega
  obtain ⟨hP1, hP2, hP8⟩ := hB.pos (by omega)
  have hroom := hB.2.1
  have hAw : R .x23 = P1 + BitVec.ofNat 64 (48 * ((vecLen m (regs .x10)).toNat + j)) :=
    BitVec.eq_of_toNat_eq (by rw [h23, toNat_add_ofNat (by omega)])
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have hs8 : top + 18446744073709551480#64 + 8#64 = top + 18446744073709551488#64 := by rw [BitVec.add_assoc]; rfl
  have hs16 : top + 18446744073709551480#64 + 16#64 = top + 18446744073709551496#64 := by
    rw [BitVec.add_assoc]; rfl
  have hcM : M.code = m.code := hM.1.2.2.2
  have hnM := hM.1.2.1.2.1
  have hN1 := hM.2.2.2.1
  have hsl := hA.src_lt (by omega)
  have e22 : (R .x22 + 24#64).toNat = (m.getMem (regs .x11)).toNat + 16 + 24 * (j + 1) := by
    rw [toNat_add_ofNat (by omega)]; omega
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR18, hR19, hR26, hR27⟩ := id hR
  have hAe : (R .x23).toNat + 48 ≤ env.heapEnd.toNat := by omega
  have hA0 : 0x10000000 ≤ (R .x23).toNat := by omega
  have w8 : (R .x23 + 8#64).toNat = (R .x23).toNat + 8 := toNat_add_ofNat (by omega)
  have w16 : (R .x23 + 16#64).toNat = (R .x23).toNat + 16 := toNat_add_ofNat (by omega)
  have w24 : (R .x23 + 24#64).toNat = (R .x23).toNat + 24 := toNat_add_ofNat (by omega)
  have w32 : (R .x23 + 32#64).toNat = (R .x23).toNat + 32 := toNat_add_ofNat (by omega)
  have w40 : (R .x23 + 40#64).toNat = (R .x23).toNat + 40 := toNat_add_ofNat (by omega)
  have hK6 : ∀ v0 v1 v2 v3 v4 v5 : Word, KW m (regs .x10) P1
      ((((((M.setMem (R .x23) v0).setMem (R .x23 + 8#64) v1).setMem (R .x23 + 16#64) v2).setMem (R .x23 + 24#64)
        v3).setMem (R .x23 + 32#64) v4).setMem (R .x23 + 40#64) v5) := fun _ _ _ _ _ _ =>
    ExtendTrustedKeepT.KW.six hK (by omega) (by have := env.heapEnd.isLt; omega)
  clear hK
  rv_introT hR
  obtain ⟨hM6, n6⟩ := blk_mem (u := R .x24) (w := R .x25)
    (z := M.getMem (m.getMem (regs .x11 + 32#64) + 72#64)) hA h144 hB (by omega) hM hS hSf hAw
  rw [hs8, hs16] at hM6 n6
  rw [← n6] at hN
  rv_symT hp stop [78, 118] with [hL]
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [e22, hR18]; omega)) hc
      · exact h
    clear hc
    exact h78 hk0 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, hR18, hR19, rfl, rfl⟩, j + 1, by omega, e22,
      by show (R .x23 + 48#64).toNat = _; rw [toNat_add_ofNat (by omega), h23]; omega, hM6⟩, hK6 _ _ _ _ _ _⟩ hN
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [e22, hR18] at this; omega
    clear hc
    have hj1 : j + 1 = cnt regs m := by omega
    rw [hj1] at hM6
    exact hex _ _ ⟨rfl, rfl, rfl, rfl⟩ hR19 hM6 (hK6 _ _ _ _ _ _)

end Rv64mc.Proof.Layout.ExtendTrustedBParts
