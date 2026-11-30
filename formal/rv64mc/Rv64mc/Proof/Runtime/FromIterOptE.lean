/-
  Rv64mc.Proof.Runtime.FromIterOptE

  `Vec<Option<E>>`'s `from_iter` over `Some` (function 141) satisfies `FromIterOptE.FnT` (`total`):
  `FromIterOptW.FnT`'s contract, and on an empty source the result's pointer, the dangling `8` the code stores,
  below `NEXT` (which `Windows` puts at or above `2^28`).

  `FromIterOptW.total`'s proof with the empty path's pointer carried: `tailE` is `FromIterOptW.tailW` with the
  pointer's bound in its empty case (the copy to `sret` then gives it), its non-empty case `FromIterOptW.loopW`
  unchanged (the extra postcondition is vacuous there); `total` is `FromIterOptW.total` over `tailE`.

  ## Main results

  * `tailE`, `total`
-/

import Rv64mc.Proof.Runtime.FromIterOptE.Defs

namespace Rv64mc.Proof.Runtime.FromIterOptE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.FromElemT (keep_store data0)
open Rv64mc.Proof.Runtime.FromIterOptT
open Rv64mc.Proof.Runtime.FromIterOptW (PreF PostF loopW post_ok)
open Rv64mc.Spec.Keccak.PointSome (NewVecOptE)
open Rv64mc.Gen.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter
  (Link tmpl d_c8_131d94e1_words)

variable {env : Env}

set_option rv_sym.heap true in
/-- **From `reserve`'s return, with the values**: an empty source straight to the copy, else into the loop. -/
theorem tailE {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 80 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {xs : List E}
    (hk : ∀ r' m', HoldsT.post env (PostE env xs) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpre : PreF env xs regs m) (htop : regs .x2 = top)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0) (hsrc : SrcT env (regs .x11) (regs .x12))
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat) (hend : env.heapEnd.toNat ≤ 0x78000000)
    (hnw : ((regs .x12 - regs .x11) >>> 4).toNat = ((regs .x12).toNat - (regs .x11).toNat) / 16)
    (h63 : 24 * (((regs .x12).toNat - (regs .x11).toNat) / 16) < 2 ^ 63)
    (R : Reg → Word) (M : MachineState) (hR : TailRegs top regs R) (c q : Word)
    (hK : ∀ a, top + 18446744073709551536#64 ≤ a → M.getMem a = (hdr (saved m top ret regs) top c q).getMem a)
    (hF : env.Frame top Tactic.F m M) (hS : env.Static M) (hcode : M.code = m.code)
    (hcq : (((regs .x12).toNat - (regs .x11).toNat) / 16 = 0 ∧ c = 0#64 ∧ q.toNat ≤ (env.next M).toNat) ∨
      (c = (regs .x12 - regs .x11) >>> 4 ∧ 0 < ((regs .x12).toNat - (regs .x11).toNat) / 16 ∧
        env.Fresh m M q (24 * (((regs .x12).toNat - (regs .x11).toNat) / 16)) ∧ q.toNat % 8 = 0)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  have hK' := hK
  simp only [hdr, saved] at hK
  have hnl : ((regs .x12).toNat - (regs .x11).toNat) / 16 = xs.length := by
    have := hpre.2.2.2.1; simp only [Layouts.E.byteSize] at this; omega
  have hpre' := hpre
  rv_introT hR
  obtain ⟨hs1, hs2, hs3⟩ := hsrc
  rcases hcq with ⟨hn0, rfl, hq0⟩ | ⟨rfl, hpos, hfr, hq8⟩
  · have hfin : True → ∀ c' l q' : Word, c'.toNat = 0 → l.toNat = 0 →
        NewVecOptE env m (((M.setMem (regs .x10) c').setMem (regs .x10 + 8#64) q').setMem (regs .x10 + 16#64) l)
          (regs .x10) (xs.map some) := fun _ c' l q' hc' hl =>
      post_ok (fun k hk => absurd hk (by simp only [List.length_map]; omega)) hown hwin (by omega) hF.2.1
        (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
        (.inl (by rw [List.length_map]; omega))
    clear hpre hpre'
    rv_symT hp stop [106]
    all_goals try (exfalso; exact hc (BitVec.eq_of_toNat_eq (by omega)))
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals try rv_closeT
    exact hfin trivial _ _ _ rfl rfl
  · have hfr1 := hfr.1
    have hfr2 := hfr.2
    have hFn := hF.2.1
    rv_symT hp stop [106]
    all_goals try (exfalso; have := congrArg BitVec.toNat hc; omega)
    have hsw := hs3.resolve_left hc
    have hsw' := hsw.1
    unfold InWin at hsw'
    have hb8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have hsh : ((regs .x12 - regs .x11) >>> 4 <<< 4).toNat = (regs .x12).toNat - (regs .x11).toNat := by
      rw [BitVec.toNat_shiftLeft, hnw, Nat.shiftLeft_eq]; omega
    have he8 : (regs .x11 + 8#64 + (regs .x12 - regs .x11) >>> 4 <<< 4).toNat = (regs .x12).toNat + 8 := by
      rw [BitVec.toNat_add, hb8, hsh]; omega
    have hq16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
    have hne : xs ≠ [] := fun h => by subst h; simp at hnl; omega
    have hk' : ∀ r' m', HoldsT.post env (PostF env xs) SretVecOut ret top regs m r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩ := fun r' m' ⟨⟨h1, h2, h3, h4⟩, h5⟩ =>
      hk r' m' ⟨⟨h1, h2, h3, h4, fun h => absurd h hne⟩, h5⟩
    refine loopW hp hn hk' hpre' htop hstk hnx hown hwin hal hs1 hs2 hsw.1 hsw.2 hW h16 hge hnw h63 hpos hfr hq8 hFn
      (((regs .x12).toNat - (regs .x11).toNat) / 16 - 1) _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK', hF, hS, hcode, rfl⟩, rfl, ?_⟩
    all_goals try simp only [Tactic.rf]
    all_goals rv_closeT
    rw [show xs.length - (((regs .x12).toNat - (regs .x11).toNat) / 16 - 1 + 1) = 0 by omega]
    intro k hk; simp at hk

set_option rv_sym.heap true in
/-- **`Vec<Option<E>>`'s `from_iter` over `Some` builds `xs.map some`**, an empty result's pointer below `NEXT`,
    with 80 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env [(L.d_c8_131d94e1, d_c8_131d94e1_words)])
    {need needA needR needH : Nat} (hnA : 80 + needA ≤ need) (hnR : 80 + needR ≤ need) (hnH : 80 + needH ≤ need)
    (hal : AllocT.AllocSpecT env p L.alloc.idx needA) (hres : ReserveT.ReserveSpecT env 8 24 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need := by
  intro xs
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hw := hdata.words (List.mem_singleton_self _)
  rv_autoT hp stop [80] with [hL, hw] using [hal', hres, hhe]
  · exact (data0 hpre_20 hdata Nat.one_pos).1
  · exact (data0 hpre_20 hdata Nat.one_pos).2
  all_goals have hov := ovf2 hpre_10 hpre_11 hc_1
  all_goals have hpf : PreF env xs regs m := ⟨⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, ⟨hpre_10, hpre_11, hpre_12⟩⟩,
    ⟨hpre_13, hpre_14⟩, hpre_15, hpre_16, ⟨hpre_17, hpre_18⟩⟩
  on_goal 11 =>
    refine tailE hp (by omega) hk hpf hpre_2 hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9
      ⟨hpre_10, hpre_11, hpre_12⟩ hpre_20 hpre_19 hpre_20.next_ge hpre_20.heapEnd_le hov.1 hov.2.2 _ _
      ?_ ((regs .x12 - regs .x11) >>> 4) (r2 .x10)
      (hdr_kept rfl keep2_1 keep3_1 ?_ ?_) ?_ hret3_15 (hret3_25.trans hret2_19) ?_
  on_goal 5 =>
    refine tailE hp (by omega) hk hpf hpre_2 hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9
      ⟨hpre_10, hpre_11, hpre_12⟩ hpre_20 hpre_19 hpre_20.next_ge hpre_20.heapEnd_le hov.1 hov.2.2 _ _
      ?_ ((regs .x12 - regs .x11 &&& 18446744073709551600#64) + (regs .x12 - regs .x11) >>> 4 <<< 3) 8#64
      (hdr_kept rfl (fun _ _ => rfl) keep1_1 ?_ ?_) ?_ hret1_15 hret1_25 ?_
  all_goals try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rv_closeT
  all_goals
    have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
    have hF0 : env.Frame top Tactic.F m (saved m top ret regs) := saved_frame hlim hpre_5
    have h24 := hov.2.1
  -- no bytes: the dangling pointer
  · have h0 := congrArg BitVec.toNat hc
    exact (hret1_17 (hdr_spare _ _ _ _ (by rw [hov.1]; omega))).1
  · have h0 := congrArg BitVec.toNat hc
    exact (hret1_17 (hdr_spare _ _ _ _ (by rw [hov.1]; omega))).2
  · have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    exact Multilinear.frame_call_own (hdr_frame hlim hF0) hret1_14 (by omega) fun b hb => grow_stack hlim rfl hb
  · have h0 := congrArg BitVec.toNat hc
    have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have hFr := (Multilinear.frame_call_own (hdr_frame hlim hF0) hret1_14 (by omega)
      fun b hb => grow_stack hlim rfl hb).1
    have hge := hpre_20.next_ge
    exact Or.inl ⟨by simp only [BitVec.toNat_ofNat] at h0; omega, hc, by simp only [BitVec.toNat_ofNat]; omega⟩
  -- a block from `alloc`
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).1
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).2
  · have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    exact Multilinear.frame_call_own (hdr_frame hlim (Tactic.frame_call hF0 hret2_14 (by omega))) hret3_14
      (by omega) fun b hb => grow_stack hlim rfl hb
  · have hpos : 0 < ((regs .x12).toNat - (regs .x11).toNat) / 16 :=
      Nat.pos_of_ne_zero fun h => hc_2 (BitVec.eq_of_toNat_eq (by rw [h24, h]; rfl))
    have hn3 := hret3_14.1
    have s56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at hn3
    refine Or.inr ⟨trivial, hpos, ⟨hret2_16, ?_⟩, hret2_17⟩
    rw [h24] at hret2_18
    omega


end Rv64mc.Proof.Runtime.FromIterOptE

/-- info: 'Rv64mc.Proof.Runtime.FromIterOptE.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.FromIterOptE.total
