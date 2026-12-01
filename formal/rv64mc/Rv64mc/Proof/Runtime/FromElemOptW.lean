/-
  Rv64mc.Proof.Runtime.FromElemOptW

  `<Option<E> as SpecFromElem>::from_elem` (`vec![elem; n]`) fills its vector with `n` copies of the element
  (`FnT`): from `FromElemOptT`'s precondition and `FromElemOpt.Pre` (the element `o`, a caller's object), it ends with
  `ClonePostT` and `FromElemOpt.Post` (the buffer holds `List.replicate n o`), writing at most the result's slot, or
  the run ends with `a0 = 2`; and so its windowed partial contract (`specW`, by `holds_abort_code`).

  `FromElemOptT`'s cuts are kept (`loopW`, `tailW`, `total_raw`), each invariant its first conjunct. The element is
  read once after `reserve` (kept from the entry by the calls' frames, `opt_frame`); the loop carries the three words
  it stores (`Trip`) and the copies stored so far (`LInvW`); the last copy is read again from the element.

  ## Main definitions

  * `PreF`, `PostW`, `FnT`, `specW`, `LInvW`, `ExtraS`

  ## Main results

  * `loopW`, `tailW`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Runtime.FromElemOptT
import Rv64mc.Proof.Runtime.FromElemOptW.Vals
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Runtime.FromElemOptW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.FromElemT (saved hdr hdr_kept hdr_spare keep_store data0)
open Rv64mc.Proof.Runtime.FromElemOptT (FromElemOptPreT LInv TailRegs ovf)
open Rv64mc.Gen.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal (Link tmpl d_c8_d6dfd6bc_words)

/-- The precondition: `FromElemOptT`'s and `FromElemOpt.Pre`. -/
def PreF (env : Env) (o : Option E) (regs : Reg → Word) (m : MachineState) : Prop :=
  FromElemOptPreT env regs m ∧ FromElemOpt.Pre env o regs m

/-- The postcondition: `ClonePostT` and `FromElemOpt.Post`. -/
def PostW (env : Env) (o : Option E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ClonePostT env 24 regs m r' m' ∧ FromElemOpt.Post o regs m r' m'

/-- **`from_elem::<Option<E>>`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o, HoldsT env p i need (PreF env o) (PostW env o) SretVecOut (Stop := AbortStop)

/-- **`from_elem::<Option<E>>`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o, HoldsW env p i need (PreF env o) (PostW env o) SretVecOut

/-- `FromElemOpt.Post`, sealed so that the executor keeps it as one goal. -/
@[irreducible] def PostS (o : Option E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  FromElemOpt.Post o regs m r' m'

theorem postS {o : Option E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    PostS o regs m r' m' ↔ FromElemOpt.Post o regs m r' m' := by
  unfold PostS; rfl

/-- `PostW` with its values sealed. -/
def PostQ (env : Env) (o : Option E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ClonePostT env 24 regs m r' m' ∧ PostS o regs m r' m'

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun o => (h o).holds_abort_code

/-- The loop's head with values: `LInv`, the three words the next store writes and those the element holds (`Trip`),
    and the copies below the cursor. -/
def LInvW (env : Env) (m M0 : MachineState) (top ret q : Word) (regs : Reg → Word) (o : Option E) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env m M0 top ret q regs k R M ∧ Trip o (R .x12) (R .x13) (R .x14) ∧ Trip o (R .x12) (R .x17) (R .x6) ∧
    ArrayAt Layouts.OptionE.byteSize OptionEAt M q (List.replicate ((regs .x12).toNat - 2 - k) o)

-- `FromElemOptT.loop`'s run with the copies' bookkeeping added.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The loop with values**, from its head; its last pass stores the last copy and copies the header to `sret`. -/
theorem loopW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 64 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m M0 : MachineState} {q : Word} {o : Option E}
    (hk : ∀ r' m', HoldsT.post env (PostQ env o) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0) (hwe : InWin env (regs .x11) 24) (hale : (regs .x11).toNat % 8 = 0)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat) (hend : env.heapEnd.toNat ≤ 0x78000000)
    (hov : (regs .x12 <<< 4 + regs .x12 <<< 3).toNat = 24 * (regs .x12).toNat ∧ 24 * (regs .x12).toNat < 2 ^ 63)
    (hpos : 0 < (regs .x12).toNat) (hfr : env.Fresh m M0 q (24 * (regs .x12).toNat)) (hq8 : q.toNat % 8 = 0)
    (hF0 : (env.next M0).toNat ≤ env.heapEnd.toNat)
    (hvm : OptionEAt m (regs .x11) o) (hown1 : env.Owned m top (regs .x11) 24) :
    ∀ k R M, LInvW env m M0 top ret q regs o k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env m M0 top ret q regs o) fun k R M ⟨hI, ht1, ht2, hA⟩ ih => ?_
  have hlay := env.layout
  have hfr1 := hfr.1
  have hfr2 := hfr.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hq1, hq2, hq3, hq4, hK, hF, hS, hcode, hnM⟩ := id hI
  clear hK
  have hvM : OptionEAt M (regs .x11) o := opt_frame hvm hown1 hF hnx (by omega)
  have hX : True → _ := fun _ => And.intro ht1 (And.intro ht2 (And.intro hA hvM))
  clear ht1 ht2 hA hvM
  rv_introT hI
  simp only [hdr, saved] at hI_18
  have hx24 : (R .x11 + 24#64).toNat = (R .x11).toNat + 24 := toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
  have hx8 : (R .x11 + 8#64).toNat = (R .x11).toNat + 8 := toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
  have hx16 : (R .x11 + 16#64).toNat = (R .x11).toNat + 16 := toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
  rv_symT hp stop [136]
  · -- the last element
    have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [hx24] at this; omega
    clear hc
    subst hk0
    rv_symT hp
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals rv_closeT
    obtain ⟨-, ht2, hA, hvM⟩ := hX trivial
    have hwin' := hwin
    unfold InWin at hwin'
    have := hown.2
    rw [postS]
    unfold FromElemOpt.Post
    rw [vecPtr_hdr (by simp only [Layouts.Vec.byteSize] at this; omega)]
    have e32 : R .x11 + 32#64 = R .x11 + 24#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
    have e40 : R .x11 + 40#64 = R .x11 + 24#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hrep : List.replicate (regs .x12).toNat o = List.replicate ((regs .x12).toNat - 2 - 0 + 1 + 1) o := by
      congr 1; omega
    rw [e32, e40, hrep]
    refine post_of hown (by omega) (.inr hfr1) (.inr (by omega)) ⟨?_, ?_⟩
    · simp only [List.length_replicate, Layouts.OptionE.byteSize]; omega
    · exact arr_store (arr_store hA ht2 (by omega) (by omega)) (trip_of hvM) (by rw [hx24]; omega) (by omega)
  -- back to the head, whatever the element's tag
  all_goals
    have hk0 : k ≠ 0 := fun h0 => hc_1 (BitVec.eq_of_toNat_eq (by rw [hx24]; subst h0; omega))
    clear hc_1 hc
    have hlo : (env.next m).toNat ≤ (R .x11).toNat := by omega
    have hhi : (R .x11).toNat + 24 ≤ (env.next M).toNat := by rw [hnM]; omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    all_goals try rv_closeT
    all_goals first
      | exact (hX trivial).1
      | exact (hX trivial).2.1
      | (have ht64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 :=
            Multilinear.slot_toNat (by decide) (by omega) (by decide)
         have := hnM ▸ hF0
         exact keep_store (keep_store (keep_store hI_18 (by omega)) (by rw [hx8]; omega)) (by rw [hx16]; omega))
      | (rw [show (regs .x12).toNat - 2 - (k - 1) = (regs .x12).toNat - 2 - k + 1 by omega]
         exact arr_store (hX trivial).2.2.1 (hX trivial).2.1 (by omega) (by omega))

set_option rv_sym.heap true in
/-- **From `reserve`'s return, with values**: `n < 2` straight to the copy, else into the loop. -/
theorem tailW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 64 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {o : Option E}
    (hk : ∀ r' m', HoldsT.post env (PostQ env o) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0) (hwe : InWin env (regs .x11) 24) (hale : (regs .x11).toNat % 8 = 0)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat) (hend : env.heapEnd.toNat ≤ 0x78000000)
    (hov : (regs .x12 <<< 4 + regs .x12 <<< 3).toNat = 24 * (regs .x12).toNat ∧ 24 * (regs .x12).toNat < 2 ^ 63)
    (hvm : OptionEAt m (regs .x11) o) (hown1 : env.Owned m top (regs .x11) 24)
    (R : Reg → Word) (M : MachineState) (hR : TailRegs top regs R) (c q : Word)
    (hK : ∀ a, top + 18446744073709551552#64 ≤ a → M.getMem a = (hdr (saved m top ret regs) top c q).getMem a)
    (hF : env.Frame top Tactic.F m M) (hS : env.Static M) (hcode : M.code = m.code)
    (hcq : ((regs .x12).toNat = 0 ∧ c = 0#64) ∨
      (c = regs .x12 ∧ 0 < (regs .x12).toNat ∧ env.Fresh m M q (24 * (regs .x12).toNat) ∧ q.toNat % 8 = 0)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩ := by
  have hK' := hK
  simp only [hdr, saved] at hK
  have hvM : OptionEAt M (regs .x11) o := opt_frame hvm hown1 hF hnx (by omega)
  have hX : True → _ := fun _ => trip_of hvM
  clear hvM
  have hlay := env.layout
  have hwin' := hwin
  unfold InWin at hwin'
  have hown2 := hown.2
  simp only [Layouts.Vec.byteSize] at hown2
  rv_introT hR
  rcases hcq with ⟨hn0, rfl⟩ | ⟨rfl, hpos, hfr, hq8⟩
  · rv_symT hp stop [106]
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals try rv_closeT
    all_goals try (rw [postS]; unfold FromElemOpt.Post; rw [vecPtr_hdr (by omega), hn0]
                   refine ⟨?_, arr_zero rfl⟩
                   simpa using q.isLt)
    all_goals exfalso
    all_goals first
      | exact hc (BitVec.eq_of_toNat_eq hn0)
      | (rw [BitVec.le_def] at hc_1; have : (2#64 : Word).toNat = 2 := rfl; omega)
  · have hfr1 := hfr.1
    have hfr2 := hfr.2
    have hFn := hF.2.1
    rv_symT hp stop [106]
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals rv_closeT
    all_goals try (exfalso; rw [hc] at hpos; exact absurd hpos (by decide))
    -- one element: its copy at `q`
    all_goals try (
      have h1 : (regs .x12).toNat = 0 + 1 := by have := BitVec.lt_def.1 hc_1; simp at this; omega
      rw [postS]; unfold FromElemOpt.Post; rw [vecPtr_hdr (by omega), h1]
      refine post_of hown (by omega) (.inr hfr1) (.inr (by omega)) ⟨?_, ?_⟩
      · simp only [List.length_replicate, Layouts.OptionE.byteSize]; omega
      · exact arr_store (arr_zero rfl) (hX trivial) (by omega) (by omega))
    all_goals
      have h2 : 2 ≤ (regs .x12).toNat := BitVec.le_def.1 hc_1
      have hx15 : (regs .x12 <<< 4 + regs .x12 <<< 3 + q + 18446744073709551592#64).toNat =
          q.toNat + 24 * (regs .x12).toNat - 24 := by
        rw [BitVec.toNat_add, BitVec.toNat_add, hov.1]; have := env.heapEnd.isLt; simp only [BitVec.toNat_ofNat]
        omega
      refine loopW hp hn hk hstk hnx hown hwin hal hwe hale hW h16 hge hend hov hpos hfr hq8 hFn hvm hown1
        ((regs .x12).toNat - 2) _ _
        ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK', hF, hS, hcode, rfl⟩, ?_, ?_, ?_⟩
      all_goals try simp only [Tactic.rf]
      all_goals try rv_closeT
    all_goals first
      | (rw [hx15]; omega)
      | (refine arr_zero ?_; omega)
      | exact hX trivial
      | exact trip_zero (hX trivial) hc

/-- `FromElemOpt.Pre`, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def ExtraS (env : Env) (o : Option E) (regs : Reg → Word) (m : MachineState) : Prop :=
  FromElemOpt.Pre env o regs m

theorem extraS {env : Env} {o : Option E} {regs : Reg → Word} {m : MachineState} :
    ExtraS env o regs m ↔ FromElemOpt.Pre env o regs m := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps, over `FromElemOptPreT` and `ExtraS`, to `PostQ`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c8_d6dfd6bc, d_c8_d6dfd6bc_words)])
    {need needA needR needH : Nat} (hnA : 64 + needA ≤ need) (hnR : 64 + needR ≤ need) (hnH : 64 + needH ≤ need)
    (hal : AllocT.AllocSpecT env p L.alloc.idx needA) (hres : ReserveT.ReserveSpecT env 8 24 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) (o : Option E) :
    HoldsT env p i need (fun regs m => FromElemOptPreT env regs m ∧ ExtraS env o regs m) (PostQ env o) SretVecOut
      (Stop := AbortStop) := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hw := hdata.words (List.mem_singleton_self _)
  rv_autoT hp stop [76] with [hL, hw] using [hal', hres, hhe]
  · exact (data0 hpre_14 hdata Nat.one_pos).1
  · exact (data0 hpre_14 hdata Nat.one_pos).2
  all_goals have hov := ovf hc_1
  all_goals have hvm := (extraS.mp hpre_12).1
  all_goals have hown1 : env.Owned m top (regs .x11) 24 := by rw [← hpre_2]; exact (extraS.mp hpre_12).2
  all_goals try
    first
    | refine tailW hp (by omega) hk hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9 hpre_10
        hpre_11 hpre_14 hpre_13 hpre_14.next_ge hpre_14.heapEnd_le hov hvm hown1 _ _
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ 0#64 8#64
        (hdr_kept rfl (fun _ _ => rfl) keep1_1 ?_ ?_) ?_ hret1_15 hret1_25 ?_
    | refine tailW hp (by omega) hk hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9 hpre_10
        hpre_11 hpre_14 hpre_13 hpre_14.next_ge hpre_14.heapEnd_le hov hvm hown1 _ _
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (regs .x12) (r2 .x10)
        (hdr_kept rfl keep2_1 keep3_1 ?_ ?_) ?_ hret3_15 (hret3_25.trans hret2_19) ?_
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rv_closeT
  all_goals
    have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
    obtain ⟨e8, e16, e24, e32, e40, e48, e56, e64⟩ := Multilinear.SelectorPoint.slots hlim
    obtain ⟨hF0, -⟩ := Multilinear.SelectorPoint.prologue (ret := ret) (regs := regs) hlim hpre_5
    have hgo : ∀ {R : Reg → Word} {M : MachineState} {b : Word}, R .x10 = top + 18446744073709551552#64 →
        GrowOut R M b → env.stackLimit.toNat ≤ b.toNat ∧ b.toNat < top.toNat := fun hx hb => by
      have := Multilinear.SelectorPoint.grow_in hx (by omega) hb; unfold InRange at this; omega
  -- no bytes: the dangling pointer
  · have h0 : (regs .x12).toNat = 0 := by have := hov.1; rw [hc] at this; simp at this; omega
    exact (hret1_17 (hdr_spare _ _ _ _ (by omega))).1
  · have h0 : (regs .x12).toNat = 0 := by have := hov.1; rw [hc] at this; simp at this; omega
    exact (hret1_17 (hdr_spare _ _ _ _ (by omega))).2
  · exact Multilinear.frame_call_own (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store hF0
      (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) hret1_14 (by omega) fun b hb => hgo rfl hb
  · have := hov.1; rw [hc] at this; simp at this
    exact Or.inl ⟨by omega, trivial⟩
  -- a block from `alloc`
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).1
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).2
  · exact Multilinear.frame_call_own (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_call hF0 hret2_14 (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega)
      (by omega)) hret3_14 (by omega) fun b hb => hgo rfl hb
  · have hpos : 0 < (regs .x12).toNat :=
      Nat.pos_of_ne_zero fun h => hc_2 (BitVec.eq_of_toNat_eq (by rw [hov.1, h]; rfl))
    have hn3 := hret3_14.1
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at hn3
    refine Or.inr ⟨trivial, hpos, ⟨hret2_16, ?_⟩, hret2_17⟩
    rw [hov.1] at hret2_18
    omega

/-- **`from_elem::<Option<E>>` fills its vector with `n` copies of the element**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env [(L.d_c8_d6dfd6bc, d_c8_d6dfd6bc_words)])
    {need needA needR needH : Nat} (hnA : 64 + needA ≤ need) (hnR : 64 + needR ≤ need) (hnH : 64 + needH ≤ need)
    (hal : AllocT.AllocSpecT env p L.alloc.idx needA) (hres : ReserveT.ReserveSpecT env 8 24 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need := fun o =>
  Isa.TContract.mono (total_raw env p i L hp hL hdata hnA hnR hnH hal hres hhe o)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨h1, h2, h3, hc, hs⟩, h5⟩ => ⟨⟨h1, h2, h3, hc, postS.mp hs⟩, h5⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Runtime.FromElemOptW

/-- info: 'Rv64mc.Proof.Runtime.FromElemOptW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.FromElemOptW.total
