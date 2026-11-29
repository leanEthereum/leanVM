/-
  Rv64mc.Proof.Runtime.FromElemEW

  `<E as SpecFromElem>::from_elem` (`vec![E::new(c0, 0); n]`, function 58) fills its vector with `n` copies of the
  element (`FnT`): from `FromElemT`'s precondition it ends with `ClonePostT` and `Post` (the buffer holds
  `List.replicate n (c0, 0)`), writing at most the result's slot, or the run ends with `a0 = 2`; and so its windowed
  partial contract (`specW`, by `holds_abort_code`).

  `FromElemT`'s cuts are kept (`loopW`, `tailW`, `total_raw`), each invariant its first conjunct; the loop carries the
  copies stored below its cursor (`LInvW`). The element is the register `a1` and the word `0`.

  ## Main definitions

  * `Post`, `PostW`, `FnT`, `specW`, `LInvW`

  ## Main results

  * `elist_rep_zero`, `elist_rep_store`, `elist_hdr`, `loopW`, `tailW`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Runtime.FromElemT
import Rv64mc.Proof.Runtime.FromElemOptW.Vals
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Runtime.FromElemEW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.FromElemT (FromElemPreT saved hdr hdr_kept hdr_spare keep_store LInv TailRegs)
open Rv64mc.Proof.Runtime.FromElemOptW (vecPtr_hdr)
open Rv64mc.Proof.Transcript (getMem_setMem_gt)
open Rv64mc.Gen.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- The buffer holds `n` (`a2`) copies of `E::new(c0, 0)` (`c0` in `a1`). -/
def Post (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  EListAt m' (vecPtr m' (regs .x10)) (List.replicate (regs .x12).toNat (regs .x11, 0#64))

/-- The postcondition: `ClonePostT` and `Post`. -/
def PostW (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ClonePostT env 16 regs m r' m' ∧ Post regs m r' m'

/-- **`from_elem::<E>`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (FromElemPreT env) (PostW env) SretVecOut (Stop := AbortStop)

/-- **`from_elem::<E>`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (FromElemPreT env) (PostW env) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  h.holds_abort_code

/-- `Post`, sealed so that the executor keeps it as one goal. -/
@[irreducible] def PostS (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Post regs m r' m'

theorem postS {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    PostS regs m r' m' ↔ Post regs m r' m' := by
  unfold PostS; rfl

/-- `PostW` with its values sealed. -/
def PostQ (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ClonePostT env 16 regs m r' m' ∧ PostS regs m r' m'

/-- No copies. -/
theorem elist_rep_zero {M : MachineState} {q : Word} {e : Word × Word} {j : Nat} (h : j = 0) :
    EListAt M q (List.replicate j e) := by
  subst h; exact ⟨by simpa using q.isLt, fun k hk => by simp at hk⟩

/-- **One more copy**: two stores at `q + 16 j` add copy `j`, keeping the copies below. -/
theorem elist_rep_store {M : MachineState} {q b b8 : Word} {e : Word × Word} {j : Nat}
    (hA : EListAt M q (List.replicate j e)) (hb : b.toNat = q.toNat + 16 * j) (e8 : b8.toNat = b.toNat + 8)
    (hlt : q.toNat + 16 * (j + 1) < 2 ^ 64) :
    EListAt ((M.setMem b e.1).setMem b8 e.2) q (List.replicate (j + 1) e) := by
  refine ⟨by simp only [List.length_replicate, Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  rw [List.length_replicate] at hk
  simp only [List.getElem_replicate, EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize]
  have ek : (q + BitVec.ofNat 64 (16 * k)).toNat = q.toNat + 16 * k := toNat_add_ofNat (by omega)
  have e0 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0).toNat = q.toNat + 16 * k := by
    rw [toNat_add_ofNat (by omega), ek]; rfl
  have e8' : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = q.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega), ek]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
  · have hk0 := hA.2 k (by rw [List.length_replicate]; exact hk)
    simp only [List.getElem_replicate, EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize] at hk0
    rw [getMem_setMem_gt (by rw [e0, e8]; omega), getMem_setMem_gt (by rw [e0]; omega),
      getMem_setMem_gt (by rw [e8', e8]; omega), getMem_setMem_gt (by rw [e8']; omega)]
    exact hk0
  · subst hk
    have eb : q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0 = b := BitVec.eq_of_toNat_eq (by rw [e0, hb])
    have eb8 : q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8 = b8 :=
      BitVec.eq_of_toNat_eq (by rw [e8', e8, hb])
    rw [eb, eb8, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩

/-- **The copies kept by the header's stores** into `sret` (`a`, a caller's, apart from the buffer). -/
theorem elist_hdr {env : Env} {m M : MachineState} {top a c q l : Word} {n : Nat} {e : Word × Word}
    (ho : env.Owned m top a 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hfr : n = 0 ∨ (env.next m).toNat ≤ q.toNat) (hq : n = 0 ∨ q.toNat + 16 * n ≤ env.heapEnd.toNat)
    (hA : EListAt M q (List.replicate n e)) :
    EListAt (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l) q (List.replicate n e) := by
  have hlay := env.layout
  have h2 := ho.2
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  refine hA.keep fun b hb => ?_
  unfold InRange at hb
  simp only [List.length_replicate, Layouts.E.byteSize] at hb
  have hap : ∀ x : Word, x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 → x ≠ b := by
    intro x hx
    refine Tactic.ne_of_toNat ?_
    rcases hfr with h0 | h0
    · subst h0; omega
    rcases hq with h1 | h1
    · subst h1; omega
    rcases ho.1 with h3 | h3 <;> omega
  rw [MachineState.getMem_setMem_ne (hap _ (by omega)).symm, MachineState.getMem_setMem_ne (hap _ (by omega)).symm,
    MachineState.getMem_setMem_ne (hap _ (by omega)).symm]

/-- The loop's head with values: `LInv`, and the copies below the cursor. -/
def LInvW (env : Env) (m M0 : MachineState) (top ret q : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env m M0 top ret q regs k R M ∧
    EListAt M q (List.replicate ((regs .x12).toNat - 2 - k) (regs .x11, 0#64))

set_option rv_sym.heap true in
/-- **The loop with values**, from its head; its last pass stores the last copy and copies the header to `sret`. -/
theorem loopW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 64 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m M0 : MachineState} {q : Word}
    (hk : ∀ r' m', HoldsT.post env (PostQ env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat) (hend : env.heapEnd.toNat ≤ 0x78000000)
    (hov : (regs .x12 <<< 4).toNat = 16 * (regs .x12).toNat ∧ 16 * (regs .x12).toNat < 2 ^ 63)
    (hpos : 0 < (regs .x12).toNat) (hfr : env.Fresh m M0 q (16 * (regs .x12).toNat)) (hq8 : q.toNat % 8 = 0)
    (hF0 : (env.next M0).toNat ≤ env.heapEnd.toNat) :
    ∀ k R M, LInvW env m M0 top ret q regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env m M0 top ret q regs) fun k R M ⟨hI, hA⟩ ih => ?_
  have hlay := env.layout
  have hfr1 := hfr.1
  have hfr2 := hfr.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hq1, hq2, hq3, hq4, hK, hF, hS, hcode, hnM⟩ := id hI
  clear hK
  have hX : True → _ := fun _ => hA
  clear hA
  rv_introT hI
  simp only [hdr, saved] at hI_18
  have hx16 : (R .x11 + 16#64).toNat = (R .x11).toNat + 16 := toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
  have hx8 : (R .x11 + 8#64).toNat = (R .x11).toNat + 8 := toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
  rv_symT hp stop [106]
  · -- back to the head
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hx16]; subst h0; omega))
    clear hc
    have hlo : (env.next m).toNat ≤ (R .x11).toNat := by omega
    have hhi : (R .x11).toNat + 16 ≤ (env.next M).toNat := by rw [hnM]; omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    all_goals try rv_closeT
    · have ht64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 :=
        Multilinear.slot_toNat (by decide) (by omega) (by decide)
      have := hnM ▸ hF0
      exact keep_store (keep_store hI_18 (by omega)) (by rw [hx8]; omega)
    · rw [show (regs .x12).toNat - 2 - (k - 1) = (regs .x12).toNat - 2 - k + 1 by omega]
      exact elist_rep_store (hX trivial) (by omega) hx8 (by omega)
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [hx16] at this; omega
    clear hc
    subst hk0
    rv_symT hp
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals rv_closeT
    have hwin' := hwin
    unfold InWin at hwin'
    have := hown.2
    rw [postS]
    unfold Post
    rw [vecPtr_hdr (by simp only [Layouts.Vec.byteSize] at this; omega)]
    have hrep : (regs .x12).toNat = (regs .x12).toNat - 2 - 0 + 1 + 1 := by omega
    rw [hrep]
    refine elist_hdr hown (by omega) (.inr hfr1) (.inr (by omega)) ?_
    have hx24 : (R .x11 + 24#64).toNat = (R .x11 + 16#64).toNat + 8 := by
      rw [hx16, toNat_add_ofNat (by have := env.heapEnd.isLt; omega)]
    exact elist_rep_store (elist_rep_store (hX trivial) (by omega) hx8 (by omega)) (by rw [hx16]; omega) hx24
      (by omega)

set_option rv_sym.heap true in
/-- **From `reserve`'s return, with values**: `n < 2` straight to the copy, else into the loop. -/
theorem tailW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 64 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostQ env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat) (hend : env.heapEnd.toNat ≤ 0x78000000)
    (hov : (regs .x12 <<< 4).toNat = 16 * (regs .x12).toNat ∧ 16 * (regs .x12).toNat < 2 ^ 63)
    (R : Reg → Word) (M : MachineState) (hR : TailRegs top regs R) (c q : Word)
    (hK : ∀ a, top + 18446744073709551552#64 ≤ a → M.getMem a = (hdr (saved m top ret regs) top c q).getMem a)
    (hF : env.Frame top Tactic.F m M) (hS : env.Static M) (hcode : M.code = m.code)
    (hcq : ((regs .x12).toNat = 0 ∧ c = 0#64) ∨
      (c = regs .x12 ∧ 0 < (regs .x12).toNat ∧ env.Fresh m M q (16 * (regs .x12).toNat) ∧ q.toNat % 8 = 0)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  have hK' := hK
  simp only [hdr, saved] at hK
  have hlay := env.layout
  have hwin' := hwin
  unfold InWin at hwin'
  have hown2 := hown.2
  simp only [Layouts.Vec.byteSize] at hown2
  rv_introT hR
  rcases hcq with ⟨hn0, rfl⟩ | ⟨rfl, hpos, hfr, hq8⟩
  · rv_symT hp stop [98]
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals try rv_closeT
    all_goals try (rw [postS]; unfold Post; rw [vecPtr_hdr (by omega), hn0]; exact elist_rep_zero rfl)
    all_goals exfalso
    all_goals first
      | exact hc (BitVec.eq_of_toNat_eq hn0)
      | (rw [BitVec.le_def] at hc; have : (2#64 : Word).toNat = 2 := rfl; omega)
  · have hfr1 := hfr.1
    have hfr2 := hfr.2
    have hFn := hF.2.1
    rv_symT hp stop [98]
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals rv_closeT
    all_goals try (exfalso; rw [hc] at hpos; exact absurd hpos (by decide))
    -- one element: its copy at `q`
    all_goals try (
      have h1 : (regs .x12).toNat = 0 + 1 := by have := BitVec.lt_def.1 hc_1; simp at this; omega
      rw [postS]; unfold Post; rw [vecPtr_hdr (by omega), h1]
      refine elist_hdr hown (by omega) (.inr hfr1) (.inr (by omega)) ?_
      exact elist_rep_store (elist_rep_zero rfl) (by omega) (toNat_add_ofNat (by omega)) (by omega))
    have h2 : 2 ≤ (regs .x12).toNat := BitVec.le_def.1 hc
    have hx12 : (regs .x12 <<< 4 + q + 18446744073709551600#64).toNat =
        q.toNat + 16 * (regs .x12).toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hov.1]; have := env.heapEnd.isLt; simp only [BitVec.toNat_ofNat]
      omega
    refine loopW hp hn hk hstk hnx hown hwin hal hW h16 hge hend hov hpos hfr hq8 hFn ((regs .x12).toNat - 2) _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK', hF, hS, hcode, rfl⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    all_goals try rv_closeT
    all_goals first
      | (rw [hx12]; omega)
      | (refine elist_rep_zero ?_; omega)

set_option rv_sym.heap true in
/-- The steps, over `FromElemPreT`, to `PostQ`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needH : Nat} (hnA : 64 + needA ≤ need) (hnR : 64 + needR ≤ need)
    (hnH : 64 + needH ≤ need) (hal : AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH) :
    HoldsT env p i need (FromElemPreT env) (PostQ env) SretVecOut (Stop := AbortStop) := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [80] with [hL] using [hal', hres, hhe]
  all_goals have hov := Multilinear.SelectorPoint.ovf hc_1
  all_goals try
    first
    | refine tailW hp (by omega) hk hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9
        hpre_11 hpre_10 hpre_11.next_ge hpre_11.heapEnd_le hov _ _
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ 0#64 8#64
        (hdr_kept rfl (fun _ _ => rfl) keep1_1 ?_ ?_) ?_ hret1_15 hret1_25 ?_
    | refine tailW hp (by omega) hk hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9
        hpre_11 hpre_10 hpre_11.next_ge hpre_11.heapEnd_le hov _ _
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

/-- **`from_elem::<E>` fills its vector with `n` copies of `E::new(c0, 0)`**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH : Nat} (hnA : 64 + needA ≤ need) (hnR : 64 + needR ≤ need) (hnH : 64 + needH ≤ need)
    (hal : AllocT.AllocSpecT env p L.alloc.idx needA) (hres : ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need :=
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnR hnH hal hres hhe)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨h1, h2, h3, hc, hs⟩, h5⟩ => ⟨⟨h1, h2, h3, hc, postS.mp hs⟩, h5⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Runtime.FromElemEW

/-- info: 'Rv64mc.Proof.Runtime.FromElemEW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.FromElemEW.total
