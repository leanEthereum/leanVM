/-
  Rv64mc.Proof.Layout.FromElemFormB

  `<Form as SpecFromElem>::from_elem` (`vec![form; 3]` of an empty `Form`) never aborts where the heap at entry holds
  its constant budget (`PreB`): `alloc(72)` under `Fits`, `reserve` for `3` through its contract with no abort
  (`ReserveB.ReserveSpecB`, its charge paid though the header has the room), the empty element's length check passing
  and its clones allocating nothing. The proof is `FromElemFormT`'s (`tailB` its `tail`).

  ## Main definitions

  * `fefBudget`, `PreB`, `SpecB`

  ## Main results

  * `tailB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.FromElemFormT
import Rv64mc.Proof.Runtime.FromElemOptB
import Rv64mc.Proof.Runtime.GoalB

namespace Rv64mc.Proof.Layout.FromElemFormB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecB reserveBudget)
open Rv64mc.Proof.Layout.FromElemFormT (PreT PostT hdr TRegs memOk_of fin hdr_kept hdr_spare)
open Rv64mc.Gen.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal (Link tmpl d_c8_51ab739d_words)

/-- `from_elem`'s budget: three `Form` headers with `alloc`'s rounding, and `reserve`'s charge for `3`. -/
def fefBudget (_regs : Reg → Word) (_m : MachineState) : Nat := 512

/-- `from_elem`'s precondition with no abort: `PreT` and `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env fefBudget regs m

/-- **`<Form as SpecFromElem>::from_elem` of an empty `Form`, with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) SretVecOut

set_option rv_sym.heap true in
/-- **From `reserve`'s return, with no abort**: `FromElemFormT.tail`'s run, the length check passing. -/
theorem tailB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : DataRef.InData env [(L.d_c8_51ab739d, d_c8_51ab739d_words)])
    {need needH : Nat} (hnH : 192 + needH ≤ need) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (R : Reg → Word) (M : MachineState) (q : Word) (hR : TRegs top regs R)
    (hK : ∀ a, top + 18446744073709551424#64 ≤ a →
      M.getMem a = (hdr (CloneFormsT.saved m top ret regs) top q).getMem a)
    (hF : env.Frame top Tactic.F m M) (hS : env.Static M) (hcode : M.code = m.code) (hSm : env.Static m)
    (hq1 : (env.next m).toNat ≤ q.toNat) (hq2 : q.toNat + 72 ≤ (env.next M).toNat) (hq8 : q.toNat % 8 = 0)
    (he : ∀ b : Word, (regs .x11).toNat ≤ b.toNat → b.toNat < (regs .x11).toNat + 24 → M.getMem b = m.getMem b) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  obtain ⟨hM, s168, s160⟩ := memOk_of hlim (hF.1.trans hF.2.1) hSm hK hF hS hcode
  have hfin := fin hp hL hk hlim hW h16 hpre h2
  simp only [hdr, CloneFormsT.saved] at hK
  obtain ⟨hown, hwin, hal, hown1, hv, hlen⟩ := hpre
  have hw1 := hd.words (List.mem_singleton_self _)
  have hdw := Runtime.FromElemT.data0 hW hd (by decide)
  have h0 : m.getMem (regs .x11 + 16#64) = 0#64 := by rw [← vecLen_eq]; exact hlen
  rv_introT hR
  rv_symT hp stop [96] with [hL, hw1, h0] using [hhe]
  -- the length check's failure: not reached, the element is empty
  all_goals try (intro _ _ _ _ _ _
                 rw [h0] at hc
                 exact absurd hc (by decide))
  all_goals try exact hdw.1
  · -- the first `Form`'s header stored at `q`: to the join
    have hlay := env.layout
    have hnM := hF.2.1
    have h24 : (regs .x11).toNat + 24 < 2 ^ 64 := hown1.2
    have hq24 : q.toNat + 24 < 2 ^ 64 := by omega
    have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
    have e8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
    obtain ⟨m1, n1, k1⟩ := CloneFormsT.heap_store (a := q) (v := 0#64) (by omega) hM (by omega) (by omega)
    obtain ⟨m2, n2, k2⟩ := CloneFormsT.heap_store (a := q + 8#64) (v := 8#64) (by omega) m1 (by omega)
      (by rw [n1]; omega)
    obtain ⟨m3, n3, k3⟩ := CloneFormsT.heap_store (a := q + 16#64) (v := m.getMem (regs .x11 + 16#64)) (by omega) m2
      (by omega) (by rw [n2, n1]; omega)
    have hk3 : ∀ b : Word, (b.toNat < q.toNat ∨ q.toNat + 24 ≤ b.toNat) →
        (((M.setMem q 0#64).setMem (q + 8#64) 8#64).setMem (q + 16#64) (m.getMem (regs .x11 + 16#64))).getMem b =
          M.getMem b := fun b hb => by
      rw [k3 b (ne _ _ (by omega)), k2 b (ne _ _ (by omega)), k1 b (ne _ _ (by omega))]
    have hsep : ∀ b : Word, (regs .x11).toNat ≤ b.toNat → b.toNat < (regs .x11).toNat + 24 →
        b.toNat < q.toNat ∨ q.toNat + 24 ≤ b.toNat := fun b hb1 hb2 => by
      have := hown1.1; rw [h2] at this; rcases this with h | h <;> omega
    refine hfin _ _ q ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩ m3 ?_ ?_ hq1 (by rw [n3, n2, n1]; exact hq2) hq8 ?_ ?_ ?_
      fun b h1 h2 => (hk3 b (hsep b h1 h2)).trans (he b h1 h2)
    · show m.getMem (regs .x11 + 16#64) = 0#64
      exact h0
    · rw [hk3 _ (by rw [CloneFormsT.es (k := 168) rfl (by omega)]; omega)]; exact s168
    · rw [hk3 _ (by rw [CloneFormsT.es (k := 160) rfl (by omega)]; omega)]; exact s160
    · rw [k3 _ (ne _ _ (by omega)), k2 _ (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    · rw [k3 _ (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq, h0]
  · -- a nonzero length: not reached
    exact absurd (by rw [h0]; rfl) hc

set_option rv_sym.heap true in
/-- **`<Form as SpecFromElem>::from_elem` with no abort** for an empty element, with 192 bytes of stack beyond its
    callees', given its bound's word in the static data. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_51ab739d, d_c8_51ab739d_words)])
    {need needA needR needH : Nat} (hnA : 192 + needA ≤ need) (hnR : 192 + needR ≤ need)
    (hnH : 192 + needH ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecB env 8 24 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) : SpecB env p i need := by
  have hw1 := hd.words (List.mem_singleton_self _)
  rv_autoT hp stop [56] with [hL, hw1] using [hac, hres, hhe]
  all_goals try (simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rv_closeT)
  -- `alloc`'s `Fits` and `reserve`'s (the header holds `3` and length `0`)
  all_goals try (unfold_in allocBudget
                 simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
                 have hf := hpre_19
                 unfold Fits fefBudget at hf
                 simp only [BitVec.toNat_ofNat] at hf ⊢
                 omega)
  all_goals try (unfold_in Fits
                 unfold reserveBudget
                 have hf := hpre_19
                 unfold Fits fefBudget at hf
                 have hn1 := hret1_19
                 simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hn1
                 simp only [vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, BitVec.add_zero, Lprog.updReg_apply,
                   Tactic.rf, reduceCtorEq, ↓reduceIte]
                 rv_mem
                 simp only [BitVec.toNat_ofNat] at hn1 ⊢
                 omega)
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  obtain ⟨hsl0, hF0, -, -⟩ := CloneFormsT.saved_ok (top := top) (ret := ret) (regs := regs) (by omega) hpre_5 hpre_4
  have e : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 192 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => CloneFormsT.es hc (by omega)
  have e192 := e 18446744073709551424#64 192 rfl (by omega)
  have e168 := e 18446744073709551448#64 168 rfl (by omega)
  have e160 := e 18446744073709551456#64 160 rfl (by omega)
  have e152 := e 18446744073709551464#64 152 rfl (by omega)
  have hgo : ∀ {R : Reg → Word} {M : MachineState} {b : Word}, R .x10 = top + 18446744073709551448#64 →
      GrowOut R M b → env.stackLimit.toNat ≤ b.toNat ∧ b.toNat < top.toNat := fun hx hb => by
    have := Multilinear.SelectorPoint.grow_in hx (by omega) hb; unfold InRange at this; omega
  have hF3 : env.Frame top Tactic.F m m3 :=
    Multilinear.frame_call_own (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_call hF0 hret1_14 (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega)
      (by omega)) hret3_14 (by omega) fun b hb => hgo rfl hb
  have hn3 := hret3_14.1
  rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)] at hn3
  have hown1 : env.Owned m top (regs .x11) 24 := by rw [← hpre_2]; exact ⟨hpre_10, hpre_11⟩
  refine tailB hp hL hd hnH hhe hk hpre_3 hpre_21 hpre_20
    ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, ⟨hpre_10, hpre_11⟩, ⟨hpre_12, ⟨hpre_13, hpre_14, hpre_15, hpre_16⟩, hpre_17⟩,
      hpre_18⟩ hpre_2 _ _ (r1 .x10) ⟨rfl, rfl, rfl⟩ (hdr_kept rfl keep1_1 keep3_1 ?_ ?_) hF3 hret3_15 ?_ hpre_4
    hret1_16 (by simp only [BitVec.toNat_ofNat] at hret1_18; omega) hret1_17 fun b h1 h2 =>
      Runtime.ReserveT.getMem_owned hF3 hown1 hpre_5 (by omega) ⟨h1, h2⟩ id
  · exact (hret3_17 (hdr_spare _ _ _)).1
  · exact (hret3_17 (hdr_spare _ _ _)).2
  · rw [hret3_26]; simp only [MachineState.code_setMem]; rw [hret1_20]; simp only [MachineState.code_setMem]

/-- An object `Owned` at the stack pointer is `Placed`. -/
theorem placed_of_owned {env : Env} {m : MachineState} {sp top a : Word} {n : Nat} (h : env.Owned m sp a n)
    (ht : sp = top) (hs : env.stackLimit.toNat ≤ top.toNat) : Runtime.WinB.Placed env m a n := by
  rcases h.1 with h1 | h1
  · exact .inl h1
  · subst ht; exact .inr (by omega)

/-- `PreB` at the heap end `hE = NEXT + fefBudget`: the result's slot and the element `Owned`, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + fefBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, ho, hv, hl⟩, hf⟩, -⟩, -⟩ := h
  have hs' : env.stackLimit.toNat ≤ top.toNat := by omega
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw (placed_of_owned hp ht hs') hn hge, ha, ho,
    Runtime.WinB.VecT.lower hv (placed_of_owned ho ht hs') hn hge, hl⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`from_elem`'s heap use**: `NEXT` at most `fefBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + fefBudget regs m)
      SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.FromElemFormB

/-- info: 'Rv64mc.Proof.Layout.FromElemFormB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FromElemFormB.total
