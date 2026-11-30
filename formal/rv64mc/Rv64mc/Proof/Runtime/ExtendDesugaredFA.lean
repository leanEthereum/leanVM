/-
  Rv64mc.Proof.Runtime.ExtendDesugaredFA

  A second functional contract of `Vec<(StackWeight, E)>::extend_desugared` (function 64), beside
  `ExtendDesugaredF.FnT`: its postcondition adds, for each pushed element, its point's buffer apart from the returned
  vector's buffer (`PostA`), which the loop's `VInv` carries (`ElF`'s `ApartB`) and `postV_of` drops. The proof is
  `ExtendDesugaredF`'s (`loop`, `total`) with `postA_of` beside `postV_of` at the return.

  ## Main definitions

  * `PostA`, `PostFA`, `FnTA`, `specWA`

  ## Main results

  * `postA_of`, `postF_of`, `ofTA`, `loopA`, `totalA`
-/

import Rv64mc.Proof.Runtime.ExtendDesugaredF

namespace Rv64mc.Proof.Runtime.ExtendDesugaredF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Runtime.ExtendDesugaredT
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (LInvW PInvW Ex Elems ex_keep ex_refl pre_live words_of_bytes SlotOk pts_of
  PostW add_add add0)
open LeanVM.Protocol.Verifier (ColumnClaim)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Gen.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

/-- **Each pushed element's point apart from the returned buffer**: for the `k`th pushed element, an `Eq` weight of
    point `pt`, its point's buffer (`vecPtr` of its weight's `Vec<E>`, `16 * pt.length` bytes) ends before the vector's
    buffer or starts after its capacity's end. -/
def PostA (l : Model.LayoutRust) (cs : List ColumnClaim) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  ∀ k (h : k < (cs.filterMap (Model.onStackRust l)).length) pt, (cs.filterMap (Model.onStackRust l))[k].1 = .eq pt →
    (vecPtr m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (80 * (vecLen m (regs .x10)).toNat) +
      BitVec.ofNat 64 (Layouts.StackClaim.byteSize * k + Layouts.StackClaim.f0) +
      BitVec.ofNat 64 Layouts.StackWeight.Eq.f0)).toNat + 16 * pt.length ≤ (vecPtr m' (regs .x10)).toNat ∨
    (vecPtr m' (regs .x10)).toNat + 80 * (vecCap m' (regs .x10)).toNat ≤
      (vecPtr m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (80 * (vecLen m (regs .x10)).toNat) +
        BitVec.ofNat 64 (Layouts.StackClaim.byteSize * k + Layouts.StackClaim.f0) +
        BitVec.ofNat 64 Layouts.StackWeight.Eq.f0)).toNat

/-- **The second functional postcondition**: `PostW`, `PostV` and `PostA`. -/
def PostFA (env : Env) (l : Model.LayoutRust) (cs : List ColumnClaim) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostW env regs m r' m' ∧ PostV env l cs regs m m' ∧ PostA l cs regs m m'

theorem postF_of {env : Env} {l : Model.LayoutRust} {cs : List ColumnClaim} {regs r' : Reg → Word}
    {m m' : MachineState} (h : PostFA env l cs regs m r' m') : PostF env l cs regs m r' m' :=
  ⟨h.1, h.2.1⟩

/-- **`extend_desugared`'s second functional total contract**: `FnT`'s with `PostA`. -/
def FnTA (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l cs, HoldsT env p i need (PreF env l cs) (PostFA env l cs) Out AbortStop

/-- **Its windowed partial contract.** -/
def specWA (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l cs, HoldsW env p i need (PreF env l cs) (PostFA env l cs) Out

theorem ofTA {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnTA env p i need) : specWA env p i need :=
  fun l cs => (h l cs).holds_abort_code

variable {env : Env}

/-- **`PostA` at the return** from `VInv` of all the claims' elements. -/
theorem postA_of {l : Model.LayoutRust} {cs : List ColumnClaim} {regs : Reg → Word} {m M : MachineState}
    (hI : VInv env m (regs .x10) (cs.filterMap (Model.onStackRust l)) M) (hV : VecT env M (regs .x10) 80) :
    PostA l cs regs m M := by
  obtain ⟨hl0, -, he0⟩ := hI
  intro k hk pt' hx'
  obtain ⟨pt, ptr, cap, hx, -, hv, -, -, ha⟩ := he0 k hk
  rw [hx] at hx'
  cases hx'
  have ea : vecPtr M (regs .x10) + BitVec.ofNat 64 (80 * (vecLen m (regs .x10)).toNat) +
      BitVec.ofNat 64 (Layouts.StackClaim.byteSize * k + Layouts.StackClaim.f0) +
      BitVec.ofNat 64 Layouts.StackWeight.Eq.f0 =
      vecPtr M (regs .x10) + BitVec.ofNat 64 (80 * ((vecLen m (regs .x10)).toNat + k)) + 8#64 := by
    rw [add_add, add_add, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_add]
    congr 2
    simp only [Layouts.StackClaim.byteSize, Layouts.StackClaim.f0, Layouts.StackWeight.Eq.f0]
    ring
  have hp : vecPtr M (vecPtr M (regs .x10) + BitVec.ofNat 64 (80 * ((vecLen m (regs .x10)).toNat + k)) + 8#64) =
      ptr := hv.ptr_eq
  rw [ea, hp]
  have hc := hV.2.2
  unfold ApartB at ha
  omega

-- Raised: one executor run over a pass (`on_stack`'s call, the push and its `reserve` branch) and the closings of
-- both branches in one declaration exceed the default budget, as in `loop`; measured with `#count_heartbeats` under
-- `Elab.async false`, the limit at about 1.5 times the use.
set_option maxHeartbeats 730000 in
set_option rv_sym.heap true in
/-- **The loop**, `loop`'s proof to `PostFA`. -/
theorem loopA (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needO needC needR : Nat} (hnO : 144 + needO ≤ need) (hnC : 144 + needC ≤ need)
    (hnR : 144 + needR ≤ need)
    (hos : Bus.OnStackF.FnT env p L.onStack.idx needO) (hmc : MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hdr : DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    {lm : Model.LayoutRust} {cs : List ColumnClaim}
    (hk : ∀ r' m', HoldsT.post env (PostFA env lm cs) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hst : (regs .x2).toNat ≤ (regs .x10).toNat) (h2 : regs .x2 = top) (hVm : VecT env m (regs .x10) 80)
    {c0 e l : Word}
    (hce : (e.toNat - c0.toNat) % 48 = 0)
    (hcw : e = c0 ∨ InWin env c0 (e.toNat - c0.toNat) ∧ c0.toNat % 8 = 0 ∧
      env.Owned m top c0 (e.toNat - c0.toNat) ∧
      Away m (regs .x10) c0 (e.toNat - c0.toNat))
    (hpt : ∀ c : Word, c0.toNat ≤ c.toNat → c.toNat + 48 ≤ e.toNat → (c.toNat - c0.toNat) % 48 = 0 →
      OwnSlice env m top (m.getMem (c + 8#64)) (m.getMem (c + 16#64)).toNat)
    (hlw : InWin env l 192) (hla : l.toNat % 8 = 0) (hlo : env.Owned m top l 192) (hlA : Away m (regs .x10) l 192)
    (hpl : (m.getMem (l + 112#64)).toNat = 0 ∨
      InWin env (m.getMem (l + 104#64)) (24 * (m.getMem (l + 112#64)).toNat) ∧
      (m.getMem (l + 104#64)).toNat % 8 = 0 ∧
      env.Owned m top (m.getMem (l + 104#64)) (24 * (m.getMem (l + 112#64)).toNat))
    (hcs : e.toNat - c0.toNat = 48 * cs.length)
    (hCl : ArrayAt Layouts.ColumnClaim.byteSize (Spec.Bus.ColumnClaimAt env) m c0 cs)
    (hCa : ∀ k (h : k < cs.length), Away m (regs .x10)
      (vecPtr m (c0 + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) + BitVec.ofNat 64 Layouts.ColumnClaim.point))
      (Layouts.E.byteSize * cs[k].point.length))
    (hpa : Spec.Bus.OnStack.PlacementsAt env m l lm.placements)
    (hpL : (m.getMem (l + 104#64)).toNat + 24 * lm.placements.length ≤ (env.next m).toNat)
    (hplA : Away m (regs .x10) (m.getMem (l + 104#64)) (24 * lm.placements.length))
    (hsl : m.getMem (l + BitVec.ofNat 64 Layouts.Layout.stack_log) = BitVec.ofNat 64 lm.stackLog)
    (hslt : lm.stackLog < 2 ^ 64) (hbd : Bus.OnStackW.Bound lm) (hne : PtNe lm cs)
    (hn0 : (vecLen m (regs .x10)).toNat ≠ 0) :
    ∀ k R M, LInvF env lm cs ret top regs m e l k R M ∧ c0.toNat + 48 * k ≤ e.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k R M hI0 ih => ?_
  obtain ⟨⟨⟨hI1, hX⟩, hY⟩, hck0⟩ := hI0
  have hI := And.intro hI1 hck0
  clear hI1 hck0
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, h11, hM, hV, hB⟩, hck⟩ := id hI
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  -- what `on_stack` reads, kept at the head
  have hplM : True → Spec.Bus.OnStack.PlacementsAt env M l lm.placements := fun _ =>
    pla_keep hpa (by have := hlw.lt; omega) (keeps_of hM (by omega) hlo.1 (away_out hlA))
      (keeps_of hM (by omega) (.inl hpL) (away_out hplA)) hM.1.1
  have hslM : True → M.getMem (l + BitVec.ofNat 64 Layouts.Layout.stack_log) = BitVec.ofNat 64 lm.stackLog :=
    fun _ => by
      have hl1 := hlw.lt
      have e168 : (l + BitVec.ofNat 64 Layouts.Layout.stack_log).toNat = l.toNat + 168 :=
        toNat_add_ofNat (by simp only [Layouts.Layout.stack_log]; omega)
      rw [keeps_of hM (by omega) hlo.1 (away_out hlA) _ ⟨by rw [e168]; omega, by rw [e168]; omega⟩]
      exact hsl
  replace hCl := fun (_ : True) => hCl
  replace hCa := fun (_ : True) => hCa
  replace hpa := fun (_ : True) => hpa
  replace hpL := fun (_ : True) => hpL
  replace hplA := fun (_ : True) => hplA
  replace hsl := fun (_ : True) => hsl
  replace hne := fun (_ : True) => hne
  replace hn0 := fun (_ : True) => hn0
  replace hcw := fun (_ : True) => hcw
  replace hpt := fun (_ : True) => hpt
  replace hlo := fun (_ : True) => hlo
  replace hlA := fun (_ : True) => hlA
  replace hpl := fun (_ : True) => hpl
  have hlay := env.layout
  have hhe := hW.heapEnd_le
  have hnM := hM.1.2.1
  have hnm := hM.1.1
  have hs : top.toNat ≤ (regs .x10).toNat := h2 ▸ hst
  have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rv_introT hI
  rv_symT hp stop [40] with [hL, hlim] using [hos lm (cs.getD (cs.length - k) default)]
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  -- the end: the return
  · refine ⟨?_, hM.1, hM.2.2.1, ⟨⟨hV, hB⟩, by rw [h2]; exact hX trivial⟩, ?_⟩
    · rv_closeT
    · have hk0 : k = 0 := by
        have := congrArg BitVec.toNat hc; omega
      subst hk0
      have hv := hY trivial
      simp only [pushed, Nat.sub_zero, List.take_length] at hv
      exact ⟨postV_of hv hV (hn0 trivial), postA_of hv hV⟩
  -- a claim: `on_stack`'s precondition
  all_goals
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by subst h; omega))
    obtain ⟨hcw1, hca, hco, hcA⟩ := (hcw trivial).resolve_left (fun h => by subst h; omega)
    have hcl := hcw1.lt
    have hko : ∀ b : Word, c0.toNat ≤ b.toNat → b.toNat + 8 ≤ e.toNat → M.getMem b = m.getMem b :=
      fun b h1 h2 =>
      kept hM (by omega) (by rcases hco.1 with h | h <;> omega) (by
        unfold Out InRange; unfold Away at hcA; rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq] at hcA ⊢
        omega)
    have hlko : ∀ b : Word, l.toNat ≤ b.toNat → b.toNat + 8 ≤ l.toNat + 192 → M.getMem b = m.getMem b :=
      fun b h1 h2 => kept hM (by omega) (by rcases (hlo trivial).1 with h | h <;> omega) (by
        have hA := hlA trivial
        unfold Out InRange; unfold Away at hA; rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq] at hA ⊢
        omega)
  · unfold InWin at hcw1; omega
  · omega
  · rcases hco.1 with h | h <;> omega
  · have := hco.2; omega
  · rcases (hlo trivial).1 with h | h <;> omega
  · rcases hco.1 with h | h <;> omega
  · have hl1 := hlw.lt
    rw [hlko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      hlko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    rcases hpl trivial with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, ⟨h3.1.imp (fun h => by omega) (fun h => by omega), h3.2⟩⟩
  · rw [hko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      hko _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact Multilinear.OwnSliceT.OwnSlice.frame (hpt trivial (R .x11) (by omega) (by omega) (by omega)) hM.1 (by omega)
  -- `on_stack`'s values: the claim the loop is at, the placements, `stack_log`
  · have hj : cs.length - k < cs.length := by omega
    have hx11 : R .x11 = c0 + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * (cs.length - k)) :=
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat (by simp only [Layouts.ColumnClaim.byteSize]; omega)]
        simp only [Layouts.ColumnClaim.byteSize]; omega)
    have hcj := hCl trivial _ hj
    have hpj := hCa trivial _ hj
    rw [← hx11] at hcj hpj
    have hpl' := hcj.2.2.2.1
    unfold Env.Live at hpl'
    rw [List.getD_eq_getElem _ _ hj]
    apply preS_at <;> try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · exact ⟨.inr (by rw [e144, e136]; omega), by rw [e136]; omega⟩
    · exact ⟨by rcases hco.1 with h | h
                · exact .inl (by omega)
                · exact .inr (by rw [e144]; omega), by omega⟩
    · have hl1 := hlw.lt
      exact ⟨by rcases (hlo trivial).1 with h | h
                · exact .inl (by omega)
                · exact .inr (by rw [e144]; omega), by omega⟩
    · rw [e136]; rcases hco.1 with h | h <;> omega
    · refine cca_keep hcj (by omega) (keeps_of hM (by omega) ?_ fun b hb => away_out hcA b ?_)
        (keeps_of hM (by omega) (.inl hpl') (away_out hpj)) hnm
      · rcases hco.1 with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
      · unfold InRange at hb ⊢; omega
    · exact hplM trivial
    · exact hslM trivial
    · exact hslt
    · exact hbd
  -- after `on_stack`
  · have hho := hret1_14
    have hM1 := (hM.call_at slots (by omega) hlim e144 hret1_14 (fun a ha => by
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.OptionStackClaim.byteSize] at ha
        omega) keep1_1 hret1_18 hret1_15).1
    have kh : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 →
        m1.getMem b = M.getMem b := fun b h1 h2 => keep1_1 b (Tactic.le_of_toNat (by omega)) fun h => by
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.OptionStackClaim.byteSize] at h
      omega
    have hwl := hV.1.lt
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    refine push env p i L hp hL hnC hnR hmc hdr hstop hstk hal hW hst h2 (e := e) (l := l) (k := k - 1) hVm
      (fun R' M' h => ih (k - 1) R' M' (by omega) ⟨h, by omega⟩) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hM1,
        Layout.FormReprT.vecT_keep hV hret1_14.1 kh, ?_⟩, fun _ => ⟨?_, ?_⟩⟩,
        fun _ => ⟨Model.onStackRust lm (cs.getD (cs.length - k) default), pushed lm cs (cs.length - k), ?_, ?_, ?_⟩⟩
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
    · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq, kh _ (by omega) (by omega),
        kh _ (by omega) (by omega), ← Runtime.VecHdrT.vecPtr_eq, ← Runtime.VecHdrT.vecCap_eq]
      exact hB
    · refine ex_keep (hX trivial) hV hnm hVm kh (fun b hb => keep1_2 b (.inl hb) fun h => ?_) hret1_14.1
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.OptionStackClaim.byteSize] at h
      omega
    · exact hret1_16.imp id fun h => ⟨h.1, h.2.1⟩
    · refine vinv_keep (hY trivial) hV kh (fun b hb => keep1_2 b (.inl hb) fun h => ?_) hret1_14.1
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.OptionStackClaim.byteSize] at h
      omega
    · have hj : cs.length - k < cs.length := by omega
      have hmem : cs.getD (cs.length - k) default ∈ cs := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
      have hpo := Bus.OnStackF.postS.mp hret1_17
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hpo
      refine slot_of hpo (fun w v h => hne trivial _ hmem w v h) hV ?_ ?_
      · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, kh _ (by omega) (by omega)]
      · rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, kh _ (by omega) (by omega)]
    · have hj : cs.length - k < cs.length := by omega
      rw [show cs.length - (k - 1) = cs.length - k + 1 by omega, pushed_succ lm cs hj]

set_option rv_sym.heap true in
/-- **`extend_desugared`'s second functional contract holds**: `total`'s proof over `loopA`. -/
theorem totalA (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needO needC needR : Nat} (hnO : 144 + needO ≤ need) (hnC : 144 + needC ≤ need)
    (hnR : 144 + needR ≤ need)
    (hos : Bus.OnStackF.FnT env p L.onStack.idx needO) (hmc : MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hdr : DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR) :
    FnTA env p i need := by
  intro lm cs
  rv_autoT hp stop [2] with [hL]
  replace hpre_19 := fun (_ : True) => hpre_19
  replace hpre_20 := fun (_ : True) => hpre_20
  replace hpre_21 := fun (_ : True) => hpre_21
  replace hpre_23 := fun (_ : True) => hpre_23
  replace hpre_25 := fun (_ : True) => hpre_25
  replace hpre_26 := fun (_ : True) => hpre_26
  replace hpre_27 := fun (_ : True) => hpre_27
  have hlim144 : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_symT hp stop [28] through [26] with [hL, hlim144]
  have hlay := env.layout
  have hV : VecT env m (regs .x10) 80 := ⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩, hpre_11⟩
  have hwl := hV.1.lt
  have hs : top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_12
  have kp : ∀ b : Word, top.toNat ≤ b.toNat → (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
      (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
      (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).getMem b =
      m.getMem b := fun b hb => pro_keep (by omega) hb
  have hP : Mem env ret top regs m (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
      (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
      (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  have k0 := kp (regs .x10) hs
  have k8 := kp (regs .x10 + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega)
  have hpt0 := hpre_20 trivial
  rw [hpre_2] at hpt0
  obtain ⟨hcs, hCl, hCa, hpa, hsl, hslt, hbd, hplA, hne, hn0⟩ := fun_iff.mp hpre_28
  have e104 : vecPtr m (m.getMem (regs .x11 + 16#64) + BitVec.ofNat 64 Layouts.Layout.placements) =
      m.getMem (m.getMem (regs .x11 + 16#64) + 104#64) := by
    unfold vecPtr; rw [ExtendDesugaredWT.add_add]; rfl
  have e112 : vecLen m (m.getMem (regs .x11 + 16#64) + BitVec.ofNat 64 Layouts.Layout.placements) =
      m.getMem (m.getMem (regs .x11 + 16#64) + 112#64) := by
    unfold vecLen; rw [ExtendDesugaredWT.add_add]; rfl
  have hpL := hpa.2.2
  have hpn := hpa.1.1
  have hpw := hpa.2.1
  rw [e104] at hpL hpn
  rw [e112] at hpw
  unfold Env.Live at hpL
  simp only [Layouts.OptionPlacement.byteSize] at hpL hpn
  have hpw' : (m.getMem (m.getMem (regs .x11 + 16#64) + 112#64)).toNat = lm.placements.length := by
    rw [hpw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hplA' := hplA
  unfold ExtendDesugaredB.PlAway at hplA'
  rw [hpw'] at hplA'
  refine loopA env p i L hp hL hnO hnC hnR hos hmc hdr hstop hk hpre_3 hpre_29 hpre_30 hpre_12 hpre_2 hV hpre_18
    (hpre_2 ▸ hpre_19 trivial) (pts_of hpre_17 hpt0) (hpre_21 trivial) hpre_22
    ⟨hpre_2 ▸ hpre_23 trivial, hpre_24⟩ ⟨hpre_25 trivial, hpre_26 trivial⟩ (hpre_2 ▸ hpre_27 trivial)
    hcs hCl hCa hpa hpL hplA' hsl hslt hbd hne hn0
    (((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) / 48) _ _
    ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hP,
      Layout.FormReprT.vecT_keep hV (by rv_closeT) fun b h1 h2 => kp b (by omega), .inl ?_⟩, fun _ => ?_⟩,
      fun _ => ?_⟩, ?_⟩
  · simp only [Tactic.rf]; omega
  · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq,
      k0, k8]
    exact ⟨rfl, rfl⟩
  all_goals
    have hpk := Whir.StackWeightEvaluateT.pro_keep (env := env) (m := m) (top := top) (v1 := ret) (v2 := regs .x8)
      (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19) (v6 := regs .x20) (v7 := regs .x21) (by omega)
    have hnx := hP.1.2.1
    rw [hpk.1] at hnx
  · refine ex_keep (ex_refl id) hV (Nat.le_refl _) hV (fun b h1 h2 => kp b (by omega))
      (fun b hb => hpk.2 b (.inl (by omega))) (by rw [hpk.1])
  · rw [show cs.length - ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) / 48 = 0 by omega]
    have k16 := kp (regs .x10 + 16#64) (by rw [toNat_add_ofNat (by omega)]; omega)
    exact vinv_init hV (by rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, k8])
      (by rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq, k16]) fun b hb => hpk.2 b (.inl (by omega))
  · omega

end Rv64mc.Proof.Runtime.ExtendDesugaredF

/-- info: 'Rv64mc.Proof.Runtime.ExtendDesugaredF.totalA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ExtendDesugaredF.totalA
