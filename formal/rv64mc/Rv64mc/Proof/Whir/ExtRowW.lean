/-
  Rv64mc.Proof.Whir.ExtRowW

  `verifier::whir::ext_row(words)` computes `Model.extRowRust` (`FnT`): from `ExtRowT.PreT` and `ExtRow.Pre` (the
  words `ws` a live slice), it ends with `ExtRowT.PostT` and `ExtRow.Post` (a fresh `Vec<E>` of the words' full
  pairs), writing at most the slot, or the run ends with `a0 = 2`; and so its windowed partial contract (`specW`, by
  `holds_abort_code`). `ExtRowT`'s parts re-run with the words and the buffer's contents carried: the words are live
  at the entry, the buffer fresh, so the copy loop's stores (`EBufW.push`, one pair a pass, `ExtRowW.ev_succ`) keep
  the words, and `alloc`'s and `reserve`'s frames keep both.

  ## Main definitions

  * `PreF`, `PostW`, `FnT`, `specW`, `LInvW`, `FinInvW`, `RInvW`

  ## Main results

  * `post_of`, `fin_okW`, `loopW`, `res_okW`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.ExtRowT
import Rv64mc.Proof.Whir.ExtRowW.Model
import Rv64mc.Proof.Runtime.EBufW
import Rv64mc.Proof.Runtime.WBufW
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Whir.ExtRowW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Whir.ExtRowT
open Rv64mc.Proof.Whir.VecWordT (vecT_stores)
open Rv64mc.Gen.Verifier.Whir.ExtRow (Link tmpl)

/-- The precondition: `ExtRowT.PreT` and `ExtRow.Pre`. -/
def PreF (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ExtRow.Pre env ws regs m

/-- The postcondition: `ExtRowT.PostT` and `ExtRow.Post`. -/
def PostW (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ ExtRow.Post env ws regs m r' m'

/-- **`ext_row`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (PreF env ws) (PostW env ws) (SretOut Layouts.Vec.byteSize) (Stop := AbortStop)

/-- **`ext_row`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsW env p i need (PreF env ws) (PostW env ws) (SretOut Layouts.Vec.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun ws => (h ws).holds_abort_code

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The `Vec<E>` the exit writes**: the header `(c, q, n)` stored into the slot, the buffer holding `ws`' full
    pairs, fresh unless it has no capacity. -/
theorem post_of {env : Env} {m M : MachineState} {top a c q : Word} {ws : List Word} {n : Nat}
    (hw : InWin env a 24) (ha : a.toNat % 8 = 0) (ho : env.Owned m top a 24)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hb : BufT env M c q 16) (hc : c.toNat * 16 < 2 ^ 63)
    (hn : n ≤ c.toNat) (hfr : c = 0#64 ∨ (env.next m).toNat ≤ q.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (he : EListAt M q ((Model.extRowRust ws).map Model.limbs)) (hl : (Model.extRowRust ws).length = n) :
    Spec.Multilinear.FreshVecE env m (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) (BitVec.ofNat 64 n))
      a (Model.extRowRust ws) := by
  have hlt := hw.lt
  have hlay := env.layout
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have n1 : a ≠ a + 16#64 := Tactic.ne_of_toNat (by rw [e16]; omega)
  have n2 : a ≠ a + 8#64 := Tactic.ne_of_toNat (by rw [e8]; omega)
  have n3 : a + 8#64 ≠ a + 16#64 := Tactic.ne_of_toNat (by rw [e8, e16]; omega)
  have hna : ∀ x : Word, x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 → x ≠ env.nextAddr :=
    fun x hx => hw.ne_next (by omega) (by omega)
  have hnn : env.next (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) (BitVec.ofNat 64 n)) = env.next M := by
    rw [Tactic.next_setMem (hna _ (by omega)), Tactic.next_setMem (hna _ (by omega)),
      Tactic.next_setMem (hna _ (by omega))]
  have hn64 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  -- the buffer's words lie apart from the slot: empty, or fresh while the slot is not
  have hk : ∀ (x v : Word) (N : MachineState), x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 →
      Keeps N (N.setMem x v) q (Layouts.E.byteSize * ((Model.extRowRust ws).map Model.limbs).length) := by
    intro x v N hx
    refine Keeps.setMem fun hr => ?_
    unfold InRange at hr
    simp only [List.length_map, hl, Layouts.E.byteSize] at hr
    rcases hfr with h0 | h0
    · have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega
    · rcases hb with hb | ⟨-, hb, -⟩
      · omega
      · unfold Env.Live at hb; rcases ho.1 with h1 | h1 <;> omega
  refine ⟨q, c.toNat, ⟨?_, ?_, ?_, by simpa [hl] using hn, by omega,
    ((he.keep (hk _ _ _ (by omega))).keep (hk _ _ _ (by omega))).keep (hk _ _ _ (by omega))⟩, ?_⟩
  · simp only [vecPtr, Layouts.Vec.ptr]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_eq]
  · simp only [vecCap, Layouts.Vec.cap]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, MachineState.getMem_setMem_ne n1,
      MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [vecLen, Layouts.Vec.len, List.length_map, hl]
    rw [show BitVec.ofNat 64 16 = 16#64 from rfl, MachineState.getMem_setMem_eq]
  · by_cases h0 : c.toNat = 0
    · exact .inl h0
    · obtain ⟨-, hb, -⟩ := hb.resolve_left h0
      refine .inr ⟨hfr.resolve_left fun e => h0 (by rw [e]; rfl), ?_⟩
      rw [hnn]; unfold Env.Live at hb; simp only [Layouts.E.byteSize]; omega

/-- The exit with values: `FinInv`, the buffer holding `ws`' full pairs. -/
def FinInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FinInv env ret top regs m n R M ∧
    EListAt M (M.getMem (top + 18446744073709551560#64)) ((Model.extRowRust ws).map Model.limbs) ∧
    (Model.extRowRust ws).length = n

set_option rv_sym.heap true in
/-- **The exit with values**: the vector's header copied into the slot, the epilogue, the return. -/
theorem fin_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {ws : List Word}
    (hk : ∀ r' m', HoldsT.post env (PostW env ws) (SretOut Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 64 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) {n : Nat} :
    ∀ R M, FinInvW env ret top regs m ws n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinvW
  obtain ⟨hinv, he, hel⟩ := hinvW
  obtain ⟨-, -, -, hnl, hn64, -, hF, -, -, -, hb, hcap, hncap, hfr, -⟩ := id hinv
  have hlS := hwS.lt
  have hn' : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have hpost := post_of hwS haS hoS (by omega) hb hcap hncap hfr hF.2.1 he hel
  have hX : True → _ := fun _ => hpost
  clear hpost he
  rv_introT hinv
  have hlc : (BitVec.ofNat 64 n).toNat ≤ (M.getMem (top + 18446744073709551552#64)).toNat := by rw [hn']; exact hncap
  rv_symT hp with [(by omega : env.stackLimit.toNat + 64 ≤ top.toNat)]
  · have o : ∀ k : Nat, k < 24 → SretOut Layouts.Vec.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  · exact (vecT_stores hwS haS hb hcap hlc).1.2.1.2.2.1
  · exact (vecT_stores hwS haS hb hcap hlc).1.2.1.2.2.2
  · exact hX trivial

/-- The copy loop's head with values: `LInv`, the words `ws` kept, the buffer holding the first `n - k` pairs. -/
def LInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (n k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m n k R M ∧ ws.length = (regs .x12).toNat ∧ WordsAt M (regs .x11) ws ∧
    EListAt M (M.getMem (top + 18446744073709551560#64)) (ev ws (n - k))

set_option rv_sym.heap true in
/-- **The copy loop with values**: the pair `ws[2 t]`, `ws[2 t + 1]` read and pushed. -/
theorem loopW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 64 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {ws : List Word} {n : Nat}
    (hfin : ∀ R M, FinInvW env ret top regs m ws n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvW env ret top regs m ws n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env ret top regs m ws n) fun k R M hIW ih => ?_
  obtain ⟨hI, hwl, hws, he⟩ := hIW
  obtain ⟨-, -, -, h19, h9, h11, hk1, hkn, hnl, hK, hH, wl, ww, wa⟩ := id hI
  have hlay := env.layout
  have hnM := hH.1.2.1
  have hnm := hH.1.1
  have hcap0 : (M.getMem (top + 18446744073709551552#64)).toNat ≠ 0 := by have := hH.2.2.2.2.2.2.1; omega
  obtain ⟨hp0, hpl, hpa⟩ := hH.2.2.2.2.1.resolve_left hcap0
  have hfr := hH.2.2.2.2.2.2.2.1.resolve_left fun e => hcap0 (by rw [e]; rfl)
  unfold Env.Live at hpl wl
  have hncap := hH.2.2.2.2.2.2.1
  have e19 : (R .x19 + 18446744073709551608#64).toNat = (R .x19).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e11 : (R .x11 + 18446744073709551608#64).toNat = (R .x11).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- the pair read and pushed, hidden from the executor's `omega` calls
  have ht : 2 * (n - k) + 1 < ws.length := by omega
  have hv0 : M.getMem (R .x19 + 18446744073709551608#64) = ws[2 * (n - k)] :=
    Runtime.WBufW.get hws (by omega) (by rw [e19]; omega)
  have hv1 : M.getMem (R .x19) = ws[2 * (n - k) + 1] := Runtime.WBufW.get hws (by omega) (by omega)
  have hlen := length_ev (ws := ws) (t := n - k) (by omega)
  have hC : ∀ v w : Word, v = ws[2 * (n - k)] → w = ws[2 * (n - k) + 1] →
      WordsAt ((M.setMem (R .x11 + 18446744073709551608#64) v).setMem (R .x11) w) (regs .x11) ws ∧
        EListAt ((M.setMem (R .x11 + 18446744073709551608#64) v).setMem (R .x11) w) (M.getMem
          (top + 18446744073709551560#64)) (ev ws (n - k + 1)) := by
    intro v w hv hw
    refine ⟨(hws.keep (Keeps.setMem fun hc => by unfold InRange at hc; rw [e11] at hc; omega)).keep
      (Keeps.setMem fun hc => by unfold InRange at hc; omega), ?_⟩
    rw [ev_succ ht, ← hv, ← hw]
    exact Runtime.EBufW.push he (v, w) (by rw [e11, hlen]; omega) (by rw [hlen]; omega) (by rw [hlen]; omega)
  have hX : True → _ := fun _ => And.intro hC (And.intro hv0 hv1)
  clear hC hv0 hv1 hws he
  rv_introT hI
  clear hI_26 hI_29
  rv_symT hp stop [76, 90] with [(by omega : env.stackLimit.toNat + 64 ≤ top.toNat)]
  all_goals
    have hP := fun v w => Hdr.push2 (b := R .x11) (v := v) (w := w) hH (by omega) (by omega) (by omega) (by omega)
    obtain ⟨hC, hv0, hv1⟩ := hX trivial
  -- back to the head
  · refine ih (k - 1) _ _ (by omega) ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, ?_, by rv_closeT, ?_, ?_, by omega,
      hnl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, (hP _ _).1, wl, ww, wa⟩, hwl, (hC _ _ hv0 hv1).1, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [(hP _ _).2, toNat_add_ofNat (by omega)]; omega
    · refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega)]; omega
    · rw [(hP _ _).2, show n - (k - 1) = n - k + 1 by omega]; exact (hC _ _ hv0 hv1).2
  -- the last pair: the exit
  · have hw := ww.lt
    have hk : k = 1 := by
      have := congrArg BitVec.toNat hc; rw [toNat_add_ofNat (by omega)] at this; omega
    refine hfin _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, hnl, by omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      (hP _ _).1⟩, ?_, by rw [length_extRowRust]; omega⟩
    have h2 := (hC _ _ hv0 hv1).2
    rw [(hP _ _).2]
    rw [show n - k + 1 = ws.length / 2 by omega, ev, take_half] at h2
    exact h2

/-- Before `reserve`'s call with values: `RInv`, the words `ws` live since the entry. -/
def RInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  RInv env ret top regs m R M ∧ ws.length = (regs .x12).toNat ∧ WordsAt M (regs .x11) ws ∧
    env.Live m (regs .x11) (8 * ws.length)

/-- No pair: nothing to hold. -/
theorem nil_of {ws : List Word} {a : Word} {M : MachineState} (h : ws.length / 2 = 0) :
    EListAt M a ((Model.extRowRust ws).map Model.limbs) := by
  have : Model.extRowRust ws = [] := List.eq_nil_of_length_eq_zero (by rw [length_extRowRust]; exact h)
  rw [this]; exact Runtime.EBufW.nil a.isLt

set_option rv_sym.heap true in
/-- **`reserve(len / 2)` with values**, then the copy loop, or the exit when there is no pair. -/
theorem res_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 64 + needR ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {ws : List Word}
    (hloop : ∀ k R M, LInvW env ret top regs m ws ((regs .x12).toNat / 2) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FinInvW env ret top regs m ws ((regs .x12).toNat / 2) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInvW env ret top regs m ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinvW
  obtain ⟨hinv, hwl, hws, hlv⟩ := hinvW
  obtain ⟨-, -, -, -, -, hK, hH, hS⟩ := id hinv
  have hV := hH.vecT (by omega) hW.top_le hal
  have hX : True → _ := fun _ => And.intro hws hlv
  clear hws hlv
  rv_introT hinv
  rv_symT hp stop [76, 90] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [hres]
  all_goals
    have hlay := env.layout
    have hsp : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by tn
    have hH1 := hH.reserve (by rw [hsp]; omega) (by rw [hsp]; omega)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact shr1 _) hret1_14 hret1_25 hret1_15
      ⟨hret1_16, hret1_17, hret1_18⟩
    have hz : m1.getMem (top + 18446744073709551568#64) = 0#64 := hH1.2.2.2.2.2.2.2.2
    have hn2 := shr1 (regs .x12)
    obtain ⟨hws, hlv⟩ := hX trivial
    have hnM := hH.1.2.1
    have hnm := hH.1.1
    unfold Env.Live at hlv
    have hws1 : WordsAt m1 (regs .x11) ws := Runtime.WBufW.frame hws hret1_14 hnM (by rw [hsp]; omega)
      ⟨.inl (by omega), hws.1⟩ fun b hb hg => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_words top).1,
          (hdr_words top).2.1] at hg
        unfold InRange at hb
        rcases hg with rfl | rfl
        · omega
        · rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hb; omega
  -- no pair: the exit
  · refine hfin _ _ ⟨⟨by rv_closeT, by rv_closeT, ?_, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hH1⟩,
      nil_of ?_, by rw [length_extRowRust, hwl]⟩
    · simp only [Tactic.rf, hz]
      have := congrArg BitVec.toNat hc; rw [hn2] at this; simp only [BitVec.toNat_ofNat] at this; rw [this]
    · have := congrArg BitVec.toNat hc; rw [hn2] at this; simp only [BitVec.toNat_ofNat] at this; omega
    · have := congrArg BitVec.toNat hc; rw [hn2] at this; simp only [BitVec.toNat_ofNat] at this; omega
  -- the copy loop
  · have hn0 : (regs .x12).toNat / 2 ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [hn2, h]; rfl))
    obtain ⟨wl, ww, wa⟩ := hS.resolve_left (by omega)
    have hw := ww.lt
    have hw2 : (regs .x11).toNat + 8 * (regs .x12).toNat ≤ 0xc0000000 := by
      have := env.layout; unfold InWin at ww; rcases ww with h | h <;> omega
    refine hloop _ _ _ ⟨⟨by rv_closeT, by rv_closeT, ?_, ?_, ?_, ?_, by omega, Nat.le_refl _, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hH1, wl, ww, wa⟩, hwl, hws1, ?_⟩
    on_goal 5 => rw [Nat.sub_self]; exact Runtime.EBufW.nil (BitVec.isLt _)
    all_goals simp only [Tactic.rf, hz]
    · rw [BitVec.zero_add]; apply BitVec.eq_of_toNat_eq; rw [hn2, BitVec.toNat_ofNat]; omega
    · rw [toNat_add_ofNat (by omega)]
    · rw [BitVec.toNat_add, toNat_add_ofNat (by omega), shl4 (x := regs .x12 >>> 1) (by rw [hn2]; omega), hn2]; omega
    · have hcap1 := hH1.2.2.2.2.2.2.1
      obtain ⟨-, hql, -⟩ := hH1.2.2.2.2.1.resolve_left (by omega)
      have hnx1 := hH1.1.2.1
      unfold Env.Live at hql
      have hlay := env.layout
      rw [show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.zero_add, toNat_add_ofNat (by omega)]

/-- Words below the heap's end across a store into the stack. -/
theorem ws_stk {env : Env} {M : MachineState} {a x v : Word} {ws : List Word} (h : WordsAt M a ws)
    (hb : a.toNat + 8 * ws.length ≤ env.heapEnd.toNat) (hx : env.stackLimit.toNat ≤ x.toNat) :
    WordsAt (M.setMem x v) a ws := by
  have := env.layout
  exact h.keep (Keeps.setMem fun hc => by unfold InRange at hc; omega)

/-- Words below `NEXT` across a call writing no `out`. -/
theorem ws_call {env : Env} {M M' : MachineState} {a t : Word} {out : Word → Prop} {ws : List Word}
    (h : WordsAt M a ws) (hf : env.Frame t out M M') (hl : a.toNat + 8 * ws.length ≤ (env.next M).toNat)
    (hout : ∀ b, ¬ out b) : WordsAt M' a ws :=
  h.keep (hf.keeps_live (by have := hf.1; have := hf.2.1; omega) hl fun b _ => hout b)

/-- `ExtRow.Pre`, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def ExtraS (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  ExtRow.Pre env ws regs m

theorem extraS {env : Env} {ws : List Word} {regs : Reg → Word} {m : MachineState} :
    ExtraS env ws regs m ↔ ExtRow.Pre env ws regs m := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR needA needH : Nat} (hnR : 64 + needR ≤ need) (hnA : 64 + needA ≤ need)
    (hnH : 64 + needH ≤ need) (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (ws : List Word) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env ws regs m) (PostW env ws)
      (SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)]
  have hfin := fin_okW env p i L hp hk hpre_3 (by omega) hpre_12 hpre_13 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
    (n := (regs .x12).toNat / 2) (ws := ws)
  have hres_ok := res_okW env p i L hp hL hnR hres hstop hpre_3 hpre_12 hpre_13
    (loopW env p i L hp hpre_3 (by omega) hpre_12 hpre_13 hfin) hfin
  clear hfin
  obtain ⟨-, ⟨hl, hws⟩, hlv⟩ := extraS.mp hpre_11
  have hwl : ws.length = (regs .x12).toNat := by rw [hl, BitVec.toNat_ofNat]; have := hws.1; omega
  simp only [Layouts.K.byteSize] at hlv
  have hX : True → _ := fun _ => And.intro hws hlv
  clear hws hlv hl
  have hl60 : (regs .x12).toNat = 0 ∨ (regs .x12).toNat < 2 ^ 60 := by
    rcases hpre_10 with h | ⟨h1, -, -⟩
    · exact .inl h
    · right; unfold Env.Live at h1; have := env.layout; have := hpre_13.top_le; omega
  have hn2 := shr1 (regs .x12)
  rv_symT hp stop [50] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [hac, hhe]
  · refine hres_ok _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpre_10⟩, hwl, ?_,
      (hX trivial).2⟩
    all_goals try rv_closeT
    · exact .inl rfl
    · have hb : (regs .x11).toNat + 8 * ws.length ≤ env.heapEnd.toNat := by
        have := (hX trivial).2; unfold Env.Live at this; omega
      repeat refine ws_stk ?_ hb (by tn)
      exact (hX trivial).1
  · have hc' : (regs .x12).toNat / 2 ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [hn2, h]; rfl))
    rw [shl4 (x := regs .x12 >>> 1) (by rw [hn2]; omega), hn2]; omega
  · refine hres_ok _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpre_10⟩, hwl, ?_,
      (hX trivial).2⟩
    all_goals try rv_closeT
    · have hc' : (regs .x12).toNat / 2 ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq (by rw [hn2, h]; rfl))
      refine .inr ⟨by have := hpre_13.next_ge; omega, ?_, hret1_17⟩
      unfold Env.Live
      repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
      rw [shl4 (x := regs .x12 >>> 1) (by rw [hn2]; omega)] at hret1_18; omega
    · exact .inr hret1_16
    · have hb : (regs .x11).toNat + 8 * ws.length ≤ env.heapEnd.toNat := by
        have := (hX trivial).2; unfold Env.Live at this; omega
      repeat (first
        | refine ws_stk ?_ hb (by tn)
        | refine ws_call ?_ hret1_14 ?_ (fun _ h => h))
      · exact (hX trivial).1
      · simp (disch := tn) only [Env.next_setMem_stack]
        have := (hX trivial).2; unfold Env.Live at this; omega

/-- **`ext_row` computes `Model.extRowRust`** into a fresh vector, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needH : Nat} (hnR : 64 + needR ≤ need) (hnA : 64 + needA ≤ need) (hnH : 64 + needH ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need := fun ws =>
  Isa.TContract.mono (total_raw env p i L hp hL hnR hnA hnH hres hal hhe ws)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.ExtRowW

/-- info: 'Rv64mc.Proof.Whir.ExtRowW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.ExtRowW.total
