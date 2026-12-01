/-
  Rv64mc.Proof.Whir.FoldRowW

  `verifier::whir::fold_row` computes `Model.foldRowRust` (`specW`): the windowed partial contract against
  `FoldRow.specR`'s precondition (the row's header in the caller's frame, its buffer apart from the rounds), with
  `FoldRowT.PreT`'s window and alignment facts, `FoldRow.Post` and `FoldRow.Out`. It comes from a functional total
  contract (`FnT`, `total`), `FoldRowT`'s proof with the buffer's values carried through the in-place folding
  (`FoldRowW/Body.lean`, `Inner.lean`, `Exit.lean`; the representation through stores and frames is
  `Runtime/EBufW.lean`), by `HoldsT.holds_abort_code` (`ofT`).

  ## Main definitions

  * `Extra`, `PreF`, `FnT`, `specW`

  ## Main results

  * `roundsAt_keep`, `outer`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.FoldRowW.Body
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Whir.FoldRowW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.FoldRowT (BufR Ctx OInv BInv ExitInv cur_step shl5)
open Rv64mc.Spec.Whir.FoldRow (RoundsAt)
open Rv64mc.Gen.Verifier.Whir.FoldRow (Link tmpl)

/-- The precondition: `FoldRowT.PreT` and `FoldRow.specR`'s `PreR`. -/
def PreF (env : Env) (values : List E) (rs : List FoldRound) (regs : Reg → Word) (m : MachineState) : Prop :=
  FoldRowT.PreT env regs m ∧ Spec.Whir.FoldRow.PreR env values rs regs m

/-- **`fold_row`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ values rs, HoldsT env p i need (PreF env values rs) (Spec.Whir.FoldRow.Post values rs) Spec.Whir.FoldRow.Out
    (Stop := AbortStop)

/-- **`fold_row`'s windowed partial contract**: `FoldRow.specR` with `FoldRowT.PreT` and the windows. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ values rs, HoldsW env p i need (PreF env values rs) (Spec.Whir.FoldRow.Post values rs) Spec.Whir.FoldRow.Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun values rs => (h values rs).holds_abort_code

theorem roundsAt_keep {m M : MachineState} {a : Word} {rs : List FoldRound} (h : RoundsAt m a rs)
    (hk : Keeps m M a (32 * rs.length)) : RoundsAt M a rs := by
  refine ⟨h.1, fun j hj => ?_⟩
  obtain ⟨ha, hb⟩ := h.2 j hj
  have hl := h.1
  simp only [Layouts.FoldRound.byteSize, Layouts.FoldRound.alpha, Layouts.FoldRound.beta, Nat.add_zero] at ha hb hl ⊢
  refine ⟨ha.keep ?_ (hk.mono ?_ ?_), hb.keep ?_ (hk.mono ?_ ?_)⟩
  all_goals first
    | omega
    | (simp only [Layouts.E.byteSize]; omega)
    | (rw [toNat_add_ofNat (by omega)]; omega)
    | (simp only [Layouts.E.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)

/-- The value facts the steps use, read off `PreF`: the row's values in its buffer, as many as its length; the
    rounds, as many as `a3`, allocated before and apart from the buffer. -/
def Extra (env : Env) (values : List E) (rs : List FoldRound) (regs : Reg → Word) (m : MachineState) : Prop :=
  EListAt m (m.getMem (regs .x10 + 8#64)) (values.map Model.limbs) ∧
    values.length = (m.getMem (regs .x10 + 16#64)).toNat ∧ rs.length = (regs .x13).toNat ∧
    RoundsAt m (regs .x12) rs ∧ env.Live m (regs .x12) (32 * rs.length) ∧
    Rv64mc.Spec.Transcript.Apart (m.getMem (regs .x10 + 8#64)) (16 * values.length) (regs .x12) (32 * rs.length)

theorem extra_of {env : Env} {values : List E} {rs : List FoldRound} {regs : Reg → Word} {m : MachineState}
    (h : Spec.Whir.FoldRow.PreR env values rs regs m) : Extra env values rs regs m := by
  obtain ⟨⟨-, ⟨ptr, cap, hv, -⟩, h13, hro, hlv⟩, -, hap⟩ := h
  have hpe : m.getMem (regs .x10 + 8#64) = ptr := hv.ptr_eq
  have hle : (m.getMem (regs .x10 + 16#64)) = BitVec.ofNat 64 values.length := by
    have := hv.len_eq; simp only [vecLen, Layouts.Vec.len, List.length_map] at this; exact this
  have hcl := hv.cap_lt
  have hll := hv.len_le
  simp only [List.length_map] at hll hle
  have hrl := hro.1
  simp only [Layouts.FoldRound.byteSize] at hrl hlv
  refine ⟨hpe ▸ hv.elems, ?_, ?_, hro, hlv, ?_⟩
  · rw [hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · have := hap
    simp only [vecPtr, Layouts.Vec.ptr, Layouts.E.byteSize, Layouts.FoldRound.byteSize] at this
    exact this

set_option rv_sym.heap true in
/-- **The outer loop**, from its head: the next round's address; to the final check after the last round, else a
    round (`body`), which comes back here. -/
theorem outer (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needB needK needA : Nat} (hnM : 144 + needM ≤ need) (hnB : 144 + needB ≤ need)
    (hnK : 144 + needK ≤ need) (hnA : 144 + needA ≤ need) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needK)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needA) {values : List E} {rs : List FoldRound}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (Spec.Whir.FoldRow.Post values rs) Spec.Whir.FoldRow.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hC : Ctx env top regs m)
    (hrs : rs.length = (regs .x13).toNat)
    (hkeep : ∀ M, env.Frame top (Spec.Whir.FoldRow.Out regs m) m M → RoundsAt M (regs .x12) rs) :
    ∀ k R M, OInvW env ret top regs m values rs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvW env ret top regs m values rs) fun k R M hIW ih => ?_
  obtain ⟨hI, hE, hlen⟩ := hIW
  have hC' := hC
  obtain ⟨hstk', hal, hW, htop, hw, ha, hb, hrn, hrw, hra⟩ := hC'
  have hlay := env.layout
  have := hW.top_le
  have hrl := hrw.lt
  obtain ⟨-, -, -, hcl, hkr, hF, -⟩ := id hI
  have hsh := shl5 (regs .x13)
  rv_introT hI
  rv_symT hp stop [64, 144] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  · -- the last round done: to the final check
    have hk0 : k = 0 := by
      rw [cur_step, hI_12, hsh] at hc
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    subst hk0
    clear hc
    refine exit_ok env p i L hp hL hnA haf hstop hk hstk hal hW htop hw ha hb _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    case refine_20 => rw [Nat.sub_zero, cur_all hrs] at hE; exact hE
    case refine_21 => simp only [Tactic.rf]; rw [Nat.sub_zero, cur_all hrs] at hlen; exact hlen
    all_goals try simp only [Tactic.rf]
    all_goals omega
  · -- a round
    have hk0 : k ≠ 0 := by
      intro h0
      apply hc
      rw [cur_step, hI_12, hsh, h0, show (regs .x13).toNat - (0 + 1) + 1 = (regs .x13).toNat by omega]
    clear hc
    refine body env p i L hp hL hnM hnB hnK hmu hpb hbm hstop hstk hC (k := k - 1) hrs hkeep
      (ih (k - 1) · · (by omega)) _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    case refine_26 => rw [show (regs .x13).toNat - (k - 1 + 1) = (regs .x13).toNat - k by omega]; exact hE
    case refine_27 =>
      simp only [Tactic.rf]; rw [show (regs .x13).toNat - (k - 1 + 1) = (regs .x13).toNat - k by omega]; exact hlen
    all_goals try simp only [Tactic.rf]
    case refine_2 => rw [cur_step, show (regs .x13).toNat - (k - 1 + 1) = (regs .x13).toNat - (k + 1) + 1 by omega]
    all_goals omega

/-- The row's values kept by the prologue's stores (a frame with no `out`), when it has any. -/
theorem buf_keep {env : Env} {top P : Word} {m M : MachineState} {es : List (Word × Word)} (h : EListAt m P es)
    (hf : env.Frame top Tactic.F m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hb : es.length = 0 ∨ P.toNat + 16 * es.length ≤ (env.next m).toNat) : EListAt M P es := by
  rcases hb with h0 | h1
  · rw [List.eq_nil_of_length_eq_zero h0]; exact Runtime.EBufW.nil (BitVec.isLt _)
  · exact Runtime.EBufW.frame h hf hnx hlim
      ⟨.inl h1, by simp only [Layouts.E.byteSize]; have := env.heapEnd.isLt; omega⟩ fun _ _ h => h

theorem buf_len {env : Env} {m : MachineState} {P l : Word} {values : List E} (hb : BufR env m P l)
    (hl : values.length = l.toNat) :
    (values.map Model.limbs).length = 0 ∨ P.toNat + 16 * (values.map Model.limbs).length ≤ (env.next m).toNat := by
  rw [List.length_map, hl]
  rcases hb with h0 | ⟨-, h1, -⟩
  · exact .inl h0
  · exact .inr h1

set_option rv_sym.heap true in
/-- The steps from the entry, over `FoldRowT.PreR` and `Extra`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needB needK needA : Nat} (hnM : 144 + needM ≤ need) (hnB : 144 + needB ≤ need)
    (hnK : 144 + needK ≤ need) (hnA : 144 + needA ≤ need) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needK)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needA) (values : List E) (rs : List FoldRound) :
    HoldsT env p i need (fun regs m => FoldRowT.PreR env regs m ∧ Extra env values rs regs m)
      (Spec.Whir.FoldRow.Post values rs) Spec.Whir.FoldRow.Out (Stop := AbortStop) := by
  rv_autoT hp stop [64, 144] with [hL] using [hbm, hmu, hpb, haf]
  all_goals have htop : top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_6
  all_goals have hkeep : ∀ M, env.Frame top (Spec.Whir.FoldRow.Out regs m) m M → RoundsAt M (regs .x12) rs :=
    fun M hM => roundsAt_keep ⟨hpre_14, hpre_15⟩ (hM.keeps_live hpre_5 hpre_16 fun b hb ho => by
      simp only [Spec.Whir.FoldRow.Out, InRange, vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len,
        Layouts.E.byteSize] at ho
      unfold InRange at hb
      omega)
  all_goals have hbuf := buf_len hpre_9 hpre_12
  · -- no rounds: to the final check
    have hr0 : rs = [] := List.eq_nil_of_length_eq_zero (by rw [hpre_13, hc]; rfl)
    subst hr0
    refine exit_ok env p i L hp hL hnA haf hstop hk hpre_3 hpre_18 hpre_19 htop hpre_7 hpre_8 hpre_9 _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    case refine_20 => exact buf_keep (top := top) hpre_11 (by rv_closeT) hpre_5 (by omega) hbuf
    case refine_21 => simp only [Tactic.rf, List.foldl_nil]; exact hpre_12
    all_goals clear hkeep hbuf hpre_11 hpre_15
    all_goals try simp only [Tactic.rf]
    case refine_2 => exact Nat.le_refl _
    all_goals rv_closeT
  · -- the first round
    have hrn : 1 ≤ (regs .x13).toNat := by
      rcases Nat.eq_zero_or_pos (regs .x13).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hc
      · exact h0
    obtain ⟨hrw, hra⟩ := hpre_10.resolve_left (by omega)
    have hC : Ctx env top regs m := ⟨by omega, hpre_18, hpre_19, htop, hpre_7, hpre_8, hpre_9, hrn, hrw, hra⟩
    clear hc
    refine body env p i L hp hL hnM hnB hnK hmu hpb hbm hstop hpre_3 hC (k := (regs .x13).toNat - 1) hpre_13 hkeep
      (outer env p i L hp hL hnM hnB hnK hnA hmu hpb hbm haf hstop hk hpre_3 hC hpre_13 hkeep _) _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    case refine_26 =>
      rw [show (regs .x13).toNat - ((regs .x13).toNat - 1 + 1) = 0 by omega, cur_zero]
      exact buf_keep (top := top) hpre_11 (by rv_closeT) hpre_5 (by omega) hbuf
    case refine_27 =>
      simp only [Tactic.rf]
      rw [show (regs .x13).toNat - ((regs .x13).toNat - 1 + 1) = 0 by omega, cur_zero]; exact hpre_12
    all_goals clear hkeep hbuf hpre_11 hpre_15
    all_goals try simp only [Tactic.rf]
    case refine_2 => rw [show (regs .x13).toNat - ((regs .x13).toNat - 1 + 1) = 0 by omega]; simp
    case refine_4 => exact Nat.le_refl _
    all_goals try omega
    all_goals rv_closeT

/-- **`fold_row` computes `Model.foldRowRust`**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needB needK needA : Nat} (hnM : 144 + needM ≤ need) (hnB : 144 + needB ≤ need)
    (hnK : 144 + needK ≤ need) (hnA : 144 + needA ≤ need) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needK)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needA) : FnT env p i need := fun values rs =>
  Isa.TContract.mono (total_raw env p i L hp hL hnM hnB hnK hnA hmu hpb hbm haf values rs)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ =>
      ⟨⟨h1, h2, h3, h4, ⟨FoldRowT.preR_of_preT hP.1, extra_of hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.FoldRowW

/-- info: 'Rv64mc.Proof.Whir.FoldRowW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.FoldRowW.total
