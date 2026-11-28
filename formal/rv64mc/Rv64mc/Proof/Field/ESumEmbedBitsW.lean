/-
  Rv64mc.Proof.Field.ESumEmbedBitsW

  `E::sum` over `(lo..hi).filter(|b| e >> b & 1 == 1).map(|b| powers[b])` (`instance_weights`'s sum, index 30)
  keeps its class-C contract (`Spec.Field.ESumBits`) under `ESumEmbedBitsT`'s safety precondition and `Windows`: a
  total contract with the sum in its postcondition (`SumFnT`, precondition `ESumEmbedBitsT.SumPreT ∧ ESumBits.Pre`)
  gives the windowed partial contract (`specW`). `ESumBits.spec` itself, with neither, is left as stated: its
  precondition has no window and no alignment of `e`. The loop is `ESumEmbedBitsT.loop_ok`'s, its invariant carrying
  the sum up to the index tested last.

  ## Main definitions

  * `PreF`, `SumFnT`, `specW`

  ## Main results

  * `sumBits_limbs`, `loop_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumEmbedBitsT
import Rv64mc.Proof.Field.ESumFilterW
import Rv64mc.Proof.Field.ESumRcBitsW
import Rv64mc.Spec.Field.ESumBits
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.Proof.Field.ESumEmbedBitsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT Rv64mc.Proof.Field.ESumFilterW
open Rv64mc.Proof.Field.ESumEmbedBitsT (SumPreT)
open Rv64mc.Spec.Field.ESumBits (sumBits Pre Post)
open Rv64mc.Gen.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea (Link tmpl)

/-- The sum over `[lo, z)`: the powers at `e`'s set bits. -/
abbrev bsum (e : BitVec 32) (xs : List E) (lo z : Nat) : Model.Limbs :=
  fsum (Model.bit32 e) ((xs.map Model.limbs).getD · Model.eZero) lo z

/-- `ESumBits`'s sum is `bsum`'s, in limbs. -/
theorem sumBits_limbs (e : BitVec 32) (xs : List E) (lo hi : Nat) :
    Model.limbs (sumBits e xs lo hi) = bsum e xs lo hi := by
  rw [sumBits, Model.sumRust, Model.limbs_ofLimbsW, bsum, fsum, List.map_map]
  congr 2
  funext b
  simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[b]? <;> simp [Model.limbs_zero]

/-- The functional precondition: the safety one and `ESumBits`'s. -/
def PreF (env : Env) (e : BitVec 32) (xs : List E) (lo hi : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧ Pre e xs lo hi regs m

/-- **The functional total contract.** -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ e xs lo hi, HoldsT env p i need (PreF env e xs lo hi) (Post e xs lo hi) (Stop := AbortStop)

/-- **The windowed partial contract**: `ESumBits`'s, with `ESumEmbedBitsT`'s safety precondition. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ e xs lo hi, HoldsW env p i need (PreF env e xs lo hi) (Post e xs lo hi) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun e xs lo hi => (h e xs lo hi).holds_abort_code

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The continuation, with the sum. -/
abbrev ContF (env : Env) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (e : BitVec 32) (xs : List E)
    (lo hi : Nat) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsT.post env (Post e xs lo hi) (fun _ _ _ => False) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

/-- The `u32` the code loads, sign-extended, as its low 32 bits. -/
theorem sext_w (w : BitVec 32) : ((UnOp.sext .b4).eval (w.zeroExtend 64)).setWidth 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [UnOp.eval, Width.bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hj, decide_true,
    Bool.true_and]
  simp [hj, show j < 64 by omega]

/-- The return after the loop. -/
theorem ret_ok (hp : p[i]? = some (tmpl L)) {e : BitVec 32} {xs : List E} {lo hi : Nat}
    (hk : ContF env p Q e xs lo hi ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) {r : Reg → Word} (h1 : r .x1 = ret) (ha : AbiRegs top regs r)
    (h10 : r .x10 = (bsum e xs lo hi).1) (h11 : r .x11 = (bsum e xs lo hi).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, r, m⟩ := by
  have hx2 := ha.1
  rv_symT hp with [h1, hx2]
  exact hk _ _ ⟨⟨ha, Env.Frame.refl hnx, hst, by rw [sumBits_limbs]; exact h10, by rw [sumBits_limbs]; exact h11⟩,
    rfl⟩

/-- The loop from its head after index `x10`, below the end `hi`, the sum up to it in `x12`, `x11`. -/
theorem loop_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need : Nat}
    (hpanic : Aborts env p L.panicBoundsCheck.idx need) {e : BitVec 32} {xs : List E} {lo hi : Nat}
    (hk : ContF env p Q e xs lo hi ret top rest regs m)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {ptr : Word} (ht : TabW env ptr 24#64)
    (he : EListAt m ptr (xs.map Model.limbs)) (hxs : xs.length = 24) (hhi : hi ≤ 24) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ r .x2 = top ∧ AbiRegs top regs r ∧ r .x14 = BitVec.ofNat 64 hi ∧ r .x16 = 24#64 ∧
      (r .x10).toNat < hi ∧ hi - (r .x10).toNat - 1 = k ∧ r .x15 = r .x10 <<< 4 + ptr + 8#64 ∧
      (r .x13).setWidth 32 = e ∧
      r .x17 = r .x10 ∧ lo ≤ (r .x10).toNat ∧ r .x12 = (bsum e xs lo ((r .x10).toNat + 1)).1 ∧
      r .x11 = (bsum e xs lo ((r .x10).toNat + 1)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 30, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _
    fun k r M ⟨hM, h1, h2, ha, h14, h16, hlt, hk', h15, h13, h17, hlo, h12, h11⟩ ih => ?_
  subst hM
  have hx10 : (r .x10 + 1#64).toNat = (r .x10).toNat + 1 := toNat_add_ofNat (by omega)
  have hhi' : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat]; omega
  rv_symT hp stop [30, 64] with [hL, h1, h2, h16, h14, h17] using [hpanic]
  · have hz : (r .x10).toNat + 1 = hi := by rw [← hx10, ← hc, h14, hhi']
    exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha) (by tnorm; rw [h12, hz]) (by tnorm; rw [h11, hz])
  · have hne : (r .x10 + 1#64).toNat ≠ hi := fun h => hc_1 (by rw [h14]; exact BitVec.eq_of_toNat_eq (h ▸ hhi'))
    rw [h17, bit32_and _ _ e h13 (by omega), hx10] at hc
    refine ih (k - 1) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · tnorm; exact h2
    · abi_ok ha
    · tnorm; exact h14
    · tnorm; exact h16
    · tnorm; omega
    · tnorm; omega
    · tnorm; rw [h15, ← succ_shl8]
    · tnorm; exact h13
    · tnorm; rw [h17]
    · tnorm; omega
    · tnorm; rw [hx10, bsum, fsum_succ_neg (by omega) hc]; exact h12
    · tnorm; rw [hx10, bsum, fsum_succ_neg (by omega) hc]; exact h11
  · rw [h2]; omega
  · rw [h2]; omega
  · rw [h15, succ_shl]; exact (ht.entry' hW (h16 ▸ hc)).1.1
  · rw [h15, succ_shl]; exact (ht.entry' hW (h16 ▸ hc)).1.2
  · rw [h15, succ_shl8]; exact (ht.entry' hW (h16 ▸ hc)).2.1
  · rw [h15, succ_shl8]; exact (ht.entry' hW (h16 ▸ hc)).2.2
  · have hne : (r .x10 + 1#64).toNat ≠ hi := fun h => hc_1 (by rw [h14]; exact BitVec.eq_of_toNat_eq (h ▸ hhi'))
    rw [h17, bit32_and _ _ e h13 (by omega), hx10] at hc_2
    have hb : Model.bit32 e ((r .x10).toNat + 1) = true := by simpa using hc_2
    have hv := ESumRcBitsW.entry_val he (by rw [List.length_map, hxs, ← h16]; exact hc)
    rw [hx10] at hv
    refine ih (k - 1) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · tnorm; exact h2
    · abi_ok ha
    · tnorm; exact h14
    · tnorm; exact h16
    · tnorm; omega
    · tnorm; omega
    · tnorm; rw [h15, ← succ_shl8]
    · tnorm; exact h13
    · tnorm; rw [h17]
    · tnorm; omega
    · tnorm; rw [hx10, bsum, fsum_succ_pos (by omega) hb, h15, succ_shl, hv.1, h12]
      exact BitVec.xor_comm _ _
    · tnorm; rw [hx10, bsum, fsum_succ_pos (by omega) hb, h15, succ_shl8, hv.2, h11]
      exact BitVec.xor_comm _ _

end Rv64mc.Proof.Field.ESumEmbedBitsW

namespace Rv64mc.Proof.Field.ESumEmbedBitsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Field.ESumWinT Rv64mc.Proof.Field.ESumFilterW
open Rv64mc.Gen.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea (Link tmpl)

/-- **`E::sum` over the embedding's bits computes its sum**, with no stack. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) : SumFnT env p i need := by
  intro e xs lo hi
  rv_autoT hp with [hL] using [hpanic]
  all_goals
    have hlo : (BitVec.ofNat 64 lo).toNat = lo := by rw [BitVec.toNat_ofNat]; omega
    have hhi : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat]; omega
  any_goals first
    | exact (TabW.entry' hpre_10 hpre_20 hc).1.1
    | exact (TabW.entry' hpre_10 hpre_20 hc).1.2
    | exact (TabW.entry' hpre_10 hpre_20 hc).2.1
    | exact (TabW.entry' hpre_10 hpre_20 hc).2.2
  · rw [hpre_13, hpre_14, BitVec.le_def, hlo, hhi] at hc
    rw [sumBits_limbs, show hi = lo by omega, bsum, fsum_self]; rfl
  · rw [hpre_13, hpre_14, BitVec.le_def, hlo, hhi] at hc
    rw [sumBits_limbs, show hi = lo by omega, bsum, fsum_self]; rfl
  all_goals
    refine loop_ok (lo := lo) (hi := hi) hp hL hpanic hk hstop hpre_4 hpre_5 hpre_3 hpre_19 hpre_20 hpre_10 hpre_18
      hpre_17 hpre_16 (hi - lo - 1) _ _ ?_
    refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, ?_, ?_, rfl, ?_,
      rfl, ?_, ?_, ?_⟩
  all_goals dsimp only [Tactic.rf]
  all_goals rw [hpre_13, hpre_14] at *
  all_goals rw [BitVec.lt_def, hlo, hhi] at hc_1
  all_goals try rw [hlo]
  all_goals try omega
  all_goals have h13 := (sext_w _).trans hpre_12
  · exact h13
  · rw [bit32_and _ _ e h13 (by rw [hlo]; omega), hlo] at hc
    rw [bsum, fsum_succ_neg le_rfl hc, fsum_self]; rfl
  · rw [bit32_and _ _ e h13 (by rw [hlo]; omega), hlo] at hc
    rw [bsum, fsum_succ_neg le_rfl hc, fsum_self]; rfl
  · exact h13
  all_goals
    rw [bit32_and _ _ e h13 (by rw [hlo]; omega), hlo] at hc_2
    have hb : Model.bit32 e lo = true := by simpa using hc_2
    have hv := ESumRcBitsW.entry_val hpre_18 (by rw [List.length_map, hpre_17]; exact hc)
    rw [hlo] at hv
    rw [bsum, fsum_succ_pos le_rfl hb, fsum_self]
  · rw [hv.1]; simp [Model.eAdd, Model.eZero]
  · rw [hv.2]; simp [Model.eAdd, Model.eZero]

end Rv64mc.Proof.Field.ESumEmbedBitsW
