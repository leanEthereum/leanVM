/-
  Rv64mc.Proof.Field.ESumRcBitsW

  `E::sum` over `(lo..hi).filter(|z| constant >> z & 1 == 1).map(|z| claim.weights[z])` (`verify_layer`'s iota term,
  index 31, called with `lo = 0`, `hi = 64`) computes its sum: a total contract with the sum in its postcondition
  (`SumFnT`), from which the windowed partial contract follows (`specW`). Beside `ESumRcBitsT`'s safety
  precondition it asks the constant `c`, the range's ends `lo ≤ hi ≤ 64` and the claim's weights `ws` (`EListAt`,
  their length word `ws.length`). The sum is `fsum` of the set bits' weights; an index past the weights panics. The
  loop is `ESumRcBitsT.loop_ok`'s, its invariant carrying the sum up to the index tested last.

  ## Main definitions

  * `PreF`, `PostF`, `SumFnT`, `specW`

  ## Main results

  * `loop_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumRcBitsT
import Rv64mc.Proof.Field.ESumFilterW
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Field.ESumRcBitsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT Rv64mc.Proof.Field.ESumFilterW
open Rv64mc.Proof.Field.ESumRcBitsT (SumPreT)
open Rv64mc.Gen.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21 (Link tmpl)

/-- The sum over `[lo, z)`: the weights of `c`'s set bits. -/
abbrev bsum (c : Word) (ws : List Model.Limbs) (lo z : Nat) : Model.Limbs :=
  fsum (Model.bit64 c) (ws.getD · Model.eZero) lo z

/-- The functional precondition: `ESumRcBitsT`'s, the constant `c`, the range `[lo, hi)`, the weights `ws`. -/
def PreF (env : Env) (c : Word) (lo hi : Nat) (ws : List Model.Limbs) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  SumPreT env regs m ∧ m.getMem (m.getMem (regs .x10)) = c ∧ m.getMem (regs .x10 + 8#64) = BitVec.ofNat 64 lo ∧
    m.getMem (regs .x10 + 16#64) = BitVec.ofNat 64 hi ∧ lo ≤ hi ∧ hi ≤ 64 ∧
    EListAt m (m.getMem (m.getMem (regs .x10 + 24#64) + 0x38#64)) ws ∧
    m.getMem (m.getMem (regs .x10 + 24#64) + 0x40#64) = BitVec.ofNat 64 ws.length

/-- The sum's limbs in `a0`, `a1`. -/
def PostF (c : Word) (lo hi : Nat) (ws : List Model.Limbs) (_regs : Reg → Word) (_m : MachineState)
    (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (bsum c ws lo hi).1 ∧ r' .x11 = (bsum c ws lo hi).2

/-- **The functional total contract.** -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ c lo hi ws, HoldsT env p i need (PreF env c lo hi ws) (PostF c lo hi ws) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ c lo hi ws, HoldsW env p i need (PreF env c lo hi ws) (PostF c lo hi ws) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun c lo hi ws => (h c lo hi ws).holds_abort_code

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The continuation, with the sum. -/
abbrev ContF (env : Env) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (c : Word) (lo hi : Nat)
    (ws : List Model.Limbs) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsT.post env (PostF c lo hi ws) (fun _ _ _ => False) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

/-- The weight at an index below the length, both limbs, at the offsets the loop keeps. -/
theorem entry_val {M : MachineState} {ptr : Word} {ws : List Model.Limbs} (he : EListAt M ptr ws) {z : Word}
    (hz : z < BitVec.ofNat 64 ws.length) :
    M.getMem (z <<< 4 + ptr) = (ws.getD z.toNat Model.eZero).1 ∧
      M.getMem (z <<< 4 + ptr + 8#64) = (ws.getD z.toNat Model.eZero).2 := by
  have hb := he.1
  simp only [Layouts.E.byteSize] at hb
  have hz' : z.toNat < ws.length := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hz; exact hz
  have hs : z <<< 4 + ptr = ptr + BitVec.ofNat 64 (Layouts.E.byteSize * z.toNat) := by
    rw [BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Layouts.E.byteSize]; omega
  have e := he.2 z.toNat hz'
  simp only [EAt, Layouts.E.c0, Layouts.E.c1] at e
  rw [List.getD_eq_getElem _ _ hz', hs, ← e.1, ← e.2]
  simp

/-- The return after the loop. -/
theorem ret_ok (hp : p[i]? = some (tmpl L)) {c : Word} {lo hi : Nat} {ws : List Model.Limbs}
    (hk : ContF env p Q c lo hi ws ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) {r : Reg → Word} (h1 : r .x1 = ret) (ha : AbiRegs top regs r)
    (h10 : r .x10 = (bsum c ws lo hi).1) (h11 : r .x11 = (bsum c ws lo hi).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, r, m⟩ := by
  have hx2 := ha.1
  rv_symT hp with [h1, hx2]
  exact hk _ _ ⟨⟨ha, Env.Frame.refl hnx, hst, h10, h11⟩, rfl⟩

/-- The loop from its head after index `x10`, below the end `hi`, the sum up to it in `x12`, `x11`. -/
theorem loop_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need : Nat}
    (hpanic : Aborts env p L.panicBoundsCheck.idx need) {c : Word} {lo hi : Nat} {ws : List Model.Limbs}
    (hk : ContF env p Q c lo hi ws ret top rest regs m)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {ptr lw : Word} (ht : TabW env ptr lw)
    (he : EListAt m ptr ws) (hlw : lw = BitVec.ofNat 64 ws.length) (hhi : hi ≤ 64) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ r .x2 = top ∧ AbiRegs top regs r ∧ r .x14 = BitVec.ofNat 64 hi ∧ r .x13 = lw ∧
      (r .x10).toNat < hi ∧ hi - (r .x10).toNat - 1 = k ∧ r .x16 = r .x10 <<< 4 + ptr + 8#64 ∧ r .x15 = c ∧
      lo ≤ (r .x10).toNat ∧ r .x12 = (bsum c ws lo ((r .x10).toNat + 1)).1 ∧
      r .x11 = (bsum c ws lo ((r .x10).toNat + 1)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 30, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k r M ⟨hM, h1, h2, ha, h14, h13, hlt, hk', h16, h15, hlo, h12, h11⟩ ih => ?_
  subst hM
  have hx10 : (r .x10 + 1#64).toNat = (r .x10).toNat + 1 := toNat_add_ofNat (by omega)
  have hhi' : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat]; omega
  rv_symT hp stop [30, 62] with [hL, h1, h2, h13, h14, h15] using [hpanic]
  · have hz : (r .x10).toNat + 1 = hi := by rw [← hx10, ← hc, h14, hhi']
    exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha) (by tnorm; rw [h12, hz]) (by tnorm; rw [h11, hz])
  · have hne : (r .x10 + 1#64).toNat ≠ hi := fun h => hc_1 (by rw [h14]; exact BitVec.eq_of_toNat_eq (h ▸ hhi'))
    rw [h15, bit64_and _ _ (by omega), hx10] at hc
    refine ih (k - 1) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · tnorm; exact h2
    · abi_ok ha
    · tnorm; exact h14
    · tnorm; exact h13
    · tnorm; omega
    · tnorm; omega
    · tnorm; rw [h16, ← succ_shl8]
    · tnorm; exact h15
    · tnorm; omega
    · tnorm; rw [hx10, bsum, fsum_succ_neg (by omega) hc]; exact h12
    · tnorm; rw [hx10, bsum, fsum_succ_neg (by omega) hc]; exact h11
  · rw [h2]; omega
  · rw [h2]; omega
  · rw [h16, succ_shl]; exact (ht.entry' hW (h13 ▸ hc)).1.1
  · rw [h16, succ_shl]; exact (ht.entry' hW (h13 ▸ hc)).1.2
  · rw [h16, succ_shl8]; exact (ht.entry' hW (h13 ▸ hc)).2.1
  · rw [h16, succ_shl8]; exact (ht.entry' hW (h13 ▸ hc)).2.2
  · have hne : (r .x10 + 1#64).toNat ≠ hi := fun h => hc_1 (by rw [h14]; exact BitVec.eq_of_toNat_eq (h ▸ hhi'))
    rw [h15, bit64_and _ _ (by omega), hx10] at hc_2
    have hb : Model.bit64 c ((r .x10).toNat + 1) = true := by simpa using hc_2
    have hv := entry_val he (hlw ▸ h13 ▸ hc)
    rw [hx10] at hv
    refine ih (k - 1) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · tnorm; exact h2
    · abi_ok ha
    · tnorm; exact h14
    · tnorm; exact h13
    · tnorm; omega
    · tnorm; omega
    · tnorm; rw [h16, ← succ_shl8]
    · tnorm; exact h15
    · tnorm; omega
    · tnorm; rw [hx10, bsum, fsum_succ_pos (by omega) hb, h16, succ_shl, hv.1, h12]
      exact BitVec.xor_comm _ _
    · tnorm; rw [hx10, bsum, fsum_succ_pos (by omega) hb, h16, succ_shl8, hv.2, h11]
      exact BitVec.xor_comm _ _

end Rv64mc.Proof.Field.ESumRcBitsW

namespace Rv64mc.Proof.Field.ESumRcBitsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Field.ESumWinT Rv64mc.Proof.Field.ESumFilterW
open Rv64mc.Gen.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21 (Link tmpl)

/-- **`E::sum` over the round constant's bits computes its sum**, with no stack. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) : SumFnT env p i need := by
  intro c lo hi ws
  rv_autoT hp with [hL] using [hpanic]
  all_goals
    have hlo : (BitVec.ofNat 64 lo).toNat = lo := by rw [BitVec.toNat_ofNat]; omega
    have hhi : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat]; omega
  any_goals first
    | exact (TabW.entry' hpre_12 hpre_21 hc).1.1
    | exact (TabW.entry' hpre_12 hpre_21 hc).1.2
    | exact (TabW.entry' hpre_12 hpre_21 hc).2.1
    | exact (TabW.entry' hpre_12 hpre_21 hc).2.2
  · rw [hpre_14, hpre_15, BitVec.le_def, hlo, hhi] at hc
    rw [show hi = lo by omega, bsum, fsum_self]; rfl
  · rw [hpre_14, hpre_15, BitVec.le_def, hlo, hhi] at hc
    rw [show hi = lo by omega, bsum, fsum_self]; rfl
  all_goals
    refine loop_ok (lo := lo) (hi := hi) hp hL hpanic hk hstop hpre_4 hpre_5 hpre_3 hpre_20 hpre_21 hpre_12 hpre_18
      hpre_19 hpre_17 (hi - lo - 1) _ _ ?_
    refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, ?_, ?_, rfl, ?_,
      ?_, ?_, ?_⟩
  all_goals dsimp only [Tactic.rf]
  all_goals rw [hpre_13, hpre_14, hpre_15] at *
  all_goals rw [hlo]
  all_goals rw [BitVec.lt_def, hlo, hhi] at hc_1
  all_goals try omega
  · rw [bit64_and _ _ (by rw [hlo]; omega), hlo] at hc
    rw [bsum, fsum_succ_neg le_rfl hc, fsum_self]; rfl
  · rw [bit64_and _ _ (by rw [hlo]; omega), hlo] at hc
    rw [bsum, fsum_succ_neg le_rfl hc, fsum_self]; rfl
  all_goals
    rw [bit64_and _ _ (by rw [hlo]; omega), hlo] at hc_2
    have hb : Model.bit64 c lo = true := by simpa using hc_2
    rw [hpre_19] at hc
    have hv := entry_val hpre_18 hc
    rw [hlo] at hv
    rw [bsum, fsum_succ_pos le_rfl hb, fsum_self]
  · rw [hv.1]; simp [Model.eAdd, Model.eZero]
  · rw [hv.2]; simp [Model.eAdd, Model.eZero]

end Rv64mc.Proof.Field.ESumRcBitsW
