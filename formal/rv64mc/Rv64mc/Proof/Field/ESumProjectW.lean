/-
  Rv64mc.Proof.Field.ESumProjectW

  `E::sum` over `(lo..hi).filter(|&i| RMFE_PROJECT[i] >> c & 1 == 1).map(|i| claim.mu[i])` (`verify_layer`'s
  functional term, index 29, called with `lo = 0`, `hi = PACK = 16`) computes its sum: a total contract with the sum
  in its postcondition (`SumFnT`), from which the windowed partial contract follows (`specW`). Beside
  `ESumProjectT`'s safety precondition it asks the captured `c < 64`, the range's ends `lo ≤ hi ≤ 16` (so that the
  table index never panics) and `mu`'s elements `ws` (`EListAt`, their length word `ws.length`). The sum is `fsum` of
  `mu`'s elements at the indices whose `Model.rmfeProjectRust` word has bit `c` set; an index past `mu` panics. The
  loop is `ESumProjectT.loop_ok`'s with the table's bound fixed at `16`, its invariant carrying the sum below the
  index to test.

  ## Main definitions

  * `psum`, `PreF`, `PostF`, `SumFnT`, `specW`

  ## Main results

  * `tbl_val`, `loop_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumProjectT
import Rv64mc.Proof.Field.ESumFilterW
import Rv64mc.Proof.Field.ESumRcBitsW
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Field.ESumProjectW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT Rv64mc.Proof.Field.ESumFilterW
open Rv64mc.Proof.Field.ESumProjectT (SumPreT Tab tbl_win succ_shl3 back8)
open Rv64mc.Gen.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5 (Link tmpl d_c128_bf6fc22b_words)

/-- The sum over `[lo, z)`: `mu`'s elements at the indices whose `RMFE_PROJECT` word has bit `c` set. -/
abbrev psum (c : Nat) (ws : List Model.Limbs) (lo z : Nat) : Model.Limbs :=
  fsum (fun i => Model.bit64 (Model.rmfeProjectRust.getD i 0#64) c) (ws.getD · Model.eZero) lo z

/-- The functional precondition: `ESumProjectT`'s, the captured `c`, the range `[lo, hi)`, `mu`'s elements `ws`. -/
def PreF (env : Env) (c lo hi : Nat) (ws : List Model.Limbs) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧ m.getMem (m.getMem (regs .x10)) = BitVec.ofNat 64 c ∧ c < 64 ∧
    m.getMem (regs .x10 + 8#64) = BitVec.ofNat 64 lo ∧ m.getMem (regs .x10 + 16#64) = BitVec.ofNat 64 hi ∧
    lo ≤ hi ∧ hi ≤ 16 ∧ EListAt m (m.getMem (m.getMem (regs .x10 + 24#64) + 8#64)) ws ∧
    m.getMem (m.getMem (regs .x10 + 24#64) + 16#64) = BitVec.ofNat 64 ws.length

/-- The sum's limbs in `a0`, `a1`. -/
def PostF (c lo hi : Nat) (ws : List Model.Limbs) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  r' .x10 = (psum c ws lo hi).1 ∧ r' .x11 = (psum c ws lo hi).2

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
abbrev ContF (env : Env) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (c lo hi : Nat) (ws : List Model.Limbs)
    (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsT.post env (PostF c lo hi ws) (fun _ _ _ => False) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

/-- **Word `j` of `RMFE_PROJECT`** (`j < 16`), as the code addresses it: `Model.rmfeProjectRust`'s. -/
theorem tbl_val (hst : env.Static m) (hd : Tab env L) {j : Word} (hj : j.toNat < 16) :
    m.getMem (L.d_c128_bf6fc22b.hi + L.d_c128_bf6fc22b.lo + j <<< 3) = Model.rmfeProjectRust.getD j.toNat 0#64 := by
  have hl : d_c128_bf6fc22b_words.length = 16 := rfl
  have e : j <<< 3 = BitVec.ofNat 64 (8 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have hw : d_c128_bf6fc22b_words = Model.rmfeProjectRust := rfl
  rw [e, (hd.words (List.mem_singleton_self _)) m hst j.toNat (by rw [hl]; omega), List.getD_eq_getElem _ _
    (by rw [← hw, hl]; omega)]
  simp only [hw]

/-- The return after the loop. -/
theorem ret_ok (hp : p[i]? = some (tmpl L)) {c lo hi : Nat} {ws : List Model.Limbs}
    (hk : ContF env p Q c lo hi ws ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) {r : Reg → Word} (h1 : r .x1 = ret) (ha : AbiRegs top regs r)
    (h13 : r .x13 = (psum c ws lo hi).1) (h11 : r .x11 = (psum c ws lo hi).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, r, m⟩ := by
  have hx2 := ha.1
  rv_symT hp with [h1, hx2]
  exact hk _ _ ⟨⟨by abi_ok ha, Env.Frame.refl hnx, hst, by tnorm; exact h13, by tnorm; exact h11⟩, rfl⟩

/-- The loop from its head (instruction 28) at index `x10`, below the end `hi`, the sum below it in `x13`, `x11`. -/
theorem loop_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hd : Tab env L) {need : Nat}
    (hpanic : Aborts env p L.panicBoundsCheck.idx need) {c lo hi : Nat} {ws : List Model.Limbs}
    (hk : ContF env p Q c lo hi ws ret top rest regs m)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {ptr lw : Word} (ht : TabW env ptr lw)
    (he : EListAt m ptr ws) (hlw : lw = BitVec.ofNat 64 ws.length) (hhi : hi ≤ 16) (hc64 : c < 64) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ r .x2 = top ∧ AbiRegs top regs r ∧ r .x15 = BitVec.ofNat 64 hi ∧ r .x14 = lw ∧
      r .x12 = 16#64 ∧ (r .x10).toNat < hi ∧ hi - (r .x10).toNat - 1 = k ∧ r .x5 = r .x10 <<< 4 + ptr + 8#64 ∧
      r .x16 = L.d_c128_bf6fc22b.hi + L.d_c128_bf6fc22b.lo + r .x10 <<< 3 ∧ r .x17 = BitVec.ofNat 64 c ∧
      lo ≤ (r .x10).toNat ∧ r .x13 = (psum c ws lo (r .x10).toNat).1 ∧ r .x11 = (psum c ws lo (r .x10).toNat).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _
    fun k r M ⟨hM, h1, h2, ha, h15, h14, h12, hlt, hk', h5, h16, h17, hlo, h13, h11⟩ ih => ?_
  subst hM
  have hx10 : (r .x10 + 1#64).toNat = (r .x10).toNat + 1 := toNat_add_ofNat (by omega)
  have hhi' : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat]; omega
  have hz16 : (r .x10).toNat < 16 := by omega
  have hnb : ¬ r .x12 = r .x10 := fun h => by rw [h12] at h; have := congrArg BitVec.toNat h; simp at this; omega
  rv_symT hp stop [56, 84] through [48] with [hL, h1, h2, h12, h14, h15] using [hpanic]
  any_goals contradiction
  any_goals (rw [h2]; omega)
  any_goals first
    | rw [h16]; exact (tbl_win hW hd hz16).1
    | rw [h16]; exact (tbl_win hW hd hz16).2
  any_goals first
    | rw [h5, back8]; exact (ht.entry' hW (h14 ▸ hc)).1.1
    | rw [h5, back8]; exact (ht.entry' hW (h14 ▸ hc)).1.2
    | rw [h5]; exact (ht.entry' hW (h14 ▸ hc)).2.1
    | rw [h5]; exact (ht.entry' hW (h14 ▸ hc)).2.2
  all_goals
    have hcz : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
    rw [h16, tbl_val hst hd hz16, h17, bit64_and _ _ (by rw [hcz]; omega), hcz] at hc_2
  · have hz : (r .x10).toNat + 1 = hi := by rw [← hx10, ← hc, h15, hhi']
    exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha)
      (by tnorm; rw [← hz, psum, fsum_succ_neg hlo hc_2]; exact h13)
      (by tnorm; rw [← hz, psum, fsum_succ_neg hlo hc_2]; exact h11)
  · have hne : (r .x10 + 1#64).toNat ≠ hi := fun h => hc (by rw [h15]; exact BitVec.eq_of_toNat_eq (h ▸ hhi'))
    refine ih (k - 1) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try tnorm
    · exact h1
    · exact h2
    · abi_ok ha
    · exact h15
    · exact h14
    · exact h12
    · omega
    · omega
    · rw [h5, succ_shl8]
    · rw [h16, succ_shl3]
    · exact h17
    · omega
    · rw [hx10, psum, fsum_succ_neg hlo hc_2]; exact h13
    · rw [hx10, psum, fsum_succ_neg hlo hc_2]; exact h11
  all_goals
    have hb : Model.bit64 (Model.rmfeProjectRust.getD (r .x10).toNat 0#64) c = true := by simpa using hc_2
    have hv := ESumRcBitsW.entry_val he (hlw ▸ h14 ▸ hc_3)
  · have hz : (r .x10).toNat + 1 = hi := by rw [← hx10, ← hc, h15, hhi']
    exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha)
      (by tnorm; rw [← hz, psum, fsum_succ_pos hlo hb, h5, back8, hv.1, h13]; exact BitVec.xor_comm _ _)
      (by tnorm; rw [← hz, psum, fsum_succ_pos hlo hb, h5, hv.2, h11]; exact BitVec.xor_comm _ _)
  · have hne : (r .x10 + 1#64).toNat ≠ hi := fun h => hc (by rw [h15]; exact BitVec.eq_of_toNat_eq (h ▸ hhi'))
    refine ih (k - 1) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try tnorm
    · exact h1
    · exact h2
    · abi_ok ha
    · exact h15
    · exact h14
    · exact h12
    · omega
    · omega
    · rw [h5, succ_shl8]
    · rw [h16, succ_shl3]
    · exact h17
    · omega
    · rw [hx10, psum, fsum_succ_pos hlo hb, h5, back8, hv.1, h13]; exact BitVec.xor_comm _ _
    · rw [hx10, psum, fsum_succ_pos hlo hb, h5, hv.2, h11]; exact BitVec.xor_comm _ _

end Rv64mc.Proof.Field.ESumProjectW

namespace Rv64mc.Proof.Field.ESumProjectW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Field.ESumWinT Rv64mc.Proof.Field.ESumFilterW
open Rv64mc.Proof.Field.ESumProjectT (Tab)
open Rv64mc.Gen.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5 (Link tmpl)

/-- **`E::sum` over `RMFE_PROJECT`'s filter computes its sum**, with no stack. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : Tab env L) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) :
    SumFnT env p i need := by
  intro c lo hi ws
  rv_autoT hp stop [56] with [hL] using [hpanic]
  all_goals
    have hlo : (BitVec.ofNat 64 lo).toNat = lo := by rw [BitVec.toNat_ofNat]; omega
    have hhi : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat]; omega
  · rw [hpre_15, hpre_16, BitVec.le_def, hlo, hhi] at hc
    rw [show hi = lo by omega, psum, fsum_self]; rfl
  · rw [hpre_15, hpre_16, BitVec.le_def, hlo, hhi] at hc
    rw [show hi = lo by omega, psum, fsum_self]; rfl
  · rw [hpre_15, BitVec.lt_def, hlo] at hc; exact absurd hc (by simp; omega)
  refine loop_ok (lo := lo) (hi := hi) hp hL hd hpanic hk hstop hpre_4 hpre_5 hpre_3 hpre_21 hpre_22 hpre_12 hpre_19
    hpre_20 hpre_18 hpre_14 (hi - lo - 1) _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [Tactic.rf]
  all_goals rw [hpre_15] at *
  all_goals try rw [hlo]
  all_goals rw [hpre_16, BitVec.lt_def, hlo, hhi] at hc_1
  all_goals try omega
  · rw [hpre_13]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  all_goals rw [psum, fsum_self]; rfl

end Rv64mc.Proof.Field.ESumProjectW
