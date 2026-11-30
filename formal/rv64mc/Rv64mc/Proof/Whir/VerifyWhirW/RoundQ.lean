/-
  Rv64mc.Proof.Whir.VerifyWhirW.RoundQ

  The round's pushes in `verify_whir::<verify_stacked_opening::{closure#1}>` with values (template steps 222 to 236
  and 109 to 129), the functional twins of `VerifyWhirB.pa_okB`, `pb_okB`, `pc_okB`, `pr_okB` and `ps_okB`: from
  `GInvF` (`alphas` with room, the round's value `RvF` known) `alpha` is pushed onto `alphas`, the folded claim's limbs
  are computed into `x25` and `sp + 0x138`, the round `⟨alpha, beta⟩` is pushed onto the rounds, and the loop goes on
  with `RInvF (r + 1)`, or leaves it with `AInvF` once the rounds are full. The run is the round's continuation at
  its value, which is the next round's head's (`Defs.roundK`, by `rfl`), or the level's tail (`Defs.acc_zero`). No
  call and no error exit.

  ## Main definitions

  * `QInvF` (step 227), `PInvF` (step 231), `TInvF` (step 109), `UInvF` (step 127): each its B twin (`QInvB`,
    `PInvB`, `TInvB`, `UInvB`) with `RdF` and the round's values

  ## Main results

  * `pa_okF`, `pb_okF`, `pc_okF`, `pr_okF`, `ps_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.RoundQMem

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirB (RInvB AInvB GInvB PInvB TInvB RB rk GLen LOf FOf rb_push rb_six xl_get rcN)
open Rv64mc.Proof.Whir.VerifyWhirT (SM RdW LvM BaseM PreT)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## The invariants -/

/-- **After the challenge's two stores with values** (step 227): `QInvB`'s memory, the stores of `alpha`'s limbs
    (`x8`, `x21`) over a memory with `RdF`, `RvF` and the rate at `sp + 0xb0`. -/
def QInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (X : MachineState) : Prop :=
  ∃ M : MachineState, R .x2 = top + 18446744073709550912#64 ∧
    R .x27 = vecLen M (top + 18446744073709551296#64) ∧
    R .x9 = BitVec.ofNat 64 (16 * (vecLen M (top + 18446744073709551296#64)).toNat) ∧
    vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64) ∧
    SM env ret top regs m lv r M ∧ RB env top regs fp N0 lv r (rk regs m lv r) M ∧ Ground M (regs .x10) false ∧
    GLen top regs lv M ∧
    X = (M.setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64))
      (R .x8)).setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64)
      (R .x21) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (tbl : List E) (alpha beta : E),
      RdF env top regs cfg lv r s rate rest al rs M ∧
      RvF env top regs G (kOf regs cfg basis lv r rate rest s al rs) c tbl alpha beta (R .x20) R M ∧
      M.getMem (rtSlot top) = BitVec.ofNat 64 rate

/-- **After the challenge's push with values** (step 231): `PInvB`; `RdF` with `alphas` `al ++ [alpha]`; `RvF`; the
    rate. -/
def PInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PInvB env ret top regs m fp N0 lv r R M ∧ ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E)
      (al : List E) (rs : List FoldRound) (tbl : List E) (alpha beta : E),
    RdF env top regs cfg lv (r + 1) s rate rest (al ++ [alpha]) rs M ∧
    RvF env top regs G (kOf regs cfg basis lv r rate rest s al rs) c tbl alpha beta (R .x20) R M ∧
    M.getMem (rtSlot top) = BitVec.ofNat 64 rate

/-- **The rounds' push with values** (step 109): `TInvB`; `RdF`, `RvF` and the rate as at `PInvF`. -/
def TInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  TInvB env ret top regs m fp N0 lv r R M ∧ ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E)
      (al : List E) (rs : List FoldRound) (tbl : List E) (alpha beta : E),
    RdF env top regs cfg lv (r + 1) s rate rest (al ++ [alpha]) rs M ∧
    RvF env top regs G (kOf regs cfg basis lv r rate rest s al rs) c tbl alpha beta (R .x20) R M ∧
    M.getMem (rtSlot top) = BitVec.ofNat 64 rate

/-- **The round pushed with values** (step 127): `UInvB`'s memory, the six stores over a memory with `RdF` as at
    `PInvF` and the run at the round's value; the stores the folded claim's second limb and the round's four limbs,
    the claim's first limb in `x25`, the rate. -/
def UInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (X : MachineState) : Prop :=
  ∃ (M : MachineState) (n : Nat) (a v0 v1 v2 v3 x k9 k18 : Word), R .x2 = top + 18446744073709550912#64 ∧
    R .x27 = BitVec.ofNat 64 (n + 1) ∧ vecLen M (top + 18446744073709551296#64) = BitVec.ofNat 64 (n + 1) ∧
    R .x9 = k9 + 16#64 ∧ k9 = BitVec.ofNat 64 (16 * n) ∧ R .x13 = M.getMem (top + 18446744073709551352#64) ∧
    x = BitVec.ofNat 64 r ∧ R .x22 = x + 1#64 ∧ R .x18 = k18 + 18446744073709551615#64 ∧
    k18 = BitVec.ofNat 64 ((vecCap M (top + 18446744073709551344#64)).toNat - r) ∧
    r < (vecCap M (top + 18446744073709551344#64)).toNat ∧
    vecLen M (top + 18446744073709551344#64) = BitVec.ofNat 64 r ∧ RdW top lv M ∧ LvM env ret top regs m lv M ∧
    RB env top regs fp N0 lv (r + 1) (rk regs m lv r) M ∧ Ground M (regs .x10) false ∧ GLen top regs lv M ∧
    X = (((((M.setMem (top + 18446744073709551224#64) a).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5) v0).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 8#64) v1).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 16#64) v2).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 24#64) v3).setMem
      (top + 18446744073709551360#64) (x + 1#64) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (tbl : List E) (alpha beta : E),
      RdF env top regs cfg lv (r + 1) s rate rest (al ++ [alpha]) rs M ∧
      RunAt env M (regs .x10) G (kOf regs cfg basis lv r rate rest s al rs (roundVal c tbl alpha beta)) ∧
      v0 = (Model.limbs alpha).1 ∧ v1 = (Model.limbs alpha).2 ∧ v2 = (Model.limbs beta).1 ∧
      v3 = (Model.limbs beta).2 ∧ R .x25 = (Model.limbs (roundVal c tbl alpha beta).1).1 ∧
      a = (Model.limbs (roundVal c tbl alpha beta).1).2 ∧ M.getMem (rtSlot top) = BitVec.ofNat 64 rate

/-! ## The parts -/

set_option rv_sym.heap true in
/-- **The challenge's two words stored with values** (steps 222 to 226) at `ptr + 16 len` of `alphas`, which has
    room. -/
theorem pa_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {fp : Word} {N0 lv r : Nat} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, QInvF env ret top regs m fp N0 lv r G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, GInvF env ret top regs m fp N0 lv r G cfg basis R M ∧
      vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 444, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h27, hS, hRB, hg, hGL⟩, hF⟩, hlt⟩
  have hB := hS.2.2.2.2.2.2.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  clear hB
  rv_introT h2
  have hX := PLift.up (And.intro hS (And.intro h27 (And.intro hlt (And.intro hRB (And.intro hg
    (And.intro hGL hF))))))
  clear hS h27 hlt hRB hg hGL hF
  rv_symT hp stop [454] with [hstk]
  all_goals
    obtain ⟨hS, h27, hlt, hRB, hg, hGL, hF⟩ := hX.down
    have E := VerifyWhirT.el_goals hS hW hlt
  rotate_right
  · gen_mem
    exact hok _ _ ⟨M, rfl, h27, hS.2.2.1, hlt, hS, hRB, hg, hGL, hXe.symm, hF⟩
  all_goals
    first
      | with_reducible exact E.1 | with_reducible exact E.2.1 | with_reducible exact E.2.2.1
      | with_reducible exact E.2.2.2

set_option rv_sym.heap true in
/-- **`alphas`' length raised with values** (steps 227 to 230): `alphas` holds `al ++ [alpha]`, to `PInvF`. -/
theorem pb_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {t0 : Model.TState}
    (ht0 : TranscriptAt env m (regs .x10) t0) {fp : Word} {N0 lv r : Nat} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R M, PInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, QInvF env ret top regs m fp N0 lv r G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R, X⟩ := by
  intro R X ⟨M, h2, h27, h9, hlt, hS, hRB, hg, hGL, hX, hF⟩
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  obtain ⟨hBX, -⟩ := VerifyWhirT.qm hS hO0 hstk hlt hX
  have hc0 := hBX.1.2.1
  have hn0 := hBX.1.1.1
  have hs0 := hBX.1.2.2.1
  have hnM := hBX.1.1.2.1
  clear hBX
  rv_introT h2
  have hY := PLift.up (And.intro hS (And.intro h27 (And.intro h9 (And.intro hlt (And.intro hX
    (And.intro hRB (And.intro hg (And.intro hGL (And.intro hF hpre)))))))))
  clear hS h27 h9 hlt hX hRB hg hGL hF hpre
  rv_symT hp stop [462] with [hstk]
  obtain ⟨hS, h27, h9, hlt, hX, hRB, hg, hGL, hF, hpre⟩ := hY.down
  gen_mem
  obtain ⟨s, rate, rest, c, al, rs, tbl, alpha, beta, hRd, hRv, hrt⟩ := hF
  obtain ⟨hRBZ, hgZ, hGLZ⟩ := rb_push (Z := X) (v1 := R .x8) (v2 := R .x21) hS hO0 hstk (le_trans hn0 hnM) htr
    hlt (w := R .x27 + 1#64) (by rw [h27]) (by rw [← hXe, hX]) hRB hg hGL
  obtain ⟨hlen, hr, hlr, w120, hRd', hL', k1, k2⟩ := VerifyWhirT.pm (Z := X) (v1 := R .x8) (v2 := R .x21) hS hO0
    hstk (le_trans hn0 hnM) hlt (w := R .x27 + 1#64) (by rw [h27]) (by rw [← hXe, hX])
  obtain ⟨hRdZ, hrun, q1, q2, q3⟩ := f_push (Z := X) (v1 := R .x8) (v2 := R .x21) (alpha := alpha) hS hstk hlt
    (w := R .x27 + 1#64) (by rw [h27]) (by rw [← hXe, hX]) hRv.2.1 hRv.2.2.1 hRd hpre hre ht0
  rw [← hX] at k1 k2
  refine hok _ _ ⟨⟨⟨(vecLen M (top + 18446744073709551296#64)).toNat, rfl, ?_, hlen, h9, k2, k1, hr, hlr, w120,
    hRd', hL'⟩, hRBZ, hgZ, hGLZ⟩, s, rate, rest, c, al, rs, tbl, alpha, beta, hRdZ, ⟨hrun _ _ hRv.1, hRv.2.1,
    hRv.2.2.1, hRv.2.2.2.1, hRv.2.2.2.2.1, by rw [q1]; exact hRv.2.2.2.2.2.1, by rw [q2]; exact hRv.2.2.2.2.2.2⟩,
    q3.trans hrt⟩
  show R .x27 + 1#64 = _
  rw [h27]
  apply BitVec.eq_of_toNat_eq
  have := (vecLen M (top + 18446744073709551296#64)).isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]

set_option rv_sym.heap true in
/-- **The rounds' room checked with values** (steps 231 to 236): to step 109 (pc 218). -/
theorem pc_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {fp : Word} {N0 lv r : Nat} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R M, TInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨n, h2, h27, hlen, h9, h23, h10, hr, hlr, w120, hRd, hLv⟩, hRB, hg, hGL⟩, hF⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  clear hB
  rv_introT h2
  have hY := PLift.up (And.intro hLv (And.intro hRd (And.intro hRB (And.intro hg (And.intro hGL hF)))))
  clear hLv hRd hRB hg hGL hF
  rv_symT hp stop [218, 466] with [hstk]
  · apply hok
    exact ⟨⟨⟨n, rfl, h27, hlen, h9, h23.trans hlr, hr, w120, hlr, hY.down.2.1, hY.down.1⟩, hY.down.2.2.1,
      hY.down.2.2.2.1, hY.down.2.2.2.2.1⟩, hY.down.2.2.2.2.2⟩
  · exfalso
    have e2 := congrArg BitVec.toNat (h23.symm.trans (hc.trans h10))
    rw [hlr, BitVec.toNat_ofNat] at e2
    have := (vecCap M (top + 18446744073709551344#64)).isLt
    omega

set_option rv_sym.heap true in
/-- **The round's four words stored with values** (steps 109 to 126) at `ptr + 32 r` of the rounds, the folded
    claim's limbs into `x25` and `sp + 0x138`, their length raised. -/
theorem pr_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {fp : Word} {N0 lv r : Nat} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, UInvF env ret top regs m fp N0 lv r G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, TInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨n, h2, h27, hlen, h9, h23, hr, h18, hlr, hRd, hLv⟩, hRB, hg, hGL⟩, hF⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  clear hB
  rv_introT h2
  have hY := PLift.up (And.intro hLv (And.intro hRd (And.intro hRB (And.intro hg (And.intro hGL hF)))))
  clear hLv hRd hRB hg hGL hF
  rv_symT hp stop [254] with [hstk]
  all_goals have E := VerifyWhirT.rl_goals hY.down.1 hW hr h23
  rotate_right
  · gen_mem
    obtain ⟨s, rate, rest, c, al, rs, tbl, alpha, beta, hRdF, hRv, hrt⟩ := hY.down.2.2.2.2.2
    apply hok
    exact ⟨M, n, _, _, _, _, _, R .x23, R .x9, R .x18, rfl, h27, hlen, rfl, h9, rfl, h23, rfl, rfl, h18, hr, hlr,
      hY.down.2.1, hY.down.1, hY.down.2.2.1, hY.down.2.2.2.1, hY.down.2.2.2.2.1, hXe.symm, s, rate, rest, c, al, rs,
      tbl, alpha, beta, hRdF, hRv.1, hRv.2.1, hRv.2.2.1, hRv.2.2.2.1, hRv.2.2.2.2.1, hRv.2.2.2.2.2.1.symm,
      hRv.2.2.2.2.2.2.symm, hrt⟩
  all_goals
    first
      | with_reducible exact E.1 | with_reducible exact E.2.1 | with_reducible exact E.2.2.1
      | with_reducible exact E.2.2.2.1 | with_reducible exact E.2.2.2.2.1 | with_reducible exact E.2.2.2.2.2.1
      | with_reducible exact E.2.2.2.2.2.2.1 | with_reducible exact E.2.2.2.2.2.2.2

set_option rv_sym.heap true in
/-- **The round done with values** (steps 127 to 129): to the loop's head with `RInvF (r + 1)`, the run the next
    rounds' from the folded claim, `al ++ [alpha]` and `rs ++ [⟨alpha, beta⟩]` (`roundK`); or past the loop with
    `AInvF` when the rounds are full, the run the level's tail (`acc_zero`). -/
theorem ps_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {t0 : Model.TState}
    (ht0 : TranscriptAt env m (regs .x10) t0) {fp : Word} {N0 lv r : Nat} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hrl : ∀ R M, RInvF env ret top regs m fp N0 lv (r + 1) G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩)
    (haf : ∀ R M, AInvF env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, UInvF env ret top regs m fp N0 lv r G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, X⟩ := by
  intro R X ⟨M, n, a, v0, v1, v2, v3, x, k9, k18, h2, h27, hlen, h9, hk9, h13, hx, h22, h18, hk18, hr, hlr, hRd,
    hLv, hRB, hg, hGL, hX, s, rate, rest, c, al, rs, tbl, alpha, beta, hRdF, hrun, hv0, hv1, hv2, hv3, h25, ha, hrt⟩
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  obtain ⟨hRdX, hrunK, hc2, hrtX⟩ := f_six hLv hstk hr hx hlr hX hv0 hv1 hv2 hv3 hRdF hpre hre ht0
  have hrunX := hrunK _ _ hrun
  have hFX := PLift.up (And.intro hRdX (And.intro hrunX (And.intro (hc2.trans ha) (And.intro h25
    (hrtX.trans hrt)))))
  clear hRdF hrun hrunK hRdX hrunX hc2 ha h25 hv0 hv1 hv2 hv3 hrtX hrt
  clear hpre
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hLv.base.1.1.1 hLv.base.1.1.2.1
  have hcF : (vecCap M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv := (xl_get hRB.1).2.2.2.1
  obtain ⟨hRBX, hgX, hGLX⟩ := rb_six hLv hO0 hstk hnx htr hr hx hX hRB hg hGL
  obtain ⟨lR, cR, pR, lA, hRdX, hLvX⟩ := VerifyWhirT.pq hLv hRd hO0 hstk hnx hr hx hX
  obtain ⟨-, e13, -, -, -, hc32⟩ := VerifyWhirT.rnd_addr hLv hr
  have hC := (vecCap M (top + 18446744073709551344#64)).isLt
  have e : (R .x18).toNat = (vecCap M (top + 18446744073709551344#64)).toNat - r - 1 := by
    rw [h18, hk18, VerifyWhirT.dec64 hr hC]
  have hx8 := hLvX.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := hLvX.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  clear hB hLv hRd hX hRB hg hGL
  rv_introT h2
  have hY := PLift.up (And.intro hLvX (And.intro hRdX (And.intro hRBX (And.intro hgX hGLX))))
  clear hLvX hRdX hRBX hgX hGLX
  rv_symT hp stop [260, 482] with [hstk]
  · obtain ⟨hXL', hal', hXB'⟩ := hY.down.2.2.1
    obtain ⟨hRdF, hrunX, hc2, h25, hrt⟩ := hFX.down
    have hF : FOf (LOf regs) lv = r + 1 := by
      have e' := e
      rw [hc] at e'
      simp only [BitVec.toNat_ofNat] at e'
      omega
    have hk : rk regs m lv r = VerifyWhirB.restOf regs m lv := by
      show (FOf (LOf regs) lv - (r + 1)) * rcN (LOf regs) + VerifyWhirB.restOf regs m lv = _
      rw [hF, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    have hrun' : RunAt env X (regs .x10) G (foldRoundsAcc (FOf (LOf regs) lv - (r + 1))
        (roundVal c tbl alpha beta).1 (al ++ [alpha]) (rs ++ [⟨alpha, beta⟩]) >>=
          tailOf regs cfg basis lv rate rest s) := hrunX
    rw [show FOf (LOf regs) lv - (r + 1) = 0 by omega, acc_zero] at hrun'
    have hRdA : RdF env top regs cfg lv (FOf (LOf regs) lv) s rate rest (al ++ [alpha]) (rs ++ [⟨alpha, beta⟩]) X := by
      rw [hF]; exact hRdF
    apply haf
    refine ⟨⟨⟨rfl, rfl, h27.trans (lA.trans hlen).symm, h13.trans (e13.trans pR.symm),
      by rw [h22, hx, lR]; exact VerifyWhirT.succ64 r, ?_, hY.down.2.1, hY.down.1⟩, hXL', hY.down.2.2.2.1,
      by rw [hal', hF], ?_, hY.down.2.2.2.2⟩, s, rate, rest, (roundVal c tbl alpha beta).1, al ++ [alpha],
      rs ++ [⟨alpha, beta⟩], hRdA, ?_, ?_, ?_, hrt⟩
    · rw [lR, cR]
      rw [hc] at e
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat] at e
      omega
    · rw [hF]
      rw [hk] at hXB'
      exact hXB'
    · exact hrun'
    · exact h25
    · exact hc2
  · obtain ⟨hXL', hal', hXB'⟩ := hY.down.2.2.1
    obtain ⟨hRdF, hrunX, hc2, h25, hrt⟩ := hFX.down
    have hrunR : RunAt env X (regs .x10) G (foldRoundsAcc (FOf (LOf regs) lv - (r + 1))
        (roundVal c tbl alpha beta).1 (al ++ [alpha]) (rs ++ [⟨alpha, beta⟩]) >>=
          tailOf regs cfg basis lv rate rest s) := hrunX
    apply hrl
    have hne : (R .x18).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    refine ⟨⟨⟨rfl, hx8, rfl, h27.trans (lA.trans hlen).symm, by rw [h9, hk9, lA, hlen]; exact VerifyWhirT.x9e n,
      by rw [cR]; omega, ?_, lR, hY.down.2.1, hY.down.1⟩, hXL', hY.down.2.2.2.1, hal', hXB',
      hY.down.2.2.2.2⟩, s, rate, rest, (roundVal c tbl alpha beta).1, al ++ [alpha], rs ++ [⟨alpha, beta⟩], hRdF,
      hrunR, h25, hc2, hrt⟩
    rw [cR]
    apply BitVec.eq_of_toNat_eq
    show (R .x18).toNat = _
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

end Rv64mc.Proof.Whir.VerifyWhirW

