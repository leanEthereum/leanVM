/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.LayOpen

  `verify_keccak`'s committed outputs with values, to their `next_scalar` (template labels 326 to 415):
  `VerifyKeccakT/Outputs.lean`'s `p326`, `p370` and `o371` re-run with the run's rest. The segments' dispatch
  (`p326W`, `p370W`) leaves `segments - 1` in `a6` (`seg_lit`, against `segments_table`); at depth at most `12` the
  one-segment branch to label 441 is refuted. `open(first, 1, segments - 1, committed)` through `OpenW.FnT`
  (`o371W`, `opW_sealed`), `Err` where its run fails (`afterLayers_open_none`), its slot's challenges, row and value
  to label 386 (`K386W`); `next_scalar` through `NextScalar.spec` (`o386W`, `nsW_sealed`), `Err` where it fails
  (`e404W`), its scalar to label 415 with the rest `whenChecked (require (row[0] * word = value))` then the inputs
  (`K415W`).

  ## Main definitions

  * `I371W`, `K386`, `K386W`, `K415W`

  ## Main results

  * `seg_lit`, `afterLayers_open_none`, `afterLayers_open_some`, `wc_false`, `wc_ok`, `wc_fail`, `openRust_row`,
    `eat_words`, `row0`
  * `err3_tagA`, `e404W`, `p326W`, `p370W`, `o371W`, `o386W`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.LayLoop

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A register of the executor's register file read. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-! ### The model after the layers -/

/-- `segments - 1` on a branch of the code's comparisons, `lo ≤ depth ≤ hi`. -/
theorem seg_lit {l : Nat} {d : Word} {lo hi k : Nat} (h1 : lo ≤ d.toNat) (h2 : d.toNat ≤ hi) (hhi : hi ≤ 24)
    (ht : ∀ n < 25, lo ≤ n → n ≤ hi → segmentsT.getD n 0 - 1 = k) :
    BitVec.ofNat 64 k = BitVec.ofNat 64 (Model.KeccakShape.segments ⟨l, d.toNat⟩ - 1) := by
  rw [segments_table l _ (by omega), ht _ (by omega) h1 h2]

theorem afterLayers_open_none {sh : Model.KeccakShape} {inst : List E} {first claim : KeccakClaim} {committed : E}
    {tk : Model.TState} (hs : 1 < sh.segments)
    (ho : (Model.openRust sh first 1 (sh.segments - 1) committed).run tk = none) :
    (afterLayers sh inst first committed claim).run tk = none := by
  rw [afterLayers]
  simp only [hs, ↓reduceIte]
  exact run_bind_none ho

/-- **The outputs' opening returns**: what is left is the word's `next_scalar`, the check, the inputs. -/
theorem afterLayers_open_some {sh : Model.KeccakShape} {inst : List E} {first claim : KeccakClaim} {committed : E}
    {tk t1 : Model.TState} {slot row : List E} {value : E} (hs : 1 < sh.segments)
    (ho : (Model.openRust sh first 1 (sh.segments - 1) committed).run tk = some ((slot, row, value), t1)) :
    (afterLayers sh inst first committed claim).run tk =
      (Model.TM.nextScalar >>= fun word =>
        Model.TM.whenChecked (Model.TM.require (row.getD 0 0 * word = value)) >>=
          fun _ => inputsOf sh claim (some (inst ++ slot, word))).run t1 := by
  rw [afterLayers]
  simp only [hs, ↓reduceIte]
  rw [run_bind_some ho]
  simp only [pure_bind]

theorem wc_false {P : Prop} [Decidable P] {α : Type} {k : Unit → Model.TM α} {t : Model.TState}
    (h : t.checked = false) : (Model.TM.whenChecked (Model.TM.require P) >>= k).run t = (k ()).run t := by
  simp only [Model.TM.whenChecked, StateT.run_bind]
  rw [show StateT.run Model.TM.checked t = some (t.checked, t) from rfl]
  simp [h]

theorem wc_ok {P : Prop} [Decidable P] {α : Type} {k : Unit → Model.TM α} {t : Model.TState}
    (h : t.checked = true) (hp : P) : (Model.TM.whenChecked (Model.TM.require P) >>= k).run t = (k ()).run t := by
  have hr : StateT.run (Model.TM.require P) t = some ((), t) := by
    show (if P then some ((), t) else none) = _; simp [hp]
  simp only [Model.TM.whenChecked, StateT.run_bind]
  rw [show StateT.run Model.TM.checked t = some (t.checked, t) from rfl]
  simp [h, hr]

theorem wc_fail {P : Prop} [Decidable P] {α : Type} {k : Unit → Model.TM α} {t : Model.TState}
    (h : t.checked = true) (hp : ¬ P) : (Model.TM.whenChecked (Model.TM.require P) >>= k).run t = none := by
  have hr : StateT.run (Model.TM.require P) t = none := by
    show (if P then some ((), t) else none) = _; simp [hp]
  simp only [Model.TM.whenChecked, StateT.run_bind]
  rw [show StateT.run Model.TM.checked t = some (t.checked, t) from rfl]
  simp [h, hr]

/-- **`open`'s row has `64` entries.** -/
theorem openRust_row {sh : Model.KeccakShape} {c : KeccakClaim} {f n : Nat} {v value : E} {t t1 : Model.TState}
    {slot row : List E} (h : (Model.openRust sh c f n v).run t = some ((slot, row, value), t1)) : row.length = 64 := by
  rcases hs : (Model.TM.sumcheck v 3 (List.replicate sh.slotBits none)).run t with _ | ⟨⟨sl, v'⟩, t'⟩
  · rw [OpenW.run_none hs] at h; cases h
  · rw [OpenW.run_some hs] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1.2.1]
    exact OpenW.length_openRow _ _ _ _ _

/-! ### Error stores -/

/-- An `Err`'s three stores into the result at `a` (the result's address) leave the niche in its first word. -/
theorem err3_tagA {a : Word} (ha : a = regs .x10) (hC : Ctx env top regs m) (u v : Word) :
    (((M.setMem a 18446744073709551615#64).setMem (a + 8#64) u).setMem (a + 16#64) v).getMem (regs .x10) =
      18446744073709551615#64 := by
  subst ha; exact err3_tag hC u v

set_option rv_sym.heap true in
/-- **An error's last stores with values** (label 404): the run fails, to the epilogue. -/
theorem e404W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E404 env ret top regs m R M ∧ (Model.verifyKeccakRust (shOf regs) inst output).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 808, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h14, hA, hB⟩, hn⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  have hY := PLift.up h14
  clear hB h14
  rv_introT h2
  rv_symT hp stop [130] with [hlim, h16]
  all_goals rcases hY.down with h14 | h14 <;> rw [h14] <;> first
      | (rw [hA]; first
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
      | exact hfin _ _ ⟨⟨rfl, errD hA hX.down hC hlim (by decide) _⟩,
          post_none hn (by rw [← hA]; exact MachineState.getMem_setMem_eq)⟩

/-! ### The segments' dispatch -/

/-- **At label 371 with values**: `I326W`, `segments - 1` in `a6`. -/
def I371W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  I326W env ret top regs m t inst output R M ∧ R .x16 = BitVec.ofNat 64 ((shOf regs).segments - 1)

set_option hygiene false in
/-- `segments - 1` on the dispatch's branches. -/
local macro "segK" : tactic => `(tactic| first
  | exact seg_lit (lo := 9) (hi := 12) (by bv_omega) (by bv_omega) (by decide) (by decide)
  | exact seg_lit (lo := 7) (hi := 8) (by bv_omega) (by bv_omega) (by decide) (by decide)
  | exact seg_lit (lo := 5) (hi := 6) (by bv_omega) (by bv_omega) (by decide) (by decide)
  | exact seg_lit (lo := 4) (hi := 4) (by bv_omega) (by bv_omega) (by decide) (by decide)
  | exact seg_lit (lo := 3) (hi := 3) (by bv_omega) (by bv_omega) (by decide) (by decide)
  | exact seg_lit (lo := 2) (hi := 2) (by bv_omega) (by bv_omega) (by decide) (by decide)
  | exact seg_lit (lo := 0) (hi := 1) (by bv_omega) (by bv_omega) (by decide) (by decide))

set_option rv_sym.heap true in
/-- **The segments' dispatch with values** (label 326): `segments - 1` into `a6`, to the outputs' `open`
    (label 371); the one-segment branch (`12 < depth`) refuted. -/
theorem p326W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E} (hd : (regs .x13).toNat ≤ 12)
    (h371 : ∀ R M, I371W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 742, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I326W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hC1, hC2, h23, h22, hB⟩, first, committed, c, tk, hrun, hTt, h25, h24,
    hfa, hca⟩
  have hc0 := hB.1.2.1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x25 = (Model.limbs committed).1 ∧ R .x24 = (Model.limbs committed).2 :=
    ⟨h2, h19, h20, h27, h25, h24⟩
  have hX := PLift.up (And.intro hF (And.intro hC1 (And.intro hC2 (And.intro h23 (And.intro h22 hB)))))
  have hV := fun (_ : True) => And.intro hrun (And.intro hTt (And.intro hfa hca))
  clear hF hC1 hC2 hB hrun hTt hfa hca h2 h19 h20 h27 h25 h24
  rv_introT hR
  rv_symT hp stop [742, 882]
  · exfalso; bv_omega
  all_goals
    obtain ⟨hF, hC1, hC2, h23, h22, hB⟩ := hX.down
    obtain ⟨hrun, hTt, hfa, hca⟩ := hV trivial
    refine h371 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, h4, hF, hC1, hC2, h23, h22, hB⟩, first, committed, c, tk, hrun, hTt,
      rfl, rfl, hfa, hca⟩, ?_⟩
    segK

set_option rv_sym.heap true in
/-- **One layer with values** (label 370, depth at most `1`): `segments - 1 = 23` into `a6`, to label 371. -/
theorem p370W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (h371 : ∀ R M, I371W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 742, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I326W env ret top regs m t inst output R M ∧ (regs .x13).toNat ≤ 1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 740, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h19, h20, h27, h4, hF, hC1, hC2, h23, h22, hB⟩, first, committed, c, tk, hrun, hTt, h25, h24,
    hfa, hca⟩, hd1⟩
  have hc0 := hB.1.2.1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x25 = (Model.limbs committed).1 ∧ R .x24 = (Model.limbs committed).2 :=
    ⟨h2, h19, h20, h27, h25, h24⟩
  have hX := PLift.up (And.intro hF (And.intro hC1 (And.intro hC2 (And.intro h23 (And.intro h22 hB)))))
  have hV := fun (_ : True) => And.intro hrun (And.intro hTt (And.intro hfa hca))
  clear hF hC1 hC2 hB hrun hTt hfa hca h2 h19 h20 h27 h25 h24
  rv_introT hR
  rv_symT hp stop [742]
  obtain ⟨hF, hC1, hC2, h23, h22, hB⟩ := hX.down
  obtain ⟨hrun, hTt, hfa, hca⟩ := hV trivial
  refine h371 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, h4, hF, hC1, hC2, h23, h22, hB⟩, first, committed, c, tk, hrun, hTt,
    rfl, rfl, hfa, hca⟩, ?_⟩
  exact seg_lit (lo := 0) (hi := 1) (by omega) hd1 (by decide) (by decide)

/-! ### `open` -/

/-- After the outputs' `open` (label 386): the stack pointer, `log_steps`, `depth`, the transcript, `F2`, the last
    claim `ClaimT` with its `mu` in `s7`, `s6`, the slot's challenges `VecT` at `sp + 0x560`, their pointer and
    length in `s2`, `s0`, `BaseM`. -/
def K386 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x27 = regs .x11 ∧
    4 ≤ (regs .x15).toNat ∧ F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
    R .x23 = M.getMem (top + 18446744073709549320#64) ∧ R .x22 = M.getMem (top + 18446744073709549328#64) ∧
    VecT env M (top + 18446744073709550448#64) 16 ∧ R .x18 = M.getMem (top + 18446744073709550456#64) ∧
    R .x8 = M.getMem (top + 18446744073709550464#64) ∧ BaseM env ret top regs m M

/-- **After the outputs' `open` with values** (label 386): `K386`, the last claim `c` at `sp + 0xf0`, the opening's
    slot's challenges at `sp + 0x560`, its row (`64` entries) at `sp + 0x578`, its value at `sp + 0x978`, the
    transcript `t1` after it, and what is left: the word's `next_scalar`, the check, the inputs. -/
def K386W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  K386 env ret top regs m R M ∧ ∃ (c : KeccakClaim) (slot row : List E) (value : E) (t1 : Model.TState),
    (Model.verifyKeccakRust (shOf regs) inst output).run t =
      (Model.TM.nextScalar >>= fun word =>
        Model.TM.whenChecked (Model.TM.require (row.getD 0 0 * word = value)) >>=
          fun _ => inputsOf (shOf regs) c (some (inst ++ slot, word))).run t1 ∧
    TranscriptAt env M (regs .x11) t1 ∧ ClaimAt env M (top + 18446744073709549312#64) c ∧
    MuW env M (top + 18446744073709550448#64) slot ∧
    EListAt M (top + 18446744073709550472#64) (row.map Model.limbs) ∧
    row.length = 64 ∧ EAt M (top + 18446744073709551496#64) (Model.limbs value)

set_option rv_sym.heap true in
/-- **The outputs' `open` with values** (label 371 to 386) through `OpenW.FnT`: `Err` where its run fails (labels
    410 to 414), else its slot's challenges, row and value to label 386. -/
theorem o371W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needO : Nat} (hnO : 2544 + needO ≤ need) (hop : OpenW.FnT env p L.«open».idx needO)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hls : regs .x15 = regs .x12)
    (hd : (regs .x13).toNat ≤ 12)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, K386W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 772, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I371W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 742, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h19, h20, h27, h4, hF, hC1, hC2, h23, h22, hB⟩, first, committed, c, tk, hrun, hTt, h25, h24,
    hfa, hca⟩, h16'⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hsg := segments_le (sh := shOf regs) hd
  have hop' := opW_sealed (ret := ret) (s := 18446744073709550448#64) (c := 18446744073709549224#64) hop hC.tO hlim
    hW.top_le h16 hT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (shOf regs) 1
    ((shOf regs).segments - 1) first committed tk
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x25 = (Model.limbs committed).1 ∧ R .x24 = (Model.limbs committed).2 ∧
    R .x16 = BitVec.ofNat 64 ((shOf regs).segments - 1) := ⟨h2, h19, h20, h27, h25, h24, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hC1 (And.intro hC2 (And.intro hF (And.intro h23 h22)))))
  have hV := fun (_ : True) => And.intro hrun (And.intro hTt (And.intro hfa hca))
  clear hB h2 h19 h20 h27 h25 h24 h16' hC1 hC2 hF h23 h22 hrun hTt hfa hca
  rv_introT hR
  rv_symT hp stop [772, 130] with [hL, hlim, h16] using [hop']
  · obtain ⟨hB, hC1, -, -, -, -⟩ := hX.down
    obtain ⟨-, hTt, hfa, -⟩ := hV trivial
    unfold OpPreW
    refine ⟨by unfold OpPre; exact ⟨rfl, rfl, rfl, rfl, hC1, hB⟩, by rg; rw [hls], by rg; rfl, ?_,
      by rg; omega, by omega, by rg, by rg, hTt, hfa⟩
    rg
    rw [BitVec.toNat_ofNat]
    omega
  all_goals
    unfold OpQW at hret1_16
    obtain ⟨hop1, hh1, hm⟩ := hret1_16
    unfold OpPost at hop1
    have hA1 : MachineState.getMem m1 (top + 18446744073709549136#64) = regs .x10 :=
      (f2_fk hX.down.2.2.2.1 hop1.2.1 hlim (by decide)).1
  iterate 6 (rw [hA1]; first
          | exact (res_dw0 hC hW).1 | exact (res_dw0 hC hW).2
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
  all_goals
    obtain ⟨hrun, -, -, hca⟩ := hV trivial
    rcases hr : (Model.openRust (shOf regs) first 1 ((shOf regs).segments - 1) committed).run tk with
      _ | ⟨⟨slot, row, v'⟩, t1⟩ <;> rw [hr] at hm
  · exact hfin _ _ ⟨⟨rfl, errA hA1 hop1.1 hC hlim _ _⟩,
      post_none (hrun.trans (afterLayers_open_none hsg.1 hr)) (err3_tagA hA1 hC _ _)⟩
  · exact absurd hc (muW_tag hm.1)
  · exact absurd hm hc
  · obtain ⟨-, hC1, hC2, hF, h23, h22⟩ := hX.down
    obtain ⟨hsl, hrow, hval, hT1⟩ := hm
    have hn1 := hret1_14.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrow hval
    refine hk _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, f2_fk hF hop1.2.1 hlim (by decide),
      claim_fk hC2 hop1.2.1 hn1 hlim (by decide) (by decide) (by decide) (by decide), ?_, ?_, hop1.2.2 hc, rfl,
      rfl, hop1.1⟩, c, slot, row, v', t1, hrun.trans (afterLayers_open_some hsg.1 hr), hT1,
      claim_fkW hca hop1.2.1 hh1 hlim (by decide) (by decide) (by decide) (by decide), hsl, hrow, openRust_row hr,
      hval⟩
    · rw [fk_rd (c := 18446744073709549320#64) hop1.2.1 hlim (by decide) (by decide) (by decide)]
      exact h23
    · rw [fk_rd (c := 18446744073709549328#64) hop1.2.1 hlim (by decide) (by decide) (by decide)]
      exact h22

end Rv64mc.Proof.Keccak.VerifyKeccakW

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- An `E`'s two words. -/
theorem eat_words {X : MachineState} {a : Word} {e : Word × Word} (h : EAt X a e) :
    X.getMem a = e.1 ∧ X.getMem (a + 8#64) = e.2 := by
  simpa only [EAt, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero] using h

/-- A row's first entry's two words. -/
theorem row0 {X : MachineState} {a : Word} {row : List E} (h : EListAt X a (row.map Model.limbs))
    (hl : row.length = 64) :
    X.getMem a = (Model.limbs (row.getD 0 0)).1 ∧ X.getMem (a + 8#64) = (Model.limbs (row.getD 0 0)).2 := by
  have h0 := h.2 0 (by simp [hl])
  rw [List.getD_eq_getElem _ _ (by omega)]
  simpa only [Nat.mul_zero, BitVec.add_zero, List.getElem_map] using eat_words h0

/-- **At the outputs' check with values** (label 415): `K415`, the last claim `c` at `sp + 0xf0`, the slot's
    challenges at `s2` (`s0` of them, allocated), the row's first entry in `s10`, `s8`, the value in `s5`, `s1`, the
    word in `s9`, `a3`, and what is left from `tk`: the check, then the inputs. -/
def K415W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  K415 env ret top regs m R M ∧ ∃ (c : KeccakClaim) (slot row : List E) (value word : E) (tk : Model.TState),
    (Model.verifyKeccakRust (shOf regs) inst output).run t =
      (Model.TM.whenChecked (Model.TM.require (row.getD 0 0 * word = value)) >>=
        fun _ => inputsOf (shOf regs) c (some (inst ++ slot, word))).run tk ∧
    TranscriptAt env M (regs .x11) tk ∧ ClaimAt env M (top + 18446744073709549312#64) c ∧
    EListAt M (R .x18) (slot.map Model.limbs) ∧ R .x8 = BitVec.ofNat 64 slot.length ∧
    env.Live M (R .x18) (16 * slot.length) ∧
    R .x26 = (Model.limbs (row.getD 0 0)).1 ∧ R .x24 = (Model.limbs (row.getD 0 0)).2 ∧
    R .x21 = (Model.limbs value).1 ∧ R .x9 = (Model.limbs value).2 ∧
    R .x25 = (Model.limbs word).1 ∧ R .x13 = (Model.limbs word).2

set_option rv_sym.heap true in
/-- **The word's `next_scalar` with values** (label 386 to 415) through `NextScalar.spec`: `Err` where it fails
    (label 404), else the word in `s9`, `a3` and the rest from the check on. -/
theorem o386W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 2544 + needS ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, K415W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K386W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 772, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, hV0, h18, h8, hB⟩, c, slot, row, value, t1, hrun, hT1,
    hca, hsl, hrow, hlen, hval⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hns' := nsW_sealed (ret := ret) (s := 18446744073709550448#64) hns hnsP hC.tO hlim hW.top_le h16 hT
    (by decide) (by decide) (by decide) t1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧
    R .x18 = M.getMem (top + 18446744073709550456#64) ∧ R .x8 = M.getMem (top + 18446744073709550464#64) :=
    ⟨h2, h27, h18, h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨q, hq8, hq16, hqE, hqL⟩ := VerifyLayerW.muW_words hsl
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq8 hq16
  have hr0 := row0 hrow hlen
  have hv0 := eat_words hval
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr0 hv0
  have hX := PLift.up (And.intro hB (And.intro hC2 (And.intro hF (And.intro h23 (And.intro h22 hV0)))))
  have hVv := fun (_ : True) => And.intro hrun (And.intro hT1 (And.intro hca (And.intro hq8 (And.intro hq16
    (And.intro hqE (And.intro hqL (And.intro hr0 hv0)))))))
  clear hB hC2 hF h23 h22 hV0 h2 h27 h18 h8 hrun hT1 hca hsl hrow hval hq8 hq16 hqE hqL hr0 hv0
  rv_introT hR
  rv_symT hp stop [830, 808] with [hL, hlim, h16] using [hns']
  · unfold NsPreW
    exact ⟨by unfold TrPre; exact ⟨rfl, rfl, rfl, hX.down.1⟩, (hVv trivial).2.1⟩
  all_goals
    unfold NsQW at hret1_16
    obtain ⟨hnp, hh2, hm⟩ := hret1_16
    unfold NsPost at hnp
    have hA2 : MachineState.getMem m1 (top + 18446744073709549136#64) = regs .x10 :=
      (f2_fk hX.down.2.2.1 hnp.2 hlim (by decide)).1
    have hn1 := hret1_14.1
    rcases hr : Model.TM.nextScalar.run t1 with _ | ⟨word, t2⟩ <;> rw [hr] at hm
  all_goals first
    | (rw [hA2]; first
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2)
    | exact absurd hm.1 hc
    | exact absurd (hc.symm.trans hm) (by decide)
    | (obtain ⟨hrun, -⟩ := hVv trivial
       have hn0 : (env.next m).toNat ≤ env.heapEnd.toNat := by
          have := hX.down.1.1.1.1; have := hX.down.1.1.1.2.1; omega
       have hne := res_ne hC hn0 hlim (k := 8) (by decide) (c := 18446744073709549136#64) (by decide)
       obtain ⟨b, -⟩ := base_res (a := regs .x10 + BitVec.ofNat 64 8) (v := MachineState.getMem m1
         (top + 18446744073709550456#64)) hnp.1 hC hlim
         (by rw [toNat_add_ofNat (by have := hC.wS.lt; omega)]; omega)
         (by rw [toNat_add_ofNat (by have := hC.wS.lt; omega)]; omega)
       rw [hA2]
       refine e404W env p i L hp hlim h16 hW hC hfin _ _ ⟨⟨rfl, .inr rfl, ?_, b⟩, hrun.trans (run_bind_none hr)⟩
       rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (Ne.symm hne)), hA2])
    | (obtain ⟨hrun, -, hca, hq8, hq16, hqE, hqL, hr0, hv0⟩ := hVv trivial
       obtain ⟨-, hC2, hF, h23, h22, hV0⟩ := hX.down
       have hv := vecOk_of hV0
       simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
       obtain ⟨-, hw, hT2⟩ := hm
       have hw' := eat_words hw
       simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw'
       refine hk _ _ ⟨⟨rfl, h19, h20, rfl, h4, f2_fk hF hnp.2 hlim (by decide),
         claim_fk hC2 hnp.2 hn1 hlim (by decide) (by decide) (by decide) (by decide), ?_, ?_, ⟨_, hv.mono hn1⟩,
         hnp.1⟩, c, slot, row, value, word, t2, hrun.trans (run_bind_some hr), hT2,
         claim_fkW hca hnp.2 hh2 hlim (by decide) (by decide) (by decide) (by decide), ?_, hq16, ?_, hr0.1, hr0.2,
         hv0.1, hv0.2, hw'.1, hw'.2⟩
       · rw [fk_rd (c := 18446744073709549320#64) hnp.2 hlim (by decide) (by decide) (by decide)]
         exact h23
       · rw [fk_rd (c := 18446744073709549328#64) hnp.2 hlim (by decide) (by decide) (by decide)]
         exact h22
       · rw [hq8]
         exact hqE.keep (hh2.keeps (by simpa only [List.length_map, Layouts.E.byteSize] using hqL))
       · rw [hq8]
         exact hh2.live hqL)

end Rv64mc.Proof.Keccak.VerifyKeccakW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.e404W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.e404W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.p326W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.p326W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.p370W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.p370W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.o371W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.o371W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.o386W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.o386W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.seg_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.seg_lit

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.afterLayers_open_none' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.afterLayers_open_none

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.afterLayers_open_some' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.afterLayers_open_some

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.wc_false' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.wc_false

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.wc_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.wc_ok

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.wc_fail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.wc_fail

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.openRust_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.openRust_row

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.err3_tagA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.err3_tagA

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.eat_words' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.eat_words

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.row0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.row0
