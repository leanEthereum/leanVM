/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.EntA

  `VerifyKeccakT.ent_ok` with values (labels 14 to 81, `entAW`): the shape's check (`instance.len != log_steps ||
  log_steps < 4`, an `Err` to the epilogue exactly where the model's `require` fails, `req_err`), the segment bits by
  the comparison tree on `depth` (`seg2` to `seg5`: `s0 = 64 - segment_bits`, `segBits_table`), `grinding_bits` of
  `segment_bits + 5` (`gc_bits`) and `grind_check` through its functional contract (`Ent.gcW`): its `Err` to the
  epilogue where the model's `grind_check` fails (`gerr_run`), its `Ok` to `I81W`, what is left `afterGrind` from the
  transcript it returns (`gok_vals`).

  ## Main definitions

  * `I81W`, `gbOf`

  ## Main results

  * `entAW`, `req_ok`, `req_err`, `run_gc_some`, `run_gc_none`, `gok_vals`, `gerr_run`, `post_none`, `gc_bits`,
    `seg2`, `seg3`, `seg4`, `seg5`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.EntCalls
import Rv64mc.Proof.Keccak.VerifyKeccakT.Entry

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Ent

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (GcF)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- After the grind (label 81) with values: `I81`, `64 - segment_bits` in `s0`, what is left `afterGrind`. -/
def I81W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  I81 env ret top regs m R M ∧ R .x8 = BitVec.ofNat 64 (64 - segBits (shOf regs)) ∧
    ∃ tk, Rest env M regs t inst output (afterGrind (shOf regs) inst output) tk

/-- The bits `grind_check` is passed. -/
abbrev gbOf (regs : Reg → Word) : Nat := Model.grindingBitsRust (BitVec.ofNat 128 (segBits (shOf regs) + 5))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}
  {inst output : List E}

/-- The bits fit `u32`. -/
theorem gb_lt : gbOf regs < 2 ^ 32 :=
  lt_of_le_of_lt (Transcript.SumcheckRoundPolyW.bits_le _) (by norm_num)

/-- `grinding_bits(w)` truncated to `u32` as the code does it, at `w = segment_bits + 5`. -/
theorem gc_bits {w : Word} (hw : w.toNat = segBits (shOf regs) + 5) :
    BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ w)) <<< 32 >>> 32 = BitVec.ofNat 64 (gbOf regs) := by
  apply BitVec.eq_of_toNat_eq
  rw [Transcript.SumcheckRoundPolyW.bits_word, hw, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Transcript.SumcheckRoundPolyW.bits_le _) (by norm_num))]

/-- `instance`'s length is `a5`. -/
theorem len_inst (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) :
    (regs .x15).toNat = inst.length := by
  obtain ⟨-, -, ⟨hl, -⟩, hL, -⟩ := hP
  unfold Env.Live at hL
  simp only [Layouts.E.byteSize] at hL
  have := (env.next m).isLt
  rw [hl, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]

/-- The shape's check passed: the model's `require` holds. -/
theorem req_ok (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m)
    (h : BinOp.ult.eval (regs .x12) 4#64 ||| BinOp.ult.eval 0#64 (regs .x15 ^^^ regs .x12) = 0#64) :
    inst.length = (shOf regs).logSteps ∧ output.length = 25 ∧ 4 ≤ (shOf regs).logSteps := by
  obtain ⟨e, h4⟩ := chk_ok h
  exact ⟨by rw [← len_inst hP, e], hP.2.2.2.2.2.1, h4⟩

/-- Where the model's `require` holds the shape's check passes. -/
theorem chk_zero (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m)
    (hq : inst.length = (shOf regs).logSteps ∧ output.length = 25 ∧ 4 ≤ (shOf regs).logSteps) :
    BinOp.ult.eval (regs .x12) 4#64 ||| BinOp.ult.eval 0#64 (regs .x15 ^^^ regs .x12) = 0#64 := by
  obtain ⟨hl, -, h4⟩ := hq
  have e : regs .x15 = regs .x12 := BitVec.eq_of_toNat_eq (by rw [len_inst hP]; exact hl)
  have h1 : (regs .x12).ult 4#64 = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; simp only at h4; omega
  rw [e, BitVec.xor_self]
  simp only [BinOp.eval, h1]
  decide

/-- The shape's check failed: the model's `require` fails. -/
theorem req_err (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m)
    (h : ¬BinOp.ult.eval (regs .x12) 4#64 ||| BinOp.ult.eval 0#64 (regs .x15 ^^^ regs .x12) = 0#64) :
    (Model.verifyKeccakRust (shOf regs) inst output).run t = none := by
  rw [verifyKeccakRust_eq]
  refine run_bind_none ?_
  show (if _ then _ else _) = _
  split
  · rename_i hq
    exfalso
    exact h (chk_zero hP hq)
  · rfl

/-- The model's `require` passed. -/
theorem req_some (hq : inst.length = (shOf regs).logSteps ∧ output.length = 25 ∧ 4 ≤ (shOf regs).logSteps) :
    (Model.TM.require
      (inst.length = (shOf regs).logSteps ∧ output.length = 25 ∧ 4 ≤ (shOf regs).logSteps)).run t =
        some ((), t) := by
  show (if _ then _ else _) = _
  split
  · rfl
  · contradiction

/-- `grind_check` passed: what is left is `afterGrind` from its transcript. -/
theorem run_gc_some (hq : inst.length = (shOf regs).logSteps ∧ output.length = 25 ∧ 4 ≤ (shOf regs).logSteps)
    {t1 : Model.TState} (hg : (Model.TM.grindCheck (gbOf regs)).run t = some ((), t1)) :
    (Model.verifyKeccakRust (shOf regs) inst output).run t = (afterGrind (shOf regs) inst output).run t1 := by
  rw [verifyKeccakRust_eq, run_bind_some (t' := t) (a := ()) (req_some hq),
    run_bind_some hg]

/-- `grind_check` failed: the run fails. -/
theorem run_gc_none (hq : inst.length = (shOf regs).logSteps ∧ output.length = 25 ∧ 4 ≤ (shOf regs).logSteps)
    (hg : (Model.TM.grindCheck (gbOf regs)).run t = none) :
    (Model.verifyKeccakRust (shOf regs) inst output).run t = none := by
  rw [verifyKeccakRust_eq, run_bind_some (t' := t) (a := ()) (req_some hq),
    run_bind_none hg]

/-- **`grind_check`'s `Ok`**: what is left is `afterGrind`, from the transcript it returns. -/
theorem gok_vals {r' : Reg → Word} {M' : MachineState}
    (hq : inst.length = (shOf regs).logSteps ∧ output.length = 25 ∧ 4 ≤ (shOf regs).logSteps)
    (gv : match (Model.TM.grindCheck (gbOf regs)).run t with
      | some ((), t') => r' .x10 = BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ TranscriptAt env M' (regs .x11) t'
      | none => r' .x10 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag)
    (hc : r' .x10 = 18446744073709551615#64) :
    ∃ tk, Rest env M' regs t inst output (afterGrind (shOf regs) inst output) tk := by
  rcases hg : (Model.TM.grindCheck (gbOf regs)).run t with _ | ⟨⟨⟩, t1⟩
  · simp only [hg] at gv; exact absurd hc gv
  · simp only [hg] at gv; exact ⟨t1, run_gc_some hq hg, gv.2⟩

/-- **`grind_check`'s `Err`**: the run fails. -/
theorem gerr_run {r' : Reg → Word} {M' : MachineState}
    (hq : inst.length = (shOf regs).logSteps ∧ output.length = 25 ∧ 4 ≤ (shOf regs).logSteps)
    (gv : match (Model.TM.grindCheck (gbOf regs)).run t with
      | some ((), t') => r' .x10 = BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ TranscriptAt env M' (regs .x11) t'
      | none => r' .x10 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag)
    (hc : ¬r' .x10 = 18446744073709551615#64) :
    (Model.verifyKeccakRust (shOf regs) inst output).run t = none := by
  rcases hg : (Model.TM.grindCheck (gbOf regs)).run t with _ | ⟨⟨⟩, t1⟩
  · exact run_gc_none hq hg
  · simp only [hg] at gv; exact absurd gv.1 hc

/-- **`Post` where the run fails**: the result's first word the `Err` niche. -/
theorem post_none {R : Reg → Word} {M' : MachineState}
    (h : (Model.verifyKeccakRust (shOf regs) inst output).run t = none)
    (hm : M'.getMem (regs .x10) = 18446744073709551615#64) :
    Spec.Keccak.VerifyKeccak.Post env t inst output regs m R M' := by
  unfold Spec.Keccak.VerifyKeccak.Post
  rw [h]
  simp only [Layouts.ResultKeccakOpenings.tagOffset, BitVec.add_zero]
  exact hm

/-- The `Err` niche stored first, two words after it. -/
theorem tag2 {M : MachineState} (hC : Ctx env top regs m) (a : Word) :
    ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).getMem (regs .x10) =
      18446744073709551615#64 := by
  have hl := hC.wS.lt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact MachineState.getMem_setMem_eq

/-- The `Err` niche stored first, three words after it. -/
theorem tag3 {M : MachineState} (hC : Ctx env top regs m) (a b : Word) :
    (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem (regs .x10 + 16#64)
      b).getMem (regs .x10) = 18446744073709551615#64 := by
  have hl := hC.wS.lt
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact tag2 hC a

/-- `depth` is at most `12`. -/
theorem d13 (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) : ¬13#64 ≤ regs .x13 := fun h => by
  have := BitVec.le_def.1 h
  have hd := hP.2.2.2.2.2.2.2
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The segment bits at `depth` in `(lo, hi]`, at most `12`. -/
theorem seg_of (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) {lo hi k : Nat}
    (hlo : lo < (regs .x13).toNat) (hhi : (regs .x13).toNat ≤ hi)
    (key : ∀ x < 13, lo < x → x ≤ hi → segBitsT.getD x 0 = k) : segBits (shOf regs) = k := by
  have hd := hP.2.2.2.2.2.2.2
  show segBits ⟨(regs .x12).toNat, (regs .x13).toNat⟩ = k
  rw [segBits_table _ _ (by omega)]
  exact key _ (by omega) hlo hhi

/-- `depth` in `9..12`: one segment bit. -/
theorem seg2 (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h : 8#64 < regs .x13) :
    segBits (shOf regs) = 1 :=
  seg_of hP (lo := 8) (hi := 12) (BitVec.lt_def.1 h) hP.2.2.2.2.2.2.2 (by decide)

/-- `depth` in `5..8`: two segment bits. -/
theorem seg3 (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h1 : regs .x13 ≤ 8#64)
    (h2 : 4#64 < regs .x13) : segBits (shOf regs) = 2 :=
  seg_of hP (lo := 4) (hi := 8) (BitVec.lt_def.1 h2) (BitVec.le_def.1 h1) (by decide)

/-- `depth` in `3..4`: three segment bits. -/
theorem seg4 (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h1 : regs .x13 ≤ 4#64)
    (h2 : 2#64 < regs .x13) : segBits (shOf regs) = 3 :=
  seg_of hP (lo := 2) (hi := 4) (BitVec.lt_def.1 h2) (BitVec.le_def.1 h1) (by decide)

/-- At `depth ≤ 2`: `s0` and the grinding numerator as the code computes them. -/
theorem seg5 (h : regs .x13 ≤ 2#64) :
    BinOp.ult.eval (regs .x13 + 18446744073709551614#64) 1#64 + 59#64 = BitVec.ofNat 64 (64 - segBits (shOf regs)) ∧
      (69#64 - (BinOp.ult.eval (regs .x13 + 18446744073709551614#64) 1#64 + 59#64)).toNat =
        segBits (shOf regs) + 5 := by
  have h' : (regs .x13).toNat ≤ 2 := BitVec.le_def.1 h
  show _ = BitVec.ofNat 64 (64 - segBits ⟨(regs .x12).toNat, (regs .x13).toNat⟩) ∧
    _ = segBits ⟨(regs .x12).toNat, (regs .x13).toNat⟩ + 5
  rw [segBits_table _ _ (by omega)]
  generalize regs .x13 = d at h' ⊢
  rcases (show d.toNat = 0 ∨ d.toNat = 1 ∨ d.toNat = 2 by omega) with e | e | e
  · obtain rfl : d = 0#64 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
    decide
  · obtain rfl : d = 1#64 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
    decide
  · obtain rfl : d = 2#64 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
    decide

set_option hygiene false in
/-- `grind_check`'s pre with values, the grinding numerator `w` meeting `hw`. -/
local macro "gpreW" f:ident c:ident t:ident k:ident hw:term : tactic => `(tactic| (
  have b0 := bs_slot (c := 18446744073709549144#64) (v := regs .x16) hC.tO hlim (by decide) (by decide) hX.down.1
  obtain ⟨b1, rd1⟩ := base_none b0 hlim $f $c $t $k
  have hK := (keepHA_slot (c := 18446744073709549144#64) (v := regs .x16) hX.down.1 hlim (by decide)).trans
    (keepHA_none ($f).1 rd1)
  unfold GcPreW GcPre
  exact ⟨⟨rfl, rfl, b1⟩, keepHA_tr hX.down.1 hT0 hX.down.2 hK, gc_bits $hw, gb_lt⟩))

set_option hygiene false in
/-- `grind_check` passed: `I81W`, `s0` meeting `hs`. -/
local macro "gokW" f:ident c:ident t:ident k:ident g:ident M:ident hs:term : tactic => `(tactic| (
  have b0 := bs_slot (c := 18446744073709549144#64) (v := regs .x16) hC.tO hlim (by decide) (by decide) hX.down.1
  obtain ⟨b1, -⟩ := base_none b0 hlim $f $c $t $k
  unfold GcPostW TrPost at $g:ident
  obtain ⟨⟨b2, k2⟩, gv⟩ := $g:ident
  obtain ⟨e15, h4⟩ := chk_ok hc_1
  have h48 : ($M).getMem (top + 18446744073709549144#64) = regs .x16 := by
    rw [k2 _ (by rw [slot_eq hlim (by decide)]; omega) (by rw [slot_eq hlim (by decide)]; omega)
      (.inr (Nat.zero_le _)), $k:ident _ (sp_le hlim (by decide))]
    exact MachineState.getMem_setMem_eq
  exact hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [e15]; exact h4, h48, b2⟩, $hs,
    gok_vals (req_ok hP hc_1) gv hc⟩, e15⟩))

set_option hygiene false in
/-- `grind_check`'s `Err`: three words into the result, the run fails. -/
local macro "gerrW" g:ident : tactic => `(tactic| (
  unfold GcPostW TrPost at $g:ident
  obtain ⟨⟨b2, -⟩, gv⟩ := $g:ident
  exact hfin _ _ ⟨⟨rfl, err3 b2 hC hlim _ _⟩, post_none (gerr_run (req_ok hP hc_1) gv hc) (tag3 hC _ _)⟩))

set_option rv_sym.heap true in
/-- **The shape's check and the grind with values** (labels 14 to 81): from `EInv` and the transcript `t`, to
    `I81W` and the entry's `instance.len == log_steps` (`hnext`), or an `Err` to the epilogue with `FInvW`
    (`hfin`) where the model's run fails. -/
theorem entAW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG : Nat} (hnB : 2544 + needB ≤ need) (hnG : 2544 + needG ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : GcF env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, I81W env ret top regs m t inst output R M ∧ regs .x15 = regs .x12 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv env ret top regs m R M ∧ TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2', h10, h11, h12, h13, h14, h15, h16', hB⟩, hT⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT0 : top.toNat ≤ (regs .x11).toNat := h2 ▸ hP.2.1.1.1
  have hgc' := gcW (ret := ret) hgc hC.tO hlim hT0 t (gbOf regs)
  have hR : R .x2 = top + 18446744073709549584#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧ R .x14 = regs .x14 ∧ R .x15 = regs .x15 ∧ R .x16 = regs .x16 :=
    ⟨h2', h10, h11, h12, h13, h14, h15, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB hT)
  have hwS := hC.wS
  have haS := hC.aS
  clear hB h2' h10 h11 h12 h13 h14 h15 h16' hT
  rv_introT hR
  rv_symT hp stop [130, 162] with [hL, hlim] using [hgb, hgc']
  · exact hfin _ _ ⟨⟨rfl, err2 hX.down.1 hC hlim _⟩, post_none (req_err hP hc) (tag2 hC _)⟩
  · exact absurd hc (d13 hP)
  · exact absurd hc_2 (d13 hP)
  · exact absurd hc_2 (d13 hP)
  · gpreW hret3_14 hret3_17 hret3_15 keep3_1 (by rw [seg2 hP hc]; rfl)
  · gokW hret3_14 hret3_17 hret3_15 keep3_1 hret4_16 m4 (by rw [seg2 hP hc_3]; rfl)
  · gerrW hret4_16
  · gpreW hret5_14 hret5_17 hret5_15 keep5_1 (by rw [seg3 hP hc_3 hc]; rfl)
  · gokW hret5_14 hret5_17 hret5_15 keep5_1 hret6_16 m6 (by rw [seg3 hP hc_3 hc_4]; rfl)
  · gerrW hret6_16
  · gpreW hret7_14 hret7_17 hret7_15 keep7_1 (by rw [seg4 hP hc_4 hc]; rfl)
  · gokW hret7_14 hret7_17 hret7_15 keep7_1 hret8_16 m8 (by rw [seg4 hP hc_4 hc_5]; rfl)
  · gerrW hret8_16
  · gpreW hret9_14 hret9_17 hret9_15 keep9_1 (seg5 hc).2
  · gokW hret9_14 hret9_17 hret9_15 keep9_1 hret10_16 m10 (seg5 hc_5).1
  · gerrW hret10_16

end Rv64mc.Proof.Keccak.VerifyKeccakW.Ent

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.gb_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.gb_lt

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.gc_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.gc_bits

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.len_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.len_inst

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.req_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.req_ok

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.chk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.chk_zero

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.req_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.req_err

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.req_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.req_some

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.run_gc_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.run_gc_some

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.run_gc_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.run_gc_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.gok_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.gok_vals

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.gerr_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.gerr_run

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.post_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.post_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.tag2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.tag2

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.tag3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.tag3

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.d13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.d13

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg_of

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg2

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg3

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg4

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg5

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.entAW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.entAW
