/-
  Rv64mc.Proof.Whir.FoldRowW.Inner

  `fold_row`'s inner loop with the row's values (`inner`): `FoldRowT.inner` with the buffer holding the round's values
  after the pairs folded so far (`LInvW`, `part`) and the combiner's limbs in `s5`, `s6`; each pass reads two values,
  calls `E::mul` (through its total contract, whose postcondition is the product), and stores the sum over element
  `n` (`step_store`); the buffer is the caller's, allocated before the call, so `E::mul`'s frame keeps it
  (`EBufW.frame`). After the last pair the values left are the prefix `OInvW` asks.

  ## Main definitions

  * `OInvW`, `LInvW`

  ## Main results

  * `inner`
-/

import Rv64mc.Proof.Whir.FoldRowW.Exit

namespace Rv64mc.Proof.Whir.FoldRowW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.FoldRowT (BufR Ctx LInv OInv cnt_dec)
open Rv64mc.Gen.Verifier.Whir.FoldRow (Link tmpl)

/-- The outer loop's head after round `rn - (k + 1)`, with the values after it in the buffer, as many as `x8` says. -/
def OInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (values : List E)
    (rs : List FoldRound) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m k R M ∧
    EListAt M (m.getMem (regs .x10 + 8#64))
      ((cur values (BF64.ofBitVec (regs .x11)) rs ((regs .x13).toNat - k)).map Model.limbs) ∧
    (cur values (BF64.ofBitVec (regs .x11)) rs ((regs .x13).toNat - k)).length = (R .x8).toNat

/-- The inner loop's head with the round's values `vs` after `h - (ki + 1)` pairs folded by `aff` in the buffer, and
    `aff`'s limbs in `s5`, `s6`. -/
def LInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (vs : List E) (aff : E)
    (k c h ki : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m k c h ki R M ∧ R .x21 = (Model.limbs aff).1 ∧ R .x22 = (Model.limbs aff).2 ∧
    EListAt M (m.getMem (regs .x10 + 8#64)) ((part vs aff (h - (ki + 1))).map Model.limbs)

/-- A pass's reads: elements `2n` and `2n + 1`, from the cursor `x27` at element `2n + 1`. -/
theorem pass_reads {M : MachineState} {P x27 : Word} {ws : List E} {n : Nat}
    (hE : EListAt M P (ws.map Model.limbs)) (hn : 2 * n + 1 < ws.length)
    (r27 : x27.toNat = P.toNat + 16 * (2 * n + 1)) :
    M.getMem (x27 + 18446744073709551600#64) = (Model.limbs ws[2 * n]).1 ∧
      M.getMem (x27 + 18446744073709551608#64) = (Model.limbs ws[2 * n]).2 ∧
      M.getMem x27 = (Model.limbs ws[2 * n + 1]).1 ∧ M.getMem (x27 + 8#64) = (Model.limbs ws[2 * n + 1]).2 := by
  have hEl := hE.1
  simp only [List.length_map, Layouts.E.byteSize] at hEl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Runtime.EBufW.get0 hE (k := 2 * n) (by simp; omega) (b := x27 + 18446744073709551600#64)
      (by rw [BitVec.toNat_add, r27, BitVec.toNat_ofNat]; omega)
    simpa using this
  · have := Runtime.EBufW.get1 hE (k := 2 * n) (by simp; omega) (b := x27 + 18446744073709551608#64)
      (by rw [BitVec.toNat_add, r27, BitVec.toNat_ofNat]; omega)
    simpa using this
  · have := Runtime.EBufW.get0 hE (k := 2 * n + 1) (by simp; omega) (b := x27) (by omega)
    simpa using this
  · have := Runtime.EBufW.get1 hE (k := 2 * n + 1) (by simp; omega) (b := x27 + 8#64)
      (by rw [toNat_add_ofNat (by omega), r27])
    simpa using this

/-- A pass's stores after `E::mul`'s frame: element `n` replaced by the folded pair. -/
theorem pass_store {env : Env} {t P x24 u0 u1 : Word} {M X : MachineState} {ws : List E} {aff : E} {n : Nat}
    (hE : EListAt M P (ws.map Model.limbs)) (hX : env.Frame t Tactic.F M X)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ t.toNat)
    (hlv : P.toNat + 16 * ws.length ≤ (env.next M).toNat) (hn : 2 * n + 1 < ws.length)
    (h24 : x24.toNat = P.toNat + 16 * n + 8)
    (hu0 : u0 = (Model.eMul (Model.limbs aff) (Model.limbs ws[2 * n])).1 ^^^ (Model.limbs ws[2 * n + 1]).1)
    (hu1 : u1 = (Model.eMul (Model.limbs aff) (Model.limbs ws[2 * n])).2 ^^^ (Model.limbs ws[2 * n + 1]).2) :
    EListAt ((X.setMem (x24 + 18446744073709551608#64) u0).setMem x24 u1) P
      ((Model.foldRowStep aff ws n).map Model.limbs) := by
  have hEl := hE.1
  simp only [List.length_map, Layouts.E.byteSize] at hEl
  have hEX := Runtime.EBufW.frame hE hX hnx hlim
    ⟨.inl (by simp only [List.length_map, Layouts.E.byteSize]; omega), by simp; omega⟩ fun _ _ h => h
  exact step_store hEX hn (by rw [BitVec.toNat_add, h24, BitVec.toNat_ofNat]; omega) h24 hu0 hu1

/- The executor's run of the pass, with the buffer's reads, its store and the combiner's registers on top of
   `FoldRowT.inner`'s goals, goes a little past the default budget. -/
set_option maxHeartbeats 250000 in
set_option rv_sym.heap true in
/-- **The inner loop**, from its head: a pair folded into one value, then back to the head or to the outer loop's. -/
theorem inner (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needB : Nat} (hnM : 144 + needM ≤ need) (hnB : 144 + needB ≤ need)
    (hmu : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needB)
    {values : List E} {rs : List FoldRound}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hC : Ctx env top regs m) {k c h : Nat}
    {vs : List E} {aff : E} (hvs : vs.length = c)
    (hnext : cur values (BF64.ofBitVec (regs .x11)) rs ((regs .x13).toNat - k) = (part vs aff h).take h)
    (hp0 : 0x10000000 ≤ (m.getMem (regs .x10 + 8#64)).toNat)
    (hpl : (m.getMem (regs .x10 + 8#64)).toNat + 16 * (m.getMem (regs .x10 + 16#64)).toNat ≤ (env.next m).toNat)
    (hpa : (m.getMem (regs .x10 + 8#64)).toNat % 8 = 0)
    (hout : ∀ R M, OInvW env ret top regs m values rs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, R, M⟩) :
    ∀ ki R M, LInvW env ret top regs m vs aff k c h ki R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env ret top regs m vs aff k c h) fun ki R M hIW ih => ?_
  obtain ⟨hI, hx21, hx22, hE⟩ := hIW
  obtain ⟨hstk', hal, hW, htop, hw, ha, -, hrn, hrw, hra⟩ := hC
  have hlay := env.layout
  have := hW.top_le
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  obtain ⟨-, -, -, -, -, -, -, -, -, hkh, h2c, hcl, -, hF, -⟩ := id hI
  have hnm := hF.1
  have hnx := hF.2.1
  have hj1 : 2 * (h - (ki + 1)) + 1 < (part vs aff (h - (ki + 1))).length := by rw [part_length]; omega
  obtain ⟨v0, v1, v2, v3⟩ := pass_reads hE hj1 hI.2.2.2.2.2.2.2.1
  have hlv : (m.getMem (regs .x10 + 8#64)).toNat + 16 * (part vs aff (h - (ki + 1))).length ≤ (env.next M).toNat :=
    by rw [part_length]; omega
  -- hidden from the executor's `omega` calls
  have hV : True → _ := fun _ => And.intro hE (And.intro hlv (And.intro v0 (And.intro v1 (And.intro v2 v3))))
  clear hE hlv v0 v1 v2 v3
  rv_introT hI
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx24 : (R .x24 + 18446744073709551608#64).toNat = (R .x24).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlt : (m.getMem (regs .x10 + 8#64)).toNat + 16 * (m.getMem (regs .x10 + 16#64)).toNat < 2 ^ 64 := by
    have := env.heapEnd.isLt; omega
  have hF2 : ∀ (X : MachineState) (v0 v8 : Word), env.Frame (top + 18446744073709551472#64) Tactic.F M X →
      env.Frame top (Spec.Whir.FoldRow.Out regs m) m
        ((X.setMem (R .x24 + 18446744073709551608#64) v0).setMem (R .x24) v8) := by
    intro X v0 v8 hX
    have hFX := Tactic.frame_callF hI_14 hX (by omega)
    have hnX := hFX.2.1
    refine Tactic.frame_out (Tactic.frame_out hFX ?_ ?_) ?_ ?_
    · simp only [Spec.Whir.FoldRow.Out, vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, Layouts.E.byteSize,
        InRange, hx24]
      omega
    · intro he; have := congrArg BitVec.toNat he; rw [hx24] at this; omega
    · simp only [Spec.Whir.FoldRow.Out, vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, Layouts.E.byteSize,
        InRange]
      omega
    · intro he; have := congrArg BitVec.toNat he; omega
  rv_symT hp stop [56, 104] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hmu, hpb]
  all_goals obtain ⟨hE, hlv, v0, v1, v2, v3⟩ := hV trivial
  · -- back to the head
    have hk0 : ki ≠ 0 := fun h0 => hc (by rw [h0]; decide)
    clear hc
    refine ih (ki - 1) _ _ (by omega) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    case refine_34 => simp only [Tactic.rf]; exact hx21
    case refine_35 => simp only [Tactic.rf]; exact hx22
    case refine_36 =>
      rw [show h - (ki - 1 + 1) = h - (ki + 1) + 1 by omega, part_succ]
      exact pass_store hE hret2_14 (by omega) (by omega) hlv hj1 (by omega) (by rw [hx21, hx22, v0, v1, v2])
        (by rw [hx21, hx22, v0, v1, v3])
    all_goals clear v0 v1 v2 v3 hV hE hlv hj1 hx21 hx22 hnext hvs ih
    all_goals try simp only [Tactic.rf]
    case refine_6 => rw [cnt_dec, Nat.sub_add_cancel (by omega)]
    case refine_7 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_8 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_9 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_14 => exact hF2 _ _ _ hret2_14
    all_goals try omega
    all_goals rv_closeT
  · -- the last pair: to the outer loop's head
    have hki : ki = 0 := by
      have := congrArg BitVec.toNat hc; rw [cnt_dec, BitVec.toNat_ofNat] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    subst hki
    clear hc
    refine hout _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, ?_, ?_⟩
    case refine_26 =>
      rw [hnext, List.map_take, show part vs aff h = part vs aff (h - (0 + 1) + 1) by
        rw [show h - (0 + 1) + 1 = h by omega], part_succ]
      exact Runtime.EBufW.take (pass_store hE hret2_14 (by omega) (by omega) hlv hj1 (by omega)
        (by rw [hx21, hx22, v0, v1, v2]) (by rw [hx21, hx22, v0, v1, v3])) h
    case refine_27 =>
      simp only [Tactic.rf]
      rw [hnext, List.length_take, part_length, hvs]
      omega
    all_goals clear v0 v1 v2 v3 hV hE hlv hj1 hx21 hx22 hnext hvs ih hout
    all_goals try simp only [Tactic.rf]
    case refine_4 => omega
    case refine_6 => exact hF2 _ _ _ hret2_14
    all_goals try omega
    all_goals rv_closeT

end Rv64mc.Proof.Whir.FoldRowW
