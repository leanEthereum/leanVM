/-
  Rv64mc.Proof.Layout.TablesTailF

  The end of `tables` (function 175) with values (`TablesT.Tail` again): the six copies into the buffer with their
  tags by `TablesCopyF.mstepF` (`p165F`: the `Table`s `0` to `2`; `p184F`: `3`, the one at `top - 648`, the
  `KECCAK` one at `top - 920`), the header at `sret` and the return by `fin_okF`, which give `PostF`.

  ## Main results

  * `p165F`, `p184F`
-/

import Rv64mc.Proof.Layout.TablesCopyF

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.TablesBaseT
open Rv64mc.Gen.Verifier.Layout.Tables (Link tmpl)

variable {env : Env}

set_option rv_sym.heap true in
/-- **From label 165 with values** (pc 331): the `Table`s `0` to `2` copied into the buffer, with their tags. -/
theorem p165F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 928 + needM ≤ need)
    (hmc : HoldsT env p L.memcpy.idx needM (CopyPreT false env) (CopyPostT env) CopyOut AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      GF env top ret regs m B 4 M ∧ TB env B M (top + 18446744073709550968#64) ∧
        TV env B M (top + 18446744073709550968#64) (padOf 4) (flOf 4) ∧ BTF env B M 3 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 369, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → GF env top ret regs m B 4 M ∧ TB env B M (top + 18446744073709550968#64) ∧
        TV env B M (top + 18446744073709550968#64) (padOf 4) (flOf 4) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 331, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH r18 hG
  subst r9
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hG.1.1.1.2.1 hG.1.1.1.1.1
  have htl := hW.top_le
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  have hmM := hG.1.1.1.1.1
  have hx := hG.1.1.1.1.2.1
  have hB1 := hG.1.1.2.1
  have hB2 := hG.1.1.2.2.1
  have hB3 := hG.1.1.2.2.2.1
  have b1 : 0x10000000 ≤ (R .x9).toNat := by omega
  have b2 : (R .x9).toNat + 480 ≤ 0x78000000 := by omega
  have q400 := top_sub (top := top) (c := 18446744073709551216#64) (k := 400) rfl (by omega)
  have q328 := top_sub (top := top) (c := 18446744073709551288#64) (k := 328) rfl (by omega)
  have q256 := top_sub (top := top) (c := 18446744073709551360#64) (k := 256) rfl (by omega)
  have e80 : (R .x9 + 80#64).toNat = (R .x9).toNat + 80 := toNat_add_ofNat (by omega)
  have e160 : (R .x9 + 160#64).toNat = (R .x9).toNat + 160 := toNat_add_ofNat (by omega)
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → GF env top ret regs m (R .x9) 4 M ∧ TB env (R .x9) M (top + 18446744073709550968#64) ∧
      TV env (R .x9) M (top + 18446744073709550968#64) (padOf 4) (flOf 4) := fun _ => hG
  rv_introT r2
  rv_symT hp stop [369] with [hL, hnM] using [hmc]
  · exact (hG trivial).1.1.1.2.2.1
  · exact mc_pre hW hlim (by omega) (by omega) ⟨by omega, by omega⟩
  · exact mc_pre hW hlim (by omega) (by omega) ⟨by omega, by omega⟩
  · exact mc_pre hW hlim (by omega) (by omega) ⟨by omega, by omega⟩
  obtain ⟨hG0, hT40, hT40V⟩ := hG trivial
  have S0 := mstepF (c := 0) (S := top + 18446744073709551216#64) hW hlim h16 (by omega) hG0 hT40 hT40V
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (hG0.1.2.2.2.2.2 0 (by omega)) (hG0.2.2 0 (by omega)) ⟨by omega, by omega⟩ (by omega) hret1_14
    rfl rfl hret1_17 hret1_19 hret1_15 (BitVec.add_zero _).symm rfl rfl
  have S1 := mstepF (c := 1) (S := top + 18446744073709551288#64) hW hlim h16 (by omega) S0.1 S0.2.1 S0.2.2.1
    S0.2.2.2 (S0.1.1.2.2.2.2.2 1 (by omega)) (S0.1.2.2 1 (by omega)) ⟨by omega, by omega⟩ (by omega) hret2_14 rfl
    rfl hret2_17 hret2_19 hret2_15 rfl rfl r18
  have S2 := mstepF (c := 2) (S := top + 18446744073709551360#64) hW hlim h16 (by omega) S1.1 S1.2.1 S1.2.2.1
    S1.2.2.2 (S1.1.1.2.2.2.2.2 2 (by omega)) (S1.1.2.2 2 (by omega)) ⟨by omega, by omega⟩ (by omega) hret3_14 rfl
    rfl hret3_17 hret3_19 hret3_15 rfl rfl rfl
  refine hk _ _ (R .x9) ?_ ?_ ?_ ?_ S2
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩

set_option rv_sym.heap true in
/-- **From label 184 with values** (pc 369): the `Table`s `3`, at `top - 648` and at `top - 920` copied into the
    buffer with their tags, the header at `sret`, the return with `PostF`. -/
theorem p184F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 928 + needM ≤ need)
    (hmc : HoldsT env p L.memcpy.idx needM (CopyPreT false env) (CopyPostT env) CopyOut AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      GF env top ret regs m B 4 M ∧ TB env B M (top + 18446744073709550968#64) ∧
        TV env B M (top + 18446744073709550968#64) (padOf 4) (flOf 4) ∧ BTF env B M 3 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 369, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH hG
  subst r9
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hG.1.1.1.2.1 hG.1.1.1.1.1
  have htl := hW.top_le
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  have hmM := hG.1.1.1.1.1
  have hx := hG.1.1.1.1.2.1
  have hB1 := hG.1.1.2.1
  have hB2 := hG.1.1.2.2.1
  have hB3 := hG.1.1.2.2.2.1
  have b1 : 0x10000000 ≤ (R .x9).toNat := by omega
  have b2 : (R .x9).toNat + 480 ≤ 0x78000000 := by omega
  have q184 := top_sub (top := top) (c := 18446744073709551432#64) (k := 184) rfl (by omega)
  have q648 := top_sub (top := top) (c := 18446744073709550968#64) (k := 648) rfl (by omega)
  have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
  have e240 : (R .x9 + 240#64).toNat = (R .x9).toNat + 240 := toNat_add_ofNat (by omega)
  have e320 : (R .x9 + 320#64).toNat = (R .x9).toNat + 320 := toNat_add_ofNat (by omega)
  have e400 : (R .x9 + 400#64).toNat = (R .x9).toNat + 400 := toNat_add_ofNat (by omega)
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → GF env top ret regs m (R .x9) 4 M ∧ TB env (R .x9) M (top + 18446744073709550968#64) ∧
      TV env (R .x9) M (top + 18446744073709550968#64) (padOf 4) (flOf 4) ∧ BTF env (R .x9) M 3 := fun _ => hG
  rv_introT r2
  rv_symT hp with [hL, hnM] using [hmc]
  · exact (hG trivial).1.1.1.2.2.1
  · exact mc_pre hW hlim (by omega) (by omega) ⟨by omega, by omega⟩
  · exact mc_pre hW hlim (by omega) (by omega) ⟨by omega, by omega⟩
  · exact mc_pre hW hlim (by omega) (by omega) ⟨by omega, by omega⟩
  all_goals
    obtain ⟨hG0, hT40, hT40V, hBT0⟩ := hG trivial
    have hsv := hG0.1.1.2.2.2
  · rw [Tactic.rf_get_x1]; exact hsv.1
  · have S3 := mstepF (c := 3) (S := top + 18446744073709551432#64) hW hlim h16 (by omega) hG0 hT40 hT40V hBT0
      (hG0.1.2.2.2.2.2 3 (by omega)) (hG0.2.2 3 (by omega)) ⟨by omega, by omega⟩ (by omega) hret1_14 rfl rfl
      hret1_17 hret1_19 hret1_15 rfl rfl rfl
    have S4 := mstepF (c := 4) (S := top + 18446744073709550968#64) hW hlim h16 (by omega) S3.1 S3.2.1 S3.2.2.1
      S3.2.2.2 S3.2.1 S3.2.2.1 ⟨by omega, by omega⟩ (by omega) hret2_14 rfl rfl hret2_17 hret2_19 hret2_15 rfl rfl
      rfl
    have S5 := mstepF (c := 5) (S := top + 18446744073709550696#64) hW hlim h16 (by omega) S4.1 S4.2.1 S4.2.2.1
      S4.2.2.2 S4.1.1.2.2.2.2.1 S4.1.2.1 ⟨by omega, by omega⟩ (by omega) hret3_14 rfl rfl hret3_17 hret3_19
      hret3_15 rfl rfl rfl
    obtain ⟨hPo, hFr, hSt⟩ := fin_okF hW hlim hpre h2 S5.1.1 S5.2.2.2
    rw [r8]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, hPo _⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact hsv.2.1
    · rw [Tactic.rf_get_x9]; exact hsv.2.2.1
    · rw [Tactic.rf_get_x18]; exact hsv.2.2.2.1
    · rw [Tactic.rf_get_x19]; exact hsv.2.2.2.2.1
    · rw [Tactic.rf_get_x20]; exact k20
    · rw [Tactic.rf_get_x21]; exact k21
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
  · simp only [MachineState.code_setMem]
    rw [hret3_19]; simp only [MachineState.code_setMem]
    rw [hret2_19]; simp only [MachineState.code_setMem]
    rw [hret1_19]; exact hG0.1.1.2.1

end Rv64mc.Proof.Layout.TablesT
