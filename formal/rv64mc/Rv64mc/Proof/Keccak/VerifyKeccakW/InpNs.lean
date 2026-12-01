/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpNs

  `verify_keccak` from the inputs' `open` to the slices (label 488 to 512) with values, `VerifyKeccakT.i488` and
  `VerifyKeccakT.e537` re-run: `open`'s `Err` into the result where the run fails (label 537, `e537W`), the committed
  outputs' capacity saved at `sp + 0x38`, the row copied to `sp + 0x160` (`mcK`), `open`'s value in `s0` and at
  `sp + 0x28`, `next_scalars(64)` (`nssK`): the state `I512W`.

  ## Main definitions

  * `I512W`

  ## Main results

  * `e537W`, `i488W`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpOp

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **After the slices' `next_scalars`** (label 512): `I512`, the claim, the committed outputs (`OutsAt2`), `low`
    (`s10`, `s5`), the slot's challenges (`s2`, `s8`), the row at `sp + 0x160`, `open`'s value in `s0` and at
    `sp + 0x28`, the whole run that of `afterOp` from `tk`, and `next_scalars`' result as its run from `tk` says. -/
def I512W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  I512 env ret top regs m R M ∧ ∃ (claim : KeccakClaim) (outputs : Option (List E × E)) (low slot row : List E)
    (v : E) (tk : Model.TState),
    (Model.verifyKeccakRust (shOf regs) inst output).run t =
      (afterOp (shOf regs) claim outputs low slot row v).run tk ∧
    ClaimAt env M (top + 18446744073709549312#64) claim ∧ OutsAt2 env top outputs R M ∧
    SlW env M (R .x26) (R .x21) low ∧ SlW env M (R .x18) (R .x24) slot ∧
    EListAt M (top + 18446744073709549424#64) (row.map Model.limbs) ∧ row.length = 64 ∧
    R .x8 = (Model.limbs v).1 ∧ M.getMem (top + 18446744073709549112#64) = (Model.limbs v).2 ∧
    NsRes env top regs M ((Model.TM.nextScalars 64).run tk) ∧ low ≠ []

set_option rv_sym.heap true in
/-- **The inputs' `open`'s `Err` with values** (label 537): its three words into the result, where the run fails. -/
theorem e537W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E537 env ret top regs m R M ∧ (Model.verifyKeccakRust (shOf regs) inst output).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1074, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h9, hA, hB⟩, hnone⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up (And.intro hA hB)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x9 = 18446744073709551615#64 := ⟨h2, h9⟩
  clear hB hA h2 h9
  rv_introT hR
  rv_symT hp stop [130] with [hlim, h16]
  all_goals first
    | (rw [hX.down.1]; first
          | exact (res_dw0 hC hW).1 | exact (res_dw0 hC hW).2
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
    | exact hfin _ _ (finErr3 hX.down.1 hX.down.2 hC hlim rfl hnone _ _)

set_option rv_sym.heap true in
/-- **The row's copy and the slices' `next_scalars` with values** (label 488 to 512), or `open`'s `Err`. -/
theorem i488W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needY needS : Nat} (hnY : 2544 + needY ≤ need) (hnS : 2544 + needS ≤ need)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, I512W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1024, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J488W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 976, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2', h27, hK, hS, hV, hB⟩, claim, outs, low, v, tk, hrun, hCA, hOut, hlow, hres, hlne⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT := hT_of hP h2
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 := ⟨h2', h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hA : M.getMem (top + 18446744073709549136#64) = regs .x10 := hK.1.1.1
  have he537 := e537W env p i L hp hlim h16 hW hC hfin
  rcases hr : (Model.openRust (shOf regs) claim 0 (shOf regs).segments v).run tk with
    _ | ⟨⟨slot, row, v'⟩, t2⟩ <;>
    rw [hr] at hres <;> unfold OpRes at hres
  · have hnone : (Model.verifyKeccakRust (shOf regs) inst output).run t = none :=
      hrun.trans (afterSc_none hr)
    have hmc' := mcK (ret := ret) hmc hC hlim hW.top_le h16 hT tk []
    have hns' := nssK (ret := ret) hns hnsP hC.tO hlim hW.top_le h16 hT tk
    have hX := PLift.up hB
    clear hB h2' h27 hK hS hV hCA hOut hlow hrun
    rv_introT hR
    rv_symT hp stop [1024, 1074] with [hL, hlim, h16] using [hmc', hns']
    · exact he537 _ _ ⟨⟨rfl, rfl, hA, hX.down⟩, hnone⟩
    all_goals exact absurd hres hc
  · obtain ⟨hslot, hrow, hv', hT2⟩ := hres
    have hl64 : row.length = 64 := open_row_len hr
    have hrun' : (Model.verifyKeccakRust (shOf regs) inst output).run t =
        (afterOp (shOf regs) claim outs low slot row v').run t2 :=
      hrun.trans (afterSc_some hr)
    have hmc' := mcK (ret := ret) hmc hC hlim hW.top_le h16 hT t2 row
    have hns' := nssK (ret := ret) hns hnsP hC.tO hlim hW.top_le h16 hT t2
    have hsl := slW_of_muW hslot
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsl
    have hvw := eAt_words hv'
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvw
    have hne := muW_ne hslot
    obtain ⟨hh0, hk0⟩ := storeK (c := 18446744073709549128#64) (v := R .x8) hlim (by decide) hnM
    have e38 : (top + 18446744073709549128#64).toNat = top.toNat - 2544 + 56 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e578 : (top + 18446744073709550472#64).toNat = top.toNat - 2544 + 1400 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrow0 : EListAt (M.setMem (top + 18446744073709549128#64) (R .x8)) (top + 18446744073709550472#64)
        (row.map Model.limbs) := elistK hrow fun b h1 _ => rd_set (by omega)
    have hT0 := trK hB hC hT hT2 hh0 fun b h1 _ => hk0 b h1
    have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro hV (And.intro hCA (And.intro hOut
      (And.intro hlow (And.intro hrow0 (And.intro hT0 (And.intro hsl (And.intro hvw (And.intro hrun' hh0))))))))))))
    clear hB h2' h27 hK hS hV hCA hOut hlow hrun hrow hT2 hsl hvw hrun' hh0 hrow0 hT0 hslot hv'
    rv_introT hR
    rv_symT hp stop [1024, 1074] with [hL, hlim, h16] using [hmc', hns']
    · exact absurd hc hne
    · unfold McK McPre
      exact ⟨⟨rfl, rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hX.down.1⟩, hX.down.2.2.2.2.2.2.2.1,
        hl64, hX.down.2.2.2.2.2.2.2.2.1⟩
    · unfold McKQ at hret1_16
      obtain ⟨hmp, -, -, hT1⟩ := hret1_16
      unfold McPost at hmp
      obtain ⟨hhs, hks⟩ := storeK (c := 18446744073709549112#64) (v := M.getMem (top + 18446744073709551504#64))
        hlim (by decide) hmp.1.1.1.2.1
      unfold NssK TrPre
      exact ⟨⟨rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hmp.1⟩,
        trK hmp.1 hC hT hT1 hhs fun b h1 _ => hks b h1, rfl⟩
    · unfold McKQ at hret1_16
      unfold NssKQ at hret2_16
      obtain ⟨hmp2, hh1, hrow1, -⟩ := hret1_16
      obtain ⟨hnp3, hh3, hns⟩ := hret2_16
      unfold McPost at hmp2
      unfold NssPost at hnp3
      obtain ⟨b2, k2⟩ := hmp2
      obtain ⟨b3, k3, hv3⟩ := hnp3
      obtain ⟨b, ⟨⟨hF, hC2, h23, h22⟩, h8⟩, hS, hV, hCA, hOut, hlow, -, -, hsl, hvw, hrun', hh0⟩ := hX.down
      have n1 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709549128#64) (R .x8))).toNat := by
        rw [next_slot hlim (by decide)]
      have n2 := hret1_14.1
      have n3 : (env.next m1).toNat ≤ (env.next (m1.setMem (top + 18446744073709549112#64)
          (M.getMem (top + 18446744073709551504#64)))).toNat := by rw [next_slot hlim (by decide)]
      have n4 := hret2_14.1
      have hn : (env.next M).toNat ≤ (env.next m2).toNat := by omega
      have rd : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709549424 →
          c.toNat ≠ 18446744073709549112 → c.toNat ≠ 18446744073709549128 →
          m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 h4 => by
        rw [fk_rd k3 hlim (by decide) h1 (by simp only [BitVec.toNat_ofNat]; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
            rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := c.isLt; omega)),
          fk_rd k2 hlim (by decide) h1 (by simp only [BitVec.toNat_ofNat]; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
            rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := c.isLt; omega))]
      have hc4 := claim_fk (claim_fk (claim_fk (claim_fk hC2 (fk_set (d := 18446744073709549128#64) (v := R .x8)
        hlim (by decide)) n1 hlim (by decide) (by decide) (by decide) (by decide)) k2 n2 hlim (by decide)
        (by decide) (by decide) (by decide)) (fk_set (d := 18446744073709549112#64)
        (v := M.getMem (top + 18446744073709551504#64)) hlim (by decide)) n3 hlim (by decide) (by decide)
        (by decide) (by decide)) k3 n4 hlim (by decide) (by decide) (by decide) (by decide)
      have h38 : m2.getMem (top + 18446744073709549128#64) = R .x8 := by
        rw [fk_rd k3 hlim (by decide) (by decide) (by decide), Transcript.getMem_setMem_off (by decide),
          fk_rd k2 hlim (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]
      have h28 : m2.getMem (top + 18446744073709549112#64) = (Model.limbs v').2 := by
        rw [fk_rd k3 hlim (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]; exact hvw.2
      have hhs := (storeK (c := 18446744073709549112#64) (v := M.getMem (top + 18446744073709551504#64)) hlim
        (by decide) b2.1.1.2.1).1
      have hhA : HeapKept env M m2 := hkT (hkT (hkT hh0 hh1) hhs) hh3
      have e28 : (top + 18446744073709549112#64).toNat = top.toNat - 2544 + 40 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e38 : (top + 18446744073709549128#64).toNat = top.toNat - 2544 + 56 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have rdw : ∀ b : Word, top.toNat ≤ b.toNat + 2480 → b.toNat + 2200 ≤ top.toNat →
          m2.getMem b = M.getMem b := fun b h1 h2 => by
        rw [fkW (d := 1168) k3 (by decide) (by omega) (by omega), rd_set (by omega),
          fkW (d := 2192) k2 (by decide) (by omega) (by omega), rd_set (by omega)]
      have eC : (top + 18446744073709549312#64).toNat = top.toNat - 2544 + 240 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e160 : (top + 18446744073709549424#64).toNat = top.toNat - 2544 + 352 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨c, hb, hl, hc'⟩ := hS
      have hvs := vecOk_of (hV hc)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvs
      refine hk _ _ ⟨⟨rfl, rfl, by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hF.1,
        by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hF.2.2.2, hc4,
        by rw [rd 18446744073709549320#64 (by decide) (by decide) (by decide) (by decide)]; exact h23,
        by rw [rd 18446744073709549328#64 (by decide) (by decide) (by decide) (by decide)]; exact h22, ?_,
        ⟨c, ⟨hb.mono hn, hl, hc'⟩⟩, ⟨_, hvs.mono hn⟩, rfl, rfl, rfl, rfl, hv3, b3⟩,
        claim, outs, low, slot, row, v', t2, hrun',
        claimAtK hCA (by omega) hhA fun b h1 h2 => rdw b (by omega) (by omega),
        outs2_of hOut hlim hhA rdw h38 rfl, hlow.keep hhA, hsl.keep hhA,
        elistK hrow1 fun b h1 h2 => ?_, hl64, hvw.1, h28, hns, hlne⟩
      · rw [h38, rd _ (by decide) (by decide) (by decide) (by decide), rd _ (by decide) (by decide) (by decide)
          (by decide)]
        exact h8.imp id fun h => h.mono hn
      · simp only [List.length_map, hl64] at h2
        rw [fkW (d := 1168) k3 (by decide) (by omega) (by omega), rd_set (by omega)]

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.e537W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.e537W

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.i488W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.i488W
