/-
  Rv64mc.Proof.Layout.BuildLayoutT.Total

  `build_layout` (function 45) is total, given its outer loop (`OuterT`: from `OI 0` at label 212 to `MS` at label
  315, with the inner loop over each table's count columns). The entry run to the rows loop (pc 84) or an error's
  return (pc 174), then the parts in order: `rows_loop`, `hd_ok`, `al_ok`, `rs_ok`, `hl_loop`, `tb_ok`, the outer
  loop, `mid_ok`, `sh_okR`, `pl_loop`, and the tails `err_ok` and `cp_ok`/`fin_ok`.

  ## Main definitions

  * `OuterT`

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.TailOk
import Rv64mc.Proof.Layout.BuildLayoutT.Tables

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **The outer loop's contract** (labels 212 to 315, pc 424 to 630), for `build_layout` at `p[i]` with `need` bytes
    of stack: from `OI 0`, given what follows the loop from `MS`. -/
def OuterT (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (need : Nat) : Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → Windows env top m → top.toNat % 16 = 0 →
    (∀ R M, MS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, OI env top ret regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **`build_layout` is total**, given its outer loop. -/
theorem total {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env (tables L))
    {need needA needH needR needT needK needC needS needN needD needB needE needM : Nat}
    (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need) (hnR : 544 + needR ≤ need) (hnT : 544 + needT ≤ need)
    (hnK : 544 + needK ≤ need) (hnC : 544 + needC ≤ need) (hnS : 544 + needS ≤ need) (hnN : 544 + needN ≤ need)
    (hnD : 544 + needD ≤ need) (hnB : 544 + needB ≤ need) (hnE : 544 + needE ≤ need) (hnM : 544 + needM ≤ need)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.vecUsize_Reserve.idx needR)
    (htab : TablesBaseT.SpecT env p L.tables.idx needT)
    (hks : KeccakShapeT.specT env p L.keccakShape.idx needK)
    (hck : ColumnKappasT.SpecT env p L.columnKappas.idx needC) (hsk : StackT.SpecT env p L.stack.idx needS)
    (hnx : PlacementNextT.SpecT env p L.next.idx needN)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needD)
    (hdb : Runtime.DropSliceT.DropSliceSpecT env 48 p L.dropGlueVecBusBlock.idx needB)
    (hdt : Runtime.DropTablesT.SpecT env p L.dropGlueVecTable.idx needE)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    (houter : OuterT env p i need) : SpecT env p i need := by
  rv_autoT hp stop [84, 174] with [hL]
  all_goals
    have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11⟩
    have hM0 := ent_ok (ret := ret) (regs := regs) hpre_13 hlim hpre_4 hpre_5
  -- the outer loop's continuation, and everything before it
  all_goals
    have h864 := err_ok hp hL hnB hnE hdb hdt hk hpre hpre_2 hpre_3 hpre_13 hpre_12
    have h914 := cp_ok hp hL (Q := Q) (rest := rest) hlim hpre_13 hpre_12
      (fin_ok hp hL hnM hmc hk hpre hpre_2 hpre_3 hpre_13 hpre_12)
    have h822 := pl_loop hp hL hnN hnD hnx hdr hstop hpre_3 hpre_13 hpre_12 h914 h864
    have h676 := sh_okR hp hL hnN hnA hnH hnx halloc hhe hstop hpre_3 hpre_13 hpre_12 h822 h914 h864
    have h630 := mid_ok hp hL hnK hnC hnS hks hck hsk hstop hpre_3 hpre_13 hpre_12 h676
    have h424 := houter Q ret top rest regs m hstop hpre_3 hpre_13 hpre_12 h630
    have h358 := tb_ok hp hL hnT htab hstop hpre_3 hpre_13 hpre_12 h424 h630
    have h288 := hl_loop hp hL hpre_13 hlim hpre_12 hpre h358
    have h218 := rs_ok hp hL hnR hres hstop hpre_3 hpre_13 hpre_12 (h288 0) h358
    have h142 := al_ok hp hL hnA hnH halloc hhe hstop hpre_3 hpre_13 hpre_12 h218
    have h96 := hd_ok hp hL hk hpre_13 hlim hpre_12 hpre_2 hpre h142
    have h84 := rows_loop hp hL hk hpre_13 hlim hpre_12 hpre_2 hpre h96
  all_goals
    obtain ⟨hca, hcw, -⟩ : _ ∧ inWindow (L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo) 8 = true ∧ _ :=
      Hash.KeccakFT.table_range (ws := Gen.Verifier.Layout.BuildLayout.d_c8_14ca7de5_words) hpre_13 hpre_4
        (hdata _ (List.mem_cons_self ..)) (by decide) (by decide)
    obtain ⟨-, hbw, -⟩ : _ ∧ inWindow (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo) 64 = true ∧ _ :=
      Hash.KeccakFT.table_range (ws := Gen.Verifier.Layout.BuildLayout.d_c64_b1d69b10_words) hpre_13 hpre_4
        (hdata _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by decide) (by decide)
    have h8r : (regs .x14 <<< 3) = BitVec.ofNat 64 (8 * (regs .x14).toNat) := by
      apply BitVec.eq_of_toNat_eq
      have : 8 * (regs .x14).toNat < 2 ^ 64 := by
        rcases hpre_11 with h | ⟨h, -⟩
        · omega
        · unfold Runtime.MemsetT.InWin at h; have := env.layout; omega
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  all_goals first
    | exact hcw
    | exact hca
    | exact byte_in hbw _
    | exact ret_ok hp hL hk hpre_13 hlim hpre_12 _ _ (by rw [Tactic.rf_get_x2]) (err_mem hpre_2 hlim hpre hM0).1
        (err_mem hpre_2 hlim hpre hM0).2
    | (refine h84 (regs .x14).toNat _ _ ?_
       refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl⟩, hM0, Nat.le_refl _, ?_, ?_, rfl⟩
       · rw [Tactic.rf_get_x2]
       · rw [Tactic.rf_get_x16]; exact h8r
       · rw [Tactic.rf_get_x5, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm)

end Rv64mc.Proof.Layout.BuildLayoutT

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutT.total
