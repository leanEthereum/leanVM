/-
  Rv64mc.Proof.Layout.BuildLayoutB.Total

  `build_layout` (function 45) with no abort: `BuildLayoutT.total`'s entry run to the rows loop (pc 84) or an error's
  return (pc 174), then the no-abort parts in order: `rows_loopB`, `hd_okB`, `al_okB`, `rs_okB`, `hl_loopB`, `tb_okB`,
  the outer loop `outer_okB`, `mid_okB`, `place_okB`, and the tails `err_ok` and `cp_ok`/`fin_ok`. The heap at entry
  holds `blBudget`, which is `blBud 6` under `RowsB`; each part's room is a fold of it. The bytecode and the rows are
  `Placed` (below `NEXT` or on the stack), so the precondition holds at the heap end `NEXT + blBudget` and the
  contract bounds `build_layout`'s heap use (`within`).

  ## Main definitions

  * `ArgsPlaced`, `PreB`, `SpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.BuildLayoutB.Heights
import Rv64mc.Proof.Layout.BuildLayoutB.Tables
import Rv64mc.Proof.Layout.BuildLayoutB.OuterE
import Rv64mc.Proof.Layout.BuildLayoutB.Mid
import Rv64mc.Proof.Layout.BuildLayoutB.Place
import Rv64mc.Proof.Layout.BuildLayoutT.TailOk
import Rv64mc.Proof.Layout.BuildLayoutT.TailErr

namespace Rv64mc.Proof.Layout.BuildLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.BuildLayoutT Rv64mc.Proof.Layout.BuildLayoutInvB Rv64mc.Proof.Layout.BuildLayoutBudB
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.GrowAmortizedB (GrowPreB gaBudget)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

/-- The bytecode (at `a1`) and the rows (at `a3`) `Placed`: below `NEXT` or on the stack. -/
def ArgsPlaced (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Placed env m (regs .x11) 32 ∧ Placed env m (regs .x13) (8 * (regs .x14).toNat)

/-- The precondition with no abort: `PreT`, at least six rows (`RowsB`), the bytecode and the rows `Placed`, the
    heap holding `blBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ RowsB regs ∧ ArgsPlaced env regs m ∧ Fits env blBudget regs m

/-- **`build_layout` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) OutT

variable {env : Env}

/-- The prologue's stores keep `NEXT`. -/
theorem ent_nextB {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) : env.next (ent m top ret regs) = env.next m := by
  unfold ent
  simp (disch := decide) only [next_slot hlim]

/-- A part's return, its `NEXT` bound dropped. -/
theorem post_dropB {X : (Reg → Word) → MachineState → Nat} {ret top : Word} {regs r' : Reg → Word}
    {m m' : MachineState}
    (h : HoldsT.post env (fun regs m r' m' => PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + X regs m) OutT ret top regs m r' m') :
    HoldsT.post env (PostT env) OutT ret top regs m r' m' :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1⟩, h.2⟩

/-- The room after the outer loop: `blBud 6` unfolded around the heights' and `tables`' charges. -/
theorem room_midB {N0 H : Nat} (hroom : N0 + blBud 6 ≤ H) :
    N0 + (hB 6 + TablesBudB.tB) + outerB 6 + ckB + stB + plB ≤ H := by
  unfold blBud at hroom
  generalize hB 6 = a at *
  generalize TablesBudB.tB = b at *
  generalize outerB 6 = c at *
  generalize ckB = d at *
  generalize stB = e at *
  generalize plB = f at *
  omega

set_option rv_sym.heap true in
/-- **`build_layout` with no abort.** -/
theorem total {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env (tables L))
    {need needA needH needR needT needK needC needS needN needD needB needE needM needET needCC needRB needCo
      needL needDF needP : Nat}
    (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need) (hnR : 544 + needR ≤ need) (hnT : 544 + needT ≤ need)
    (hnK : 544 + needK ≤ need) (hnC : 544 + needC ≤ need) (hnS : 544 + needS ≤ need) (hnN : 544 + needN ≤ need)
    (hnD : 544 + needD ≤ need) (hnB : 544 + needB ≤ need) (hnE : 544 + needE ≤ need) (hnM : 544 + needM ≤ need)
    (hnET : 544 + needET ≤ need) (hnCC : 544 + needCC ≤ need) (hnRB : 544 + needRB ≤ need)
    (hnCo : 544 + needCo ≤ need) (hnL : 544 + needL ≤ need) (hnDF : 544 + needDF ≤ need)
    (hnP : 544 + needP ≤ need)
    (halloc : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveB.ReserveSpecBW env 8 8 p L.vecUsize_Reserve.idx needR)
    (htab : HoldsT env p L.tables.idx needT (TablesB.PreB env)
      (fun regs m r' m' => (TablesBaseT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + TablesBudB.tB) ∧ TablesFl env regs m r' m') SretVecOut)
    (hks : ∀ hs, HoldsT env p L.keccakShape.idx needK (KeccakShapeB.PreB env hs)
      (fun r m r' m' => Spec.Layout.KeccakShape.Post hs r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hck : HoldsT env p L.columnKappas.idx needC
      (fun r m => ColumnKappasB.PreB env r m ∧ ColumnKappasW.PreF env [0, 1, 2, 3, 4, 5] r m)
      (fun r m r' m' => ColumnKappasW.PostF env [0, 1, 2, 3, 4, 5] r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ColumnKappasB.ckBudget r m) SretVecOut)
    (hsk : HoldsT env p L.stack.idx needS (StackB.PreB env)
      (fun r m r' m' => StackT.PostT env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + StackB.stBudget r m)
      (Spec.Whir.SretOut 32))
    (hnx : HoldsT env p L.next.idx needN (PlacementNextB.PreB env)
      (fun r m r' m' => PlacementNextB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      PlacementNextT.OutT)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needD (GrowPreB env)
      (fun r m r' m' => Runtime.DoReserveB.DoReservePostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget r m) GrowOut)
    (hext : HoldsT env p L.extendTrustedMapIterVecFH61757d77.idx needET (ExtendTrustedB.PreB env)
      (fun regs m r' m' => ExtendTrustedBParts.PostKB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ExtendTrustedBParts.etBudget regs m) ExtendTrustedT.OutT)
    (hcc : HoldsT env p L.countColumns.idx needCC TableB.OpPre
      (fun r m r' m' => (Spec.Layout.Table.CountColumnsPost env r m r' m' ∧ CountColumnsWinT.SliceIn r m r' m') ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hrb : Runtime.ReserveB.ReserveSpecBW env 8 48 p L.vecBusBlock_Reserve.idx needRB)
    (hcol : HoldsT env p L.col.idx needCo (ColB.ColPreB env)
      (fun regs m r' m' => (Spec.Layout.Constant.Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs
        m r' m' ∧ TermAlT.FormAl m' (regs .x10)) ∧ (env.next m').toNat ≤ (env.next m).toNat + ColB.colBudget regs m)
      Spec.Layout.Term.Out)
    (hcl : ExtendTrustedB.CloneFormsW env p L.clone.idx needL)
    (hdf : DropNB env p L.dropGlueVecForm.idx needDF)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    (hdb : Runtime.DropSliceT.DropSliceSpecT env 48 p L.dropGlueVecBusBlock.idx needB)
    (hdt : Runtime.DropTablesT.SpecT env p L.dropGlueVecTable.idx needE)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM) : SpecB env p i need := by
  have houter := outer_okB hp hL hnET hnCC hnRB hnA hnCo hnL hnDF hnP hext hcc hrb halloc hcol hcl hdf hpanic
  rv_autoT hp stop [84, 174] with [hL]
  all_goals
    have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11⟩
    have hM0 := ent_ok (ret := ret) (regs := regs) hpre_17 hlim hpre_4 hpre_5
    have hroom : (env.next m).toNat + blBud 6 ≤ env.heapEnd.toNat := by
      rw [← blBudget_of_rows hpre_12 m]; exact hpre_15
    have hkB := fun r' m' h => hk r' m' (post_dropB (X := fun _ _ => 0) h)
  all_goals
    have h864 := err_ok hp hL hnB hnE hdb hdt hk hpre hpre_2 hpre_3 hpre_17 hpre_16
    have h914 := cp_ok hp hL (Q := Q) (rest := rest) hlim hpre_17 hpre_16
      (fin_ok hp hL hnM hmc hk hpre hpre_2 hpre_3 hpre_17 hpre_16)
    have h676 := place_okB hp hL hnN hnA hnH hnD hnx halloc hhe hdr hpre_3 hpre_17 hpre_16
      (room_midB hroom) h914 h864
    have h630 := mid_okB hp hL hnK hnC hnS hks hck hsk hpre_3 hpre_17 hpre_16 (room_midB hroom) hpre_12 h676
    have h424 := houter Q ret top rest regs m _ hpre_3 hpre_17 hpre_16 hpre (room_outer hroom) h630
    have h358 := tb_okB hp hL hnT htab hpre_3 hpre_17 hpre_16 hroom h424 h630
    have h288 := hl_loopB hp hL hpre_17 hlim hpre_16 hpre h358
    have h218 := rs_okB hp hL hnR hres hpre_3 hpre_17 hpre_16 hroom (h288 0) h358
    have h142 := al_okB hp hL hnA hnH halloc hhe hpre_3 hpre_17 hpre_16 hroom h218
    have h96 := hd_okB hp hL hkB hpre_17 hlim hpre_16 hpre_2 hpre h142
    have h84 := rows_loopB hp hL hkB hpre_17 hlim hpre_16 hpre_2 hpre h96
  all_goals
    obtain ⟨hca, hcw, -⟩ : _ ∧ inWindow (L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo) 8 = true ∧ _ :=
      Hash.KeccakFT.table_range (ws := Gen.Verifier.Layout.BuildLayout.d_c8_14ca7de5_words) hpre_17 hpre_4
        (hdata _ (List.mem_cons_self ..)) (by decide) (by decide)
    obtain ⟨-, hbw, -⟩ : _ ∧ inWindow (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo) 64 = true ∧ _ :=
      Hash.KeccakFT.table_range (ws := Gen.Verifier.Layout.BuildLayout.d_c64_b1d69b10_words) hpre_17 hpre_4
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
    | exact ret_ok hp hL hk hpre_17 hlim hpre_16 _ _ (by rw [Tactic.rf_get_x2]) (err_mem hpre_2 hlim hpre hM0).1
        (err_mem hpre_2 hlim hpre hM0).2
    | (refine h84 (regs .x14).toNat _ _ ?_ ?_
       · refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl⟩, hM0, Nat.le_refl _, ?_, ?_, rfl⟩
         · rw [Tactic.rf_get_x2]
         · rw [Tactic.rf_get_x16]; exact h8r
         · rw [Tactic.rf_get_x5, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
       · exact Nat.le_of_eq (congrArg BitVec.toNat (ent_nextB hlim)))

/-- **`PreB` at the heap end `NEXT + blBudget`**: the bytecode and the rows `Placed`, the rest reads no heap. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + blBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, hn, ⟨⟨hso, h10, w11, a11, hrw⟩, hR, ⟨c11, c13⟩, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + blBudget regs m ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := hle ▸ hf'
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hso, h10, Runtime.WinB.InWin.lower w11 c11 hn hge, a11,
    hrw.imp id fun ⟨w, a⟩ => ⟨Runtime.WinB.InWin.lower w c13 hn hge, a⟩⟩, hR, ⟨c11, c13⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`build_layout`'s heap use**: `NEXT` at most `blBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env) (fun regs m r' m' => PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + blBudget regs m) OutT :=
  HoldsT.within (Pre := PreB) (B := blBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.BuildLayoutB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.total

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.preB_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.preB_lower

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.within
