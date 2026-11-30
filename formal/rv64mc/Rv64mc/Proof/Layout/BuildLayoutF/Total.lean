/-
  Rv64mc.Proof.Layout.BuildLayoutF.Total

  **`build_layout` (function 45) returns `Model.buildLayoutRust`'s result** (`totalF`), given its outer loop
  (`OuterF`) and its tail from the loop's exit (`TailF`), each for every bytecode and rows: the entry run to the rows
  loop (pc 84) or an error's return (pc 174, the guard false), then the parts in order, `rowsLoopF`, `hdOkF`,
  `alOkF`, `rsOkF`, `hlLoopF`, `tbOkF`, the outer loop, the tail, and its two ends `errOkF` and `cpOkF`/`finOkF`
  (`BuildLayoutT.total`'s cuts).

  The contract proved (`SpecFA`) is `SpecF`'s with two more facts in the precondition (`PreFA`), each needed by the
  success's postcondition and not given by `SpecF`: `sret` apart from the bytecode's header (the specification's
  `Pre` states `Spec.Layout.Apart`, an interval's form, where `Spec.Transcript.Apart` was meant: as written it
  allows an `sret` overlapping the header, which the result's stores then overwrite), and one row at least (with
  none, the heights' vector is empty and `XF` does not keep its pointer below `NEXT`, which `LiveVecAt` asks).

  ## Main definitions

  * `PreFA`, `SpecFA`

  ## Main results

  * `two_pow_ne`, `totalF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailOkFin
import Rv64mc.Proof.Layout.BuildLayoutF.Tables

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **The precondition proved**: `PreF`, `sret` apart from the bytecode's header, a row announced. -/
def PreFA (env : Env) (bc : BytecodeRust) (rows : List (BitVec 64)) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  PreF env bc rows regs m ∧
    ((regs .x10).toNat + 192 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 64 ≤ (regs .x10).toNat) ∧ rows ≠ []

/-- **The functional total contract proved.** -/
def SpecFA (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc rows, HoldsT env p i need (PreFA env bc rows) (PostF env bc rows) BuildLayoutT.OutT AbortStop

theorem two_pow_ne {h : Nat} (hh : h < 64) : BitVec.ofNat 64 (2 ^ h) ≠ 0#64 := fun he => by
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hh)] at this
  exact absurd this (Nat.pos_of_ne_zero (by positivity)).ne'

set_option hygiene false in
/-- An entry's error: the guard false, `Err` at `sret`, the return. -/
local macro "errRet" : tactic => `(tactic| (
  obtain ⟨hM', hP⟩ := errPostF h2' hlim hpre hM0 hng
  exact retOkG hp hL hk hpre_26 hlim hpre_25 _ _ (by rw [Tactic.rf_get_x2]) hM' hP))

set_option rv_sym.heap true in
/-- **`build_layout` returns the Model's layout**, given its outer loop and its tail. -/
theorem totalF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env (BuildLayoutT.tables L))
    {need needA needH needR needT needB needE needM : Nat}
    (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need) (hnR : 544 + needR ≤ need) (hnT : 544 + needT ≤ need)
    (hnB : 544 + needB ≤ need) (hnE : 544 + needE ≤ need) (hnM : 544 + needM ≤ need)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.vecUsize_Reserve.idx needR)
    (htab : TablesT.SpecF env p L.tables.idx needT)
    (hdb : Runtime.DropSliceT.DropSliceSpecT env 48 p L.dropGlueVecBusBlock.idx needB)
    (hdt : Runtime.DropTablesT.SpecT env p L.dropGlueVecTable.idx needE)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    (houter : ∀ bc rows, OuterF env p i need bc rows) (htail : ∀ bc rows, rows ≠ [] → TailF env p i need bc rows) :
    SpecFA env p i need := by
  intro bc rows
  rv_autoT hp stop [84, 174] with [hL]
  all_goals
    have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11⟩
    have hpf : PreF env bc rows regs m :=
      ⟨hpre, ⟨⟨hpre_12, hpre_13⟩, ⟨hpre_14, hpre_15⟩, hpre_16, hpre_17, ⟨hpre_18, hpre_19⟩, hpre_20⟩,
        ⟨hpre_21, hpre_22⟩⟩
    have hM0 := ent_ok (ret := ret) (regs := regs) hpre_26 hlim hpre_4 hpre_5
    have h2' := hpre_2
    have hrn : rows.length < 2 ^ 64 := by have := hpre_19.1; omega
    have hlen' : m.getMem (regs .x11 + 24#64) = BitVec.ofNat 64 bc.len := hpre_16.len
  -- the parts, from the tails back to the heights
  all_goals
    have hctx : Ctx env p need bc rows Q top regs m := ⟨hstop, hpre_3, hpre_26, hpre_25, hpre_2, hpf⟩
    have h864 := errOkF hp hL hnB hnE hdb hdt hk hpre hpre_2 hpre_3 hpre_26 hpre_25
    have h914 := cpOkF hp hL (Q := Q) (rest := rest) hlim hpre_26 hpre_25
      (finOkF hp hL hnM hmc hk hpre hpre_2 hpre_3 hpre_26 hpre_25 hpre_24 hpre_16 (by rw [← hpre_2]; exact hpre_14)
        hpre_15 hpre_23)
    have h630 := htail bc rows hpre_24 Q ret top rest regs m hctx h864 h914
    have h424 := houter bc rows Q ret top rest regs m hctx h630
    have h358 := fun hg => tbOkF hp hL hnT htab hg hpre_18 hrn hstop hpre_3 hpre_26 hpre_25 h424 h630
    have h288 := fun hg => hlLoopF hp hL hpre_26 hlim hpre_25 hpre_2 hpre hpre_18 hpre_19 hpre_20 (h358 hg)
    have h218 := fun hg => rsOkF hp hL hnR hres hpre_18 hrn hstop hpre_3 hpre_26 hpre_25 (h288 hg 0) (h358 hg)
    have h142 := fun hg => alOkF hp hL hnA hnH halloc hhe hstop hpre_3 hpre_26 hpre_25 (h218 hg)
  all_goals
    obtain ⟨hca, hcw, -⟩ : _ ∧ inWindow (L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo) 8 = true ∧ _ :=
      Hash.KeccakFT.table_range (ws := Gen.Verifier.Layout.BuildLayout.d_c8_14ca7de5_words) hpre_26 hpre_4
        (hdata _ (List.mem_cons_self ..)) (by decide) (by decide)
    obtain ⟨hba, hbw, hbn⟩ : _ ∧ inWindow (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo) 64 = true ∧ _ :=
      Hash.KeccakFT.table_range (ws := Gen.Verifier.Layout.BuildLayout.d_c64_b1d69b10_words) hpre_26 hpre_4
        (hdata _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by decide) (by decide)
    have h8r : (regs .x14 <<< 3) = BitVec.ofNat 64 (8 * (regs .x14).toNat) := by
      apply BitVec.eq_of_toNat_eq
      have : 8 * (regs .x14).toNat < 2 ^ 64 := by
        rcases hpre_11 with h | ⟨h, -⟩
        · omega
        · unfold Runtime.MemsetT.InWin at h; have := env.layout; omega
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  all_goals try first
    | exact hcw
    | exact hca
    | exact byte_in hbw _
  · have hn := pow_none (BitVec.not_lt.2 hc)
    rw [hlen'] at hn
    have hng : ¬ Guard bc.len (regs .x12) rows := fun ⟨_, hl, _⟩ => by rw [hn] at hl; cases hl
    errRet
  · have hng : ¬ Guard bc.len (regs .x12) rows := fun ⟨_, _, h1, h2, _⟩ =>
      BitVec.not_le.2 hc ((lm_iff _).2 ⟨h1, h2⟩)
    errRet
  · exfalso
    obtain ⟨h, hh, hX, -⟩ := pow_some hc_1
    exact two_pow_ne hh (hX.symm.trans hc_2)
  · have hng : ¬ Guard bc.len (regs .x12) rows := fun ⟨_, _, h1, h2, _⟩ =>
      BitVec.not_le.2 hc ((lm_iff _).2 ⟨h1, h2⟩)
    errRet
  · obtain ⟨h, hh, hX, hll⟩ := pow_some hc_1
    rw [hlen'] at hll
    have hS := hM0.2.2.1
    unfold ent at hS
    have hw8 := hdata.words (List.mem_cons_self ..)
    have hw64 := hdata.words (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h96 := hdOkF hp hL hk hpre_26 hlim hpre_25 hpre_2 hpre hll hh ((lm_iff _).1 hc) h142
    refine rowsLoopF hp hL hk hpre_26 hlim hpre_25 hpre_2 hpre hpre_18 hpre_19 hpre_20 h96 (regs .x14).toNat _ _
      ⟨⟨?_, ⟨rfl, rfl, rfl, hpre_18.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hM0,
        Nat.le_refl _, ?_, ?_, rfl⟩, ?_, fun t _ ht => absurd ht (by omega)⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x16, ← hpre_18]; exact h8r
    · rw [Tactic.rf_get_x5, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
    · rw [Tactic.rf_get_x13, hw8.get0 hS (by decide), hX]
      have hl8 : Gen.Verifier.Layout.BuildLayout.d_c64_b1d69b10_words.length = 8 := rfl
      rw [hl8] at hbn
      exact debruijn hw64 hS hba (by have := env.nextAddr.isLt; omega) hh

end Rv64mc.Proof.Layout.BuildLayoutF

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutF.totalF
