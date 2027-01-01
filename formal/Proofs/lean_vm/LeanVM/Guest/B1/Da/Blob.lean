/-
  LeanVM.Guest.B1.Da.Blob

  `da_verify_blob` and its cell loop `da_verify_blob_loop0`: what a run of a blob establishes
-/

module

import LeanVM.Guest.B1.Da.BlobChk
import LeanVM.Guest.B1.LeanPcs.CapNode
import LeanVM.Guest.B1.Da.Help
import LeanVM.Guest.B1.Main.Unfolds
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_verify_blob
import LeanVM.Guest.Data.ValNames.da_verify_blob_loop0
import LeanVM.ToMathlib.Finset
import LeanVM.Guest.B1.Da.FactorsChk
import LeanVM.Guest.B1.Da.ExpandChk
import LeanVM.Guest.B1.Da.OffsetsChk
import LeanVM.Guest.B1.Da.VecFnChk
public import LeanVM.Guest.B1.Da.BlobDefs
public import LeanVM.Guest.B1.Da.VectorMath
public import LeanVM.Guest.B1.Da.Tree
public import LeanVM.Guest.B1.Main.Frames
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD

/-!
# `da_verify_blob`

`da_verify_blob(weights)`: a fresh region `base`, its running sum's first word (`DA_SUM`) zero, then
`da_verify_blob_loop0` over the cells `h < 128`: a `da_verify_cell` run on `weights[h]`, its sum
added to the running sum (word `DA_SUM + h` to `DA_SUM + h + 1`), its digest the tree's leaf `h`
(words `3h` to `3h + 2`); the running sum's last word (`DA_SUM + DA_CELLS`) is zero, and the root of
the region's tree is returned. `blob_ok` and `c_ok` check the bodies (kernel evaluation in
`BlobChk`); `blob_stepW` is a blob's run under a call relation that unfolds at a frame map `Vm`, on
weights that are the dual codeword of `z` (`WeightsAt`), the symbols those of the cell checks'
frames (`blobSyms`): they are orthogonal to the dual codeword, and the returned cells are the root
of their digests' tree.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Core

@[expose] public section

/-- **`da_factors`' core IR gives its meaning**, at both specializations. -/
theorem da_factors_holds : da_factors_sound_Spec := by
  refine ⟨fun rd args rets hrel ↦ ?_, fun rd args rets hrel ↦ ?_⟩
  · obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem find_da_factors_L13_L7_L0 _ _).mp hrel
    exact da_factors_val facTop_ok (by norm_num) hpar hb
  · obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem find_da_factors_L6_L7_L128 _ _).mp hrel
    exact da_factors_val facCell_ok (by norm_num) hpar hb

/-- **`da_expand`'s core IR gives its meaning**, at both specializations. -/
theorem da_expand_holds : da_expand_sound_Spec := by
  refine ⟨fun rd args rets hrel ↦ ?_, fun rd args rets hrel ↦ ?_⟩
  · obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem find_da_expand_L13_L7 _ _).mp hrel
    exact da_expand_val expTop_ok (by norm_num) (by norm_num) hpar hb
  · obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem find_da_expand_L6_L7 _ _).mp hrel
    exact da_expand_val expCell_ok (by norm_num) (by norm_num) hpar hb

/-- **`da_column_offsets`' core IR gives its meaning.** -/
theorem da_column_offsets_holds : da_column_offsets_sound_Spec := fun rd args rets hrel ↦ by
  obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem find_da_column_offsets _ _).mp hrel
  exact da_column_offsets_val off_ok offLoop_ok offLoop_idx hpar hb

/-- **`da_vector`'s core IR gives its meaning.** -/
theorem da_vector_holds : da_vector_sound_Spec :=
  da_vector_val vec_ok da_factors_holds da_expand_holds da_column_offsets_holds

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Main LeanVM.Core.Value.Keccak

@[expose] public section

variable {rd : Reader} {C : CallRel} {Vm : FrameMap}

/-- **A loop from `g^a`**, under `C`: a run at `g^a` gives the body at every `g^j`, `a ≤ j < m`. -/
theorem loop_fromC {f : FnId} {ps : List E} {N : E} {m a : ℕ} {B : E → Prop}
    (hm : m < ordG) (hN : N = gen ^ m)
    (hstep : ∀ x, C f (x :: ps) [] → B x ∧ (x * gen + N ≠ 0 → C f (x * gen :: ps) []))
    (h : C f (gen ^ a :: ps) []) : ∀ j, a ≤ j → j < m → B (gen ^ j) := by
  have key : ∀ t k, k + t = m → C f (gen ^ k :: ps) [] →
      ∀ j, k ≤ j → j < m → B (gen ^ j) := by
    intro t
    induction t with
    | zero => intro k hk _ j h1 h2; omega
    | succ t ih =>
      intro k hk hrun j h1 h2
      obtain ⟨hB, hnext⟩ := hstep _ hrun
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hB
      · have hne : gen ^ k * gen + N ≠ 0 := by
          intro he
          rw [gen_pow_add_eq_zero_iff, hN] at he
          have := gen_pow_inj hm (by unfold ordG at hm; omega) he
          omega
        have := hnext hne
        rw [gen_pow_mul_gen] at this
        exact ih (k + 1) (by omega) this j hlt h2
  intro j h1 h2
  exact key (m - a) a (by omega) h j h1 h2

/-! ## The cell loop -/

/-- **Cell `x` of the blob, at the loop's valuation `σc`**: `weights[x]` is `d0~4`, a
`da_verify_cell` call on it, its sum `s` added to the running sum at `base·x`, its digest `d0`,
`d1`, `d2` the leaf at `base·x³`. -/
def CellStepB (C : CallRel) (rd : Reader) (σc : Val) (w base x : E) : Prop :=
  LoadHolds rd (w * x) 0 (σc (.n (val% «da_verify_blob_loop0» "d0~4"))) ∧
    C fn_idx% «da_verify_cell» [σc (.n (val% «da_verify_blob_loop0» "d0~4"))] [σc (.n (val% «da_verify_blob_loop0» "d0")), σc (.n (val% «da_verify_blob_loop0» "d1")), σc (.n (val% «da_verify_blob_loop0» "d2")), σc (.n (val% «da_verify_blob_loop0» "s"))] ∧
    ∃ a : E, LoadHolds rd (base * x) (guest_const% DA_SUM) a ∧ LoadHolds rd (base * x) (guest_const% DA_SUM + 1) (a + σc (.n (val% «da_verify_blob_loop0» "s"))) ∧
      ReadsAt rd (base * x ^ 3) [σc (.n (val% «da_verify_blob_loop0» "d0")), σc (.n (val% «da_verify_blob_loop0» "d1")), σc (.n (val% «da_verify_blob_loop0» "d2"))]

theorem c_stepW (hVm : UnfoldsV rd C Vm) {x : E} {ps : List E}
    (h : C fn_idx% «da_verify_blob_loop0» (x :: ps) []) :
    (∀ w base, ps = [w, base] → CellStepB C rd (Vm fn_idx% «da_verify_blob_loop0» (x :: ps) []) w base x) ∧
      (x * gen + word 325 0 ≠ 0 → C fn_idx% «da_verify_blob_loop0» (x * gen :: ps) []) := by
  have hok := c_ok
  unfold cOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hparams, hbody⟩ := hok
  obtain ⟨hpar, hb⟩ := body_ofV hVm c_idx h
  set σ := Vm fn_idx% «da_verify_blob_loop0» (x :: ps) [] with hσ
  rw [stmtsEqb_sound hbody] at hb
  rw [hparams] at hpar
  simp only [List.map_cons, List.map_nil] at hpar
  obtain ⟨hx, hps⟩ := List.cons.inj hpar
  simp only [cBody, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hb
  obtain ⟨m3, l4, hc, m8, l9, a10, l10, m11, m11', m12, l5, l6, l7, c13, m14, c15, a16, c17, m18, -,
    hcall, -⟩ := hb
  refine ⟨fun w base hwb => ?_, fun hne => ?_⟩
  · rw [hwb] at hps
    simp only [List.cons.injEq, and_true] at hps
    obtain ⟨h1, h2⟩ := hps
    rw [m3, h1, hx] at l4
    rw [m8, h2, hx] at l9 l10
    rw [a10] at l10
    rw [m12, m11', m11, h2, hx, show x * x * x = x ^ 3 by ring] at l5 l6 l7
    exact ⟨l4, hc, _, l9, l10, readsAt_three.mpr ⟨l5, l6, l7⟩⟩
  · have e16 : σ (.n (val% «da_verify_blob_loop0» "s7#3")) = x * gen + word 325 0 := by rw [a16, m14, c13, c15, word_gen, hx]
    have e18 : σ (.n (val% «da_verify_blob_loop0» "s7#5")) = x * gen := by rw [m18, c17, word_gen, hx]
    have := hcall (by rw [e16]; exact hne)
    rw [e18] at this
    rw [← hps]
    exact this

/-! ## The blob -/

/-- A frame run's word, read. -/
theorem runAt_load {p : E} {n : ℕ} {f : ℕ → E} (hr : RunAt rd p n f) {k : ℕ} (hk : k < n) {v : E}
    (h : LoadHolds rd p k v) : v = f k :=
  hr.2 k hk v h.2

/-- **A blob's run** on weights that are the dual codeword of `z`, under a call relation that
unfolds at `Vm` and lies below `coreProgram.Rel`: its cells' symbols (`blobSyms`) are `128` long
and orthogonal to the dual codeword, and the returned cells are the root of their digests' tree. -/
theorem blob_stepW (hVm : UnfoldsV rd C Vm) (hle : CallRel.Le C (coreProgram.Rel rd)) {z w c0 c1 c2 : E}
    (hw : WeightsAt rd z w) (hrel : C fn_idx% «da_verify_blob» [w] [c0, c1, c2]) :
    (∀ h < 128, (blobSyms Vm w c0 c1 c2 h).length = 128) ∧
      (∀ h < 128, ∀ c ∈ blobSyms Vm w c0 c1 c2 h, c.limb 2 = 0) ∧
      ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
        dualAt z (128 * h + e) * (blobSyms Vm w c0 c1 c2 h).getD e 0 = 0 ∧
      [c0, c1, c2] =
        digestCells1 (mRoot 7 fun h => LeanDa.shakeOver keccakF1600 (cellsBytes (blobSyms Vm w c0 c1 c2 h))) := by
  have hok := blob_ok
  unfold blobOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hparams, hbody⟩ := hok
  obtain ⟨hpar, hb⟩ := body_ofV hVm find_da_verify_blob hrel
  set σ := Vm fn_idx% «da_verify_blob» [w] [c0, c1, c2] with hσ
  rw [stmtsEqb_sound hbody] at hb
  rw [hparams] at hpar
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  simp only [blobBody, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hb
  obtain ⟨-, e2, l2, c3, hloop, l4, c5, a45, hlv, cp8, cp9, cp10, hret⟩ := hb
  simp only [List.cons.injEq, and_true] at hret
  rw [e2, word_zero] at l2
  rw [c3, word_one, ← pow_zero gen, hpar] at hloop
  -- the cells
  have L : ∀ h < 128, CellStepB C rd (blobCellV Vm w c0 c1 c2 h) w (σ (.n (val% «da_verify_blob» "base"))) (gen ^ h) :=
    fun h hh => loop_fromC (C := C) (f := fn_idx% «da_verify_blob_loop0») (N := gen ^ 128) (m := 128) (a := 0)
      (B := fun x => CellStepB C rd (Vm fn_idx% «da_verify_blob_loop0» [x, w, σ (.n (val% «da_verify_blob» "base"))] []) w (σ (.n (val% «da_verify_blob» "base"))) x)
      (by unfold ordG; omega) rfl (fun x hx => by
        obtain ⟨k1, k2⟩ := c_stepW hVm hx
        exact ⟨k1 _ _ rfl, by rw [← word_g128]; exact k2⟩)
      hloop h (Nat.zero_le _) hh
  have cell : ∀ h < 128, (blobSyms Vm w c0 c1 c2 h).length = 128 ∧
      (∀ c ∈ blobSyms Vm w c0 c1 c2 h, c.limb 2 = 0) ∧ ∃ a : E,
      LoadHolds rd (σ (.n (val% «da_verify_blob» "base"))) (h + guest_const% DA_SUM) a ∧
      LoadHolds rd (σ (.n (val% «da_verify_blob» "base"))) (h + (guest_const% DA_SUM + 1)) (a + ∑ e ∈ Finset.range 128, dualAt z (128 * h + e) *
        (blobSyms Vm w c0 c1 c2 h).getD e 0) ∧
      ReadsAt rd (σ (.n (val% «da_verify_blob» "base")) * gen ^ (3 * h))
        (digestCells1 (LeanDa.shakeOver keccakF1600 (cellsBytes (blobSyms Vm w c0 c1 c2 h)))) := by
    intro h hh
    obtain ⟨hwl, hc, a, ha, has, hd⟩ := L h hh
    obtain ⟨lv, hlv0, hlvv⟩ := hw h hh
    have e4 := loadHolds_unique hwl hlv0
    rw [e4] at hc
    obtain ⟨hpc, hbc⟩ := body_ofV hVm find_da_verify_cell hc
    obtain ⟨lv', hlv', hsl, hrd, hlen, hst, hrets⟩ := da_verify_cell_val hpc hbc
    simp only [List.cons.injEq, and_true] at hlv'
    subst hlv'
    have hsy : blobSyms Vm w c0 c1 c2 h = cellSymsOf (Vm fn_idx% «da_verify_cell» [lv]
        [blobCellV Vm w c0 c1 c2 h (.n (val% «da_verify_blob_loop0» "d0")), blobCellV Vm w c0 c1 c2 h (.n (val% «da_verify_blob_loop0» "d1")), blobCellV Vm w c0 c1 c2 h (.n (val% «da_verify_blob_loop0» "d2")),
          blobCellV Vm w c0 c1 c2 h (.n (val% «da_verify_blob_loop0» "s"))]) := by
      rw [blobSyms, e4]
    rw [hsy]
    rw [cellRets] at hrets
    obtain ⟨hcells, es⟩ := List.append_inj (s₁ := [_, _, _]) (t₁ := [_]) hrets rfl
    simp only [List.cons.injEq, and_true] at es
    rw [loadHolds_mul_gen_pow] at ha has
    rw [hcells, ← pow_mul, mul_comm h 3] at hd
    refine ⟨hsl, hst, a, ha, ?_, hd⟩
    rw [es] at has
    convert has using 2
    rw [Finset.sum_range_eq_sum_map_range]
    unfold LeanDa.cellSymbols
    refine congrArg _ (List.map_congr_left fun e he ↦ ?_)
    have he' := List.mem_range.mp he
    rw [List.getD_eq_getElem (memRun rd lv 128) 0 (show e < _ by rw [hlen]; unfold LeanDa.cellSymbols; omega),
      hlvv e he' _ (hrd e (by rw [hlen]; unfold LeanDa.cellSymbols; omega)).2]
  refine ⟨fun h hh => (cell h hh).1, fun h hh => (cell h hh).2.1, ?_, ?_⟩
  · -- the running sum
    have run : ∀ h ≤ 128, LoadHolds rd (σ (.n (val% «da_verify_blob» "base"))) (h + guest_const% DA_SUM)
        (∑ h' ∈ Finset.range h, ∑ e ∈ Finset.range 128,
          dualAt z (128 * h' + e) * (blobSyms Vm w c0 c1 c2 h').getD e 0) := by
      intro h
      induction h with
      | zero => intro _; simpa using l2
      | succ h ih =>
        intro hh
        obtain ⟨-, -, a, k2, k3, -⟩ := cell h (by omega)
        rw [loadHolds_unique k2 (ih (by omega))] at k3
        rw [Finset.sum_range_succ, show h + 1 + guest_const% DA_SUM = h + (guest_const% DA_SUM + 1) by omega]
        exact k3
    rw [c5, word_zero, add_zero] at a45
    rw [a45] at l4
    exact loadHolds_unique (run 128 le_rfl) (by simpa using l4)
  · -- the root
    have e01 : [c0, c1, c2] = [σ (.n (val% «da_verify_blob» "b0")), σ (.n (val% «da_verify_blob» "b1")), σ (.n (val% «da_verify_blob» "b2"))] := by
      rw [← hret.1, ← hret.2.1, ← hret.2.2, cp8, cp9, cp10]
    rw [e01]
    have hl7 : coreProgram.Rel rd (daLevelsName 7) [σ (.n (val% «da_verify_blob» "base"))]
        [σ (.n (val% «da_verify_blob» "b0")), σ (.n (val% «da_verify_blob» "b1")), σ (.n (val% «da_verify_blob» "b2"))] := hle _ _ _ hlv
    have hk7 : ofK (Parameters.addressOfIndex 7) = gen ^ 7 := (gen_pow_eq_ofK 7).symm
    exact levels_root_of (k := 7) (L := 7)
      (g := fun i => LeanDa.shakeOver keccakF1600 (cellsBytes (blobSyms Vm w c0 c1 c2 i)))
      (Or.inr rfl) (by norm_num) hk7 hl7 fun i hi => by
        obtain ⟨-, -, -, -, -, k0⟩ := cell i (by norm_num at hi; omega)
        exact k0

end
end LeanVM.Guest.B1.Da
