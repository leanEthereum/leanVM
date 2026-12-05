/-
  Rv64mcFaithful.ProofF.Walk.P2L

  **P2's first segments** (labels 151 to 166, 308 to 316): `next_scalars`' `Err` forwarded to `E522` (`segN`), the
  announced `Vec` read and its eight high limbs checked (`loopL`, a nonzero one to `E511` through `errHi`), to label
  167 (`segL`).

  ## Main results

  * `segN`, `errHi`, `loopL`, `segL`
-/

import Rv64mcFaithful.ProofF.Walk.P2Err

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 151 to 155, 308 to 311**: `next_scalars`' `Err`, forwarded into the slot, to `E522`. -/
theorem segN (hO : Ok V L need) (hE : KE522 V) {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hC : V.on Cut.C1 lv r M) (hn : (Model.TM.nextScalars 8).run (walkT0 V.bc V.pi V.pf) = none) :
    At V 302 r M := by
  obtain ⟨hfr, h18, h23, -, hnf, hres⟩ := hC
  simp only [hn] at hres
  obtain ⟨htag, hheap⟩ := hres
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  obtain ⟨e0, ht, hb⟩ := hO.out_toNat (o := 0) (by decide)
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  rw [hO.sl_eq] at htag
  simp only [GenF.Layouts.ResultVecE.Err.tag] at htag
  unfold At Layout.Frame.At
  have hR := And.intro h2 h23
  rv_introT hR
  rv_symTH hp stop [1044] with [htag]
  all_goals try exact absurd htag hc_1
  have H := fun (r' : Reg → Word) (h2' : r' .x2 = r .x2) => hO.err3 hfr hheap h2' 18446744073709551615#64
    (M.getMem (V.sp + 1056#64)) (M.getMem (V.sp + 1064#64))
  refine hE lv _ _ ⟨⟨(H _ ?_).1, (H r rfl).2.2.trans rfl, errFin_model (ann_none_ns hn) hnf⟩,
    ⟨2, 0, (H r rfl).2.1⟩⟩
  exact (Tactic.rf_get_x2 ..).trans h2.symm

set_option rv_sym.heap true in
/-- **Labels 312 to 316**: a nonzero high limb, `Err` code `0x1a` into the slot, the announced buffer (capacity `8`)
to free, to `E511`. -/
theorem errHi (hO : Ok V L need) (hE : KE511 V) {lv : List Hole} {M : MachineState} {ann : List E}
    {t1 : Model.TState} {bA : List Hole} (hP : Pc V lv M ann t1 bA)
    (hf : (ann.all fun v => (Model.limbs v).2 = 0#64) = false) (r : Reg → Word) (h2 : r .x2 = V.sp)
    (h23 : r .x23 = V.R0 .x10) (h26 : r .x26 = M.getMem (V.sp + 1056#64)) (h27 : r .x27 = 8#64) :
    At V 624 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hP.frAt hO h2
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  obtain ⟨e0, ht, hb⟩ := hO.out_toNat (o := 0) (by decide)
  obtain ⟨-, -, hbuf, -⟩ := hP.data
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h23 (And.intro h26 h27))
  rv_introT hR
  rv_symTH hp stop [1022]
  have H := fun (r' : Reg → Word) (h2' : r' .x2 = r .x2) =>
    hO.err2 hfr hP.heap h2' 18446744073709551615#64 26#64
  refine hE bA lv _ _ ⟨⟨(H _ ?_).1, (H r rfl).2.2.trans rfl, errFin_model (ann_none_hi hP.ns hf) hP.noFail⟩,
    ⟨Tactic.rf_get_x27 .., (Tactic.rf_get_x26 ..).symm ▸ hbuf⟩, ⟨2, 0, (H r rfl).2.1⟩⟩
  exact (Tactic.rf_get_x2 ..).trans h2.symm

set_option rv_sym.heap true in
/-- **The high limbs' loop** (labels 160 to 166) at scalar `i`, `n = 8 - i` left: `a0 = 16 n`, `a1` at scalar `i`'s high
limb, the first `i` high limbs zero; a nonzero one to `errHi`, past the last to label 167. -/
theorem loopL (hO : Ok V L need) (hE : KE511 V) {lv : List Hole} {M : MachineState} {ann : List E}
    {t1 : Model.TState} {bA : List Hole} (hP : Pc V lv M ann t1 bA) {w18 w19 w20 w22 w24 : Word}
    (k : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x18 = w18 → r' .x19 = w19 → r' .x20 = w20 →
      r' .x22 = w22 → r' .x23 = V.R0 .x10 → r' .x24 = w24 → r' .x21 = 8#64 →
      r' .x26 = M.getMem (V.sp + 1056#64) → r' .x27 = 8#64 →
      (ann.all fun v => (Model.limbs v).2 = 0#64) = true → At V 334 r' M) :
    ∀ n i, i + n = 8 → 0 < n → ∀ r : Reg → Word, r .x2 = V.sp → r .x18 = w18 → r .x19 = w19 →
      r .x20 = w20 → r .x22 = w22 → r .x23 = V.R0 .x10 → r .x24 = w24 → r .x21 = M.getMem (V.sp + 1064#64) →
      r .x26 = M.getMem (V.sp + 1056#64) → r .x27 = M.getMem (V.sp + 1048#64) → (r .x10).toNat = 16 * n →
      r .x11 = M.getMem (V.sp + 1056#64) + BitVec.ofNat 64 (16 * i + 8) →
      (∀ j < i, (Model.limbs (ann.getD j 0)).2 = 0#64) → At V 320 r M := by
  intro n
  induction n with
  | zero => intro _ _ hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    intro i hin _ r h2 h18 h19 h20 h22 h23 h24 h21 h26 h27 h10 h11 hz
    have hp := hO.fx.ctx.hp
    have hL := hO.fx.hL
    have hfrn := hO.frn
    have hfr := hP.frAt hO h2
    have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
    obtain ⟨hl, hlen, hbuf, hp64, hel⟩ := hP.data
    have hcap := hP.cap
    obtain ⟨b, -, hba, hbs, -, -, hbI⟩ := hP.blk
    unfold InHeapB at hbI
    have h128 : alignSize 128 = 128 := by decide
    have ea : (M.getMem (V.sp + 1056#64) + BitVec.ofNat 64 (16 * i + 8)).toNat =
        (M.getMem (V.sp + 1056#64)).toNat + (16 * i + 8) := toNat_add_ofNat (by omega)
    have eh : M.getMem (M.getMem (V.sp + 1056#64) + BitVec.ofNat 64 (16 * i + 8)) =
        (Model.limbs (ann.getD i 0)).2 := by
      rw [← (hel i (by omega)).2, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold At Layout.Frame.At
    have hR := And.intro h2 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h22 (And.intro h23
      (And.intro h24 (And.intro h21 (And.intro h26 (And.intro h27 h11)))))))))
    rv_introT hR
    rv_symTH hp stop [320, 334, 624]
    · exact hWs.heap (by rw [ea]; omega) (by rw [ea]; omega)
    · rw [ea]; omega
    · exact errHi hO hE hP (all_hi_false (by omega) (eh ▸ hc)) _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..)
        (Tactic.rf_get_x26 ..) ((Tactic.rf_get_x27 ..).trans hcap)
    · have hn : n ≠ 0 := by rintro rfl; apply hc; bv_omega
      refine ih (i + 1) (by omega) (by omega) _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) ?_ ?_ ?_
      · rw [Tactic.rf_get_x10]; bv_omega
      · rw [Tactic.rf_get_x11, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 16 * i + 8 + 16 = 16 * (i + 1) + 8 by omega]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hz j hj
        · exact eh ▸ hc_1
    · rw [hlen] at hc; exact absurd hc (by decide)
    · have hn : n = 0 := by bv_omega
      subst hn
      refine k _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
        (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) ((Tactic.rf_get_x21 ..).trans hlen)
        (Tactic.rf_get_x26 ..) ((Tactic.rf_get_x27 ..).trans hcap) (all_hi_true hl fun j hj => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show j < i + 1 by omega) with hj | rfl
      · exact hz j hj
      · exact eh ▸ hc_1

set_option rv_sym.heap true in
/-- **Labels 151 to 166**: the announced `Vec` read (capacity `s11`, pointer `s10`, length `s5`), its eight high
limbs checked zero (a nonzero one to `errHi`), the length's bounds checks passed, to label 167. -/
theorem segL (hO : Ok V L need) (hE : KE511 V) {lv : List Hole} {M : MachineState} {ann : List E}
    {t1 : Model.TState} {bA : List Hole} (hP : Pc V lv M ann t1 bA) (r : Reg → Word) (h2 : r .x2 = V.sp)
    (h23 : r .x23 = V.R0 .x10)
    (k : ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = r .x20 →
      r' .x22 = r .x22 → r' .x23 = V.R0 .x10 → r' .x24 = r .x24 → r' .x21 = 8#64 →
      r' .x26 = M.getMem (V.sp + 1056#64) → r' .x27 = 8#64 →
      (ann.all fun v => (Model.limbs v).2 = 0#64) = true → At V 334 r' M) :
    At V 302 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hP.frAt hO h2
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  obtain ⟨hl, hlen, hbuf, hp64, hel⟩ := hP.data
  have hcap := hP.cap
  unfold At Layout.Frame.At
  have hR := And.intro h2 h23
  rv_introT hR
  rv_symTH hp stop [320]
  · exact absurd (hcap.symm.trans hc) (by decide)
  · exact loopL hO hE hP k 8 0 rfl (by decide) _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (by rw [Tactic.rf_get_x10, hlen]; rfl)
      (Tactic.rf_get_x11 ..) fun _ h => absurd h (Nat.not_lt_zero _)
  · exact absurd (hlen.symm.trans hc) (by decide)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.segN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segN

/-- info: 'Rv64mc.ProofF.Walk.errHi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms errHi

/-- info: 'Rv64mc.ProofF.Walk.loopL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loopL

/-- info: 'Rv64mc.ProofF.Walk.segL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segL

end Rv64mc.ProofF.Walk
