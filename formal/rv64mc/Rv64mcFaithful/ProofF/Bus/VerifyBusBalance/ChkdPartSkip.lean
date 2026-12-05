/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartSkip

  **Labels 2415 and 2416 of `verify_bus_balance`** (wave B2, part B28): from `Bp`, the transcript's `checked` byte
  read; unchecked, the bytecode checks are skipped to `Chkd` at 2668; checked, on to 2417.

  ## Main results

  * `Bp.congr`: `Bp` under registers agreeing on the ones it names
  * `Vx.b28_skip`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartBase

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`Bp` under registers agreeing** on `x2`, `x9`, `x18` to `x27`. -/
theorem Bp.congr {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {regs' : Reg → Word}
    (h : Bp env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb)
    (r2 : regs' .x2 = regs .x2) (r9 : regs' .x9 = regs .x9) (r18 : regs' .x18 = regs .x18)
    (r19 : regs' .x19 = regs .x19) (r20 : regs' .x20 = regs .x20) (r21 : regs' .x21 = regs .x21)
    (r22 : regs' .x22 = regs .x22) (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x24)
    (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Bp env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb B tb := by
  obtain ⟨fr, hd, kept, mem, cl, fin, sh, sp, bpt, scc, bv, sl, tr, mf, blk, vl, lay, heap, trs, mo, pm, pb, ml⟩ := h
  refine ⟨{ fr with sp := r2.trans fr.sp }, ?_, kept, mem, cl, ?_, sh, sp, bpt, by rw [r19, r18]; exact scc,
    by rw [r27, r25]; exact bv, r9.trans sl, r20.trans tr, by rw [r24, r23]; exact mf, by rw [r22]; exact blk, vl, lay,
    heap, trs, mo, pm, pb, ml⟩
  · exact { hd with la := r21.trans hd.la, alloc := ⟨r26.trans hd.alloc.1, hd.alloc.2⟩ }
  · exact ⟨by rw [r23]; exact fin.mf, fin.bf⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **Labels 2415 and 2416**: from `Bp`, `checked` read; unchecked, to `Chkd` at 2668 (the checks skipped); checked,
to 2417 with `Bp` kept. -/
theorem b28_skip {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Bp env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb)
    (hk : ∀ regs', Chkd env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb B tb →
      Run p i Q ret top rest m0 5336 regs' m)
    (hon : ∀ regs', Bp env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb B tb → tb.checked = true →
      Run p i Q ret top rest m0 4834 regs' m) :
    Run p i Q ret top rest m0 4830 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwin : inWindow (R0 .x12 + 352#64) 1 = true := by
    have hn := h.transcript.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hn
    have e : (R0 .x12 + 352#64).toNat = (R0 .x12).toNat + 352 := toNat_add_ofNat (by omega)
    have w8 := V.ta_win (x := R0 .x12 + 352#64) (by rw [e]; omega)
      (by rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega)
    rw [inWindow_iff] at w8 ⊢
    rw [e] at w8 ⊢
    omega
  have hbyte : BitVec.zeroExtend 64 (m.getByte (R0 .x12 + 352#64)) = 0#64 ↔ tb.checked = false := by
    have hb : m.getByte (R0 .x12 + 352#64) = Spec.Transcript.boolByte tb.checked := h.transcript.checked
    have hbz : ∀ c : Bool, BitVec.zeroExtend 64 (Spec.Transcript.boolByte c) = 0#64 ↔ c = false := by decide
    rw [hb]
    exact hbz _
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x20 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.tr⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4834, 5336] with [hL]
  all_goals subst hP
  · exact hwin
  · have hc0 := hbyte.1 ‹_›
    refine hk _ (V.kb_chkd (kb_init (h.congr ((Tactic.rf_get_x2 ..).trans hR_1.symm) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x20 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))) (spentTo_mono l bc (by decide)) (chkd_unchecked h.model hc0)
      (by rw [hc0]; simp) ((Tactic.rf_get_x26 ..).trans h.hd.alloc.1)) hcd
  · have hT : tb.checked = true := by
      cases hv : tb.checked
      · exact absurd (hbyte.2 hv) ‹_›
      · rfl
    exact hon _ (h.congr ((Tactic.rf_get_x2 ..).trans hR_1.symm) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x20 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) hT hcd

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b28_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.b28_skip

end Rv64mc.ProofF.Bus.VerifyBusBalance
