/-
  Rv64mc.Proof.Whir.VerifyWhirB.RoundS

  The round's scalars in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof (template steps 138 to
  163, `VerifyWhirT.gc_ok`'s): the length check's panic is dead (`NInvB`'s four elements unless `Err`), and
  `grind_check(7)` with no abort (`GcW`: no ground challenge waiting, the stream `Placed` by `sp_base`) allocates
  nothing, so `RB` is kept with the same alphas and budget into `SInvB`.

  ## Main definitions

  * `GcW`

  ## Main results

  * `gc_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.RoundN
import Rv64mc.Proof.Whir.VerifyWhirT.RoundS
import Rv64mc.Proof.Transcript.GrindCheckB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirT (NInv SInv SM BaseM base_call fr_store sm_call sm_store ld_goals)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `grind_check` with no abort and its heap use, none (`BoolB1c.grindCheckW`'s form). -/
def GcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.GrindCheckB.PreBP env)
    (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    GrindCheck.Out

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A word `a` that `grind_check` writes (`ha`) lies in the transcript. -/
local macro "gco" : tactic => `(tactic| (
  have o2' := o2
  simp only [Layouts.Transcript.byteSize] at o2'
  simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
    Layouts.Sponge.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at ha ⊢
  rcases ha with h | h
  · omega
  · subst h; rw [toNat_add_ofNat (by omega)]; omega))

set_option rv_sym.heap true in
/-- **The round's scalars with no abort** (steps 138 to 163): `next_scalars`' `Err` to the exit, its length checks
    passed (four elements), the four scalars loaded, the scratch spills, `grind_check(7)`, its `Err` to the exit, else
    `SInvB`. -/
theorem gc_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needP : Nat} (hnG : 704 + needG ≤ need) (hnP : 704 + needP ≤ need)
    (hgc : GcW env p L.grindCheck.idx needG) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv r : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, SInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, NInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 276, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h19, h27, h9, hr, h18, hlr, hRd, hLv⟩, h10, h14, h11, hV⟩, hRB, hg, h4, hGL⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hsp := hCB.sp
  have hP := PLift.up (And.intro hpre hsp)
  clear hpre hCB hsp
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h10 (And.intro h14 h11))))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hLv (And.intro hRd (And.intro h27 (And.intro h9 (And.intro hr
    (And.intro h18 (And.intro hlr (And.intro hV (And.intro hRB (And.intro hg (And.intro h4 hGL)))))))))))
  clear hLv hRd h27 h9 hr h18 hlr hV hRB hg h4 hGL
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 328] with [hL, hlim] using [hgc, hpb]
  all_goals
    obtain ⟨hLv, hRd, h27, h9, hr, h18, hlr, hV, hRB, hg, h4, hGL⟩ := hX.down
    have hB := hLv.base
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact hexit _ _ ⟨rfl, hB⟩
  -- the length below four: dead by `NInvB`'s four elements
  · intro _ _ _ _ _ _; exfalso; have e := h4 hc_1; rw [hc] at e; exact absurd e (by decide)
  · intro _ _ _ _ _ _; exfalso; have e := h4 hc_1; rw [hc] at e; exact absurd e (by decide)
  · intro _ _ _ _ _ _; exfalso; have e := h4 hc_1
    have : (M.getMem (top + 18446744073709551248#64)).toNat ≤ 2 := BitVec.le_def.1 hc
    omega
  · intro _ _ _ _ _ _; exfalso; have e := h4 hc_1; rw [hc] at e; exact absurd e (by decide)
  all_goals try have H := ld_goals hV hnM hW hc_1 hc_4 hc
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2.1
  · exact H.2.2.2.2.1
  · exact H.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  all_goals
    have e3 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 416 ∨ top.toNat ≤ x.toNat →
        (((M.setMem (top + 18446744073709551208#64) (R Reg.x9)).setMem (top + 18446744073709551200#64)
          (R Reg.x18)).setMem (top + 18446744073709551216#64) (R Reg.x27)).getMem x = M.getMem x := fun x hx => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hS3 := sm_store ⟨hR_1, hR_2, hR_3, h27, h9, hr, h18, hlr, hRd, hLv⟩ hO0 hlim hnx
  · have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e3 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e3 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e3 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  · exact hg
  · exact sp_base hS3.2.2.2.2.2.2.base hP.down.1 hre hnx (by omega) hP.down.2
  all_goals
    have hT5 : TranscriptAtT env m5 (regs .x10) :=
      ⟨⟨hret5_16, hret5_17, hret5_18, hret5_19⟩, hret5_20, hret5_21, hret5_22, hret5_23, hret5_24⟩
    have hS := sm_call hS3 hO0 hlim htr hro hret5_14 hret5_32 hret5_15 (fun a ha => by gco) keep5_1 hT5 hret5_29
  · exact hexit _ _ ⟨rfl, hS.2.2.2.2.2.2.base⟩
  have h704 : 704 ≤ top.toNat := by omega
  have hn3 : env.next (((M.setMem (top + 18446744073709551208#64) (R Reg.x9)).setMem
      (top + 18446744073709551200#64) (R Reg.x18)).setMem (top + 18446744073709551216#64) (R Reg.x27)) =
      env.next M := by
    repeat rw [Env.next_setMem_stack (by tn)]
  have hF3 : env.Frame top Tactic.F M (((M.setMem (top + 18446744073709551208#64) (R Reg.x9)).setMem
      (top + 18446744073709551200#64) (R Reg.x18)).setMem (top + 18446744073709551216#64) (R Reg.x27)) := by
    repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
    all_goals tn
  have hRB3 := rb_frame hRB hLv.g.1 hF3 (fun _ h => h.elim) (Nat.le_of_eq (by rw [hn3])) h704
    fun a _ _ h3 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  obtain ⟨-, rd1⟩ := base_call hS3.2.2.2.2.2.2.base hlim htr hro hret5_14 hret5_32 hret5_15
    (fun a ha => .inr (.inl (by gco))) keep5_1 hT5 hret5_29
  refine hok _ _ ⟨⟨rfl, rfl, hS⟩, rb_frame hRB3 hS3.2.2.2.2.2.2.g.1 hret5_14 (fun a ha => ?_) ?_ h704
    fun a h1 _ h3 => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => ?_, ?_⟩
  · have hin : InRange (regs .x10) Layouts.Transcript.byteSize a := by gco
    unfold InRange at hin; omega
  · rw [hn3]; have := hret5_31; omega
  · have hin : InRange (regs .x10) Layouts.Transcript.byteSize a := by gco
    unfold InRange at hin; omega
  · obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m5
    obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    simp only [BitVec.reduceAdd] at lX lM
    unfold GLen at hGL ⊢
    have e : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
    rw [lX, rd1 _ (by rw [e]; omega) fun ha => ?_,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; tn)), ← lM]
    · exact hGL
    · have o2' := o2
      simp only [Layouts.Transcript.byteSize] at o2'
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at ha
      rcases ha with h | h
      · rw [e] at h; omega
      · have h' := congrArg BitVec.toNat h
        rw [e, toNat_add_ofNat (by omega)] at h'; omega


end Rv64mc.Proof.Whir.VerifyWhirB
