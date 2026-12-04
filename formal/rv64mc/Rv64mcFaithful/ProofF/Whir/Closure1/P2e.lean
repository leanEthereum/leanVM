/-
  Rv64mcFaithful.ProofF.Whir.Closure1.P2e

  **Closure 1's `Eq` arm** (`evaluate_basis`, B2, labels 47 to 52): `eq_eval(point, x)` on claim `k`'s `Eq` weight
  (`EqEvalC`), to label 53 with its value, or its stop mapped to the closure's (`basis_none_of`).

  ## Main results

  * `B2.b2_eq_run`: CL at label 47 to `S53`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.P2k

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

namespace B2

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **The `Eq` arm** (labels 47 to 52): `eq_eval(point, x)`, to label 53 with its value. -/
theorem b2_eq_run {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {wp : Word}
    {bW : List Hole} {k : Nat} {ws : List E} (hH : Hyp env p i L n need X Q ret top) (hk : k < X.cs.length)
    {pt : List E} (hpt : X.cs[k].1 = .eq pt)
    (kS : ∀ v r M, S53 X k wp ws bW v r M → AtV p i Q ret top rest 106 r M)
    {r : Reg → Word} {M : MachineState} (h : CLAt X k wp ws bW r M) : AtV p i Q ret top rest 94 r M := by
  have hs := hyp_sp hH
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsp := hs.2.1
  have hlim := hs.2.2.1
  have hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨hFr, hKp, hSl, -, hws, hWb, r8, r9, r18, r20, r21, r22, g, lv, hA, hpm, hfr, hhi⟩ := id h
  have h2 := hFr.1
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlen := wsOf_length hk.le hws
  obtain ⟨eb, hsw, heb⟩ := claim_at hKp hk
  rw [hpt] at hsw
  obtain ⟨-, hev⟩ := hsw
  have hE := Fx.hEq pt X.pt
  have hX := pt_slice hs hP hKp
  have a16 : X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) +
      BitVec.ofNat 64 GenF.Layouts.StackWeight.Eq.f0 + 8#64 =
      X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + 16#64 := by rw [BitVec.add_assoc]; rfl
  have a24 : X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) +
      BitVec.ofNat 64 GenF.Layouts.StackWeight.Eq.f0 + 16#64 =
      X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + 24#64 := by rw [BitVec.add_assoc]; rfl
  have hY := evec_slice (e := X.env) (sp := X.sp) hev (fun b hb => (heb b hb).2) ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  rw [a16, a24] at hY
  obtain ⟨c16, w16, -⟩ := claim_word hP hk (o := 16) (by decide)
  obtain ⟨c24, w24, c8⟩ := claim_word hP hk (o := 24) (by decide)
  -- the state at label 53 from `eq_eval`'s return
  have hfin := fun (r' : Reg → Word) (m1 : MachineState) (h2' : r' .x2 = X.sp)
      (hf : FrameW (StackW X.env X.sp (fun _ => False)) M m1) (hst : X.env.Static m1) (hcd : m1.code = M.code) =>
    cl_frame_stack hs hP hFr hKp hSl hWb (by omega) hA hpm hf hst hcd h2'
  have stash := Stash.mk (And.intro hfin (And.intro kS (And.intro hS (And.intro hws (And.intro hA (And.intro hpm
    (And.intro hfr (And.intro hhi (And.intro r8 (And.intro r9 (And.intro r18 hY)))))))))))
  have hR := And.intro h2 (And.intro r20 (And.intro r21 r22))
  clear hEn hS hfin kS hws hA hpm hfr hhi r8 r9 r18 hY hFr hKp hSl hWb hP hev heb h
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [106] with [hL] using [hE]
  all_goals obtain ⟨hfin, kS, hS, hws, hA, hpm, hfr, hhi, r8, r9, r18, hY⟩ := stash.out
  any_goals first
    | exact w16 | exact w24 | exact hY.1 | exact hY.2.1.1 | exact hY.2.1.2 | exact hY.2.2 | exact hX.2.1.2
    | exact hX.2.2
  · intro fr st r' m' ⟨h10, hnone⟩ ha
    exact hS fr st r' m' ⟨h10, .inr (basis_none_of hk hws (by rw [hpt]; exact hnone))⟩ ha
  · obtain ⟨v, hv, h10, h11⟩ := hret1_16
    obtain ⟨hFr2, hKp2, hSl2, hWb2⟩ := hfin _ m1 (Tactic.rf_get_x2 ..) hret1_14 hret1_15 hret1_17
    exact kS v _ _ ⟨hFr2, hKp2, hSl2, hk, wsOf_succ hk hws (by rw [hpt]; exact hv), hWb2,
      (Tactic.rf_get_x8 ..).trans r8, (Tactic.rf_get_x9 ..).trans r9, (Tactic.rf_get_x18 ..).trans r18,
      Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., (Tactic.rf_get_x10 ..).trans h10,
      (Tactic.rf_get_x11 ..).trans h11, g, lv, allocAt_stack hs hA hret1_14, hpm, hfr, hhi⟩

end B2

end Rv64mc.ProofF.Whir.Closure1
