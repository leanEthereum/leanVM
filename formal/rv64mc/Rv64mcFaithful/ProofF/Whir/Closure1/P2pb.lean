/-
  Rv64mcFaithful.ProofF.Whir.Closure1.P2pb

  **Closure 1's `PlacedRing` arm, the product** (`evaluate_basis`, B2, labels 87 to 142): `a * b` of `eq_above`'s
  value and the prefix's evaluation, by three `clmul` calls (`ClmulC`, Karatsuba) and the inline reduction, whose
  result words are the limbs of `a * b` by `pv_value_of`; `x20` reloaded from its slot, `x8 = 1`; to `S53`.

  ## Main results

  * `B2.St`: CL's memory facts and the heap, kept across the product's calls
  * `B2.st_stack`: a stack-only callee keeps CL's memory facts and the heap
  * `B2.b2_pr_run3`: `S87` to `S53` with `a * b`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.P2pa
import Rv64mcFaithful.ProofF.Whir.Closure1.P2pv

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

namespace B2

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- **CL's memory facts and the heap** at `r`, `M`. -/
def St (X : Ctx) (wp : Word) (ws : List E) (bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X M ∧ Sl X wp M ∧ Wb X M wp ws bW ∧ Hp X M bW (wδ X.cs.length)

/-- **A stack-only callee keeps `St`.** -/
theorem st_stack {X : Ctx} {top : Word} (hs : Sp X top n)
    (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) {wp : Word} {ws : List E} {bW : List Hole}
    (hk : ws.length ≤ X.cs.length) {r r' : Reg → Word} {M m1 : MachineState} (h : St X wp ws bW r M)
    (hf : FrameW (StackW X.env X.sp (fun _ => False)) M m1) (hst : X.env.Static m1) (hcd : m1.code = M.code)
    (h2' : r' .x2 = X.sp) : St X wp ws bW r' m1 := by
  obtain ⟨hFr, hKp, hSl, hWb, g, lv, hA, hpm, hfr, hhi⟩ := h
  obtain ⟨hFr', hKp', hSl', hWb'⟩ := cl_frame_stack hs hP hFr hKp hSl hWb hk hA hpm hf hst hcd h2'
  exact ⟨hFr', hKp', hSl', hWb', g, lv, allocAt_stack hs hA hf, hpm, hfr, hhi⟩

set_option rv_sym.heap true in
/-- **The product** (labels 87 to 142): `a * b` by three `clmul` calls (Karatsuba) and the inline reduction
(`pv_value_of`), `x20` reloaded from its slot, `x8 = 1`; to label 53 with `a * b`. -/
theorem b2_pr_run3 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {wp : Word}
    {bW : List Hole} {k : Nat} {ws : List E} (hH : Hyp env p i L n need X Q ret top) {a b : E}
    (kS : ∀ v r M, S53 X k wp ws bW v r M → AtV p i Q ret top rest 106 r M)
    {r : Reg → Word} {M : MachineState} (h : S87 X k wp ws bW a b r M) : AtV p i Q ret top rest 174 r M := by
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
  obtain ⟨hFr, hKp, hSl, hk, hws, hWb, r9, r18, r21, r22, r23, r24, r10, r11, hHp⟩ := h
  have h2 := hFr.1
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlen : ws.length ≤ X.cs.length := by
    have := wsOf_length (by omega) hws; simp only [List.length_append, List.length_singleton] at this; omega
  have hst0 : St X wp ws bW r M := ⟨hFr, hKp, hSl, hWb, hHp⟩
  have hstep := fun (r r' : Reg → Word) (M m1 : MachineState) (h : St X wp ws bW r M)
      (hf : FrameW (StackW X.env X.sp (fun _ => False)) M m1) (hst : X.env.Static m1) (hcd : m1.code = M.code)
      (h2' : r' .x2 = X.sp) => st_stack hs hP hlen h hf hst hcd h2'
  have stash := Stash.mk (And.intro hstep (And.intro hst0 (And.intro kS (And.intro hws (And.intro hk hS)))))
  have hR := And.intro h2 (And.intro r9 (And.intro r18 (And.intro r21 (And.intro r22 (And.intro r23
    (And.intro r24 (And.intro r10 r11)))))))
  clear hEn hS hstep hst0 kS hws hk hFr hKp hSl hWb hHp hP
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [106] with [hL] using [Fx.hCl]
  obtain ⟨hstep, hst0, kS, hws, hk, hS⟩ := stash.out
  obtain ⟨hFr3, hKp3, hSl3, hWb3, hHp3⟩ := hstep r2 r3 m2 m3 (hstep r1 r2 m1 m2
    (hstep r r1 M m1 hst0 hret1_14 hret1_15 hret1_18 hret1_1) hret2_14 hret2_15 hret2_18 hret2_1) hret3_14 hret3_15
    hret3_18 hret3_1
  have hv := pv_value_of a b _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact kS (a * b) _ _ ⟨⟨Tactic.rf_get_x2 .., hFr3.2⟩, hKp3, hSl3, hk, hws, hWb3, Tactic.rf_get_x8 ..,
    Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., (Tactic.rf_get_x20 ..).trans hSl3.2.2.2.2.2.1, Tactic.rf_get_x21 ..,
    Tactic.rf_get_x22 .., (Tactic.rf_get_x10 ..).trans hv.1, (Tactic.rf_get_x11 ..).trans hv.2, hHp3⟩

end B2

end Rv64mc.ProofF.Whir.Closure1
