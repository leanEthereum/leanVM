/-
  Rv64mcFaithful.ProofF.Whir.Closure1.P2r

  **Closure 1's `Ring` arm** (`evaluate_basis`, B2, labels 68 to 73): `RingWeight::evaluate(&weight, point)` on
  claim `k`'s `Ring` weight (`RingEvalC`, scoped at CL's bound `τ + wδ n`), to label 53 with its value, or its stop
  mapped to the closure's (`room_of_ring`, `basis_none_of`).

  ## Main results

  * `B2.b2_ring_run`: CL at label 68 to `S53`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.P2k

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

namespace B2

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **The `Ring` arm** (labels 68 to 73): `RingWeight::evaluate(&weight, point)`, to label 53 with its value. -/
theorem b2_ring_run {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {wp : Word}
    {bW : List Hole} {k : Nat} {ws : List E} (hH : Hyp env p i L n need X Q ret top) (hk : k < X.cs.length)
    {w : Model.RingWeightRust} (hw : X.cs[k].1 = .ring w)
    (kS : ∀ v r M, S53 X k wp ws bW v r M → AtV p i Q ret top rest 106 r M)
    {r : Reg → Word} {M : MachineState} (h : CLAt X k wp ws bW r M) : AtV p i Q ret top rest 136 r M := by
  have hs := hyp_sp hH
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hle := hs.sp_le
  have hlim := hs.2.2.1
  have hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨hFr, hKp, hSl, -, hws, hWb, r8, r9, r18, r20, r21, r22, g, lv, hA, hpm, hfr, hhi⟩ := id h
  have h2 := hFr.1
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlen := wsOf_length hk.le hws
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨eb, hsw, heb⟩ := claim_at hKp hk
  rw [hw] at hsw
  obtain ⟨-, hev⟩ := hsw
  have hRW := Fx.hRW w X.pt lv [] (X.τ + wδ X.cs.length)
  have hX := pt_slice hs hP hKp
  obtain ⟨c8, -, -⟩ := claim_word hP hk (o := 8) (by decide)
  have g1 : (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + BitVec.ofNat 64 8).toNat % 8 = 0 := by
    rw [c8]; have := (claim_word hP hk (o := 0) (by decide)).2.2
    simp only [GenF.Layouts.StackClaim.byteSize]; omega
  have g2 := claim_rd hs hP hk (o := 8) (m := GenF.Layouts.RingWeight.byteSize) (by decide) (by decide) (by decide)
  have g3 : ∃ bs, RingWeightOwnsH M (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) +
      BitVec.ofNat 64 8) w bs ∧ ∀ b ∈ bs, b ∈ lv ∧ InHeapB X.env b :=
    ⟨eb, hev, fun b hb => ⟨hlvX b (heb b hb).1, (heb b hb).2⟩⟩
  have g5 : KeptH X.env lv [] X.sp (X.regs .x11) (GenF.Layouts.E.byteSize * X.pt.length) :=
    hP.2.2.2.2.2.2.2.2.2.2.2.1.mono (fun b hb _ => ⟨hlvX b hb, List.not_mem_nil⟩) hle
  have g6 : HeapPre X.env.alloc lv [] (X.τ + wδ X.cs.length) M := ⟨g, hA, fun _ h => absurd h List.not_mem_nil, hhi⟩
  -- the state at label 53 from `evaluate`'s return
  have hfin := fun (regs : Reg → Word) (m1 : MachineState)
      (hf : FrameW (HeapW X.env lv [] (fun _ _ _ => False) regs M) M m1) (h2r : regs .x2 = X.sp)
      (hst : X.env.Static m1) (hcd : m1.code = M.code) =>
    And.intro (fun (r' : Reg → Word) (h2' : r' .x2 = X.sp) =>
      (cl_frame hs hP hFr hKp hSl hWb (by omega) hA hpm h2r hf hst hcd h2').1)
      (cl_frame hs hP hFr hKp hSl hWb (by omega) hA hpm h2r hf hst hcd h2r).2
  have hHp := fun (m1 : MachineState) (R : List Hole → Prop)
      (hpost : HeapPost X.env.alloc lv [] (X.τ + wδ X.cs.length) 0 (fun live' => live' = lv ∧ R live') m1) =>
    hp_scoped hs hA hpm hfr hhi hpost
  have stash := Stash.mk (And.intro hfin (And.intro hHp (And.intro kS (And.intro hS (And.intro hws (And.intro r8
    (And.intro r9 r18)))))))
  have hR := And.intro h2 (And.intro r20 (And.intro r21 r22))
  clear hEn hS hfin hHp kS hws hA hpm hfr hhi r8 r9 r18 hFr hKp hSl hWb hP hev heb h hlvX
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [106] with [hL] using [hRW]
  all_goals obtain ⟨hfin, hHp, kS, hS, hws, r8, r9, r18⟩ := stash.out
  any_goals first
    | exact g2 | exact g5 | exact g6 | exact hX.2.1.2 | exact hX.2.2
  · intro fr st r' m' ⟨h10, hrn⟩ ha
    rcases hrn with hr | hnone
    · exact hS fr st r' m' ⟨h10, .inl (room_of_ring hk hw hr)⟩ ha
    · exact hS fr st r' m' ⟨h10, .inr (basis_none_of hk hws (by rw [hw]; exact hnone))⟩ ha
  · have hHp2 := hHp m1 _ hret1_16
    obtain ⟨-, -, -, -, -, v, hv, h10, h11⟩ := hret1_16
    obtain ⟨hFr2, hKp2, hSl2, hWb2⟩ := hfin _ m1 hret1_14 rfl hret1_15 hret1_17
    exact kS v _ _ ⟨hFr2 _ (Tactic.rf_get_x2 ..), hKp2, hSl2, hk, wsOf_succ hk hws (by rw [hw]; exact hv), hWb2,
      (Tactic.rf_get_x8 ..).trans r8, (Tactic.rf_get_x9 ..).trans r9, (Tactic.rf_get_x18 ..).trans r18,
      Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., (Tactic.rf_get_x10 ..).trans h10,
      (Tactic.rf_get_x11 ..).trans h11, hHp2⟩

end B2

end Rv64mc.ProofF.Whir.Closure1
