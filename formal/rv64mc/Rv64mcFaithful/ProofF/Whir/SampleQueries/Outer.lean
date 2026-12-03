/-
  Rv64mcFaithful.ProofF.Whir.SampleQueries.Outer

  `sample_queries`' outer loop body (labels 78 to 104): the inlined `Sponge::sample` (the ground taken where it is
  `Some`, its tag stored `None`; else `Sponge::duplex` and the state's first two lanes), the count checked against
  the positions so far (the exits there are unreachable: `k < count`), the inner loop's registers, to its head
  (label 105, `II` at shift `0`): the Model's outer step (`loop_step`) with the sample.

  ## Main results

  * `ground_tag`, `outer`
-/

import Rv64mcFaithful.ProofF.Whir.SampleQueries.Frame
import Rv64mcFaithful.ProofF.Whir.SampleQueries.Sponge
import Rv64mcFaithful.ProofF.Whir.SampleQueries.Fin
import Rv64mcFaithful.ProofF.Whir.SampleQueries.Depth
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.GenF.Verifier.Whir.SampleQueries (Link tmpl)

/-- The ground's tag word's low bit is set exactly where the ground is `Some`. -/
theorem ground_tag {M : MachineState} {a : Word} {s : Model.SpongeRust} (hS : SpongeAt M a s) :
    (M.getMem a &&& 1#64 = 0#64 → s.ground = none) ∧
      (¬M.getMem a &&& 1#64 = 0#64 → ∃ c, s.ground = some c) := by
  cases hg : s.ground with
  | none => exact ⟨fun _ => rfl, fun h => absurd (by rw [tag_none hS hg]; rfl) h⟩
  | some c => exact ⟨fun h => absurd h (by rw [(tag_some hS hg).1]; decide), fun _ => ⟨c, rfl⟩⟩

theorem with_none {s : Model.SpongeRust} (h : s.ground = none) : { s with ground := none } = s := by
  cases s; simp_all

/-- `count` against `k` as words, `k < count < 2^60`. -/
theorem cnt_lt {c : Word} {k : Nat} (hk : k < c.toNat) : BitVec.ofNat 64 k < c := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := c.isLt; omega)]; exact hk

-- the side goals' closers are one `first` list over every goal of the executor run: each alternative is used
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The outer loop's body**, from its head with `k` positions to the inner loop's head. -/
theorem outer {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (E : Ent env p i L needD t live τ Q ret top rest regs m) {P : Word} {d k : Nat}
    (h210 : ∀ R M, II env t live τ top ret regs m P d k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OI env t live τ top ret regs m P d k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 156, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstop := E.hstop
  have hstk := E.stk
  obtain ⟨h2, h8, h19, h20, h23, h27, h14, hK, ⟨h', hA, hfr, hstb⟩, hlog, hlt, hk, hLoc, r, tc, F, hr, hF, hRes,
    hSp, hrun⟩ := hI
  have hK' := hK
  obtain ⟨-, -, hst, hcd⟩ := hK'
  have hl2 := hLoc.2.2.1
  have hl1 := hLoc.2.1
  have wf := hw.winFacts
  unfold WinFacts at wf
  obtain ⟨-, -, -, hS0, -, hd0, -⟩ := E.pre
  have hwh := sponge_where hS0 (E.sp ▸ hd0)
  have ha8 := hS0.aligned
  simp only [spg, spongeAddr, GenF.Layouts.Transcript.sponge, BitVec.add_zero, Rv64mc.Layouts.Sponge.byteAlign]
    at hwh ha8
  have ea : ∀ c, c ≤ 328 → (regs .x11 + BitVec.ofNat 64 c).toNat = (regs .x11).toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  have hwin : ∀ c, c ≤ 320 → inWindow (regs .x11 + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    inWindow_iff.2 (by rw [ea c (by omega)]; omega)
  have hwin0 : inWindow (regs .x11) 8 = true := inWindow_iff.2 (by omega)
  have hd64 : d < 64 := by
    have := eq_two_pow (by rw [← Model.log2StrictRust_eq]; exact hlog)
    have hl := (regs .x12).isLt
    by_contra hc
    have : 2 ^ 64 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hd := E.hdup tc.sponge
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h20 (And.intro h23 (And.intro h27 h14)))))
  rv_introT hR
  rv_symTH hp stop [210, 280] with [hL] using [hd]
  all_goals try first
    | (rw [hl2]; exact hwin 8 (by omega))
    | (rw [hl2]; exact hwin 16 (by omega))
    | (rw [hl2]; exact hwin 24 (by omega))
    | (rw [hl2]; exact hwin 32 (by omega))
    | (rw [hl2]; exact hwin0)
    | (rw [hl2]; exact WindowsH.noCodeAt_of_code hw hcd hwin0 (by decide))
    | (rw [hl2, ea 8 (by omega)]; omega)
    | (rw [hl2, ea 16 (by omega)]; omega)
    | (rw [hl2]; omega)
  all_goals have hk' := cnt_lt hk
  all_goals have F1 : FrameW (fun x => x = regs .x11) M (M.setMem (regs .x11) 0#64) := (FrameW.refl _ _).setMem rfl
  all_goals obtain ⟨K1, A1, L1, R1⟩ :=
              sponge_frame E F1 (fun x hx => .inr ⟨by subst hx; omega, by subst hx; omega⟩) hK
                (EnvH.static_setMem hst (by omega)) (by simp only [MachineState.code_setMem]) hA hLoc hRes (by omega)
  all_goals have hS1 := ground_none hSp
  all_goals rw [spg_eq] at hS1
  · -- `duplex`'s precondition: the ground is `None`
    rw [hl2]
    rwa [with_none ((ground_tag hSp).1 hc)] at hS1
  all_goals try (exfalso; rw [hl1] at hc; simp only [BitVec.lt_def, BitVec.le_def] at hc hk'; omega)
  all_goals have x21 : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := BitVec.eq_of_toNat_eq (by
    rw [toNat_shl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat]; omega)
  all_goals obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  · -- the ground `None`: `duplex`, then the state's first two lanes
    have hg := (ground_tag hSp).1 hc_1
    rw [with_none hg] at hS1
    simp only [hl2] at hret1_14 hret1_16 hret1_17 ⊢
    obtain ⟨K2, A2, L2, R2⟩ := sponge_frame E hret1_14 (fun x hx => by
        rcases hx with h | h
        · exact .inl ⟨h.1, by rw [toNat_neg (k := 176) rfl (by omega)] at h; omega⟩
        · exact .inr (by simpa using h))
      K1 hret1_15 hret1_17 A1 L1 R1 (by omega)
    obtain ⟨c0e, c1e⟩ := lanes01 hret1_16
    refine h210 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl1, x21, by rw [spg_eq, Tactic.rf_get_x14], K2,
      ⟨h', A2, hfr, hstb⟩, hlog,
      hlt, hk, L2, _, _, 0, r, { tc with sponge := tc.sponge.duplex }, F', (regs .x13).toNat, rfl, rfl, rfl, rfl,
      by rw [Tactic.rf_get_x22, Nat.zero_add], hr, by omega, by omega, by omega, R2, by rw [spg_eq]; exact hret1_16, ?_⟩
    simp only [Tactic.rf_get_x25, Tactic.rf_get_x18]
    rw [hrun, Rv64mc.Proof.Whir.SampleQueriesP.loop_step (by omega), c0e, c1e]
    simp [Model.SpongeRust.sample, hg, Model.sampleWord, Model.challengeRust, Model.limbs_ofLimbsW, word]
  · -- the ground `Some c`: taken
    obtain ⟨c, hgc⟩ := (ground_tag hSp).2 hc_1
    obtain ⟨-, t8, t16⟩ := tag_some hSp hgc
    rw [spg_eq] at t8 t16
    simp only [hl2] at ⊢
    refine h210 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, by first | exact hl1 | exact L1.2.1, x21,
      by rw [spg_eq, Tactic.rf_get_x14, MachineState.getMem_setMem_eq], K1,
      ⟨h', A1, hfr, hstb⟩, hlog, hlt, hk, L1, _, _, 0, r, { tc with sponge := { tc.sponge with ground := none } },
      F', (regs .x13).toNat, rfl, rfl, rfl, rfl, by rw [Tactic.rf_get_x22, Nat.zero_add], hr, by omega, by omega,
      by omega, R1,
      by rw [spg_eq]; exact hS1, ?_⟩
    simp only [Tactic.rf_get_x25, Tactic.rf_get_x18]
    rw [hrun, Rv64mc.Proof.Whir.SampleQueriesP.loop_step (by omega), t8, t16]
    simp [Model.SpongeRust.sample, hgc, Model.sampleWord, word]

end Rv64mc.ProofF.Whir.SampleQueries
