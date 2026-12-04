import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17c

/-!
# A16: the final checks (labels 1719 to 1803), partial

From C12 the transcript's `checked` byte is tested at 1719: unchecked, the run goes to C14 with the words still owned
(`a16_unc`). The checked paths (C13 at check 0, the checks' loop, the words' free and the mismatch exit) are not
here yet.
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

section FN

variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {wp : Option Reg}
  {δ : Nat} {t' : Model.TState} {r : Reg → Word} {M : MachineState}

/-- **`FN` at a larger budget.** -/
theorem fn_mono {δ' : Nat} (h : FN X cfg sc ℓ s c al rs sub F wo wp δ t' r M) (hd : δ ≤ δ') :
    FN X cfg sc ℓ s c al rs sub F wo wp δ' t' r M := by
  obtain ⟨hsub, hℓ, ⟨bRd, bSub, bFo, bQ, bWd, ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hA, hp, hn, hhi⟩,
    hTr⟩, more⟩, rest⟩ := h
  exact ⟨hsub, hℓ, ⟨bRd, bSub, bFo, bQ, bWd, ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hV, hLc,
    ⟨g, lv, hA, hp, hn, by omega⟩, hTr⟩, more⟩, rest⟩

/-- **`FN` under registers that agree on the ones it reads** (`x2`, `x8`, `x20`, `x24`, `x26`, `x27`). -/
theorem fn_regs {r' : Reg → Word} (h : FN X cfg sc ℓ s c al rs sub F wo wp δ t' r M) (e2 : r' .x2 = r .x2)
    (e8 : r' .x8 = r .x8) (e20 : r' .x20 = r .x20) (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26)
    (e27 : r' .x27 = r .x27) (hwp : wp = some .x20 ∨ wp = none) :
    FN X cfg sc ℓ s c al rs sub F wo wp δ t' r' M := by
  obtain ⟨hsub, hℓ, ⟨bRd, bSub, bFo, bQ, bWd, ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, ⟨hFr, hV2⟩, hLc, hHp, hTr⟩, hRd,
    hSb, ⟨hFo, hx8⟩, ⟨qc, r27, hQ⟩, hW⟩, rest⟩ := h
  refine ⟨hsub, hℓ, ⟨bRd, bSub, bFo, bQ, bWd, ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, ⟨⟨e2.trans hFr.1, hFr.2⟩, hV2⟩,
    hLc, hHp, hTr⟩, hRd, hSb, ⟨by rw [e24]; exact hFo, e8.trans hx8⟩, ⟨qc, e27.trans r27, by rw [e26]; exact hQ⟩,
    ?_⟩, rest⟩
  rcases hW with hW | ⟨cap, h1, h2⟩
  · exact .inl hW
  · refine .inr ⟨cap, h1, ?_⟩
    rcases hwp with rfl | rfl
    · show BodyAtH _ _ M cap (r' .x20) F.words bWd
      rw [e20]; exact h2
    · exact h2

end FN

/-! ## The Model: unchecked, the checks are skipped -/

theorem wc_unc {t : Model.TState} {b : Model.TM Unit} (hck : t.checked = false) :
    (Model.TM.whenChecked b).run t = some ((), t) := by
  simp only [Model.TM.whenChecked, StateT.run_bind]
  rw [show Model.TM.checked.run t = some (t.checked, t) from rfl, hck]
  rfl

section Model

variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {t' : Model.TState}

theorem rest_unc (hR : Rest X (afterMerkleOf X cfg sc ℓ s c al rs sub F) t') (hck : t'.checked = false) :
    Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t' := by
  unfold Rest at hR ⊢
  rw [hR]
  simp only [afterMerkleOf, afterMerkleF, StateT.run_bind]
  rw [wc_unc hck]
  rfl

theorem prest_unc (hP : PRest X (afterMerkleFailOf X cfg sc ℓ s c al rs sub F) t') (hck : t'.checked = false) :
    PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t' := by
  unfold PRest afterMerkleFailOf afterMerkleFFail Then at hP
  unfold PRest
  rw [hP]
  constructor
  · rintro (⟨h, -⟩ | ⟨a, t'', h1, h2⟩)
    · rw [hck] at h; cases h
    · rw [wc_unc hck] at h1
      cases h1
      exact h2
  · exact fun h => .inr ⟨(), t', wc_unc hck, h⟩

end Model

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **Labels 1719 to 1720, unchecked**: the `checked` byte is `0`, to C14 with the words owned. -/
theorem a16_unc {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    (k14 : ∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : C12At X cfg sc ℓ s c al rs sub F t' r M)
    (hck : t'.checked = false) :
    AtV p i Q ret top rest 3438 r M := by
  obtain ⟨hXe, Fx, hEn, -⟩ := hH
  subst hXe
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  have hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000 := by
    have := hwf; constructor <;> omega
  have hTw := trbyte_win hP hlo (by have := hwf; omega) hwin
  obtain ⟨hFN, -, -, -, r21, r23, r25, hR, hPR⟩ := hC
  obtain ⟨-, -, ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, hTr⟩, -⟩, -⟩ := id hFN
  have hp := Fx.hp
  have hL := Fx.hL
  have stash := Stash.mk (And.intro hFN (And.intro hR (And.intro hPR (And.intro hTr k14))))
  clear hFN hR hPR k14
  have hR' := And.intro r25 r23
  unfold AtV
  rv_introT hR'
  rv_symTH hp stop [3608, 3442] with [hL] using []
  all_goals obtain ⟨hFN, hR, hPR, hTr, k14⟩ := stash.out
  · refine k14 _ _ _ ⟨fn_regs (fn_mono (by rw [hck]; exact hFN) (Nat.le_add_right _ _)) (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..) (.inl rfl), ?_, .inl hck, (Tactic.rf_get_x21 ..).trans r21, Tactic.rf_get_x23 ..,
      Tactic.rf_get_x25 .., rest_unc hR hck, prest_unc hPR hck⟩
    simp only [hck, Bool.false_eq_true, ↓reduceIte, Tactic.rf_get_x19]
    exact ‹BitVec.zeroExtend 64 (M.getByte (X.regs .x10 + 352#64)) = 0#64›
  · exact absurd ((checked_zero hTr).2 hck) ‹¬BitVec.zeroExtend 64 (M.getByte (X.regs .x10 + 352#64)) = 0#64›

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a16_unc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a16_unc

end Rv64mc.ProofF.Whir.StackedOpening
