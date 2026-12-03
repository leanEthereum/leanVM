/-
  Rv64mcFaithful.ProofF.Whir.SampleQueries.Chunk

  `sample_queries`' inner loop's first half (labels 105 to 110 and 124 to 129): the chunk `word >> sh` from the
  sample's two limbs (`shr128`'s two cases, `SampleQueriesP.chunk_lo`, `chunk_hi`), and the push's capacity check,
  whose `grow_one` branch is unreachable (`k < count = cap`), to label 111 (`IJ`).

  ## Main definitions

  * `IJ`

  ## Main results

  * `chunk`
-/

import Rv64mcFaithful.ProofF.Whir.SampleQueries.Outer

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.GenF.Verifier.Whir.SampleQueries (Link tmpl)

/-- **At label 111** (the push): as `II` but the shift, with the chunk in `s8` (masked by `s3`, it is the Model's). -/
def IJ (env : EnvH) (t : Model.TState) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (P : Word) (d k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551440#64 ∧ R .x8 = BitVec.ofNat 64 d ∧
    R .x19 = regs .x12 + 18446744073709551615#64 ∧ R .x20 = P ∧ R .x23 = 129#64 ∧ R .x27 = BitVec.ofNat 64 k ∧
    R .x9 = regs .x13 ∧ R .x21 = BitVec.ofNat 64 (8 * k) ∧
    R .x14 = M.getMem (spg regs) ∧ Kp env live top ret regs m M ∧ Hb env live τ regs m P M ∧
    Model.log2StrictRust (regs .x12) = some d ∧ (regs .x13).toNat < 2 ^ 60 ∧ k < (regs .x13).toNat ∧
    Loc top regs P k M ∧
    ∃ (c0 c1 : Word) (sh : Nat) (r : List Word) (tc : Model.TState) (F G : Nat),
      R .x25 = c0 ∧ R .x18 = c1 ∧ R .x26 = c1 <<< 1 ∧ R .x22 = BitVec.ofNat 64 (sh + d) ∧
      (regs .x12 + 18446744073709551615#64) &&& R .x24 =
        ((word c0 c1 >>> (sh % 128)).setWidth 64 &&& (regs .x12 - 1#64)) ∧
      r.length = k ∧ sh + d ≤ 128 ∧ (regs .x13).toNat ≤ G + k ∧
      (regs .x13).toNat ≤ F + k + 1 ∧ Res P r M ∧ Rv64mc.Spec.Transcript.SpongeAt M (spg regs) tc.sponge ∧
      (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t =
        (Model.sampleQueriesLoop (regs .x12) d (regs .x13).toNat F
          (Model.queryChunks (word c0 c1) (regs .x12) d (regs .x13).toNat G sh r)).run tc

set_option rv_sym.heap true in
/-- **The chunk** (labels 105 to 110, 124 to 129), from the inner loop's head to the push. -/
theorem chunk {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (E : Ent env p i L needD t live τ Q ret top rest regs m) {P : Word} {d k : Nat}
    (h222 : ∀ R M, IJ env t live τ top ret regs m P d k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, II env t live τ top ret regs m P d k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  obtain ⟨h2, h8, h19, h20, h23, h27, h9, h21, h14, hK, hHb, hlog, hlt, hk, hLoc, c0, c1, sh, r, tc,
    F, G, h25, h18, h26, h10, h22, hr, hsh, hG, hF, hRes, hSp, hrun⟩ := hI
  have hl3 := hLoc.2.2.2.1
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h20 (And.intro h23 (And.intro h27 (And.intro h9
    (And.intro h21 (And.intro h14 (And.intro h25 (And.intro h18 (And.intro h26 (And.intro h10 h22))))))))))))
  rv_introT hR
  rv_symTH hp stop [222] with [hL]
  all_goals try (exfalso; rw [hl3] at hc; have := congrArg BitVec.toNat hc
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (regs .x13).isLt; omega)] at this; omega)
  all_goals
    apply h222
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hK, hHb, hlog, hlt, hk, hLoc, c0, c1, sh, r, tc, F, G,
      rfl, rfl, rfl, rfl, ?_, hr, hsh, hG, hF, hRes, hSp, hrun⟩
    rw [Tactic.rf_get_x24]
  · exact Rv64mc.Proof.Whir.SampleQueriesP.chunk_lo (c0 := c0) (c1 := c1) (bl := regs .x12) (sh := sh) (by omega) hc_1
  · exact Rv64mc.Proof.Whir.SampleQueriesP.chunk_hi (c0 := c0) (c1 := c1) (bl := regs .x12) (sh := sh) (by omega) hc_1

end Rv64mc.ProofF.Whir.SampleQueries
