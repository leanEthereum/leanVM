/-
  Rv64mcFaithful.ProofF.Transcript.Duplex.Tail

  `Sponge::duplex`'s end (labels 50 to 63): `keccak_f` of the buffer at `sp`, `memcpy` of the permuted lanes back to
  the state, the count of waiting scalars cleared, the saved registers restored and the return, with the sponge
  `r.duplex` (`tail`). The ground challenge's three words lie before the state, so neither callee writes them.

  ## Main results

  * `tail`
-/

import Rv64mcFaithful.ProofF.Transcript.Duplex.Defs

namespace Rv64mc.ProofF.Transcript.Duplex

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.Proof.Transcript (slot_toNat)
open Rv64mc.ProofF.Shared (MemcpyGH KeccakFC)
open Rv64mc.GenF.Verifier.Transcript.Sponge.Duplex (Link tmpl)

set_option rv_sym.heap true in
/-- **The permutation, the copy back and the return** (labels 50 to 63): from `Laned` to the contract's
postcondition. -/
theorem tail {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC needK : Nat} (hcpy : MemcpyGH env p L.memcpy.idx needC)
    (hkf : KeccakFC env p L.keccakF.idx needK) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {r : Model.SpongeRust} (h2 : regs .x2 = top)
    (C : Ctx env top (regs .x10) m) (hroom : env.stackLimit.toNat + (224 + max needC needK) ≤ top.toNat)
    (hk : ∀ r' m', HoldsTH.post env (fun regs _ _ m' => SpongeAt m' (regs .x10) r.duplex)
      (fun regs _ a => StackW env (regs .x2) (spongeW (regs .x10)) a) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState} (hI : Laned env ret top regs m r R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨s1, s8, s9, hF, hst, hcode⟩, r2, r8, r9, ⟨q18, q19, q20, q21, q22, q23, q24, q25, q26, q27⟩, hs,
    hl⟩ := hI
  have hW := C.win
  have hal := C.al
  have haal := C.aal
  have hsep := C.sep
  have hhi := C.hi
  have hdw := C.dw
  have hmax := Nat.le_max_left needC needK
  have hmax' := Nat.le_max_right needC needK
  have e224 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := slot_toNat (by decide) (by omega) (by decide)
  have hlen : (Model.duplexLanes r).length = 25 := by rw [Model.duplexLanes_length, hs.inv.1]
  have hWA : WordsAt M (top + 18446744073709551392#64) (Model.duplexLanes r) :=
    ⟨by rw [e224, hlen]; omega, fun k hk => by
      rw [← List.getD_eq_getElem _ 0 hk]; exact hl k (by rw [hlen] at hk; exact hk)⟩
  have ha24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have ha320 : (regs .x10 + 320#64).toNat = (regs .x10).toNat + 320 := toNat_add_ofNat (by omega)
  have hR : R .x2 = top + 18446744073709551392#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x10 + 24#64 :=
    ⟨r2, r8, r9⟩
  rv_introT hR
  rv_symTH hp stop [] with [hL] using [hcpy, hkf (Model.duplexLanes r)]
  · rw [e224, show (200#64 : Word).toNat = 200 from rfl, show (top.toNat - 224) / 8 * 8 = top.toNat - 224 by omega]
    refine .inr ⟨?_, .inr (le_refl _)⟩
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    rw [show (top.toNat - 224 + 200 + 7) / 8 * 8 - (top.toNat - 224) = 200 by omega, inWindow_iff, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · exact ⟨rfl, s8, s9, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27⟩
  · intro b hb
    simp only [StackW, spongeW, GenF.Layouts.Sponge.byteSize, h2, not_or, not_and, not_lt] at hb
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ha320]; omega)), hret2_14 b ?_, hret1_14 b ?_,
      hF b ?_]
    · simp only [StackW, spongeW, GenF.Layouts.Sponge.byteSize, not_or, not_and, not_lt]; omega
    · simp only [StackW, Shared.stateW, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e224, not_or,
        not_and, not_lt]
      omega
    · simp only [StackW, e224, ha24, show (200#64 : Word).toNat = 200 from rfl, not_or, not_and, not_lt]
      omega
  · have hgw : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 →
        (m2.setMem (regs .x10 + 320#64) 0#64).getMem b = M.getMem b := fun b hb1 hb2 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ha320]; omega)), hret2_14 b ?_, hret1_14 b ?_]
      · simp only [StackW, Shared.stateW, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e224, not_or,
          not_and, not_lt]
        omega
      · simp only [StackW, e224, ha24, show (200#64 : Word).toNat = 200 from rfl, not_or, not_and, not_lt]
        omega
    have hl25 := (Model.duplex_inv r hs.inv).1
    simp only [Model.SpongeRust.duplex] at hl25
    refine ⟨hs.aligned, Model.duplex_inv r hs.inv, ?_, fun k hk => by simp at hk, ?_, ?_⟩
    · have hw2 : WordsAt m2 (regs .x10 + 24#64) (Model.keccakFRust (Model.duplexLanes r)) :=
        Proof.Transcript.WordsAt.of_copy hret1_16 (by rw [ha24]; omega) (by rw [e224]; omega)
          (by rw [ha24, hl25]; omega) fun k hk => hret2_16 k (by rw [hl25] at hk; exact hk)
      simp only [Layouts.Sponge.state, Model.SpongeRust.duplex]
      refine hw2.keep fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
      unfold InRange at hb
      rw [ha24, hl25] at hb
      rw [ha320]
      omega
    · simp only [Layouts.Sponge.n_pending, Model.duplex_nPending]
      exact MachineState.getMem_setMem_eq
    · have hg := hs.ground
      simp only [Layouts.Sponge.ground, Model.duplex_ground] at hg ⊢
      refine Proof.Transcript.OptionEAt.congr hg fun k hk => ?_
      have hk' : (regs .x10 + BitVec.ofNat 64 0 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := by
        rw [BitVec.add_zero, toNat_add_ofNat (by omega)]
      exact hgw _ (by omega) (by omega)

end Rv64mc.ProofF.Transcript.Duplex
