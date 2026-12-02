/-
  Rv64mcFaithful.ProofF.Transcript.Duplex.Head

  `Sponge::duplex`'s entry (labels 0 to 15): the prologue's saves, `memcpy` of the state's 200 bytes to the buffer at
  `sp`, `memset` of its first 128, to label 16 with `Filled` (`head`). The buffer's lanes are read off the two
  callees' byte postconditions by `filled_lanes`.

  ## Main results

  * `filled_lanes`, `head`
-/

import Rv64mcFaithful.ProofF.Transcript.Duplex.Defs

namespace Rv64mc.ProofF.Transcript.Duplex

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.Proof.Transcript (add_ofNat_lit slot_toNat getMem_of_zero_bytes)
open Rv64mc.ProofF.Shared (MemcpyGH MemsetGH)
open Rv64mc.GenF.Verifier.Transcript.Sponge.Duplex (Link tmpl)

/-- **The buffer after the copy and the fill**: `200` bytes from `s` copied to `d`, then the first `128` zeroed and
the rest kept, so lane `k` is zero below `16` and `s`'s word `k` from there. -/
theorem filled_lanes {M0 m1 m2 : MachineState} {d s : Word} {ws : List Word} (hd : d.toNat % 8 = 0)
    (hs : s.toNat % 8 = 0) (hdn : d.toNat + 200 < 2 ^ 64) (hsn : s.toNat + 200 < 2 ^ 64)
    (hcp : ∀ k < 200, m1.getByte (d + BitVec.ofNat 64 k) = M0.getByte (s + BitVec.ofNat 64 k))
    (hz : ∀ k < 128, m2.getByte (d + BitVec.ofNat 64 k) = 0#8)
    (hkp : ∀ k, 128 ≤ k → k < 200 → m2.getByte (d + BitVec.ofNat 64 k) = m1.getByte (d + BitVec.ofNat 64 k))
    (hw : ∀ k, 16 ≤ k → k < 25 → M0.getMem (s + BitVec.ofNat 64 (8 * k)) = ws.getD k 0) :
    ∀ k < 25, m2.getMem (d + BitVec.ofNat 64 (8 * k)) = if k < 16 then 0#64 else ws.getD k 0 := by
  intro k hk
  have hd8 : (d + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
  split_ifs with h16
  · exact getMem_of_zero_bytes hd8 fun j hj => by rw [add_ofNat_lit]; exact hz _ (by omega)
  · rw [← hw k (by omega) hk]
    refine Proof.Transcript.getMem_of_bytes hd8 (by rw [toNat_add_ofNat (by omega)]; omega) fun j hj => ?_
    rw [add_ofNat_lit, add_ofNat_lit, hkp _ (by omega) (by omega)]
    exact hcp _ (by omega)

set_option rv_sym.heap true in
/-- **The prologue, `memcpy` and `memset`** (labels 0 to 15): to label 16 with `Filled`. -/
theorem head {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC needS : Nat} (hcpy : MemcpyGH env p L.memcpy.idx needC)
    (hset : MemsetGH env p L.memset.idx needS) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {r : Model.SpongeRust} (h1 : regs .x1 = ret) (h2 : regs .x2 = top)
    (C : Ctx env top (regs .x10) m) (hroom : env.stackLimit.toNat + (224 + max needC needS) ≤ top.toNat)
    (hst : env.Static m) (hs : SpongeAt m (regs .x10) r)
    (hk : ∀ R M, Filled env ret top regs m r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 32, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  have hW := C.win
  have hal := C.al
  have haal := C.aal
  have hsep := C.sep
  have hhi := C.hi
  have hdw := C.dw
  have hmax := Nat.le_max_left needC needS
  have hmax' := Nat.le_max_right needC needS
  have hR : regs .x1 = ret ∧ regs .x2 = top := ⟨h1, h2⟩
  rv_introT hR
  rv_symTH hp stop [32] with [hL] using [hcpy, hset]
  · have ha24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    have e224 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := slot_toNat (by decide) (by omega) (by decide)
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    rw [ha24, e224, show (200#64 : Word).toNat = 200 from rfl]
    refine .inr ⟨?_, ?_⟩
    · rw [inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  · have ha24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    have e224 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := slot_toNat (by decide) (by omega) (by decide)
    have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := slot_toNat (by decide) (by omega) (by decide)
    have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := slot_toNat (by decide) (by omega) (by decide)
    have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := slot_toNat (by decide) (by omega) (by decide)
    simp only [StackW, e224, show (200#64 : Word).toNat = 200 from rfl, show (128#64 : Word).toNat = 128 from rfl,
      not_or, not_and, not_lt] at hret1_14 hret2_14 hret1_16 hret1_17 hret2_16 hret2_17
    have hM0 : ∀ b : Word, (top.toNat ≤ b.toNat ∨ b.toNat < top.toNat - 24) →
        (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
          (top + 18446744073709551592#64) (regs .x9)).getMem b = m.getMem b := fun b hb => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hm2 : ∀ b : Word, (b.toNat < env.stackLimit.toNat ∨ top.toNat - 24 ≤ b.toNat) →
        m2.getMem b = (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
          (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem b := fun b hb => by
      rw [hret2_14 b ⟨fun h => by omega, fun h => by omega⟩, hret1_14 b ⟨fun h => by omega, fun h => by omega⟩]
    have ek : ∀ k < 200, (top + 18446744073709551392#64 + BitVec.ofNat 64 k).toNat = top.toNat - 224 + k :=
      fun k hk => by rw [toNat_add_ofNat (by omega), e224]
    refine hk _ _ ⟨⟨?_, ?_, ?_, ?_, hret2_15, ?_⟩, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · rw [hm2 _ (by omega)]
      simp (disch := decide) only [Proof.Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rw [hm2 _ (by omega)]
      simp (disch := decide) only [Proof.Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rw [hm2 _ (by omega)]
      simp only [MachineState.getMem_setMem_eq]
    · intro b hb
      simp only [StackW, spongeW, GenF.Layouts.Sponge.byteSize, not_or, not_and, not_lt] at hb
      rw [hm2 _ (by omega), hM0 _ (by omega)]
    · rw [hret2_18, hret1_18]
      simp only [MachineState.code_setMem]
    · refine hs.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun b hb => ?_
      unfold InRange at hb
      simp only [Layouts.Sponge.byteSize] at hb
      rw [hm2 _ (by omega), hM0 _ (by omega)]
    · refine filled_lanes (d := top + 18446744073709551392#64) (s := regs .x10 + 24#64)
        (by rw [e224]; omega) (by rw [ha24]; omega) (by rw [e224]; omega) (by rw [ha24]; omega) hret1_16
        (fun k hk => hret2_16 k hk) (fun k h1 h2 => hret2_17 _ (fun _ => by rw [ek k (by omega)]; omega)
          fun _ => by rw [ek k (by omega)]; omega) fun k h1 h2 => ?_
      rw [hM0 _ (by rw [toNat_add_ofNat (by omega), ha24]; omega)]
      have hw := hs.state.2 k (by rw [hs.inv.1]; exact h2)
      rw [List.getD_eq_getElem _ _ (by rw [hs.inv.1]; exact h2), ← hw]

end Rv64mc.ProofF.Transcript.Duplex
