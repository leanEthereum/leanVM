/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningT.Loop

  Two parts of `verify_stacked_opening` (66): the exit (step 89, pc 178, `exit_ok`: the epilogue from `BaseM`, the
  return with `PostT`) and the copy loop (step 46, pc 92, `loop`: `Total.loop` over `LInv`, the claims left as the
  measure), which copies each claim's value (its words at `c + 80 j + 64`, `c + 80 j + 72`) into the block from
  `alloc`, then refuses more than `512` claims (`a0 = 29`, to the exit) or goes on to `sample` (step 59, pc 118, the
  continuation `hmid` from `MInv`).

  ## Main results

  * `exit_ok`, `loop`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningT.Defs
import Rv64mc.Gen.Tmpl.Verifier.VerifyStackedOpening

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Whir.EvaluateBasisT (WeightT)
open Rv64mc.Proof.Whir.InducedWeightT (SliceN)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

/-- **The exit** (step 89): from `BaseM` at the stack pointer `top - 128`, the return with `PostT`. -/
theorem exit_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 128 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) :
    ∀ R M, (R .x2 = top + 18446744073709551488#64 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
      R .x27 = regs .x27) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 178, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hM := hB.1
  have hT := hB.2.1
  have hO := hB.2.2.1
  have hP := hB.2.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    obtain ⟨⟨s1, s2, s3, s4⟩, t1, t2, t3, t4, t5⟩ := hT
    obtain ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩ := hO
    (try rw [hre]); assumption

set_option rv_sym.heap true in
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 128 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : PreT env regs m)
    (hsl : InWin env (regs .x14) (80 * (regs .x15).toNat))
    (hsa : (regs .x14).toNat % 8 = 0) {q : Word}
    (hmid : ∀ R M, MInv env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv env ret top regs m q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env ret top regs m q) fun k R M hI ih => ?_
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hP' := PLift.up hpre
  clear hpre
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, hk1, h10, h11, h24, hB, hq0, hq1, hq8⟩ := hI
  have hBc := hB.1.2.1
  have hBn := hB.1.1.1
  have hBe := hB.1.1.2.1
  have hBL := PLift.up hB
  clear hB
  have hsw := hsl.lt
  have hge := hW.next_ge
  have hl1 : (R .x11 + 18446744073709551608#64).toNat = (R .x11).toNat - 8 :=
    Runtime.CloneT.toNat_add_neg rfl (by omega)
  have hl2 : (R .x11 + 0#64).toNat = (R .x11).toNat := by rw [BitVec.add_zero]
  have hs1 : (R .x10 + 18446744073709551608#64).toNat = (R .x10).toNat - 8 :=
    Runtime.CloneT.toNat_add_neg rfl (by omega)
  have hs2 : (R .x10 + 0#64).toNat = (R .x10).toNat := by rw [BitVec.add_zero]
  have hR := And.intro r1 (And.intro r2 (And.intro r3 (And.intro r4 (And.intro r5 (And.intro r6 (And.intro r7
    (And.intro r8 (And.intro r9 (And.intro r10 (And.intro r11 r12))))))))))
  clear r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  rv_introT hR
  rv_symT hp stop [92, 118, 178] with [hlim, hl1, hl2, hs1, hs2]
  all_goals
    have hpre := hP'.down
    have hO : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
    obtain ⟨hB', hn'⟩ := two_fresh (x := R .x10) (v1 := M.getMem (R .x11 + 18446744073709551608#64))
      (v2 := M.getMem (R .x11))
      hBL.down hO hlim (by omega) (by omega)
  · have hk0 : k ≠ 0 := by
      rintro rfl
      apply hc
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (by omega)]
      omega
    clear hc
    refine ih (k - 1) _ _ (by omega)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, hB', by omega, by rw [hn']; omega, hq8⟩
    iterate 12 exact rfl
    · show (R .x10 + 16#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x11 + 80#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · exact h24
  · have h5 := BitVec.le_def.1 hc
    refine hmid _ _
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simpa using h5, hB',
        .inr ⟨⟨.inl (by rw [hn']; omega), by omega⟩, .inl ⟨by omega, by omega⟩, hq8⟩⟩
    all_goals simp only [Tactic.rf]
  · refine exit_ok env p i L hp hk hstk hn hal hW hre _ _ ⟨⟨rfl, ?_, ?_, ?_⟩, hB'⟩
    all_goals simp only [Tactic.rf]

end Rv64mc.Proof.Whir.VerifyStackedOpeningT
