/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Tail2

  `verify_keccak`'s inputs' check (label 573: `dot` of the row and the slices, `E::mul`, the comparison) and its
  `Err` (label 532).
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Tail

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option rv_sym.heap true in
/-- The inputs' mismatch (label 532): its word into the result, to the epilogue. -/
theorem e532 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1064, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  exact hfin _ _ ⟨rfl, tag_fin (res_k (k := 8) hB hC hlim (by omega) _) hC hlim⟩

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} in
/-- **`TB` kept** by a memory agreeing on the frame's words from `sp` to `sp + 0x160`, with `NEXT` no lower and the
    registers it names kept. -/
theorem tb_keep {R R' : Reg → Word} {X : MachineState} (hT : TB env ret top regs m R M)
    (hB : BaseM env ret top regs m X) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
      X.getMem (top + e) = M.getMem (top + e))
    (e2 : R' .x2 = R .x2) (e26 : R' .x26 = R .x26) (e21 : R' .x21 = R .x21) (e18 : R' .x18 = R .x18)
    (e24 : R' .x24 = R .x24) (e19 : R' .x19 = R .x19) (e20 : R' .x20 = R .x20) :
    TB env ret top regs m R' X := by
  obtain ⟨h2, h40, h10, hcl, hout, hlo, hsl, hv, -⟩ := hT
  have k : ∀ e : Word, 18446744073709549072 ≤ e.toNat ∧ e.toNat ≤ 18446744073709549416 →
      X.getMem (top + e) = M.getMem (top + e) := fun e h => hk e h.1 h.2
  refine ⟨e2.trans h2, by rw [k _ (by decide)]; exact h40, by rw [k _ (by decide)]; exact h10, ?_, ?_, ?_, ?_, ?_,
    hB⟩
  · refine claimT_keep hcl hn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
      exact k _ (by decide)
  · rw [k _ (by decide), k _ (by decide), k _ (by decide)]
    exact hout.imp id fun h => h.mono hn
  · obtain ⟨x, hx⟩ := hlo; exact ⟨x, by rw [e26, e21]; exact hx.mono hn⟩
  · obtain ⟨x, hx⟩ := hsl; exact ⟨x, by rw [e18, e24]; exact hx.mono hn⟩
  · rw [e19, e20, k _ (by decide)]; exact hv.mono hn

set_option rv_sym.heap true in
/-- **The inputs' check (label 573)**: `dot` of the row (`sp + 0x160`) and the slices, `E::mul`, the comparison
    with the opened value: equal (543) or the mismatch (532). -/
theorem pD (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needM : Nat} (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hne : NeSpecT env p L.dot.idx needD)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1064, ret, top⟩ :: rest, R, M⟩)
    (h543 : ∀ R M, TB env ret top regs m R M ∧ R .x8 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1146, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hT
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hdt' := dt2_sealed (ret := ret) (regs := regs) (m := m) hdt hne hlim
  have hR : R .x2 = top + 18446744073709549072#64 := hT.1
  have hB := hT.2.2.2.2.2.2.2.2
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up hT
  clear hT hB
  rv_introT hR
  rv_symT hp stop [1064, 1086] with [hL, hlim] using [hdt', hmul]
  · unfold Dt2Pre DtPre
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    obtain ⟨-, -, -, -, -, -, -, ⟨hb, hl, -⟩, hB⟩ := hX.down
    by_cases h0 : (M.getMem (top + 18446744073709549120#64)).toNat = 0
    · refine .inr ⟨trivial, fun h => ?_⟩
      rw [h] at h0; exact absurd h0 (by decide)
    · have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e : (top + 18446744073709549424#64).toNat = top.toNat - 2192 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h64 : (64#64 : Word).toNat = 64 := rfl
      rcases hb with hb | ⟨hge, hlv, hal⟩
      · omega
      unfold Env.Live at hlv
      have hlay := env.layout
      refine .inl ⟨trivial, ⟨.inr (by omega), by omega⟩, ⟨.inl (by omega), by omega⟩, .inr ⟨.inr ⟨by omega, ?_⟩,
        by omega⟩, .inr ⟨.inl ⟨hge, by omega⟩, hal⟩, hB⟩
      have := hW.top_le
      omega
  all_goals
    obtain ⟨h2, h40, h10, hcl, hout, hlo, hsl, hv, hB⟩ := hX.down
    unfold TrPost at hret1_16
    obtain ⟨b1, f1⟩ := hret1_16
    obtain ⟨b2, k2⟩ := base_none b1 hlim hret2_14 hret2_18 hret2_15 keep2_1
    have hn : (env.next M).toNat ≤ (env.next m2).toNat := hret1_14.1.trans hret2_14.1
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → m2.getMem (top + e) = M.getMem (top + e) := fun e h => by
      have := e.isLt
      have ee : (top + e).toNat = top.toNat + e.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
      rw [k2 _ (.inr (by omega)), f1 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
  · exact herr _ _ ⟨⟨rfl, h40, rfl⟩, b2⟩
  · exact h543 _ _ ⟨tb_keep ⟨h2, h40, h10, hcl, hout, hlo, hsl, hv, hB⟩ b2 hn (fun e h1 _ => rd e h1) h2.symm rfl rfl
      rfl rfl rfl rfl, h40⟩
  · exact herr _ _ ⟨⟨rfl, h40, rfl⟩, b2⟩

end Rv64mc.Proof.Keccak.VerifyKeccakT
