/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Tail

  `verify_keccak`'s last parts, from the slices' `next_scalars` (label 512) to the epilogue (label 65).
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.TailBase
import Rv64mc.Gen.Tmpl.Verifier.Keccak.VerifyKeccak

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} in
/-- **The niche `-1` stored into the result's first word**: `BaseM` kept, `ResOk` vacuous. -/
theorem tag_fin (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem (regs .x10) 18446744073709551615#64) ∧
      ResOk env (M.setMem (regs .x10) 18446744073709551615#64) (regs .x10) := by
  have hl := hC.wS.lt
  refine ⟨(base_res hB hC hlim (Nat.le_refl _) (by omega)).1, fun h => absurd MachineState.getMem_setMem_eq h⟩

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} in
/-- **A word stored into the result at `+ k`.** -/
theorem res_k (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) {k : Nat} (hk : k + 8 ≤ 88) (v : Word) :
    BaseM env ret top regs m (M.setMem (regs .x10 + BitVec.ofNat 64 k) v) := by
  have hl := hC.wS.lt
  have e : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
  exact (base_res hB hC hlim (by omega) (by omega)).1

set_option rv_sym.heap true in
/-- `Err` of `next_scalars` or `multilinear_eval` (label 529): its words into the result, to the epilogue. -/
theorem e529 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ M.getMem (top + 18446744073709549136#64) = regs .x10) ∧
      BaseM env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1058, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  rv_symT hp stop [130] with [hlim]
  rw [hR_2]
  exact hfin _ _ ⟨rfl, tag_fin (res_k (k := 16) (res_k (k := 8) hB hC hlim (by omega) _) hC hlim (by omega) _) hC hlim⟩

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} in
/-- **`TB` from `I512`'s facts** at a later memory `X` agreeing with `M` on the frame's words from `sp` to
    `sp + 0x160` but `sp + 0x30`, which holds the scalars' length. -/
theorem tb_mk {R' : Reg → Word} {X : MachineState} {a b c d : Word}
    (hB : BaseM env ret top regs m X) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
      e.toNat ≠ 18446744073709549120 → X.getMem (top + e) = M.getMem (top + e))
    (h30 : X.getMem (top + 18446744073709549120#64) = M.getMem (top + 18446744073709550464#64))
    (h40 : M.getMem (top + 18446744073709549136#64) = regs .x10)
    (h10 : M.getMem (top + 18446744073709549088#64) = regs .x15 - 4#64)
    (hcl : VerifyLayerT.ClaimT env M (top + 18446744073709549312#64))
    (hout : M.getMem (top + 18446744073709549128#64) = 18446744073709551615#64 ∨
      VecOk env M (M.getMem (top + 18446744073709549128#64)) (M.getMem (top + 18446744073709549408#64))
        (M.getMem (top + 18446744073709549416#64)))
    (hlo : SlOk env M a b) (hsl : SlOk env M c d)
    (hv : M.getMem (top + 18446744073709550448#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709550448#64) 16)
    (hne : M.getMem (top + 18446744073709550448#64) ≠ 18446744073709551615#64)
    (e2 : R' .x2 = top + 18446744073709549072#64) (e26 : R' .x26 = a) (e21 : R' .x21 = b) (e18 : R' .x18 = c)
    (e24 : R' .x24 = d) (e19 : R' .x19 = M.getMem (top + 18446744073709550448#64))
    (e20 : R' .x20 = M.getMem (top + 18446744073709550456#64)) :
    TB env ret top regs m R' X := by
  have k : ∀ e : Word, 18446744073709549072 ≤ e.toNat ∧ e.toNat ≤ 18446744073709549416 ∧
      e.toNat ≠ 18446744073709549120 → X.getMem (top + e) = M.getMem (top + e) := fun e h => hk e h.1 h.2.1 h.2.2
  have hvo : VecOk env M (M.getMem (top + 18446744073709550448#64)) (M.getMem (top + 18446744073709550456#64))
      (M.getMem (top + 18446744073709550464#64)) := by
    have := vecOk_of (hv hne)
    rwa [BitVec.add_assoc, BitVec.add_assoc] at this
  refine ⟨e2, by rw [k _ (by decide)]; exact h40, by rw [k _ (by decide)]; exact h10, ?_, ?_, ?_, ?_, ?_, hB⟩
  · refine claimT_keep hcl hn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
      exact k _ (by decide)
  · rw [k _ (by decide), k _ (by decide), k _ (by decide)]
    exact hout.imp id fun h => h.mono hn
  · obtain ⟨x, hx⟩ := hlo; exact ⟨x, by rw [e26, e21]; exact hx.mono hn⟩
  · obtain ⟨x, hx⟩ := hsl; exact ⟨x, by rw [e18, e24]; exact hx.mono hn⟩
  · rw [e19, e20, h30]; exact hvo.mono hn

set_option rv_sym.heap true in
/-- **From the slices' `next_scalars` (label 512)**: its `Err` (529), the unchecked path (543) or
    `multilinear_eval` and its `Err` (529) or the dot (573). -/
theorem pA (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL : Nat} (hnL : 2544 + needL ≤ need)
    (hml : Multilinear.MultilinearEvalET.specT env p L.multilinearEvalE.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧
      M.getMem (top + 18446744073709549136#64) = regs .x10) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1058, ret, top⟩ :: rest, R, M⟩)
    (h543 : ∀ R M, TB env ret top regs m R M ∧ R .x8 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩)
    (h573 : ∀ R M, TB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1146, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I512 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1024, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h27, h40, h10, hcl, h23, h22, hout, hlo, hsl, h9, h19, h20, h12, hv, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hml' := ml_sealed (ret := ret) hml hC.tO hlim hW.top_le h16 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x9 = 18446744073709551615#64 ∧
    R .x19 = M.getMem (top + 18446744073709550448#64) := ⟨h2, h27, h9, h19⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwT := hB.2.1.2.1
  have hlT := hwT.lt
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hcl (And.intro hout (And.intro hlo (And.intro hsl
    (And.intro h20 (And.intro h12 (And.intro hv (And.intro h40 (And.intro h10 (And.intro h23 h22)))))))))))
  clear hB hcl hout hlo hsl h20 h12 hv h40 h10 h23 h22 h2 h27 h9 h19
  rv_introT hR
  rv_symT hp stop [1058, 1086, 1146] with [hL, hlim] using [hml']
  all_goals obtain ⟨hB, hcl, hout, hlo, hsl, h20, h12, hv, h40, h10, h23, h22⟩ := hX.down
  · exact herr _ _ ⟨⟨rfl, h40⟩, hB⟩
  · have b1 := bs_slot (v := R .x12) hC.tO hlim (c := 18446744073709549120#64) (by decide) (by decide) hB
    refine h543 _ _ ⟨tb_mk b1 (by rw [next_slot hlim (c := 18446744073709549120#64) (by decide)])
      (fun e h1 h2 h3 => Transcript.getMem_setMem_off fun he => h3 (by rw [he]; rfl))
      (by rw [MachineState.getMem_setMem_eq, h12]) h40 h10 hcl hout hlo hsl hv hc_1 rfl rfl rfl rfl rfl rfl
      h20, h40⟩
  · unfold MlPre
    have hmu := vecOk_of hcl.2.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmu
    obtain ⟨c, hc⟩ := hlo
    refine ⟨rfl, rfl, ?_, sliceE_of hc (Nat.le_refl _) hnM, bs_slot hC.tO hlim (by decide) (by decide) hB⟩
    show Multilinear.MultilinearEvalET.SliceE env (R .x23) (R .x22)
    rw [h23, h22]
    exact sliceE_of hmu (Nat.le_refl _) hnM
  · unfold SPost at hret1_16
    obtain ⟨b2, f2⟩ := hret1_16
    have hs : (18446744073709550448#64 : Word).toNat = 18446744073709550448 := rfl
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
        m1.getMem (top + e) = (M.setMem (top + 18446744073709549120#64) (R .x12)).getMem (top + e) :=
      fun e h1 h2 => fk_rd f2 hlim (by decide) h1 (.inl (by omega))
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
      have := hret1_14.1; rwa [next_slot hlim (c := 18446744073709549120#64) (by decide)] at this
    exact h573 _ _ (tb_mk b2 hn1 (fun e h1 h2 h3 => by
      rw [rd e h1 h2]; exact Transcript.getMem_setMem_off fun he => h3 (by rw [he]; rfl))
      (by rw [rd _ (by decide) (by decide), MachineState.getMem_setMem_eq, h12]) h40 h10 hcl hout hlo hsl hv hc_1
      rfl rfl rfl rfl rfl rfl h20)
  · unfold SPost at hret1_16
    obtain ⟨b2, f2⟩ := hret1_16
    have hs : (18446744073709550448#64 : Word).toNat = 18446744073709550448 := rfl
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
        m1.getMem (top + e) = (M.setMem (top + 18446744073709549120#64) (R .x12)).getMem (top + e) :=
      fun e h1 h2 => fk_rd f2 hlim (by decide) h1 (.inl (by omega))
    refine herr _ _ ⟨⟨rfl, ?_⟩, b2⟩
    rw [rd _ (by decide) (by decide), Transcript.getMem_setMem_off (by decide)]
    exact h40

end Rv64mc.Proof.Keccak.VerifyKeccakT
