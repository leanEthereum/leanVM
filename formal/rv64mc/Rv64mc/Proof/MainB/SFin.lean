/-
  Rv64mc.Proof.MainB.SFin

  `main`'s part `SFinB` with no abort (labels 237 to 254), `MainT.sFin`'s proof with the leftover check refuted: the
  decoder at the leftover check (`St.done`) with a word left gives `decodeInput words = none` (`Tracks.done_cons`),
  against `MCtxB`, so the reader's length `s0` is `0` (`done_len`) and `main` never reaches `halt`. The `Proof`
  stored, `verify_execution` (214) through `walk`'s contract with no abort (`WalkB.specB`, sealed: `veSealedB`), whose
  entry facts are `MainT.ctx_of`'s `Ctx` and `CtxB` (`ctxB_of`): the stream's buffer `Placed` from its `MBuf`, the
  bytecode a Model bytecode with `PosW` by `BcW.walk`, and `NEXT + wB` within the heap from the decoder's budget at
  `St.done` (`NEXT ≤ Tb`, `tb_wB`). Then `X254` as `MainT.x254_of`.

  ## Main definitions

  * `VePreB`

  ## Main results

  * `done_len`, `veSealedB`, `ctxB_of`, `vePreB_of`, `sFinB`
-/

import Rv64mc.Proof.MainB.BcWalk
import Rv64mc.Proof.MainT.SFin

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.WalkT (Inv Goes Ctx)
open Rv64mc.Proof.MainT (sp X254 I237 st6P st6P_keep st6P_get ctx_of x254_of veOut VePre)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The leftover check passes** on an input that decodes: at `St.done` no word is left. -/
theorem done_len {words : List Word} {v : Decoded} {pos : Nat} {ptr len : Word}
    (h : DecodeAt words (.done v) pos ptr len) (hd : decodeInput words ≠ none) : len = 0#64 := by
  rcases e : words.drop pos with _ | ⟨w, r⟩
  · exact h.len_eq_zero.2 e
  · exact absurd (Tracks.done_cons (e ▸ h.2.2.2.2)) hd

/-- `verify_execution`'s arguments at step 250 with no abort, sealed: the stack pointer, `walk`'s `Ctx` and `CtxB`. -/
@[irreducible] def VePreB (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ Ctx env (sp top) r M ∧ WalkB.CtxB env (sp top) r M

/-- **`verify_execution`'s contract with no abort at step 250**: nothing of its result but its first word is read. -/
theorem veSealedB {p : Lprog (Op Reg) Reg} {j needV : Nat} (hve : WalkB.specB env p j needV) {top : Word} :
    HoldsT env p j needV (VePreB env top) (fun _ _ _ _ => True) WalkT.Out := by
  refine Isa.TContract.mono hve (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' _ ⟨⟨ha, hf, hst, _⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, trivial⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  unfold VePreB at hcp
  unfold WalkB.PreB WalkT.PreT
  rw [hcp.1]
  exact hcp.2

/-- **`walk`'s `CtxB` at the call**, from `I237B`, after the `Proof`'s stores. -/
theorem ctxB_of {words : List Word} {ret top : Word} {regs R r : Reg → Word} {m M : MachineState}
    (hI : I237B words env ret top regs m R M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hC : MCtxB env words regs m) (h11 : r .x11 = top + 18446744073709551288#64)
    (h13 : r .x13 = top + 18446744073709551384#64) :
    WalkB.CtxB env (sp top) r (st6P M top (R .x19) (R .x20) (R .x18) (R .x11)
      (M.getMem (top + 18446744073709551248#64)) (R .x9)) := by
  obtain ⟨M0, ⟨hF, -, hbS, -, -⟩, hBc, v, pos, -, hbud⟩ := hI
  obtain ⟨-, hMem, -, hbc, hG, hBy, -⟩ := hF
  have hlay := env.layout
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  have hk := fun (b : Word) (hb : b.toNat + 232 < top.toNat ∨ top.toNat ≤ b.toNat + 184) =>
    st6P_keep (M := M) (v0 := R .x19) (v1 := R .x20) (v2 := R .x18) (v3 := R .x11)
      (v4 := M.getMem (top + 18446744073709551248#64)) (v5 := R .x9) (by omega) hb
  have hn : env.next (st6P M top (R .x19) (R .x20) (R .x18) (R .x11) (M.getMem (top + 18446744073709551248#64))
      (R .x9)) = env.next M := hk _ (.inl (by omega))
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by tn
  have q8 : top + 18446744073709551384#64 + 8#64 = top + 18446744073709551392#64 := by rw [BitVec.add_assoc]; rfl
  have q16 : top + 18446744073709551384#64 + 0x10#64 = top + 18446744073709551400#64 := by
    rw [BitVec.add_assoc]; rfl
  obtain ⟨g8, g16, -, -⟩ := st6P_get (M := M) (top := top) (v0 := R .x19) (v1 := R .x20) (v2 := R .x18)
    (v3 := R .x11) (v4 := M.getMem (top + 18446744073709551248#64)) (v5 := R .x9)
  have hGX : MainT.Grow env M (st6P M top (R .x19) (R .x20) (R .x18) (R .x11)
      (M.getMem (top + 18446744073709551248#64)) (R .x9)) := ⟨by rw [hn], fun b hb => hk b (.inl (by omega))⟩
  have hW := BcW.walk (top' := sp top) hBc hbc (hG.trans hGX) fun b h1 h2 => by
    rw [hk b (.inl (by omega))]; exact hBy b h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h13, q8, q16, g8, g16]
    rcases hbS with h0 | ⟨-, h2, -⟩
    · exact .inl (by omega)
    · exact .inr (Or.inl (by rw [hn]; exact h2))
  · rw [h11]; exact hW.1
  · rw [h11]; exact hW.2
  · have h0 : owe (.done v) = 0 := rfl
    have e : (0x78000000#64 : Word).toNat = 0x78000000 := rfl
    have := tb_wB
    rw [hn, hC.2.2.2, e]
    omega

/-- **`verify_execution`'s arguments at the call**, from `I237B`, after the `Proof`'s stores. -/
theorem vePreB_of {words : List Word} {ret top : Word} {regs R r : Reg → Word} {m M : MachineState}
    (hI : I237B words env ret top regs m R M) (hIT : I237 env ret top regs m R M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hW : Windows env top m) (hC : MCtxB env words regs m)
    (hal : top.toNat % 16 = 0) (h2 : r .x2 = sp top) (h10 : r .x10 = top + 18446744073709551432#64)
    (h11 : r .x11 = top + 18446744073709551288#64) (h12 : r .x12 = top + 18446744073709551352#64)
    (h13 : r .x13 = top + 18446744073709551384#64) :
    VePreB env top r (st6P M top (R .x19) (R .x20) (R .x18) (R .x11) (M.getMem (top + 18446744073709551248#64))
      (R .x9)) := by
  have hc := ctx_of hIT hlim hW hC.mctx hal h2 h10 h11 h12 h13
  unfold VePre at hc
  unfold VePreB
  exact ⟨hc.1, hc.2, ctxB_of hI hlim hC h11 h13⟩

/-- **`SFinB`**: the leftover check passed, the `Proof` stored, `verify_execution` with no abort, the verdict,
    `X254`. -/
theorem sFinB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needV : Nat} (hnV : 416 + needV ≤ need) (hve : WalkB.specB env p L.verifyExecution.idx needV)
    (words : List Word) : SFinB env words p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gX : Goes env p i Q ret top rest regs m 508 X254 := houts (508, X254) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hnm, hheap⟩ := hC.mctx.numsS
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨M0, ⟨hF, h8M, hbS, hbP, hD⟩, -, v, pos, hDA, -⟩ := id hI
  have hIT : I237 env ret top regs m R M := ⟨M0, hF, h8M, hbS, hbP, hD⟩
  have h8 : R .x8 = 0#64 := done_len hDA hC.2.2.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = 0#64 := ⟨hF.1, h8⟩
  have hMem := hF.2.1
  have hst : env.Static M := hMem.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hcode : M.code = m.code := hMem.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hMem.2.1 hMem.1.1).callee (by omega)
  have hve' := veSealedB hve (top := top)
  clear hF h8M hbS hbP hD hDA
  rv_introT hR
  rv_symT hp stop [508] with [hL, hlim] using [hve']
  · exact absurd rfl hc
  · exact vePreB_of hI hIT hlim hW hC hal rfl rfl rfl rfl rfl
  · exact gX _ _ (x254_of hIT hlim hret2_14 (fun a ha => veOut (by omega) rfl ha) hret2_16 hret2_15
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..))

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.sFinB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.sFinB
