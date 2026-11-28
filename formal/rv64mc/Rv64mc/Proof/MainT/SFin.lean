/-
  Rv64mc.Proof.MainT.SFin

  `main`'s part `SFin` (labels 237 to 253): the input exhausted (else `halt`), the `Proof` stored at `sp + 0xb8` (the
  stream's capacity, pointer and length, the openings' capacity, pointer `P` and count `ph`), `verify_execution` (214)
  on the result slot `sp + 0xe8`, the bytecode `sp + 0x58`, the public input `sp + 0x98` and the proof, through `walk`'s
  contract (`WalkT.specT`, sealed: `veSealed`), then `a0` the verdict `(r + 1) <u 1`, `0` or `1`, and `X254`. `walk`'s
  entry facts (`Ctx`) from `I237`: the bytecode `BcT` by `BcT.keepG` from `Fr`, the proof `ProofT` from the stream's
  `MBuf`, its openings `OpeningsT` from the outer `MBuf` and `Done … ph ph`, every buffer below `NEXT` and kept by the
  six stack stores (`ctx_of`).

  ## Main definitions

  * `VePre`, `st6P`

  ## Main results

  * `veSealed`, `veOut`, `st6P_keep`, `st6P_get`, `ult_01`, `ctx_of`, `x254_of`, `sFin`
-/

import Rv64mc.Proof.MainT.SPsBase
import Rv64mc.Proof.WalkT.VerifyExecutionT

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.WalkT (Inv Goes offs slots BcT Ctx)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `verify_execution`'s arguments at step 250, sealed: the stack pointer and `walk`'s entry facts. -/
@[irreducible] def VePre (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ Ctx env (sp top) r M

/-- **`verify_execution`'s contract at step 250**: nothing of its result but its first word is read. -/
theorem veSealed {p : Lprog (Op Reg) Reg} {j needV : Nat} (hve : WalkT.specT env p j needV) {top : Word} :
    HoldsT env p j needV (VePre env top) (fun _ _ _ _ => True) WalkT.Out AbortStop := by
  refine Isa.TContract.mono hve (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' _ ⟨⟨ha, hf, hst, _⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, trivial⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  unfold VePre at hcp
  unfold WalkT.PreT
  rw [hcp.1]
  exact hcp.2

/-- What `verify_execution` may write at step 250: the result's `80` bytes `[sp + 0xe8, sp + 0x138)`. -/
theorem veOut {top : Word} {r : Reg → Word} {M : MachineState} {a : Word} (htop : 416 ≤ top.toNat)
    (e10 : r .x10 = top + 18446744073709551432#64) (h : WalkT.Out r M a) :
    top.toNat ≤ a.toNat + 184 ∧ a.toNat + 104 < top.toNat := by
  have e : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  unfold WalkT.Out InRange at h
  rw [e10, e] at h
  simp only [Layouts.ResultSummary.byteSize] at h
  omega

/-- The `Proof`'s six stores at `sp + 0xb8` to `sp + 0xe0`, as the executor writes them. -/
abbrev st6P (M : MachineState) (top v0 v1 v2 v3 v4 v5 : Word) : MachineState :=
  (((((M.setMem (top + 18446744073709551384#64) v0).setMem (top + 18446744073709551392#64) v1).setMem
    (top + 18446744073709551400#64) v2).setMem (top + 18446744073709551408#64) v3).setMem
    (top + 18446744073709551416#64) v4).setMem (top + 18446744073709551424#64) v5

/-- What the `Proof`'s stores keep: every word apart from `[sp + 0xb8, sp + 0xe8)`. -/
theorem st6P_keep {M : MachineState} {top v0 v1 v2 v3 v4 v5 b : Word} (htop : 416 ≤ top.toNat)
    (hb : b.toNat + 232 < top.toNat ∨ top.toNat ≤ b.toNat + 184) :
    (st6P M top v0 v1 v2 v3 v4 v5).getMem b = M.getMem b := by
  have n : ∀ c : Nat, 2 ^ 64 - 232 ≤ c → c < 2 ^ 64 - 184 → b.toNat + 2 ^ 64 ≠ top.toNat + c →
      b ≠ top + BitVec.ofNat 64 c := fun c h1 h2 h3 =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rw [MachineState.getMem_setMem_ne (n 18446744073709551424 (by omega) (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 18446744073709551416 (by omega) (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 18446744073709551408 (by omega) (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 18446744073709551400 (by omega) (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 18446744073709551392 (by omega) (by omega) (by omega)),
    MachineState.getMem_setMem_ne (n 18446744073709551384 (by omega) (by omega) (by omega))]

/-- The words of the `Proof`'s stores `walk` reads: the stream's pointer and length, the openings' pointer and count. -/
theorem st6P_get {M : MachineState} {top v0 v1 v2 v3 v4 v5 : Word} :
    (st6P M top v0 v1 v2 v3 v4 v5).getMem (top + 18446744073709551392#64) = v1 ∧
      (st6P M top v0 v1 v2 v3 v4 v5).getMem (top + 18446744073709551400#64) = v2 ∧
      (st6P M top v0 v1 v2 v3 v4 v5).getMem (top + 18446744073709551416#64) = v4 ∧
      (st6P M top v0 v1 v2 v3 v4 v5).getMem (top + 18446744073709551424#64) = v5 := by
  have n : ∀ c d : Nat, 2 ^ 64 - 416 ≤ c → c < 2 ^ 64 → 2 ^ 64 - 416 ≤ d → d < 2 ^ 64 → c ≠ d →
      top + BitVec.ofNat 64 c ≠ top + BitVec.ofNat 64 d := fun c d h1 h2 h3 h4 h5 =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (n 18446744073709551392 18446744073709551424 (by omega) (by omega) (by omega)
      (by omega) (by omega)), MachineState.getMem_setMem_ne (n 18446744073709551392 18446744073709551416 (by omega)
      (by omega) (by omega) (by omega) (by omega)), MachineState.getMem_setMem_ne (n 18446744073709551392
      18446744073709551408 (by omega) (by omega) (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 18446744073709551392 18446744073709551400 (by omega) (by omega) (by omega)
      (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 18446744073709551400 18446744073709551424 (by omega) (by omega) (by omega)
      (by omega) (by omega)), MachineState.getMem_setMem_ne (n 18446744073709551400 18446744073709551416 (by omega)
      (by omega) (by omega) (by omega) (by omega)), MachineState.getMem_setMem_ne (n 18446744073709551400
      18446744073709551408 (by omega) (by omega) (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 18446744073709551416 18446744073709551424 (by omega) (by omega) (by omega)
      (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · exact MachineState.getMem_setMem_eq

/-- The verdict `(r + 1) <u 1` is `0` or `1`. -/
theorem ult_01 (x : Word) : BinOp.ult.eval x 1#64 = 0#64 ∨ BinOp.ult.eval x 1#64 = 1#64 := by
  simp only [BinOp.eval]
  split <;> simp

/-- **`walk`'s entry facts** at the call, from `I237`, after the `Proof`'s stores. -/
theorem ctx_of {ret top : Word} {regs R r : Reg → Word} {m M : MachineState} (hI : I237 env ret top regs m R M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hW : Windows env top m) (hC : MCtx env regs m)
    (hal : top.toNat % 16 = 0) (h2 : r .x2 = sp top) (h10 : r .x10 = top + 18446744073709551432#64)
    (h11 : r .x11 = top + 18446744073709551288#64) (h12 : r .x12 = top + 18446744073709551352#64)
    (h13 : r .x13 = top + 18446744073709551384#64) :
    VePre env top r (st6P M top (R .x19) (R .x20) (R .x18) (R .x11) (M.getMem (top + 18446744073709551248#64))
      (R .x9)) := by
  obtain ⟨M0, hF, -, hbS, hbP, hD⟩ := hI
  obtain ⟨-, hMem, -, hBc, hG, hBy, hN0⟩ := hF
  obtain ⟨-, hheap⟩ := hC.numsS
  have hlay := env.layout
  have htop := hW.top_le
  have hna := hW.nextAddr_ge
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  have hG0 := hG.1
  have hk := fun (b : Word) (hb : b.toNat + 232 < top.toNat ∨ top.toNat ≤ b.toNat + 184) =>
    st6P_keep (M := M) (v0 := R .x19) (v1 := R .x20) (v2 := R .x18) (v3 := R .x11)
      (v4 := M.getMem (top + 18446744073709551248#64)) (v5 := R .x9) (by omega) hb
  have hn : env.next (st6P M top (R .x19) (R .x20) (R .x18) (R .x11) (M.getMem (top + 18446744073709551248#64))
      (R .x9)) = env.next M := hk _ (.inl (by omega))
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by tn
  have e352 : (top + 18446744073709551352#64).toNat = top.toNat - 264 := by tn
  have e384 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := by tn
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  have q8 : top + 18446744073709551384#64 + 8#64 = top + 18446744073709551392#64 := by rw [BitVec.add_assoc]; rfl
  have q16 : top + 18446744073709551384#64 + 0x10#64 = top + 18446744073709551400#64 := by
    rw [BitVec.add_assoc]; rfl
  have q32 : top + 18446744073709551384#64 + 32#64 = top + 18446744073709551416#64 := by rw [BitVec.add_assoc]; rfl
  have q40 : top + 18446744073709551384#64 + 40#64 = top + 18446744073709551424#64 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨g8, g16, g32, g40⟩ := st6P_get (M := M) (top := top) (v0 := R .x19) (v1 := R .x20) (v2 := R .x18)
    (v3 := R .x11) (v4 := M.getMem (top + 18446744073709551248#64)) (v5 := R .x9)
  have hGX : Grow env M (st6P M top (R .x19) (R .x20) (R .x18) (R .x11) (M.getMem (top + 18446744073709551248#64))
      (R .x9)) := ⟨by rw [hn], fun b hb => hk b (.inl (by omega))⟩
  unfold VePre
  refine ⟨h2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩⟩
  · rw [h10]; exact .inr ⟨by omega, by simp only [Layouts.ResultSummary.byteSize]; omega⟩
  · rw [h10, e432]; omega
  · rw [h10, e432, esp]; omega
  · rw [h11]
    refine BcT.keepG hBc (hG.trans hGX) fun b h1 h2 => ?_
    rw [hk b (.inl (by omega))]
    exact hBy b h1 h2
  · rw [h12, inWindow_iff, e352]; simp only [Layouts.Digest.byteSize]; omega
  · rw [h12]; exact .inr (by rw [e352, esp]; omega)
  · rw [h13, e384]; omega
  · rw [h13]; exact .inr ⟨by omega, by simp only [Layouts.Proof.byteSize]; omega⟩
  · rw [h13]
    unfold Transcript.NextT.StreamWin
    rw [q8, q16, g8, g16]
    rcases hbS with h0 | ⟨h1, h2', h3⟩
    · exact .inl (by omega)
    · exact .inr ⟨.inl ⟨by omega, by omega⟩, h3⟩
  · rw [h13]; exact .inr (by rw [e384, esp]; omega)
  · rw [h13]; simp only [Layouts.Proof.byteSize]; omega
  · rw [h13]
    unfold Transcript.MerkleT.OpeningsT Env.Live
    rw [q32, q40, g32, g40, hn]
    rcases hbP with h0 | ⟨h1, h2', h3⟩
    · exact .inl (by omega)
    · refine .inr ⟨h3, h2', .inl ⟨by omega, by omega⟩, fun j hj => ?_⟩
      obtain ⟨e1, -⟩ := elem_at (s := 24) (j := j) h2' (env.next M).isLt hj
      exact pathsT_grow (hD j hj).1 (by rw [e1]; omega) hGX

/-- **`X254` after the call**, from `I237`: the saved slots across the `Proof`'s stores and the call, `a0` the
    verdict. -/
theorem x254_of {ret top : Word} {regs R R' : Reg → Word} {m M M2 : MachineState} {out : Word → Prop}
    (hI : I237 env ret top regs m R M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hf : env.Frame (sp top) out (st6P M top (R .x19) (R .x20) (R .x18) (R .x11)
      (M.getMem (top + 18446744073709551248#64)) (R .x9)) M2)
    (hd : ∀ a, out a → top.toNat ≤ a.toNat + 184 ∧ a.toNat + 104 < top.toNat)
    (hc : M2.code = (st6P M top (R .x19) (R .x20) (R .x18) (R .x11) (M.getMem (top + 18446744073709551248#64))
      (R .x9)).code) (hs : env.Static M2) (h2 : R' .x2 = sp top)
    (h10 : R' .x10 = BinOp.ult.eval (M2.getMem (top + 18446744073709551432#64) + 1#64) 1#64) :
    X254 env ret top regs m R' M2 := by
  obtain ⟨M0, hF, -⟩ := hI
  have hMem := hF.2.1
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  obtain ⟨h1, -⟩ := hMem.slot slots (F := 416) (a := top + 18446744073709551384#64) (v := R .x19) hlim
    (by tn) (by tn)
  obtain ⟨h2', -⟩ := h1.slot slots (F := 416) (a := top + 18446744073709551392#64) (v := R .x20) hlim
    (by tn) (by tn)
  obtain ⟨h3, -⟩ := h2'.slot slots (F := 416) (a := top + 18446744073709551400#64) (v := R .x18) hlim
    (by tn) (by tn)
  obtain ⟨h4, -⟩ := h3.slot slots (F := 416) (a := top + 18446744073709551408#64) (v := R .x11) hlim (by tn) (by tn)
  obtain ⟨h5, -⟩ := h4.slot slots (F := 416) (a := top + 18446744073709551416#64)
    (v := M.getMem (top + 18446744073709551248#64)) hlim (by tn) (by tn)
  obtain ⟨h6, -⟩ := h5.slot slots (F := 416) (a := top + 18446744073709551424#64) (v := R .x9) hlim (by tn) (by tn)
  refine ⟨h2, (h6.call_at slots (F := 416) (by decide) hlim esp hf (fun a ha => by have := hd a ha; omega)
    (fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hc hs).1, ?_⟩
  rw [h10]; exact ult_01 _

/-- **`SFin`**: the `Proof` stored, `verify_execution`, the verdict, `X254`; or `halt` on input left over. -/
theorem sFin (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needV : Nat} (hnV : 416 + needV ≤ need) (hve : WalkT.specT env p L.verifyExecution.idx needV)
    (hhalt : Aborts env p L.halt.idx 0) : SFin env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have gX : Goes env p i Q ret top rest regs m 508 X254 := houts (508, X254) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hnm, hheap⟩ := hC.numsS
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨M0, hF, -⟩ := id hI
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hMem := hF.2.1
  have hst : env.Static M := hMem.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hcode : M.code = m.code := hMem.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hMem.2.1 hMem.1.1).callee (by omega)
  have hve' := veSealed hve (top := top)
  clear hF
  rv_introT hR
  rv_symT hp stop [508] with [hL, hlim] using [hhalt, hve']
  · exact ctx_of hI hlim hW hC hal rfl rfl rfl rfl rfl
  · exact gX _ _ (x254_of hI hlim hret2_14 (fun a ha => veOut (by omega) rfl ha) hret2_16 hret2_15
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..))

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.sFin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.sFin
