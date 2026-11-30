/-
  Rv64mc.Proof.MainW.SFinPre

  `verify_execution`'s functional precondition at `main`'s call (`SFinW`, step 250): `PreAl` of the decoded proof,
  the bytecode `Bytecode::new` made and the decoded public input, after the `Proof`'s six stores at `sp + 0xb8`
  (`MainT.st6P`). The result slot (`sp + 0xe8`), the bytecode (`sp + 0x58`), the public input (`sp + 0x98`) and the
  `Proof` (`sp + 0xb8`) lie in `main`'s frame above the callee's stack pointer and apart. The bytecode is `BcF`'s at
  `M0`, kept as `MainB.BcW.keep` keeps it; the public input's bytes and everything the stream and the phases point to
  lie off the stores, below `NEXT` or below the `Proof` (`preAl_of`). After the call, `a0 = (r + 1) <u 1` is `0`
  exactly where the result is `Ok` (`ult_ok`), and that is `MainAcc` once the input decodes (`mainAcc_iff`).

  ## Main results

  * `st6P_get03`, `PhaseAl.keep`, `preAl_of`, `ult_ok`, `mainAcc_iff`
-/

import Rv64mc.Proof.MainW.Cuts
import Rv64mc.Proof.MainT.SFin
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Proof.MainT (sp st6P st6P_keep st6P_get Fr Grow MCtx)
open Rv64mc.Spec.Walk.Execution (PreAl Pre)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The `Proof`'s stores' first and fourth words: the stream's and the openings' capacities. -/
theorem st6P_get03 {M : MachineState} {top v0 v1 v2 v3 v4 v5 : Word} :
    (st6P M top v0 v1 v2 v3 v4 v5).getMem (top + 18446744073709551384#64) = v0 ∧
      (st6P M top v0 v1 v2 v3 v4 v5).getMem (top + 18446744073709551408#64) = v3 := by
  have n : ∀ c d : Nat, 2 ^ 64 - 416 ≤ c → c < 2 ^ 64 → 2 ^ 64 - 416 ≤ d → d < 2 ^ 64 → c ≠ d →
      top + BitVec.ofNat 64 c ≠ top + BitVec.ofNat 64 d := fun c d h1 h2 h3 h4 h5 =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine ⟨?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (n 18446744073709551384 18446744073709551424 (by omega) (by omega) (by omega)
      (by omega) (by omega)), MachineState.getMem_setMem_ne (n 18446744073709551384 18446744073709551416 (by omega)
      (by omega) (by omega) (by omega) (by omega)), MachineState.getMem_setMem_ne (n 18446744073709551384
      18446744073709551408 (by omega) (by omega) (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 18446744073709551384 18446744073709551400 (by omega) (by omega) (by omega)
      (by omega) (by omega)), MachineState.getMem_setMem_ne (n 18446744073709551384 18446744073709551392 (by omega)
      (by omega) (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 18446744073709551408 18446744073709551424 (by omega) (by omega) (by omega)
      (by omega) (by omega)), MachineState.getMem_setMem_ne (n 18446744073709551408 18446744073709551416 (by omega)
      (by omega) (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq

/-- **A phase's leaves' alignment kept** by a memory that keeps the heap: its header and its paths' headers lie
    below `NEXT` (`PhaseAt`). -/
theorem PhaseAl.keep {m m' : MachineState} {a : Word} {phase : List Opening} (hp : PhaseAt env m a phase)
    (ha : PhaseAl m a phase) (h : HeapKept env m m') (hl : env.Live m a Layouts.Vec.byteSize) :
    PhaseAl m' a phase := by
  obtain ⟨ptr, cap, hv, hl2⟩ := hp
  have e1 : vecPtr m' a = vecPtr m a := by
    unfold vecPtr
    exact getMem_live h hl (k := Layouts.Vec.ptr) (by decide)
  unfold PhaseAl at ha ⊢
  rw [e1]
  rw [hv.ptr_eq] at ha ⊢
  intro k hk
  rcases ha k hk with h0 | h1
  · exact .inl h0
  · refine .inr ?_
    have hlk := ArrayAt.live_elem hl2 hk
    unfold vecPtr at h1 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1 ⊢
    rw [getMem_live h hlk (k := Layouts.MerklePath.leaf + Layouts.Vec.ptr) (by decide)]
    exact h1

/-- **`verify_execution`'s functional precondition at the call**, after the `Proof`'s stores: the result slot, the
    bytecode `bm` (at `M0`), the public input and the `Proof` (the stream `s4`/`s3`/`s2`, the phases at `P`, capacity
    `a1`, `s1` of them), owned, apart, and the proof's leaves aligned. -/
theorem preAl_of {ret top : Word} {regs R r : Reg → Word} {m M M0 : MachineState} {bm : Model.BytecodeRust}
    {pi : Digest} {pf : Proof} (hF : Fr env ret top regs m M0 R M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hW : Windows env top m) (hC : MCtx env regs m)
    (hal : top.toNat % 16 = 0) (hbm : Spec.Walk.BytecodeAt env M0 (top + 18446744073709551288#64) bm)
    (hd : DigestAt M (top + 18446744073709551352#64) (Model.digestBits pi))
    (hS : StW env M (R .x20) (R .x19) (R .x18) pf.stream) (hlen : pf.openings.length = (R .x9).toNat)
    (hPh : PhW env M (M.getMem (top + 18446744073709551248#64)) 0 pf.openings)
    (hc1 : (R .x9).toNat ≤ (R .x11).toNat) (hc2 : (R .x11).toNat < 2 ^ 63)
    (hLv : env.Live M (M.getMem (top + 18446744073709551248#64)) (24 * (R .x9).toNat))
    (h2 : r .x2 = sp top) (h10 : r .x10 = top + 18446744073709551432#64)
    (h11 : r .x11 = top + 18446744073709551288#64) (h12 : r .x12 = top + 18446744073709551352#64)
    (h13 : r .x13 = top + 18446744073709551384#64) :
    PreAl env bm (Model.digestBits pi) pf r (st6P M top (R .x19) (R .x20) (R .x18) (R .x11)
      (M.getMem (top + 18446744073709551248#64)) (R .x9)) := by
  obtain ⟨-, hMem, -, hBc, hG, hBy, -⟩ := hF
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
  have hGX : HeapKept env M (st6P M top (R .x19) (R .x20) (R .x18) (R .x11)
      (M.getMem (top + 18446744073709551248#64)) (R .x9)) := ⟨by rw [hn], fun b hb => hk b (.inl (by omega))⟩
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by tn
  have e352 : (top + 18446744073709551352#64).toNat = top.toNat - 264 := by tn
  have e384 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := by tn
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  have q0 : top + 18446744073709551384#64 + BitVec.ofNat 64 Layouts.Proof.stream + BitVec.ofNat 64 Layouts.Vec.cap =
      top + 18446744073709551384#64 := by simp only [BitVec.add_assoc]; rfl
  have q8 : top + 18446744073709551384#64 + BitVec.ofNat 64 Layouts.Proof.stream + BitVec.ofNat 64 Layouts.Vec.ptr =
      top + 18446744073709551392#64 := by simp only [BitVec.add_assoc]; rfl
  have q16 : top + 18446744073709551384#64 + BitVec.ofNat 64 Layouts.Proof.stream + BitVec.ofNat 64 Layouts.Vec.len =
      top + 18446744073709551400#64 := by simp only [BitVec.add_assoc]; rfl
  have q24 : top + 18446744073709551384#64 + BitVec.ofNat 64 Layouts.Proof.merkle_openings +
      BitVec.ofNat 64 Layouts.Vec.cap = top + 18446744073709551408#64 := by simp only [BitVec.add_assoc]; rfl
  have q32 : top + 18446744073709551384#64 + BitVec.ofNat 64 Layouts.Proof.merkle_openings +
      BitVec.ofNat 64 Layouts.Vec.ptr = top + 18446744073709551416#64 := by simp only [BitVec.add_assoc]; rfl
  have q40 : top + 18446744073709551384#64 + BitVec.ofNat 64 Layouts.Proof.merkle_openings +
      BitVec.ofNat 64 Layouts.Vec.len = top + 18446744073709551424#64 := by simp only [BitVec.add_assoc]; rfl
  obtain ⟨g8, g16, g32, g40⟩ := st6P_get (M := M) (top := top) (v0 := R .x19) (v1 := R .x20) (v2 := R .x18)
    (v3 := R .x11) (v4 := M.getMem (top + 18446744073709551248#64)) (v5 := R .x9)
  obtain ⟨g0, g24⟩ := st6P_get03 (M := M) (top := top) (v0 := R .x19) (v1 := R .x20) (v2 := R .x18)
    (v3 := R .x11) (v4 := M.getMem (top + 18446744073709551248#64)) (v5 := R .x9)
  obtain ⟨hSe, hSl, hSc, hSc', hSL⟩ := hS
  have hbc : (top + 18446744073709551288#64).toNat % 8 = 0 := hBc.2.1
  unfold PreAl Pre
  rw [h2, h10, h11, h12, h13]
  simp only [Spec.Transcript.Apart, Env.Owned, Layouts.ResultSummary.byteSize, Layouts.Bytecode.byteSize,
    Layouts.Digest.byteSize, Layouts.Proof.byteSize, e432, e288, e352, e384, esp]
  refine ⟨⟨⟨.inr (by omega), by omega⟩, by omega, ⟨.inr (by omega), by omega⟩, ?_, ⟨.inr (by omega), by omega⟩, ?_,
    ⟨.inr (by omega), by omega⟩, ⟨?_, ?_⟩, .inr (by omega), .inr (by omega), .inr (by omega)⟩, ?_⟩
  · refine Layout.BuildLayoutF.bytecodeAt_keep hbm hbc (by omega) (by rw [hn]; exact hG0) fun x hx => ?_
    rcases hx with h | h
    · rw [hk x (.inl (by omega))]; exact hG.2 x h
    · rw [hk x (.inl (by omega))]; exact hBy x h.1 h.2
  · refine ⟨hd.1, hd.2.keep fun k hk' => getByte_congr (hk _ (.inl ?_))⟩
    have hk32 : k < 32 := by rw [hd.1] at hk'; exact hk'
    rw [toNat_alignToDword, toNat_add_ofNat (by omega)]
    omega
  · refine ⟨R .x20, (R .x19).toNat, ⟨?_, ?_, ?_, ?_, hSc', ?_⟩, ?_⟩
    · unfold vecPtr; rw [q8, g8]
    · unfold vecCap; rw [q0, g0]; simp
    · unfold vecLen; rw [q16, g16, List.length_map, hSl]; simp
    · rw [List.length_map, hSl]; exact hSc
    · exact keepEList hGX hSe (by rw [List.length_map, hSl]; exact hSL)
    · rw [List.length_map, hSl]; exact hGX.live hSL
  · refine ⟨M.getMem (top + 18446744073709551248#64), (R .x11).toNat, ⟨?_, ?_, ?_, ?_, hc2, ?_⟩, ?_⟩
    · unfold vecPtr; rw [q32, g32]
    · unfold vecCap; rw [q24, g24]; simp
    · unfold vecLen; rw [q40, g40, hlen]; simp
    · rw [hlen]; exact hc1
    · intro j hj
      exact PhaseAt.keep hGX (hPh j hj).1 (ArrayAt.live_elem (by rw [hlen]; exact hLv) hj)
    · rw [hlen]; exact hGX.live hLv
  · unfold ProofAl
    have ep : vecPtr (st6P M top (R .x19) (R .x20) (R .x18) (R .x11) (M.getMem (top + 18446744073709551248#64))
        (R .x9)) (top + 18446744073709551384#64 + BitVec.ofNat 64 Layouts.Proof.merkle_openings) =
        M.getMem (top + 18446744073709551248#64) := by unfold vecPtr; rw [q32, g32]
    rw [ep]
    intro j hj
    exact PhaseAl.keep (hPh j hj).1 (hPh j hj).2.1 hGX (ArrayAt.live_elem (by rw [hlen]; exact hLv) hj)

/-- `main`'s verdict `(r + 1) <u 1` is `0` exactly where `r` is not the `Err` niche. -/
theorem ult_ok (x : Word) :
    BinOp.ult.eval (x + 1#64) 1#64 = 0#64 ↔ x ≠ BitVec.ofNat 64 Layouts.ResultSummary.Err.tag := by
  have e : BitVec.ult (x + 1#64) 1#64 = true ↔ x = BitVec.ofNat 64 Layouts.ResultSummary.Err.tag := by
    simp only [BitVec.ult, decide_eq_true_eq, Layouts.ResultSummary.Err.tag]
    bv_omega
  simp only [BinOp.eval]
  split <;> simp_all

/-- **What `main` accepts, on an input that decodes**: `verify_execution` returns `Ok` on the bytecode
    `Bytecode::new` made. -/
theorem mainAcc_iff {words : List Word} {v : Decoded} {bm : Model.BytecodeRust} (hd : decodeInput words = some v)
    (hn : Model.newRust (v.1.map BF64.toBitVec) = some bm) :
    MainAcc words ↔ (Model.verifyExecutionRust bm (Model.digestBits v.2.1) v.2.2).isSome = true := by
  obtain ⟨bc, pi, pf⟩ := v
  constructor
  · rintro ⟨bc', pi', pf', h, hv⟩
    rw [hd] at h
    obtain ⟨⟩ := h
    unfold Model.mainVerdictRust at hv
    rw [hn] at hv
    exact hv
  · intro h
    exact ⟨bc, pi, pf, hd, by unfold Model.mainVerdictRust; rw [hn]; exact h⟩

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.preAl_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.preAl_of

/-- info: 'Rv64mc.Proof.MainW.ult_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.ult_ok

/-- info: 'Rv64mc.Proof.MainW.mainAcc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.mainAcc_iff
