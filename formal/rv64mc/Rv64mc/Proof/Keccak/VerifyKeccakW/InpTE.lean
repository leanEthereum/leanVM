/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpTE

  The rest of `verify_keccak`'s `Ok` with values (label 558 to the epilogue), `VerifyKeccakT.p558` re-run: the
  slices, the committed outputs and their word stored into the result after its point (`St8`), the transcript kept:
  the contract's `Post`, its `Ok` branch, the result holding the openings the run returns (`VerifyKeccak.OpeningsAt`).

  ## Main results

  * `st8_out`, `st8_at`, `st8_heap`, `muW_of_slc`, `p558W`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpTC

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **A word outside the eight stores' kept.** -/
theorem st8_out {M : MachineState} {r x : Word} (hr : r.toNat + 88 < 2 ^ 64)
    (hx : x.toNat < r.toNat + 24 ∨ r.toNat + 88 ≤ x.toNat) (a b c d e f g h : Word) :
    (St8 M r a b c d e f g h).getMem x = M.getMem x := by
  simp only [St8]
  repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))]

/-- **The eight stores read back.** -/
theorem st8_at {M : MachineState} {r : Word} (hr : r.toNat + 88 < 2 ^ 64) (a b c d e f g h : Word) :
    (St8 M r a b c d e f g h).getMem (r + 24#64) = a ∧ (St8 M r a b c d e f g h).getMem (r + 32#64) = b ∧
      (St8 M r a b c d e f g h).getMem (r + 40#64) = c ∧ (St8 M r a b c d e f g h).getMem (r + 48#64) = d ∧
      (St8 M r a b c d e f g h).getMem (r + 56#64) = e ∧ (St8 M r a b c d e f g h).getMem (r + 64#64) = f ∧
      (St8 M r a b c d e f g h).getMem (r + 72#64) = g ∧ (St8 M r a b c d e f g h).getMem (r + 80#64) = h := by
  have := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [St8]
    repeat first
      | rw [MachineState.getMem_setMem_eq]
      | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]

/-- **The eight stores into a result at or above `top` keep the heap.** -/
theorem st8_heap {env : Env} {M : MachineState} {r : Word} (hr : r.toNat + 88 < 2 ^ 64)
    (hrl : env.stackLimit.toNat ≤ r.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (a b c d e f g h : Word) : HeapKept env M (St8 M r a b c d e f g h) := by
  have hlay := env.layout
  have hn : env.next (St8 M r a b c d e f g h) = env.next M := by
    simp only [St8]
    repeat rw [next_set (.inr (by rw [toNat_add_ofNat (by omega)]; omega))]
  refine ⟨by rw [hn], fun x hx => st8_out hr (.inl ?_) a b c d e f g h⟩
  omega

/-- **A vector from its three header words** and `SlcW`. -/
theorem muW_of_slc {env : Env} {X : MachineState} {a c q l : Word} {xs : List E} (h : SlcW env X c q l xs)
    (h0 : X.getMem a = c) (h8 : X.getMem (a + 8#64) = q) (h16 : X.getMem (a + 16#64) = l) : MuW env X a xs := by
  obtain ⟨cap, hc, hle, hlt, he, hl, hL⟩ := h
  refine ⟨q, cap, ⟨?_, ?_, ?_, by simpa only [List.length_map] using hle, hlt, he⟩,
    by simpa only [List.length_map, Layouts.E.byteSize] using hL⟩
  · rw [Runtime.VecHdrT.vecPtr_eq, h8]
  · rw [Runtime.VecHdrT.vecCap_eq, h0, hc]
  · rw [Runtime.VecHdrT.vecLen_eq, h16, hl, List.length_map]

set_option rv_sym.heap true in
/-- **The rest of the `Ok` with values** (label 558): the slices, the committed outputs and their word stored into
    the result, to the epilogue with the contract's `Post`: the result holds the openings the run returns, the
    transcript is at the run's final state. -/
theorem p558W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T558W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1116, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2', h8, hB, hpt, hsc, hout⟩, claim, outs, low, slot, slices, t3, hrun, hmu, hVT⟩
  have hT := hT_of hP h2
  have hS : top.toNat ≤ (regs .x10).toNat := h2 ▸ hP.2.1.2.1.1
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 := ⟨h2', h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hX := PLift.up (And.intro hB (And.intro hpt (And.intro hsc (And.intro hout (And.intro hmu hVT)))))
  clear hB hpt hsc hout h2' h8 hmu hVT
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  obtain ⟨hB, hpt, hsc, hout, hmu, hVT⟩ := hX.down
  have hlay := env.layout
  have hr88 : (regs .x10).toNat + 88 < 2 ^ 64 := by
    have := hC.oS.2; simpa using this
  have hhX := st8_heap (M := M) hr88 (by omega) hB.1.1.2.1 (R .x19) (R .x20)
    (M.getMem (top + 18446744073709549120#64)) (M.getMem (top + 18446744073709549128#64))
    (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64)) (R .x25)
    (M.getMem (top + 18446744073709549144#64))
  have hat := st8_at (M := M) hr88 (R .x19) (R .x20)
    (M.getMem (top + 18446744073709549120#64)) (M.getMem (top + 18446744073709549128#64))
    (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64)) (R .x25)
    (M.getMem (top + 18446744073709549144#64))
  have hout' := fun (x : Word) (hx : x.toNat < (regs .x10).toNat + 24 ∨ (regs .x10).toNat + 88 ≤ x.toNat) =>
    st8_out (M := M) hr88 hx (R .x19) (R .x20)
    (M.getMem (top + 18446744073709549120#64)) (M.getMem (top + 18446744073709549128#64))
    (M.getMem (top + 18446744073709549408#64)) (M.getMem (top + 18446744073709549416#64)) (R .x25)
    (M.getMem (top + 18446744073709549144#64))
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  refine hfin _ _ ⟨⟨rfl, ok_fin hB hC hlim hpt hsc hout⟩, ?_⟩
  unfold Spec.Keccak.VerifyKeccak.Post
  rw [hrun]
  simp only [Spec.Keccak.VerifyKeccak.OpeningsAt, Layouts.KeccakOpenings.inputs,
    Layouts.KeccakOpenings.outputs, Nat.reduceAdd]
  refine ⟨⟨?_, ?_, ?_⟩, trK hB hC hT hVT.1 hhX fun b h1 hno => hout' b (by unfold InRange at hno; omega)⟩
  · rw [show regs .x10 + BitVec.ofNat 64 0 = regs .x10 from BitVec.add_zero _]
    exact muW_k3 hmu hhX (hout' _ (.inl (by omega))) (hout' _ (.inl (by omega))) (hout' _ (.inl (by omega)))
  · refine muW_of_slc (hVT.2.2.2.2.2.1.keep hhX) hat.1 ?_ ?_
    · rw [BitVec.add_assoc]; exact hat.2.1
    · rw [BitVec.add_assoc]; exact hat.2.2.1
  · have ho := hVT.2.2.1
    unfold OutsAt2 at ho
    rcases outs with _ | ⟨pt, w⟩
    · exact hat.2.2.2.1.trans ho
    · obtain ⟨hm, hc, hw1, hw2⟩ := ho
      have hs := (slc_of_muW hm).keep hhX
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
      refine ⟨muW_of_slc hs (hat.2.2.2.1.trans hc) ?_ ?_, ?_⟩
      · rw [BitVec.add_assoc]; exact hat.2.2.2.2.1
      · rw [BitVec.add_assoc]; exact hat.2.2.2.2.2.1
      · unfold EAt
        simp only [Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
        exact ⟨hat.2.2.2.2.2.2.1.trans hw1, hat.2.2.2.2.2.2.2.trans hw2⟩

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.st8_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.st8_out

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.st8_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.st8_at

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.st8_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.st8_heap

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.muW_of_slc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.muW_of_slc

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.p558W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.p558W
