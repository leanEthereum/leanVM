/-
  Rv64mc.Proof.MainT.SCp

  `main`'s part `SCp` (labels 74 to 92): the stream's copy loop, two input words per element into the stream's
  buffer, by `Total.loop` at its head with the elements left (`a5`) as the measure; `I93` once none is left and words
  remain, else `halt`. Each element's two stores lie in the buffer, allocated after `M0` (`MBuf`), so they keep `Fr`
  (`fr_heap`).

  ## Main results

  * `fr_heap`, `sCp`
-/

import Rv64mc.Proof.MainT.Cuts

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **`Fr` across a store into what `main` allocated after `M0`**, `NEXT` kept, the frame's words kept. -/
theorem fr_heap {ret top a v : Word} {regs R R' : Reg → Word} {m M0 M : MachineState}
    (h : Fr env ret top regs m M0 R M) (hR : R' .x2 = sp top) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hnm : (env.next m).toNat ≤ (env.next M0).toNat) (hlo : (env.next M0).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat) :
    Fr env ret top regs m M0 R' (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M ∧
      ∀ b : Word, top.toNat - 416 ≤ b.toNat → (M.setMem a v).getMem b = M.getMem b := by
  obtain ⟨-, hM, hRB, hBc, hG, hkb, hn0⟩ := h
  have hlay := env.layout
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have keep : ∀ b : Word, top.toNat - 416 ≤ b.toNat → (M.setMem a v).getMem b = M.getMem b := fun b hb =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  obtain ⟨hM', hn⟩ := hM.fresh slots (by omega) (by omega) hhi
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨⟨hR, hM', hRB.of_eq (by rw [e1]; exact keep _ (by omega)) (by rw [e2]; exact keep _ (by omega)), hBc,
    hG.setMem hlo (Tactic.ne_of_toNat (by omega)), fun b h1 h2 => (keep b (by omega)).trans (hkb b h1 h2), hn0⟩,
    hn, keep⟩

/-- **`SCp`**: from the copy loop's head `ICp`, the loop, then `I93`; or the abort. -/
theorem sCp (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hn : 416 ≤ need) (hhalt : Aborts env p L.halt.idx 0) : SCp env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts
  have g93 : Goes env p i Q ret top rest regs m 186 I93 := houts (186, I93) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨words, ⟨-, -, -, hnx⟩, hend⟩ := hC
  clear houts
  have hlay := env.layout
  have htop := hW.top_le
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
  intro R M hI
  refine Total.loop (I := rvIsa)
    (fun k (R : Reg → Word) (M : MachineState) => ICp env ret top regs m R M ∧ (R Reg.x15).toNat = k) ?_ _ R M
    ⟨hI, rfl⟩
  clear R M hI
  intro k R M ⟨hI, hk⟩ ih
  obtain ⟨M0, hFr, h9, h8, hB, h14, hw, h15, h15l, hsrc, h9l, h11a, hdst⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hFr.1
  have hM := hFr.2.1
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  have hq := hFr.2.2.1.2
  rw [e1, e2, ← h9, ← h8] at hq
  obtain ⟨hq0, hq8, hql⟩ := hq
  have h15n : (R .x15).toNat ≠ 0 := fun h => h15 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hB0 := hB
  have hB' := hB.resolve_left (by omega)
  obtain ⟨hb0, hb1, hb2⟩ := hB'
  have hG := hFr.2.2.2.2.1
  have hn0 := hFr.2.2.2.2.2.2
  have hx11 : (R .x11).toNat ≤ 0x20000000 := by omega
  clear hB
  rv_introT hR'
  rv_symT hp stop [186] with [hL, hlim] using [hhalt]
  all_goals
    have h12 : 2 ≤ (R .x12).toNat := by
      have a1 : (R .x12).toNat ≠ 1 := fun h => hc_1 (by rw [h14]; exact BitVec.eq_of_toNat_eq (by simpa using h))
      have a0 : (R .x12).toNat ≠ 0 := fun h => hc_2 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    have hnm : (env.next m).toNat ≤ (env.next M0).toNat := by rw [hnx]; exact hn0
    have e13m : (R .x13 + 18446744073709551608#64).toNat = (R .x13).toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hF1, hn1, k1⟩ := fr_heap (a := R .x13 + 18446744073709551608#64) (v := M.getMem (R .x11)) hFr hFr.1
      hlim hnm (by omega) (by omega)
    obtain ⟨hF2, hn2, k2⟩ := fr_heap (a := R .x13) (v := M.getMem (R .x11 + 8#64)) hF1 hFr.1 hlim hnm (by omega)
      (by rw [hn1]; omega)
    have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e11 : (R .x11 + 16#64).toNat = (R .x11).toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hBM := hB0.grow (M := M) (by rw [hn2, hn1])
    clear hW' hW hst hF1 hFr
  · have e12 : (R .x12 + 18446744073709551614#64).toNat = (R .x12).toNat - 2 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e13 : (R .x13 + 16#64).toNat = (R .x13).toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e15 : (R .x15 + 18446744073709551615#64).toNat = (R .x15).toNat - 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ih (R .x15 + 18446744073709551615#64).toNat _ _ (by rw [e15]; omega)
      ⟨⟨M0, ⟨rfl, hF2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    all_goals simp only [Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x10, Tactic.rf_get_x11,
      Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x18,
      Tactic.rf_get_x20, e11, e12, e13, e15]
    · rw [k2 _ (by omega), k1 _ (by omega)]; exact h9
    · rw [k2 _ (by omega), k1 _ (by omega)]; exact h8
    · exact hBM
    · exact h14
    · rw [hw]; grind
    · exact hc
    all_goals omega
  · have e15 : (R .x15).toNat = 1 := by
      have := congrArg BitVec.toNat hc_3
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
    have e10 : (R .x10).toNat + 2 = (R .x12).toNat := by
      have := congrArg BitVec.toNat hw
      rw [BitVec.toNat_add, BitVec.toNat_add] at this; omega
    refine g93 _ _ ⟨M0, ⟨rfl, hF2.2⟩, hBM, hc, ?_, ?_, ?_⟩ <;>
      simp only [Tactic.rf_get_x10, Tactic.rf_get_x11, e11] <;> omega
  · exact hF2.2.1.2.2.1
  · exact hF2.2.1.1.2.1

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.sCp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.sCp
