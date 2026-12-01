/-
  Rv64mc.Proof.MainT.SPe

  `main`'s part `SPe` (labels 117 to 131 or 237): phase `k`'s header (the paths' capacity, `Q`, `n`) stored at
  `P + 24 k`, then the phase loop's next head `IPh (k + 1)`, or, after the last phase, the stream's frame words
  reloaded and `I237`.

  ## Main definitions

  * `hdr3`

  ## Main results

  * `ipe_hdr`, `ipe_iph`, `ipe_i237`, `sPe`
-/

import Rv64mc.Proof.MainT.SPeKeep

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- The three stores of a header `(c, q, n)` at `A`. -/
abbrev hdr3 (M : MachineState) (A c q n : Word) : MachineState :=
  ((M.setMem A c).setMem (A + 8#64) q).setMem (A + 16#64) n

/-- **Phase `k`'s header stored** after `IPe k`: `Fr` and `PL` kept, the phases `< k + 1` built, the frame words
    kept. -/
theorem ipe_hdr {k : Nat} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {R R' : Reg → Word}
    {A c : Word} (hI : IPe k env ret top regs m R M) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hnm : (env.next m).toNat ≤ 0x20000000)
    (hA : A.toNat = (M.getMem (top + 18446744073709551248#64)).toNat + 24 * k) :
    ∃ M0, Fr env ret top regs m M0 R' (hdr3 M A c (R .x8) (R .x20)) ∧
      PL env top M0 (hdr3 M A c (R .x8) (R .x20)) ∧
      Done env (hdr3 M A c (R .x8) (R .x20)) (M.getMem (top + 18446744073709551248#64))
        (M.getMem (top + 18446744073709551240#64)).toNat (k + 1) ∧
      ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → (hdr3 M A c (R .x8) (R .x20)).getMem b = M.getMem b := by
  obtain ⟨M0, Mh, Mp, hFr, hPL, hk, hkph, hD, hGh, h0h, hPh, hDP, hGp, hQ⟩ := hI
  have hlay := env.layout
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hFr.2.1.1.2.1
  have h0 := hFr.2.2.2.2.2.2
  have hm : (env.next m).toNat ≤ (env.next M0).toNat := hnm.trans h0
  obtain hP | ⟨hP1, hP2, hP3⟩ := hPL.2
  · omega
  have hB := (env.next M).isLt
  have e8 : (A + 8#64).toNat = A.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (A + 16#64).toNat = A.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hk24 : 24 * k + 24 ≤ 24 * (M.getMem (top + 18446744073709551240#64)).toNat := by omega
  obtain ⟨hF1, hn1⟩ := KPe.fr_heap_store hFr hR hlim hm (a := A) (v := c) (by omega) (by omega)
  obtain ⟨hF2, hn2⟩ := KPe.fr_heap_store hF1 hR hlim hm (a := A + 8#64) (v := R .x8) (by omega) (by rw [hn1]; omega)
  obtain ⟨hF3, hn3⟩ := KPe.fr_heap_store hF2 hR hlim hm (a := A + 16#64) (v := R .x20) (by omega)
    (by rw [hn2, hn1]; omega)
  have hL1 := KPe.pl_heap_store hPL hlim hnx (by omega) hn1
  have hL2 := KPe.pl_heap_store hL1 hlim (by rw [hn1]; omega) (by rw [hn1]; omega) hn2
  have hL3 := KPe.pl_heap_store hL2 hlim (by rw [hn2, hn1]; omega) (by rw [hn2, hn1]; omega) hn3
  have hrd : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → (hdr3 M A c (R .x8) (R .x20)).getMem b = M.getMem b :=
    fun b hb => by
      rw [KPe.stack_ne (by rw [hn2, hn1]; omega) (by rw [hn2, hn1]; omega) hb,
        KPe.stack_ne (by rw [hn1]; omega) (by rw [hn1]; omega) hb, KPe.stack_ne hnx (by omega) hb]
  refine ⟨M0, hF3, hL3, ?_, hrd⟩
  have hDP' : DoneP env M (R .x8) (R .x20).toNat := by
    rcases hQ with h0 | ⟨-, hq2, -⟩
    · intro j hj; omega
    · exact hDP.grow (Nat.le_refl _) hq2 hGp
  refine KPe.done_succ (hD.grow (by omega) hPh hGh) hDP' hkph (by omega) hnx hA ?_
  rcases hQ with h0 | ⟨hq1, hq2, hq3⟩
  · exact .inl h0
  · exact .inr ⟨by omega, by have := hGp.1; omega, hq3, by omega⟩

/-- **`IPh (k + 1)`** after phase `k`'s header, not the last. -/
theorem ipe_iph {k : Nat} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {R R' : Reg → Word}
    {A c : Word} (hI : IPe k env ret top regs m R M) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hnm : (env.next m).toNat ≤ 0x20000000)
    (hA : A.toNat = (M.getMem (top + 18446744073709551248#64)).toNat + 24 * k)
    (h8 : R' .x8 = M.getMem (top + 18446744073709551264#64) + 1#64)
    (hne : ¬M.getMem (top + 18446744073709551264#64) + 1#64 =
      (hdr3 M A c (R .x8) (R .x20)).getMem (top + 18446744073709551240#64)) :
    IPh (k + 1) env ret top regs m R' (hdr3 M A c (R .x8) (R .x20)) := by
  have hk := hI.choose_spec.choose_spec.choose_spec.2.2.1
  have hkph := hI.choose_spec.choose_spec.choose_spec.2.2.2.1
  obtain ⟨M0, hF, hL, hD, hrd⟩ := ipe_hdr hI hR hlim hnm hA (c := c)
  have e240 : (top + 18446744073709551240#64).toNat = top.toNat - 376 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e248 : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hrd _ (by omega)] at hne
  have hph := (M.getMem (top + 18446744073709551240#64)).isLt
  have hk1 : (M.getMem (top + 18446744073709551264#64) + 1#64).toNat = k + 1 := by
    rw [BitVec.toNat_add, hk, BitVec.toNat_ofNat]; omega
  have hlt : k + 1 < (M.getMem (top + 18446744073709551240#64)).toNat := by
    rcases Nat.lt_or_ge (k + 1) (M.getMem (top + 18446744073709551240#64)).toNat with h | h
    · exact h
    · exact absurd (BitVec.eq_of_toNat_eq (by omega)) hne
  refine ⟨M0, hF, hL, by rw [h8, hk1], by rw [hrd _ (by omega)]; exact hlt, ?_⟩
  rw [hrd _ (by omega), hrd _ (by omega)]
  exact hD

/-- **`I237`** after the last phase's header, the stream's frame words reloaded. -/
theorem ipe_i237 {k : Nat} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {R R' : Reg → Word}
    {A c : Word} (hI : IPe k env ret top regs m R M) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hnm : (env.next m).toNat ≤ 0x20000000)
    (hA : A.toNat = (M.getMem (top + 18446744073709551248#64)).toNat + 24 * k)
    (heq : M.getMem (top + 18446744073709551264#64) + 1#64 =
      (hdr3 M A c (R .x8) (R .x20)).getMem (top + 18446744073709551240#64))
    (h8 : R' .x8 = (hdr3 M A c (R .x8) (R .x20)).getMem (top + 18446744073709551280#64))
    (h9 : R' .x9 = (hdr3 M A c (R .x8) (R .x20)).getMem (top + 18446744073709551240#64))
    (h18 : R' .x18 = (hdr3 M A c (R .x8) (R .x20)).getMem (top + 18446744073709551232#64))
    (h20 : R' .x20 = (hdr3 M A c (R .x8) (R .x20)).getMem (top + 18446744073709551216#64)) :
    I237 env ret top regs m R' (hdr3 M A c (R .x8) (R .x20)) := by
  have hk := hI.choose_spec.choose_spec.choose_spec.2.2.1
  have hkph := hI.choose_spec.choose_spec.choose_spec.2.2.2.1
  obtain ⟨M0, hF, hL, hD, hrd⟩ := ipe_hdr hI hR hlim hnm hA (c := c)
  have e240 : (top + 18446744073709551240#64).toNat = top.toNat - 376 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e248 : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hph := (M.getMem (top + 18446744073709551240#64)).isLt
  have hk1 : (M.getMem (top + 18446744073709551264#64) + 1#64).toNat = k + 1 := by
    rw [BitVec.toNat_add, hk, BitVec.toNat_ofNat]; omega
  rw [hrd _ (by omega)] at heq
  have h9' : (R' .x9).toNat = k + 1 := by rw [h9, hrd _ (by omega), ← heq, hk1]
  refine ⟨M0, hF, h8, by rw [h20, h18]; exact hL.1, ?_, ?_⟩
  · rw [h9', ← hk1, heq, ← hrd _ (by omega)]; exact hL.2
  · rw [h9', hrd _ (by omega)]
    rw [← heq, hk1] at hD
    exact hD

/-- **`SPe`**: from `IPe k`, phase `k`'s header stored, then `IPh (k + 1)` or `I237`. -/
theorem sPe (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 416 ≤ need) : SPe env p i need := by
  intro k Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 262 (IPh (k + 1)) := houts (262, IPh (k + 1)) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 474 I237 := houts (474, I237) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨words, ⟨-, -, -, hnx⟩, -⟩ := hC
  have hnm : (env.next m).toNat ≤ 0x20000000 := by rw [hnx]; decide
  have hI0 := hI
  obtain ⟨M0, Mh, Mp, hFr, hPL, hk, hkph, hD, hGh, h0h, hPh, -⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 := hFr.1
  clear houts hD
  have hlay := env.layout
  have htop := hW.top_le
  have hM := hFr.2.1
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain hP | ⟨hP1, hP2, hP3⟩ := hPL.2
  · omega
  have hG0 := hFr.2.2.2.2.1
  have h0 := hFr.2.2.2.2.2.2
  have hK : (M.getMem (top + 18446744073709551264#64) <<< 4 + M.getMem (top + 18446744073709551264#64) <<< 3).toNat
      = 24 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hk]
    omega
  have hAn : (M.getMem (top + 18446744073709551248#64) +
      (M.getMem (top + 18446744073709551264#64) <<< 4 + M.getMem (top + 18446744073709551264#64) <<< 3)).toNat =
      (M.getMem (top + 18446744073709551248#64)).toNat + 24 * k := by
    rw [BitVec.toNat_add, hK]; omega
  clear hK hFr hPL hGh
  rv_introT hR
  rv_symT hp stop [262, 474] with [hlim]
  all_goals generalize hAg : M.getMem (top + 18446744073709551248#64) +
      (M.getMem (top + 18446744073709551264#64) <<< 4 + M.getMem (top + 18446744073709551264#64) <<< 3) = A
    at hc hAn ⊢
  · refine g2 _ _ ?_
    refine ipe_i237 (A := A) (c := M.getMem (top + 18446744073709551256#64)) hI0 ?_ hlim hnm hAn ?_ ?_ ?_ ?_
      ?_
    · rw [Tactic.rf_get_x2]
    · exact hc
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x18]
    · rw [Tactic.rf_get_x20]
  · refine g1 _ _ (ipe_iph (A := A) (c := M.getMem (top + 18446744073709551256#64)) hI0 ?_ hlim hnm hAn ?_
      hc)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.sPe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.sPe
