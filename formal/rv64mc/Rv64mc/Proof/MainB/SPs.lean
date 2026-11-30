/-
  Rv64mc.Proof.MainB.SPs

  `main`'s part `SPsB` with no abort (labels 154 to 167): path `i`'s header stored at `Q + 56 i`, as `MainT.sPs`,
  then `IPaB k (i + 1)` or, the last path stored, `IPeB k`. No word is read and nothing allocated: the stores lie in
  `Q`'s buffer, apart from the reader's two frame words and below the heap's end, so the decoder (`DB`) is kept with
  its budget, and `BcW` at the same `M0`.

  ## Main results

  * `ipsB_next'`, `ipsB_next`, `sPsB`
-/

import Rv64mc.Proof.MainB.SPaBase
import Rv64mc.Proof.MainT.SPs

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.MerkleT (PathT SliceKT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr PL Ph PA Grow DoneP MCtx Fr.keepS PL.keepS Grow.ofKeepS addr56 st7 MemOk.st7
  st7_next st7_keep st7_get)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **After path `i`'s header**, as `MainT.ips_next'` with the same `M0`: `IPaB k (i + 1)` or, the last path stored,
    `IPeB k`, the decoder kept. -/
theorem ipsB_next' {words : List Word} {k i : Nat} {ret top a : Word} {regs R R' : Reg → Word}
    {m M X : MachineState} (hI : IPsB words k i env ret top regs m R M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hW : Windows env top m)
    (hC : MCtx env regs m) (h2 : R' .x2 = sp top) (h8 : R' .x8 = R .x8) (h9 : R' .x9 = R .x9 + 1#64)
    (h20 : R' .x20 = R .x20) (hae : a = R .x8 + (R .x9 <<< 6 - R .x9 <<< 3))
    (hM : (env.next m).toNat ≤ a.toNat → a.toNat + 56 ≤ (env.next M).toNat → Mem env ret top regs m X)
    (hn : a.toNat + 56 ≤ env.heapEnd.toNat → env.next X = env.next M)
    (hk : a.toNat + 56 < 2 ^ 64 → ∀ b : Word, b.toNat < a.toNat ∨ a.toNat + 56 ≤ b.toNat →
      X.getMem b = M.getMem b)
    (hr : a.toNat + 56 < 2 ^ 64 → X.getMem (a + 8#64) = R .x21 ∧ X.getMem (a + 16#64) = R .x22 ∧
      X.getMem (a + 32#64) = R .x27 ∧ X.getMem (a + 40#64) = R .x19) :
    (R .x9 + 1#64 = R .x20 → IPeB words k env ret top regs m R' X) ∧
      (R .x9 + 1#64 ≠ R .x20 → IPaB words k (i + 1) env ret top regs m R' X) := by
  obtain ⟨M0, Mh, Mp, ⟨hF, ⟨hPL, hk', hkph, hi, hin, hD, hGh, hN0h, hPh, hDP, hGp, hQ⟩, hb1, hb2⟩, hBc, q, hDB, hph,
    hpa⟩ := hI
  obtain ⟨hnm, hheap⟩ := hC.numsS
  have hlay := env.layout
  have htop := hW.top_le
  have hMem := hF.2.1
  have hN0 := hF.2.2.2.2.2.2
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  obtain ⟨hQ1, hQ2, hQ3⟩ := hQ.resolve_left (by omega)
  have hGpn := hGp.1
  have ea : a.toNat = (R .x8).toNat + 56 * i := by rw [hae]; exact addr56 hi (by omega)
  have hnX := hn (by omega)
  have hkp := hk (by omega)
  obtain ⟨r8, r16, r32, r40⟩ := hr (by omega)
  have hks : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → X.getMem b = M.getMem b := fun b hb =>
    hkp b (.inr (by omega))
  have hF' : Fr env ret top regs m M0 R' X :=
    hF.keepS h2 (hM (by omega) (by omega)) (by rw [hnX]) (by omega) fun b hb => hkp b (by omega)
  have hPL' : PL env top M0 X := hPL.keepS (by rw [hnX]) (by omega) fun b h1 _ => hks b (by omega)
  have g240 : X.getMem (top + 18446744073709551240#64) = M.getMem (top + 18446744073709551240#64) := hks _ (by tn)
  have g248 : X.getMem (top + 18446744073709551248#64) = M.getMem (top + 18446744073709551248#64) := hks _ (by tn)
  have g264 : X.getMem (top + 18446744073709551264#64) = M.getMem (top + 18446744073709551264#64) := hks _ (by tn)
  have g272 : X.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) := hks _ (by tn)
  have g280 : X.getMem (top + 18446744073709551280#64) = M.getMem (top + 18446744073709551280#64) := hks _ (by tn)
  have hDB' : DB env words (.path q) (X.getMem (top + 18446744073709551272#64))
      (X.getMem (top + 18446744073709551280#64)) X := by
    rw [g272, g280]; exact spa_dbMono hDB (by rw [hnX])
  have hGh' : Grow env Mh X := hGh.ofKeepS (by rw [hnX]) fun b hb => hkp b (.inl (by omega))
  have hnew : PathT env X a := by
    have e88 : a + 8#64 + 8#64 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
    unfold PathT SliceKT Env.Live
    rw [e88, r8, r16, r32, r40, hnX]
    refine ⟨?_, ?_⟩
    · rcases hb1 with h0 | ⟨h1, h2, h3⟩
      · exact .inl (by omega)
      · exact .inr ⟨h2, .inl ⟨by omega, by omega⟩, h3⟩
    · rcases hb2 with h0 | ⟨h1, h2, -⟩
      · exact .inl (by omega)
      · exact .inr ⟨h2, .inl ⟨by omega, by omega⟩⟩
  have hDP' : DoneP env X (R .x8) (i + 1) := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have hP := hDP.grow (n := (R .x20).toNat) (by omega) hQ2 hGp j hj
      have e1 : (R .x8 + BitVec.ofNat 64 (56 * j)).toNat = (R .x8).toNat + 56 * j := toNat_add_ofNat (by omega)
      refine hP.keep (fun c hc => hkp _ (.inl ?_)) (by rw [hnX])
      rw [toNat_add_ofNat (by omega), e1]; omega
    · have eQ : R .x8 + BitVec.ofNat 64 (56 * j) = a :=
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), ea])
      rw [eQ]; exact hnew
  have hi1 : (R .x9 + 1#64).toNat = i + 1 := by rw [BitVec.toNat_add, hi]; simp only [BitVec.toNat_ofNat]; omega
  have hPh' : Ph env M0 Mh X X (X.getMem (top + 18446744073709551248#64)) (R' .x8)
      (X.getMem (top + 18446744073709551240#64)).toNat k (R' .x20).toNat (i + 1) := by
    rw [g240, g248, h8, h20]
    exact ⟨hD, hGh', hN0h, hPh, hDP', Grow.refl X, .inr ⟨hQ1, by rw [hnX]; omega, hQ3⟩⟩
  refine ⟨fun hc => ⟨M0, Mh, X, ⟨hF', hPL', by rw [g264]; exact hk', by rw [g240]; exact hkph, ?_⟩, hBc, q, hDB',
      by rw [g240]; exact hph, ?_⟩,
    fun hc => ⟨M0, Mh, X, ⟨hF', hPL', by rw [g264]; exact hk', by rw [g240]; exact hkph, by rw [h9, hi1],
      ?_, hPh'⟩, hBc, q, hDB', by rw [g240]; exact hph, ?_⟩⟩
  · have e : i + 1 = (R' .x20).toNat := by rw [h20, ← hc, hi1]
    rw [← e] at hPh' ⊢; exact hPh'
  · have e : i + 1 = (R .x20).toNat := by rw [← hc, hi1]
    omega
  · have hne : (R .x9 + 1#64).toNat ≠ (R .x20).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [h20]; omega
  · rw [h20]; omega

/-- **After path `i`'s header**, the memory the template's seven stores give. -/
theorem ipsB_next {words : List Word} {k i : Nat} {ret top : Word} {regs R R' : Reg → Word} {m M : MachineState}
    (hI : IPsB words k i env ret top regs m R M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hW : Windows env top m) (hC : MCtx env regs m) (h2 : R' .x2 = sp top) (h8 : R' .x8 = R .x8)
    (h9 : R' .x9 = R .x9 + 1#64) (h20 : R' .x20 = R .x20) :
    (R .x9 + 1#64 = R .x20 → IPeB words k env ret top regs m R'
        (st7 M (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)) (R .x23) (R .x21) (R .x22) (R .x25) (R .x27) (R .x19)
          (R .x18))) ∧
      (R .x9 + 1#64 ≠ R .x20 → IPaB words k (i + 1) env ret top regs m R'
        (st7 M (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)) (R .x23) (R .x21) (R .x22) (R .x25) (R .x27) (R .x19) (R .x18))) :=
  have hMem : Mem env ret top regs m M := by obtain ⟨_, _, _, ⟨hF, _⟩, _⟩ := hI; exact hF.2.1
  ipsB_next' hI hlim hW hC h2 h8 h9 h20 rfl (fun h1 h2 => MemOk.st7 hMem slots (by omega) h1 h2)
    (fun h => st7_next h) (fun h b hb => st7_keep h hb) (fun h => st7_get h)

/-- **`SPsB`**: path `i`'s header stored, then `IPaB k (i + 1)` or `IPeB k`. -/
theorem sPsB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) (words : List Word) : SPsB env words p i need := by
  intro k i' Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gA : Goes env p i Q ret top rest regs m 336 (IPaB words k (i' + 1)) :=
    houts (336, IPaB words k (i' + 1)) (by simp)
  have gE : Goes env p i Q ret top rest regs m 234 (IPeB words k) := houts (234, IPeB words k) (by simp)
  clear houts
  have hC' := hC.mctx
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨M0, Mh, Mp, ⟨hF, ⟨-, -, -, hi, hin, -, -, hN0h, -, -, hGp, hQ⟩, -, -⟩, -⟩ := id hI
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hMem : Mem env ret top regs m M := hF.2.1
  have hcode : M.code = m.code := hF.2.1.2.1
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1.1.2.1
  have hN0 := hF.2.2.2.2.2.2
  have hheap := hC'.numsS.2
  obtain ⟨hq1, hq2, hq3⟩ := hQ.resolve_left (by omega)
  have hGpn := hGp.1
  have ea : (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)).toNat = (R .x8).toNat + 56 * i' := addr56 hi (by omega)
  have hq1' : 0x10000000 ≤ (R .x8).toNat := by omega
  have hq2' : (R .x8).toNat + 56 * i' + 56 ≤ 0x78000000 := by omega
  clear hF hGp hGpn hN0 hN0h hnM hheap hq1 hq2 hi hin hC
  rv_introT hR
  rv_symT hp stop [336, 234] with [hlim]
  all_goals
    obtain ⟨hE, hA⟩ := ipsB_next (R' := Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9 + 1#64) (R .x9 + 1#64) (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)) (R .x12)
      (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24)
      (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) hI hlim hW hC'
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x20 ..)
  · exact gE _ _ (hE hc)
  · exact gA _ _ (hA hc)

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.sPsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.sPsB
