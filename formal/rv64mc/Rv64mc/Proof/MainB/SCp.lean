/-
  Rv64mc.Proof.MainB.SCp

  `main`'s part `SCpB` (labels 74 to 92) with no abort: `MainT.sCp`'s copy loop with `BcW` and the decoder, by
  `Total.loop` with the scalars left (`a5`) as the measure. Each scalar is the decoder's read of two words
  (`sCp_step`), which gives back 128 bytes against the 16 it had reserved; the two `halt`s at the loop's head (one or
  no word left) are its abort (`sCp_short`). After the last scalar the decoder passes to the phases' count without a
  word (`s64_zero`), and the `halt` on no word left for it is its abort.

  ## Main results

  * `sCp_sub2`, `sCp_step`, `sCp_short`, `sCpB`
-/

import Rv64mc.Proof.MainB.S64
import Rv64mc.Proof.MainT.SCp

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (fr_heap)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

theorem sCp_sub2 (x : Word) : x - 2#64 = x + 18446744073709551614#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **A scalar read**: two words, 16 bytes on. -/
theorem sCp_step {words : List Word} {bc : List LeanVM.Parameters.K} {pi : LeanVM.Protocol.Digest} {n : Nat}
    {acc : List LeanVM.Parameters.E} {pos : Nat} {ptr len : Word}
    (hD : DecodeAt words (.stream bc pi (n + 1) acc) pos ptr len) (h2 : 2 ≤ len.toNat) :
    ∃ acc', DecodeAt words (.stream bc pi n acc') (pos + 2) (ptr + 16#64) (len - 2#64) := by
  have hl := hD.len_toNat
  have hle : pos + 2 ≤ words.length := by omega
  have hlen : (words.drop pos).length = words.length - pos := List.length_drop
  rcases hr : words.drop pos with _ | ⟨c0, _ | ⟨c1, r⟩⟩ <;> rw [hr] at hlen <;>
    simp only [List.length_nil, List.length_cons] at hlen
  all_goals try omega
  have er : words.drop (pos + 2) = r := by rw [← List.drop_drop, hr]; rfl
  exact ⟨_, hD.advance (k := 2) hle (by rw [hr, er]; rfl)⟩

/-- A scalar asked of fewer than two words: the decoder aborts. -/
theorem sCp_short {words : List Word} {bc : List LeanVM.Parameters.K} {pi : LeanVM.Protocol.Digest} {n : Nat}
    {acc : List LeanVM.Parameters.E} {pos : Nat} {ptr len : Word}
    (hD : DecodeAt words (.stream bc pi (n + 1) acc) pos ptr len) (h : len.toNat < 2) : decodeInput words = none := by
  apply hD.abort
  have hl : (words.drop pos).length < 2 := by rw [List.length_drop, ← hD.len_toNat]; exact h
  generalize words.drop pos = r at hl ⊢
  match r, hl with
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => simp only [List.length_cons] at h; omega

/-- **`SCpB`**: from the copy loop's head `ICpB`, the loop, then `I93B`; no abort. -/
theorem sCpB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {need : Nat} (hn : 416 ≤ need) (words : List Word) : SCpB env words p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts
  have g93 : Goes env p i Q ret top rest regs m 186 (I93B words) := houts (186, I93B words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, hnx⟩, -, hd, hend⟩ := hC
  clear houts
  have hlay := env.layout
  have htop := hW.top_le
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
  intro R M hI
  refine Total.loop (I := rvIsa)
    (fun k (R : Reg → Word) (M : MachineState) => ICpB words env ret top regs m R M ∧ (R Reg.x15).toNat = k) ?_ _ R M
    ⟨hI, rfl⟩
  clear R M hI
  intro k R M ⟨hI, hk⟩ ih
  obtain ⟨M0, ⟨hFr, h9, h8, hB, h14, hw, h15, h15l, hsrc, h9l, h11a, hdst⟩, hbw, bc, pi, acc, pos, hD, hbud⟩ := hI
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
  obtain ⟨n, hn1⟩ : ∃ n, (R .x15).toNat = n + 1 := ⟨(R .x15).toNat - 1, by omega⟩
  rw [hn1] at hD hbud
  have ho1 : owe (.stream bc pi (n + 1) acc) = 16 * (n + 1) := rfl
  rw [ho1] at hbud
  rv_introT hR'
  rv_symT hp stop [186, 554] with [hlim]
  · exact absurd (sCp_short hD (by rw [hc, h14]; decide)) hd
  · exact absurd (sCp_short hD (by rw [hc]; decide)) hd
  all_goals
    have h12 : 2 ≤ (R .x12).toNat := by
      have a1 : (R .x12).toNat ≠ 1 := fun h => hc_1 (by rw [h14]; exact BitVec.eq_of_toNat_eq (by simpa using h))
      have a0 : (R .x12).toNat ≠ 0 := fun h => hc_2 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    obtain ⟨acc', hD'⟩ := sCp_step hD h12
    rw [sCp_sub2] at hD'
    have hp2 := hD'.2.2.1
    have hnm : (env.next m).toNat ≤ (env.next M0).toNat := by rw [hnx]; exact hn0
    have e13m : (R .x13 + 18446744073709551608#64).toNat = (R .x13).toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hF1, hn1', k1⟩ := fr_heap (a := R .x13 + 18446744073709551608#64) (v := M.getMem (R .x11)) hFr hFr.1
      hlim hnm (by omega) (by omega)
    obtain ⟨hF2, hn2, k2⟩ := fr_heap (a := R .x13) (v := M.getMem (R .x11 + 8#64)) hF1 hFr.1 hlim hnm (by omega)
      (by rw [hn1']; omega)
    have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e11 : (R .x11 + 16#64).toNat = (R .x11).toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hBM := hB0.grow (M := M) (by rw [hn2, hn1'])
    clear hW' hW hst hF1 hFr
  · have e12 : (R .x12 + 18446744073709551614#64).toNat = (R .x12).toNat - 2 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e13 : (R .x13 + 16#64).toNat = (R .x13).toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e15 : (R .x15 + 18446744073709551615#64).toNat = (R .x15).toNat - 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e15n : (R .x15 + 18446744073709551615#64).toNat = n := by rw [e15]; omega
    have hD3 : DecodeAt words (.stream bc pi (R .x15 + 18446744073709551615#64).toNat acc') (pos + 2)
        (R .x11 + 16#64) (R .x12 + 18446744073709551614#64) := by rw [e15n]; exact hD'
    have hb3 : (env.next ((M.setMem (R .x13 + 18446744073709551608#64) (M.getMem (R .x11))).setMem (R .x13)
        (M.getMem (R .x11 + 8#64)))).toNat + 64 * (words.length - (pos + 2)) ≤
        Tb + owe (.stream bc pi (R .x15 + 18446744073709551615#64).toNat acc') := by
      show _ ≤ Tb + 16 * _
      rw [hn2, hn1', e15n]; omega
    refine ih (R .x15 + 18446744073709551615#64).toNat _ _ (by rw [e15]; omega)
      ⟨⟨M0, ⟨⟨rfl, hF2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hbw, bc, pi, acc', pos + 2, hD3, hb3⟩, rfl⟩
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
  all_goals
    have e15 : (R .x15).toNat = 1 := by
      have := congrArg BitVec.toNat hc_3
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
    have e10 : (R .x10).toNat + 2 = (R .x12).toNat := by
      have := congrArg BitVec.toNat hw
      rw [BitVec.toNat_add, BitVec.toNat_add] at this; omega
    have hn0' : n = 0 := by omega
    subst hn0'
    have e1210 : R .x12 + 18446744073709551614#64 = R .x10 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [e1210] at hD'
    have hD93 := s64_zero hD'
  · have hb3 : (env.next ((M.setMem (R .x13 + 18446744073709551608#64) (M.getMem (R .x11))).setMem (R .x13)
        (M.getMem (R .x11 + 8#64)))).toNat + 64 * (words.length - (pos + 2)) ≤
        Tb + owe (.phaseCount ⟨bc, pi, acc'⟩) := by
      show _ ≤ Tb + 0
      rw [hn2, hn1']; omega
    refine g93 _ _ ⟨M0, ⟨⟨rfl, hF2.2⟩, hBM, hc, ?_, ?_, ?_⟩, hbw, _, pos + 2, hD93, hb3⟩ <;>
      simp only [Tactic.rf_get_x10, Tactic.rf_get_x11, e11] <;> omega
  · exact absurd (hD93.abort (by rw [hD93.len_eq_zero.1 hc]; rfl)) hd

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.sCpB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.sCpB
