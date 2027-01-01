/-
  LeanVM.Guest.B1.Sig.SphincsHonestFors

  `verify_lean_sphincs`'s FORS trees and FORS key hold at the honest words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestVerify
public import LeanVM.Guest.B1.Sig.KeyStreamHonest
public import LeanVM.Guest.B1.Sig.SphincsFors
public import LeanVM.Guest.B1.Sig.SphincsDigestHonest
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# FORS, honestly

* `value_sat`, `node_sat`: a hash `Th(P, ADRS, x)` of one value, or of a node's children in the order of a bit, holds
  when its first three words hold `P ‖ ADRS`, its inputs are their values' words and its output the step's value, cut
  where a block boundary cuts it (`cutWords`);
* a FORS tree's node `z` is one step over the prefix `P ‖ ADRS` of its address and its two children
  in the order of its leaf index's bit `z - 1` (`shFors_succ_kstep`), its leaf one step over the
  secret (`shFors_zero`);
* the prefix's words hold that address (`forsPre`), word `2` the arm's constant and the hinted `fq`
  (`forsLow_a`);
* so every node's row holds (`forsNode_row`, `forsLeaf_row`), the root's writing its value into the
  FORS key's stream (`roots_cells`);
* the FORS key's rows hash `P ‖ ADRS ‖ roots` (`shKeyInput`) over that stream (`forsKey_sat`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value
  LeanVM.Core.Value.Keccak

@[expose] public section

/-! ## The hashes' rows -/

/-- **A hash of one value holds** when its output is the step's value. -/
theorem value_sat {X : Type} {rd : Reader} {ρ : X → E} {c0 t a x : Tm X} {outs : List (Tm X)} {cut : ℕ}
    {pre W : List UInt8} (hpre : ThHolds (c0.eval ρ) (t.eval ρ) (a.eval ρ) ∧
      thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ) = pre)
    (hW : W.length = 20) (hx : x.eval ρ = valueWord W) (hc : cut = 0 ∨ ∃ p : Fin 5, cut = packOffset p)
    (ho : outs.length = if cut = 0 then 1 else 2) (hout : outs.map (Tm.eval ρ) = cutWords cut (kstep pre W)) :
    (thValue c0 t a x outs cut).Sat rd ρ := by
  rw [thValue_iff hc ho, hx, hpre.2, wordValue_valueWord hW, hout]
  exact ⟨hpre.1, wordHolds_valueWord hW, rfl⟩

/-- **A node's hash holds** when its output is the step's value over its children, in the order of
`bit`. -/
theorem node_sat {rd : Reader} {ρ : SphName → E} {t a x s : Tm SphName} {outs : List (Tm SphName)} {cut bit : ℕ}
    {pre W Y : List UInt8} (hpre : ThHolds (spC0.eval ρ) (t.eval ρ) (a.eval ρ) ∧
      thPre (spC0.eval ρ) (t.eval ρ) (a.eval ρ) = pre)
    (hW : W.length = 20) (hY : Y.length = 20) (hx : x.eval ρ = valueWord W) (hs : s.eval ρ = valueWord Y)
    (hc : cut = 0 ∨ ∃ p : Fin 5, cut = packOffset p) (ho : outs.length = if cut = 0 then 1 else 2)
    (hout : outs.map (Tm.eval ρ) = cutWords cut (kstep pre (nodeOrder bit W Y))) :
    (spNode t a bit x s outs cut).Sat rd ρ := by
  rw [spNode_iff hc ho, hx, hs, hpre.2, wordValue_valueWord hW, wordValue_valueWord hY, hout]
  exact ⟨hpre.1, ⟨wordHolds_valueWord hW, wordHolds_valueWord hY⟩, rfl⟩

section Fors

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-! ## The nodes' values -/

theorem shFors_zero {ch : ℕ} (hch : ch < 17) :
    shFors pk m σ ch 0 = kstep (shP pk ++ HashSig.address 0 (shTreeL pk m σ 0) Sphincs.OverPermutation.AddressType.forsTree (shLeafL pk m σ 0) 0
      (ch * 2 ^ 10 + shS pk m σ ch)) (shSec σ ch) := by
  show Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 _ _ _ ch 0 _ _) = _
  exact forsNode_kstep length_shP _ _ _ _ _ (by rw [length_shSec hch]; norm_num)

theorem shFors_succ_kstep {ch z : ℕ} (hch : ch < 17) (hz : z < 10) :
    shFors pk m σ ch (z + 1) = kstep (shP pk ++ HashSig.address 0 (shTreeL pk m σ 0) Sphincs.OverPermutation.AddressType.forsTree (shLeafL pk m σ 0) (z + 1)
      (ch * 2 ^ (10 - (z + 1)) + shS pk m σ ch / 2 ^ (z + 1)))
      (if shS pk m σ ch / 2 ^ z % 2 = 0 then shFors pk m σ ch z ++ shFsib σ ch z
        else shFsib σ ch z ++ shFors pk m σ ch z) := by
  show Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 _ _ _ ch (z + 1) _ _) = _
  rw [forsNode_kstep length_shP _ _ _ _ _]
  · rfl
  · have h1 := length_forsAt (P := shP pk) (tree := shTreeL pk m σ 0) (leaf := shLeafL pk m σ 0) (ch := ch)
      (s := shS pk m σ ch) (sib := shFsib σ ch) (sec := shSec σ ch) z
    have h2 := length_shFsib (σ := σ) hch hz
    split_ifs <;> simp [h1, h2]

/-! ## The prefix cells -/

/-- **A FORS node's prefix holds `P ‖ ADRS`** of its address, when its word `2` is
`adrs_words(z, W3)`. -/
theorem forsPre {a : Tm SphName} {z W3 : ℕ} (hz : z < 256)
    (ha : a.eval (sphHonest pk m σ rd bb p) = wordN (adrsW z W3)) :
    ThHolds ((spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p))
        ((spTf : Tm SphName).eval (sphHonest pk m σ rd bb p)) (a.eval (sphHonest pk m σ rd bb p)) ∧
      thPre ((spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p))
        ((spTf : Tm SphName).eval (sphHonest pk m σ rd bb p)) (a.eval (sphHonest pk m σ rd bb p)) =
        shP pk ++ HashSig.address 0 (shTreeL pk m σ 0) Sphincs.OverPermutation.AddressType.forsTree (shLeafL pk m σ 0) z W3 :=
  ha ▸ (spForsType_eq ▸ (sh_key_words (l := 0) (by decide)).row (by decide) hz W3 :)

/-! ## The rows -/

/-- **A FORS node's row holds**, its children in the order of its index's bit. -/
theorem forsNode_row {ch z : ℕ} (hch : ch < 17) (hz1 : 1 ≤ z) (hz10 : z ≤ 10) {a : Tm SphName}
    (ha : a.eval (sphHonest pk m σ rd bb p) = wordN (adrsW z (ch * 2 ^ (10 - z) + shS pk m σ ch / 2 ^ z)))
    {bit cut : ℕ} (hbit : bit = shS pk m σ ch / 2 ^ (z - 1) % 2) {outs : List (Tm SphName)}
    (hc : cut = 0 ∨ ∃ p : Fin 5, cut = packOffset p) (ho : outs.length = if cut = 0 then 1 else 2)
    (hout : outs.map (Tm.eval (sphHonest pk m σ rd bb p)) = cutWords cut (shFors pk m σ ch z)) :
    (spNode spTf a bit (sv (.fcur ch (z - 1))) (sv (.fsib ch (z - 1))) outs cut).Sat rd
      (sphHonest pk m σ rd bb p) := by
  obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hbit ⊢
  refine node_sat (forsPre (by omega) ha) (length_forsAt z) (length_shFsib hch (by omega)) rfl rfl hc ho ?_
  rw [hout, shFors_succ_kstep hch (by omega), hbit]
  rfl

/-- **A FORS leaf's row holds.** -/
theorem forsLeaf_row {ch : ℕ} (hch : ch < 17) {a : Tm SphName}
    (ha : a.eval (sphHonest pk m σ rd bb p) = wordN (adrsW 0 (ch * 2 ^ 10 + shS pk m σ ch))) :
    (thValue spC0 spTf a (sv (.fsec ch)) [sv (.fcur ch 0)] 0).Sat rd (sphHonest pk m σ rd bb p) := by
  refine value_sat (forsPre (by norm_num) ha) (length_shSec hch) rfl (.inl rfl) rfl ?_
  rw [← shFors_zero hch]
  rfl

/-! ## A FORS tree's arms -/

theorem rho_fq (ch z : ℕ) :
    sphHonest pk m σ rd bb p (.fq ch z) = Prover.indexWord (32 * (shS pk m σ ch / 32) / 2 ^ z) := by
  show Prover.indexWord (shS pk m σ ch / 2 ^ 5 * 2 ^ 5 / 2 ^ z) = _
  congr 2
  omega

theorem bit_low {s j : ℕ} (hj : j < 5) : s / 2 ^ j % 2 = s % 32 / 2 ^ j % 2 := by
  interval_cases j <;> omega

theorem shS_lt_1024 {ch : ℕ} (hch : ch < 17) : shS pk m σ ch < 2 ^ 10 := by
  have := shS_spec (pk := pk) (m := m) (σ := σ) hch
  have h1 := shKv_lt (pk := pk) (m := m) (σ := σ) (2 * ch) (by omega)
  have h2 := shKv_lt (pk := pk) (m := m) (σ := σ) (2 * ch + 1) (by omega)
  simp only [spN, show 2 * ch < 34 by omega, show 2 * ch + 1 < 34 by omega, ite_true] at h1 h2
  omega

/-- **A FORS tree's low arm's rows hold** at its leaf index's low half. -/
theorem forsLow_rows {ch b : ℕ} (hch : ch < 17) (hb : b = shS pk m σ ch % 32) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) (spForsLow ch b) := by
  have hs := shS_lt_1024 (pk := pk) (m := m) (σ := σ) hch
  rw [spForsLow, Cmd.satList_unroll]
  intro z _ hz
  have hz' : z < 6 := by simpa [spHalf_eq] using hz
  have ha := forsLow_a (ρ := sphHonest pk m σ rd bb p) (ch := ch) (z := z) (b := b) (h := shS pk m σ ch / 32)
    (by omega) (by omega) (by omega) (rho_fq ch z)
  rw [show 32 * (shS pk m σ ch / 32) + b = shS pk m σ ch by omega] at ha
  by_cases h0 : z = 0
  · subst h0
    simp only [↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true]
    exact forsLeaf_row hch (by simpa using ha)
  · simp only [h0, ↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true]
    refine forsNode_row hch (by omega) (by omega) ha ?_ (.inl rfl) rfl rfl
    rw [hb]
    exact (bit_low (show z - 1 < 5 by omega)).symm

/-! ### The accumulators -/

theorem acc_sat {q s : ℕ} (hq : q < 2) (hs : s < 39) (hw : spWrites q s = true) :
    (spAccEq q s (spCst s (shKv pk m σ s) q)).Sat rd (sphHonest pk m σ rd bb p) :=
  (spAccTerm_eval hq hs hw (c := fun j => spCst j (shKv pk m σ j) q)
    (fun j hj h => spCst_zero j hj _ (shKv_lt j hj) q hq h) fun _ _ _ => rfl).symm

theorem spWrites_fors : ∀ ch < 17, spCellOf ch < 2 ∧ spWrites (spCellOf ch) (2 * ch) = true ∧
    (spCrosses ch = true → spCellOf ch + 1 < 2 ∧ spWrites (spCellOf ch + 1) (2 * ch) = true) ∧
    spWrites (spCellOf ch) (2 * ch + 1) = true := by
  decide +kernel

theorem spCst_fors_low {ch k q : ℕ} (hch : ch < 17) : spCst (2 * ch) k q = spMdBits ch 0 k q := by
  simp only [spCst, show 2 * ch < 34 by omega, ↓reduceIte, show 2 * ch / 2 = ch by omega,
    show 2 * ch % 2 = 0 by omega]

theorem spCst_fors_high {ch k q : ℕ} (hch : ch < 17) : spCst (2 * ch + 1) k q = spMdBits ch 1 k q := by
  simp only [spCst, show 2 * ch + 1 < 34 by omega, ↓reduceIte, show (2 * ch + 1) / 2 = ch by omega,
    show (2 * ch + 1) % 2 = 1 by omega]

theorem shKv_even {ch : ℕ} (hch : ch < 17) : shKv pk m σ (2 * ch) = shS pk m σ ch % 32 := by
  rw [← shFw_kv (show 2 * ch < 34 by omega)]
  unfold shFw
  rw [ite_eq_left (by omega), show 2 * ch / 2 = ch by omega]
  norm_num

theorem shKv_odd {ch : ℕ} (hch : ch < 17) : shKv pk m σ (2 * ch + 1) = shS pk m σ ch / 32 := by
  rw [← shFw_kv (show 2 * ch + 1 < 34 by omega)]
  unfold shFw
  rw [ite_eq_right (by omega), show (2 * ch + 1) / 2 = ch by omega]
  norm_num

/-- **A FORS tree's low arm holds**: its rows and its accumulators. -/
theorem forsLowArm_sat {ch b : ℕ} (hch : ch < 17) (hb : b = shS pk m σ ch % 32) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) (spForsLowArm ch b) := by
  obtain ⟨hq, hw0, hw1, -⟩ := spWrites_fors ch hch
  have hkv : b = shKv pk m σ (2 * ch) := by rw [hb, shKv_even hch]
  unfold spForsLowArm
  simp only [Cmd.satList_append]
  refine ⟨⟨forsLow_rows hch hb, ?_⟩, ?_⟩
  · have := acc_sat (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) hq (show 2 * ch < 39 by omega) hw0
    rw [← hkv, spCst_fors_low hch] at this
    exact ⟨this, trivial⟩
  · split_ifs with hc
    · have := acc_sat (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) (hw1 hc).1
        (show 2 * ch < 39 by omega) (hw1 hc).2
      rw [← hkv, spCst_fors_low hch] at this
      exact ⟨this, trivial⟩
    · trivial

theorem length_of_mem_shRoots : ∀ v ∈ shRoots pk m σ, v.length = 20 := fun v hv => by
  obtain ⟨ch, -, rfl⟩ := List.mem_map.mp hv
  exact length_forsAt 10

/-- **The FORS key's stream holds the roots**, root `ch` where the tree's top node writes it. -/
theorem roots_cells {ch : ℕ} (hch : ch < 17) :
    (streamCells (fun k => (sv (.roots k) : Tm SphName)) ch).map (Tm.eval (sphHonest pk m σ rd bb p)) =
      cutWords (streamCut ch) (shFors pk m σ ch 10) := by
  have hl : ch < (shRoots pk m σ).length := by simpa [shRoots, Sphincs.forsTreeCount] using hch
  refine (streamCells_hinted length_of_mem_shRoots (fun _ => rfl) hl).trans ?_
  congr 1
  simp only [shRoots, List.getElem_map, List.getElem_range]

theorem pin_eq {h z : ℕ} (hz : z ≤ 5) : 32 * h / 2 ^ z = h * 2 ^ (5 - z) := by
  interval_cases z <;> omega

/-- **A FORS tree's high arm's rows hold** at its leaf index's high half. -/
theorem forsHigh_rows {ch hb : ℕ} (hch : ch < 17) (hhb : hb = shS pk m σ ch / 32) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) (spForsHigh ch hb) := by
  have hs32 : shS pk m σ ch = 32 * hb + shS pk m σ ch % 32 := by omega
  rw [spForsHigh, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_unroll]
  refine ⟨fun z _ hz => ?_, fun z h1 h2 => ?_⟩
  · have hz' : z ≤ 5 := by simp [spHalf_eq] at hz; omega
    refine ⟨?_, trivial⟩
    show sphHonest pk m σ rd bb p (.fq ch z) = wordN (adrsW 0 (hb * 2 ^ (spHalf - z)))
    rw [rho_fq, indexWord_eq, spHalf_eq, hhb, pin_eq hz']
  · have h1' : 6 ≤ z := by simpa [spHalf_eq] using h1
    have h2' : z < 11 := by simpa [spHeight_eq] using h2
    have hdiv : ∀ j, 5 ≤ j → hb / 2 ^ (j - spHalf) = shS pk m σ ch / 2 ^ j := fun j hj => by
      rw [hs32, fors_high_div hj (Nat.mod_lt _ (by norm_num)), spHalf_eq]
    have ha : (cn (adrsW z (ch * 2 ^ (spHeight - z) + hb / 2 ^ (z - spHalf))) : Tm SphName).eval
        (sphHonest pk m σ rd bb p) = wordN (adrsW z (ch * 2 ^ (10 - z) + shS pk m σ ch / 2 ^ z)) := by
      rw [hdiv z (by omega), spHeight_eq]
      rfl
    have hbit : hb / 2 ^ (z - 1 - spHalf) % 2 = shS pk m σ ch / 2 ^ (z - 1) % 2 := by rw [hdiv _ (by omega)]
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
    by_cases hz10 : z = 10
    · subst hz10
      simp only [spHeight_eq, ↓reduceIte]
      exact forsNode_row hch (by omega) (by omega) ha hbit (streamCut_eq ch) (length_streamCells _ ch)
        (roots_cells hch)
    · simp only [spHeight_eq, hz10, ↓reduceIte]
      exact forsNode_row hch (by omega) (by omega) ha hbit (.inl rfl) rfl rfl

theorem spArms_eq : spArms = 32 := rfl

/-- **A FORS tree's high arm holds**: its rows and its accumulator. -/
theorem forsHighArm_sat {ch hb : ℕ} (hch : ch < 17) (hhb : hb = shS pk m σ ch / 32) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) (spForsHighArm ch hb) := by
  obtain ⟨hq, -, -, hw2⟩ := spWrites_fors ch hch
  have hkv : hb = shKv pk m σ (2 * ch + 1) := by rw [hhb, shKv_odd hch]
  unfold spForsHighArm
  rw [Cmd.satList_append]
  refine ⟨forsHigh_rows hch hhb, ?_⟩
  have := acc_sat (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) hq (show 2 * ch + 1 < 39 by omega) hw2
  rw [← hkv, spCst_fors_high hch] at this
  exact ⟨this, trivial⟩

/-- **FORS tree `ch`'s two dispatches hold.** -/
theorem forsTree_sat {ch : ℕ} (hch : ch < 17) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) (spForsTree ch) := by
  have hs := shS_lt_1024 (pk := pk) (m := m) (σ := σ) hch
  refine ⟨?_, ?_, trivial⟩
  · refine match_honest (a := shS pk m σ ch % 32) (by simp [spArms_eq]; omega) ?_ ?_
    · show Prover.count (shFw pk m σ (2 * ch)) = _
      unfold shFw
      rw [ite_eq_left (by omega), show 2 * ch / 2 = ch by omega]
      norm_num
    · rw [List.getElem_map, List.getElem_range]
      exact forsLowArm_sat hch rfl
  · refine match_honest (a := shS pk m σ ch / 32) (by simp [spArms_eq]; omega) ?_ ?_
    · show Prover.count (shFw pk m σ (2 * ch + 1)) = _
      unfold shFw
      rw [ite_eq_right (by omega), show (2 * ch + 1) / 2 = ch by omega]
      norm_num
    · rw [List.getElem_map, List.getElem_range]
      exact forsHighArm_sat hch rfl

/-! ## The FORS key -/

/-- **The FORS key's rows hold.** -/
theorem forsKey_sat : Cmd.SatList rd (sphHonest pk m σ rd bb p) spForsKey :=
  streamHash_hinted (values := shRoots pk m σ) streamOk_17 (by simp [shRoots, Sphincs.forsTreeCount])
    length_of_mem_shRoots
    (spRootsType_eq ▸ (sh_key_words (l := 0) (by decide)).row_zero (by decide) :)
    (fun _ => rfl) (fun _ => rfl) rfl

end Fors

end
end LeanVM.Guest.B1.Sig
