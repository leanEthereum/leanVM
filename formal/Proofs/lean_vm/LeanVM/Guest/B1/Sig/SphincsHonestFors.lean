/-
  LeanVM.Guest.B1.Sig.SphincsHonestFors

  `verify_lean_sphincs`'s FORS trees and FORS key hold at the honest words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonest
public import LeanVM.Guest.B1.Sig.SphincsDigestHonest
import LeanVM.Guest.B1.Sig.Addr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# FORS, honestly

* a FORS tree's node `z` is one step over the prefix `P ‖ ADRS` of its address and its two children
  in the order of its leaf index's bit `z - 1` (`shFors_succ_kstep`), its leaf one step over the
  secret (`shFors_zero`);
* the prefix cells the arms build spell that address (`forsPre`), its address cell the arm's
  constants and the hinted `fq` (`forsLow_a`, `forsHigh_a`);
* so every node row holds over the honest slots (`forsNode_row`, `forsLeaf_row`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value
  LeanVM.Core.Value.Keccak

@[expose] public section

section Fors

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-! ## The nodes' values -/

/-- **A FORS node is one step.** -/
theorem forsNode_kstep {P : List UInt8} (hP : P.length = 20) (tree leaf c z i : ℕ) {x : List UInt8}
    (hx : x.length ≤ 40) :
    Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf c z i x) =
      kstep (P ++ HashSig.address 0 tree 3 leaf z (c * 2 ^ (10 - z) + i)) x := by
  show Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 P _ x) = _
  refine sph_th_kstep ?_
  simp [HashSig.address, hP]
  omega

theorem shFors_zero {ch : ℕ} (hch : ch < 17) :
    shFors pk m σ ch 0 = kstep (shP pk ++ HashSig.address 0 (shTree pk m σ) 3 (shLeaf pk m σ) 0
      (ch * 2 ^ 10 + shS pk m σ ch)) (shSec σ ch) := by
  show Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 _ _ _ ch 0 _ _) = _
  rw [forsNode_kstep length_shP _ _ _ _ _ (by rw [length_shSec hch]; norm_num)]

theorem shFors_succ_kstep {ch z : ℕ} (hch : ch < 17) (hz : z < 10) :
    shFors pk m σ ch (z + 1) = kstep (shP pk ++ HashSig.address 0 (shTree pk m σ) 3 (shLeaf pk m σ) (z + 1)
      (ch * 2 ^ (10 - (z + 1)) + shS pk m σ ch / 2 ^ (z + 1)))
      (if shS pk m σ ch / 2 ^ z % 2 = 0 then shFors pk m σ ch z ++ shFsib σ ch z
        else shFsib σ ch z ++ shFors pk m σ ch z) := by
  show Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 _ _ _ ch (z + 1) _ _) = _
  rw [forsNode_kstep length_shP _ _ _ _ _]
  · rfl
  · have h1 := length_forsAt (P := shP pk) (tree := shTree pk m σ) (leaf := shLeaf pk m σ) (ch := ch)
      (s := shS pk m σ ch) (sib := shFsib σ ch) (sec := shSec σ ch) z
    have h2 := length_shFsib (σ := σ) hch hz
    split_ifs <;> simp [h1, h2]

/-! ## The prefix cells -/

theorem rho_c0 : (spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p) = eOfNat192 (leNat (shP pk) % 2 ^ 128) :=
  spC0_eval (ρ := sphHonest pk m σ rd bb p) (fun _ _ => rfl)

theorem rho_h4 : sphHonest pk m σ rd bb p (.h 4) = eOfNat192 (leNat (shP pk) / 2 ^ 128) :=
  h4_eval (ρ := sphHonest pk m σ rd bb p) (fun _ _ => rfl)

theorem rho_kp0 : (spKp 0 : Tm SphName).eval (sphHonest pk m σ rd bb p) = eOfNat192 (2 ^ 8 * shL0 pk m σ) :=
  kp0_eval shHx_idx shL0_lt

theorem rho_tf : (spTf : Tm SphName).eval (sphHonest pk m σ rd bb p) =
    eOfNat192 (leNat (shP pk) / 2 ^ 128 + 2 ^ 72 * be4 (32 * shTop pk m σ + shL1 pk m σ) + 3 * 2 ^ 104) :=
  tf_eval rho_h4 p4_lt shHx_idx shTop_lt shL1_lt

theorem rho_tr : (spTr : Tm SphName).eval (sphHonest pk m σ rd bb p) =
    eOfNat192 (leNat (shP pk) / 2 ^ 128 + 2 ^ 72 * be4 (32 * shTop pk m σ + shL1 pk m σ) + 4 * 2 ^ 104) :=
  tr_eval rho_h4 p4_lt shHx_idx shTop_lt shL1_lt

/-- **A FORS node's prefix cells spell `P ‖ ADRS`** of its address, when its address cell is the
number of the address's key pair, height and index. -/
theorem forsPre {a : Tm SphName} {z W3 : ℕ} (hz : z < 256)
    (ha : a.eval (sphHonest pk m σ rd bb p) = eOfNat192 (2 ^ 8 * shL0 pk m σ + 2 ^ 40 * z + 2 ^ 48 * be4 W3)) :
    thPre ((spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p)) ((spTf : Tm SphName).eval (sphHonest pk m σ rd bb p))
      (a.eval (sphHonest pk m σ rd bb p)) =
      shP pk ++ HashSig.address 0 (shTree pk m σ) 3 (shLeaf pk m σ) z W3 := by
  have hl0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  refine pre_of length_shP (p4 := leNat (shP pk) / 2 ^ 128) (by norm_num) shTree_lt (by norm_num)
    (by rw [shLeaf_eq]; omega) hz rho_c0 rfl ?_ ?_
  · rw [rho_tf, shTree_eq]
    refine congrArg eOfNat192 ?_
    ring
  · rw [ha, shLeaf_eq]

/-! ## The slots' names -/

theorem fcur_even (ch z : ℕ) : sphHonest pk m σ rd bb p (.fcur ch (2 * z)) = slotCell (shFors pk m σ ch z) 0 := by
  show slotCell (shFors pk m σ ch (2 * z / 2)) (2 * z % 2) = _
  rw [show 2 * z / 2 = z by omega, show 2 * z % 2 = 0 by omega]

theorem fcur_odd (ch z : ℕ) :
    sphHonest pk m σ rd bb p (.fcur ch (2 * z + 1)) = slotCell (shFors pk m σ ch z) 1 := by
  show slotCell (shFors pk m σ ch ((2 * z + 1) / 2)) ((2 * z + 1) % 2) = _
  rw [show (2 * z + 1) / 2 = z by omega, show (2 * z + 1) % 2 = 1 by omega]

theorem fsib_even (ch z : ℕ) : sphHonest pk m σ rd bb p (.fsib ch (2 * z)) = slotCell (shFsib σ ch z) 0 := by
  show slotCell (shFsib σ ch (2 * z / 2)) (2 * z % 2) = _
  rw [show 2 * z / 2 = z by omega, show 2 * z % 2 = 0 by omega]

theorem fsib_odd (ch z : ℕ) :
    sphHonest pk m σ rd bb p (.fsib ch (2 * z + 1)) = slotCell (shFsib σ ch z) 1 := by
  show slotCell (shFsib σ ch ((2 * z + 1) / 2)) ((2 * z + 1) % 2) = _
  rw [show (2 * z + 1) / 2 = z by omega, show (2 * z + 1) % 2 = 1 by omega]

/-! ## The rows -/

theorem rho_c0_limb2 : ((spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p)).limb 2 = 0 := by
  rw [rho_c0]; exact eOfNat192_limb2 (by have := Nat.mod_lt (leNat (shP pk)) (show 2 ^ 128 > 0 by positivity); omega)

theorem rho_tf_limb2 : ((spTf : Tm SphName).eval (sphHonest pk m σ rd bb p)).limb 2 = 0 := by
  rw [rho_tf]
  have := p4_lt (pk := pk)
  have := be4_lt (32 * shTop pk m σ + shL1 pk m σ)
  exact eOfNat192_limb2 (by omega)

theorem addr_lt {l0 z W3 : ℕ} (hl : l0 < 32) (hz : z < 256) : 2 ^ 8 * l0 + 2 ^ 40 * z + 2 ^ 48 * be4 W3 < 2 ^ 80 := by
  have := be4_lt W3
  omega

/-- **A FORS node's row holds** over the honest slots, its children in the order of its index's bit. -/
theorem forsNode_row {ch z : ℕ} (hch : ch < 17) (hz1 : 1 ≤ z) (hz10 : z ≤ 10) {a : Tm SphName}
    (ha : a.eval (sphHonest pk m σ rd bb p) = eOfNat192 (2 ^ 8 * shL0 pk m σ + 2 ^ 40 * z +
      2 ^ 48 * be4 (ch * 2 ^ (10 - z) + shS pk m σ ch / 2 ^ z)))
    {bit p' : ℕ} (hbit : bit = shS pk m σ ch / 2 ^ (z - 1) % 2) {outs : List (Tm SphName)}
    (hlen : outs.length = placedCells (placeAt p'))
    (hp : placedBytes (placeAt p') (outs.map (Tm.eval (sphHonest pk m σ rd bb p))) = shFors pk m σ ch z)
    (ho : ∀ x ∈ outs.map (Tm.eval (sphHonest pk m σ rd bb p)), x.limb 2 = 0) :
    (if bit = 0 then thNode spC0 spTf a [sv (.fcur ch (2 * z - 2)), sv (.fcur ch (2 * z - 1))]
        [sv (.fsib ch (2 * z - 2)), sv (.fsib ch (2 * z - 1))] outs p'
      else thNode spC0 spTf a [sv (.fsib ch (2 * z - 2)), sv (.fsib ch (2 * z - 1))]
        [sv (.fcur ch (2 * z - 2)), sv (.fcur ch (2 * z - 1))] outs p').Sat rd (sphHonest pk m σ rd bb p) := by
  obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  have e2 : 2 * (z + 1) - 2 = 2 * z := by omega
  have e1 : 2 * (z + 1) - 1 = 2 * z + 1 := by omega
  rw [e2, e1]
  have hl0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have hpre := forsPre (a := a) (z := z + 1) (W3 := ch * 2 ^ (10 - (z + 1)) + shS pk m σ ch / 2 ^ (z + 1))
    (by omega) ha
  have hv := shFors_succ_kstep (pk := pk) (m := m) (σ := σ) hch (show z < 10 by omega)
  have hN := addr_lt (l0 := shL0 pk m σ) (z := z + 1) (W3 := ch * 2 ^ (10 - (z + 1)) + shS pk m σ ch / 2 ^ (z + 1))
    hl0 (by omega)
  have hW : (shFors pk m σ ch z).length = 20 := length_forsAt z
  have hY : (shFsib σ ch z).length = 20 := length_shFsib hch (by omega)
  rw [Nat.add_sub_cancel] at hbit
  by_cases hb : bit = 0
  · rw [ite_eq_left hb]
    refine nodePlaced_sat hpre ha hN rho_c0_limb2 rho_tf_limb2 hW hY (fcur_even ch z) (fcur_odd ch z)
      (fsib_even ch z) (fsib_odd ch z) hlen ?_ ho
    rw [hp, hv, ite_eq_left (by omega)]
  · rw [ite_eq_right hb]
    refine nodePlaced_sat hpre ha hN rho_c0_limb2 rho_tf_limb2 hY hW (fsib_even ch z) (fsib_odd ch z)
      (fcur_even ch z) (fcur_odd ch z) hlen ?_ ho
    rw [hp, hv, ite_eq_right (by omega)]

/-- **A FORS leaf's row holds** over the honest slots. -/
theorem forsLeaf_row {ch : ℕ} (hch : ch < 17) {a : Tm SphName}
    (ha : a.eval (sphHonest pk m σ rd bb p) = eOfNat192 (2 ^ 8 * shL0 pk m σ + 2 ^ 40 * 0 +
      2 ^ 48 * be4 (ch * 2 ^ 10 + shS pk m σ ch))) :
    (thValue spC0 spTf a [sv (.fsec ch 0), sv (.fsec ch 1)] [sv (.fcur ch 0), sv (.fcur ch 1)] 0).Sat rd
      (sphHonest pk m σ rd bb p) := by
  have hl0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have hpre := forsPre (a := a) (z := 0) (W3 := ch * 2 ^ 10 + shS pk m σ ch) (by omega) ha
  have hN := addr_lt (l0 := shL0 pk m σ) (z := 0) (W3 := ch * 2 ^ 10 + shS pk m σ ch) hl0 (by omega)
  exact valueSlots_sat hpre ha hN rho_c0_limb2 rho_tf_limb2 (length_shSec hch) rfl rfl (shFors_zero hch)
    (fcur_even ch 0) (fcur_odd ch 0)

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
  have hl0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have hs := shS_lt_1024 (pk := pk) (m := m) (σ := σ) hch
  rw [spForsLow, Cmd.satList_unroll]
  intro z _ hz
  have hz' : z < 6 := by simpa [spHalf_eq] using hz
  have hfq : ∀ z ≤ 5, sphHonest pk m σ rd bb p (.fq ch z) = Prover.indexWord (32 * (shS pk m σ ch / 32) / 2 ^ z) :=
    fun z _ => rho_fq ch z
  have ha : ∀ z ≤ 5, (Tm.add (Tm.add (spKp 0) (sv (.fq ch z)))
      (spInner z (ch * 2 ^ (spHeight - z) + b / 2 ^ z)) : Tm SphName).eval (sphHonest pk m σ rd bb p) =
      eOfNat192 (2 ^ 8 * shL0 pk m σ + 2 ^ 40 * z + 2 ^ 48 * be4 (ch * 2 ^ (10 - z) + shS pk m σ ch / 2 ^ z)) := by
    intro z hz5
    have := forsLow_a (ρ := sphHonest pk m σ rd bb p) (ch := ch) (z := z) (b := b) (h := shS pk m σ ch / 32)
      hz5 (by omega) (by omega) hl0 rho_kp0 (hfq z hz5)
    rwa [show 32 * (shS pk m σ ch / 32) + b = shS pk m σ ch by omega] at this
  by_cases h0 : z = 0
  · subst h0
    simp only [↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true]
    exact forsLeaf_row hch (by simpa using ha 0 (by norm_num))
  · simp only [h0, ↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true]
    refine forsNode_row hch (by omega) (by omega) (ha z (by omega)) (bit := b / 2 ^ (z - 1) % 2) ?_
      (p' := 0) (outs := [sv (.fcur ch (2 * z)), sv (.fcur ch (2 * z + 1))]) ?_ ?_ ?_
    · rw [hb]; exact (bit_low (show z - 1 < 5 by omega)).symm
    · rw [placedCells_zero]; rfl
    · show placedBytes (placeAt 0) [sphHonest pk m σ rd bb p (.fcur ch (2 * z)),
        sphHonest pk m σ rd bb p (.fcur ch (2 * z + 1))] = _
      rw [fcur_even, fcur_odd]
      exact (slot_facts (length_forsAt z)).1
    · intro x hx
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · show (sphHonest pk m σ rd bb p (.fcur ch (2 * z))).limb 2 = 0
        rw [fcur_even]; exact slotCell_limb2 _ _
      · show (sphHonest pk m σ rd bb p (.fcur ch (2 * z + 1))).limb 2 = 0
        rw [fcur_odd]; exact slotCell_limb2 _ _

/-! ### The accumulators -/

theorem acc_hA : ∀ q < 2, ∀ s < 39, spWrites q s = true →
    sphHonest pk m σ rd bb p (.acc q s) =
      wordN (xorL ((List.range (s + 1)).map fun j => spCst j (shKv pk m σ j) q)) := fun _ _ _ _ _ => rfl

theorem acc_sat {q s : ℕ} (hq : q < 2) (hs : s < 39) (hw : spWrites q s = true) :
    (spAccEq q s (spCst s (shKv pk m σ s) q)).Sat rd (sphHonest pk m σ rd bb p) :=
  acc_step (ρ := sphHonest pk m σ rd bb p) (kv := shKv pk m σ) shKv_lt acc_hA s hs q hq hw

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

/-- **The FORS trees' roots are written where the FORS key's input holds them**: the first two in the
slots `rv`, the others at their place in the stream's cells (`chain_end`). -/
def RootsPlaced (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) (rd : Reader)
    (bb p : E) : Prop :=
  ∀ ch < 17, (chainEndCells (fun k => (sv (.rv k) : Tm SphName)) spRgTm ch).length =
      placedCells (placeAt (chainEndAt ch)) ∧
    placedBytes (placeAt (chainEndAt ch)) ((chainEndCells (fun k => (sv (.rv k) : Tm SphName)) spRgTm ch).map
      (Tm.eval (sphHonest pk m σ rd bb p))) = shFors pk m σ ch 10 ∧
    ∀ x ∈ (chainEndCells (fun k => (sv (.rv k) : Tm SphName)) spRgTm ch).map (Tm.eval (sphHonest pk m σ rd bb p)),
      x.limb 2 = 0

theorem pin_eq {h z : ℕ} (hz : z ≤ 5) : 32 * h / 2 ^ z = h * 2 ^ (5 - z) := by
  interval_cases z <;> omega

theorem eval_cn_adrsW (ρ : SphName → E) (v : ℕ) :
    (cn (adrsW 0 v) : Tm SphName).eval ρ = Prover.indexWord v := by
  show wordN (adrsW 0 v) = _
  rw [adrsW_eq, Nat.zero_mul, Nat.zero_add, show beW v = spBeWord v from rfl, wordN_eq (by have := spBeWord_lt v; omega), spBeWord_eq_be4, indexWord_eq]

/-- **A FORS tree's high arm's rows hold** at its leaf index's high half. -/
theorem forsHigh_rows {ch hb : ℕ} (hch : ch < 17) (hhb : hb = shS pk m σ ch / 32)
    (hroot : RootsPlaced pk m σ rd bb p) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) (spForsHigh ch hb) := by
  have hl0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have hs := shS_lt_1024 (pk := pk) (m := m) (σ := σ) hch
  have hs32 : shS pk m σ ch = 32 * hb + shS pk m σ ch % 32 := by omega
  rw [spForsHigh, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_unroll]
  refine ⟨fun z _ hz => ?_, fun z h1 h2 => ?_⟩
  · have hz' : z ≤ 5 := by simp [spHalf_eq] at hz; omega
    refine ⟨?_, trivial⟩
    show sphHonest pk m σ rd bb p (.fq ch z) = (cn (adrsW 0 (hb * 2 ^ (spHalf - z))) : Tm SphName).eval _
    rw [rho_fq, eval_cn_adrsW, spHalf_eq, hhb, pin_eq hz']
  · have h1' : 6 ≤ z := by simpa [spHalf_eq] using h1
    have h2' : z < 11 := by simpa [spHeight_eq] using h2
    have ha : (Tm.add (spKp 0) (spInner z (ch * 2 ^ (spHeight - z) + hb / 2 ^ (z - spHalf))) : Tm SphName).eval
        (sphHonest pk m σ rd bb p) = eOfNat192 (2 ^ 8 * shL0 pk m σ + 2 ^ 40 * z +
          2 ^ 48 * be4 (ch * 2 ^ (10 - z) + shS pk m σ ch / 2 ^ z)) := by
      have := forsHigh_a (ρ := sphHonest pk m σ rd bb p) (ch := ch) (z := z) (b := shS pk m σ ch % 32) (h := hb)
        (by omega) (by omega) (by omega) hl0 rho_kp0
      rwa [← hs32] at this
    have hbit : hb / 2 ^ (z - 1 - spHalf) % 2 = shS pk m σ ch / 2 ^ (z - 1) % 2 := by
      rw [hs32, fors_high_div (by omega) (Nat.mod_lt _ (by norm_num)), spHalf_eq]
    by_cases hz10 : z = 10
    · subst hz10
      obtain ⟨hl, hp, ho⟩ := hroot ch hch
      simp only [spHeight_eq, ↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true]
      exact forsNode_row hch (by omega) (by omega) ha hbit hl hp ho
    · simp only [spHeight_eq, hz10, ↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true]
      refine forsNode_row hch (by omega) (by omega) ha hbit
        (p' := 0) (outs := [sv (.fcur ch (2 * z)), sv (.fcur ch (2 * z + 1))]) ?_ ?_ ?_
      · rw [placedCells_zero]; rfl
      · show placedBytes (placeAt 0) [sphHonest pk m σ rd bb p (.fcur ch (2 * z)),
          sphHonest pk m σ rd bb p (.fcur ch (2 * z + 1))] = _
        rw [fcur_even, fcur_odd]
        exact (slot_facts (length_forsAt z)).1
      · intro x hx
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · show (sphHonest pk m σ rd bb p (.fcur ch (2 * z))).limb 2 = 0
          rw [fcur_even]; exact slotCell_limb2 _ _
        · show (sphHonest pk m σ rd bb p (.fcur ch (2 * z + 1))).limb 2 = 0
          rw [fcur_odd]; exact slotCell_limb2 _ _

/-- **A `match` holds at the arm `a`** its scrutinee `g^a` names. -/
theorem match_arm' {Y : Type} {ρ' : Y → E} {c : Tm Y} {arms : List (List (Cmd Y))} {a : ℕ}
    (ha : a < arms.length) (hc : c.eval ρ' = Prover.count a) (h : Cmd.SatList rd ρ' arms[a]) :
    Cmd.Sat rd ρ' (.match_ c arms) := by
  show Cmd.SatArms rd ρ' _ 0 arms
  rw [Cmd.satArms_iff]
  exact ⟨a, ha, by rw [hc, count_eq, Nat.zero_add], h⟩

theorem spArms_eq : spArms = 32 := rfl

/-- **A FORS tree's high arm holds**: its rows and its accumulator. -/
theorem forsHighArm_sat {ch hb : ℕ} (hch : ch < 17) (hhb : hb = shS pk m σ ch / 32)
    (hroot : RootsPlaced pk m σ rd bb p) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) (spForsHighArm ch hb) := by
  obtain ⟨hq, -, -, hw2⟩ := spWrites_fors ch hch
  have hkv : hb = shKv pk m σ (2 * ch + 1) := by rw [hhb, shKv_odd hch]
  unfold spForsHighArm
  rw [Cmd.satList_append]
  refine ⟨forsHigh_rows hch hhb hroot, ?_⟩
  have := acc_sat (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) hq (show 2 * ch + 1 < 39 by omega) hw2
  rw [← hkv, spCst_fors_high hch] at this
  exact ⟨this, trivial⟩

/-- **FORS tree `ch`'s two dispatches hold.** -/
theorem forsTree_sat {ch : ℕ} (hch : ch < 17) (hroot : RootsPlaced pk m σ rd bb p) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) (spForsTree ch) := by
  have hs := shS_lt_1024 (pk := pk) (m := m) (σ := σ) hch
  refine ⟨?_, ?_, trivial⟩
  · refine match_arm' (a := shS pk m σ ch % 32) (by simp [spArms_eq]; omega) ?_ ?_
    · show Prover.count (shFw pk m σ (2 * ch)) = _
      unfold shFw
      rw [ite_eq_left (by omega), show 2 * ch / 2 = ch by omega]
      norm_num
    · rw [List.getElem_map, List.getElem_range]
      exact forsLowArm_sat hch rfl
  · refine match_arm' (a := shS pk m σ ch / 32) (by simp [spArms_eq]; omega) ?_ ?_
    · show Prover.count (shFw pk m σ (2 * ch + 1)) = _
      unfold shFw
      rw [ite_eq_right (by omega), show (2 * ch + 1) / 2 = ch by omega]
      norm_num
    · rw [List.getElem_map, List.getElem_range]
      exact forsHighArm_sat hch rfl hroot

end Fors

end
end LeanVM.Guest.B1.Sig
