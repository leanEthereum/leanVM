/-
  LeanVM.Guest.B1.Sig.SphincsDigestHonest

  `verify_lean_sphincs`'s claim sponge, `H_msg`'s row, the accumulators and the digest's cells at
  the honest words: `SphincsDigest` and `SphincsMdBits` back.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.RowHonest
public import Statement.LeanVmGuestProver
import LeanVM.Guest.ProverGuest
import LeanVM.Guest.Vc
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Field
import LeanVM.Semantics.KeccakCells
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The claim and `H_msg`, honestly

* The prologue's loads and the claim's sponge hold when `sk` holds the digest of the claim's cells
  at the pointer (`sp_claim_honest`, core's `sponge_honest`).
* `H_msg`'s row holds when `rand[0]` is the randomizer's first sixteen bytes, `rbyte` its last two
  and `d` the halves of Keccak-256 of `R ‖ P ‖ root ‖ M'` (`sphincsDigest_holds`, `sp_dig_honest`).
* The accumulators: when step `s`'s accumulator of cell `q` is the sum of the steps' constants up to
  `s` (`spAccH`), each written one is its predecessor plus the step's constant (`sp_acc_honest`, and
  its forms in the FORS trees' and the windows' arms).
* The digest's cells: when the steps' values are the fields of the digest's first 24 bytes
  (`sp_fields_honest`, from the hints' bytes and leaf indices), its two cells are the constants'
  sums (`sp_cells_honest`) and the digest's commands hold (`sp_digest_honest`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## The claim -/

/-- **The claim's loads and sponge at the honest words**: the two words at the pointer are the
digest of the cells, and `sk` holds them. -/
theorem sp_claim_honest {cs : List E} (hcs : spCs ρ = cs) (hc : ClaimAt rd (ρ .signer) (Node.cellsDigest cs))
    (hsk0 : ρ (.sk 0) = (digestCells (Node.cellsDigest cs)).getD 0 0)
    (hsk1 : ρ (.sk 1) = (digestCells (Node.cellsDigest cs)).getD 1 0) :
    Cmd.SatList rd ρ ([.load (sv (.sk 0)) (sv .signer) 0, .load (sv (.sk 1)) (sv .signer) 1] ++
      sponge (fun _ => kn 0) ((List.range 8).map fun i => sv (.c i)) 8 [sv (.sk 0), sv (.sk 1)]) := by
  obtain ⟨h0, h1⟩ := hc
  rw [Cmd.satList_append]
  refine ⟨⟨?_, ?_, trivial⟩, ?_⟩
  · show LoadHolds rd (ρ .signer) 0 (ρ (.sk 0))
    rw [hsk0]; exact h0
  · show LoadHolds rd (ρ .signer) 1 (ρ (.sk 1))
    rw [hsk1]; exact h1
  · have hm : ((List.range 8).map fun i => sv (.c i)).map (Tm.eval ρ) = cs := by
      rw [← hcs]; simp [spCs, Tm.eval]
    refine sponge_honest _ _ (by simp) _ (Or.inr rfl) (fun b hb => by simp [blocks, rate] at hb) ?_
    rw [hm]
    simp only [List.map_cons, List.map_nil, Tm.eval, hsk0, hsk1]
    rfl

/-! ## `H_msg` -/

/-- **leanSPHINCS's `H_msg` row holds** when its cells are the claim's block's lane pairs plus the
randomizer's and its two cells the digest's halves: `KDigest.sphincsDigest_row` back. -/
theorem sphincsDigest_holds {P root M : List UInt8} (hP : P.length = 18) (hroot : root.length = 18)
    (hM : M.length = 36) {o0 o1 r0 c2 c3 c4 F0 F1 c5 c6 c7 : E} {b0 b1 : ℕ} (hb0 : b0 < 256)
    (hb1 : b1 < 256)
    (hc2 : c2 = lanePair (spBlock P root M) 1) (hc3 : c3 = lanePair (spBlock P root M) 2)
    (hc4 : c4 = lanePair (spBlock P root M) 3) (hF0 : F0 = lanePair (spBlock P root M) 4)
    (hF1 : F1 = lanePair (spBlock P root M) 5) (hc5 : c5 = lanePair (spBlock P root M) 6)
    (hc6 : c6 = lanePair (spBlock P root M) 7) (hc7 : c7 = lanePair (spBlock P root M) 8)
    (ho : (o0, o1) = digestHalves (keccak256
      (Sphincs.messageDigestInput (cellBytes r0 ++ [UInt8.ofNat b0, UInt8.ofNat b1]) P root M))) :
    KeccakHolds (.ofBits { outTwo := true })
      ([r0, c2 + word (b0 + 256 * b1) 0, c3, c4, F0, F1, c5, c6, c7] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0])
      [o0, o1] := by
  set R := cellBytes r0 ++ [UInt8.ofNat b0, UInt8.ofNat b1]
  have hRl : R.length = 18 := by simp [R]
  have hz : lanePair (spBlock P root M) 0 = 0 := by
    refine lanePair_padBlock_zero (by simp [Sphincs.messageDigestInput, hP, hroot, hM, length_messageFrame])
      (fun j hj ↦ ?_) (by simp [Sphincs.messageDigestInput, hP, hroot, hM, length_messageFrame])
    simp only [Sphincs.messageDigestInput, List.append_assoc]
    rw [getD_append_left' (by simp; omega)]
    exact getD_replicate_zero _ _
  have hblk := sphincsDigest_block hP hroot hM hRl
    (cells := [r0, c2 + word (b0 + 256 * b1) 0, c3, c4, F0, F1, c5, c6, c7])
    (r1 := word (b0 + 256 * b1) 0) rfl (by rw [List.take_left' (by simp)])
    (by rw [List.drop_left' (by simp), cellBytes_word2 hb0 hb1]) (by
      intro i hi
      interval_cases i
      · show r0 = _; rw [hz, zero_add]; rfl
      · rw [hc2]; rfl
      · rw [hc3]; exact (add_zero _).symm
      · rw [hc4]; exact (add_zero _).symm
      · rw [hF0]; exact (add_zero _).symm
      · rw [hF1]; exact (add_zero _).symm
      · rw [hc5]; exact (add_zero _).symm
      · rw [hc6]; exact (add_zero _).symm
      · rw [hc7]; exact (add_zero _).symm)
  have hlenI : (Sphincs.messageDigestInput R P root M).length < 136 := by
    simp [Sphincs.messageDigestInput, hRl, hP, hroot, hM, length_messageFrame]
  have hO : keccakF1600 (xorRate zeroState (cellsBytes ([r0, c2 + word (b0 + 256 * b1) 0, c3, c4, F0, F1,
      c5, c6, c7]))) = keccakF1600 (xorRate zeroState (padBlock (Sphincs.messageDigestInput R P root M))) := by
    rw [← hblk, show (136 : ℕ) = rate from rfl, xorRate_take]
  rw [keccak256_one _ hlenI, ← hO, digestHalves_digestOf] at ho
  refine (freshRow (f := .ofBits { outTwo := true }) (by decide) (by decide)
    (by intro c hc; fin_cases c <;> first | rfl | (simp at hc))).mpr ⟨fun j => by fin_cases j <;> rfl, ?_⟩
  refine (keccakWrites_two (by decide) (by decide)).mpr ?_
  obtain ⟨h0, h1⟩ := Prod.ext_iff.mp ho
  exact ⟨h0, h1⟩

/-- A cell of a randomizer's first sixteen bytes holds them. -/
theorem cellBytes_cellOfBytes {R : List UInt8} (hR : 16 ≤ R.length) :
    cellBytes (Prover.cellOfBytes (R.take 16)) = R.take 16 := by
  rw [ProverGuest.cellOfBytes_eq (by simp; omega), cellBytes, ofLimbs_limb0, ofLimbs_limb1,
    toBytes_kOfBytes (by simp; omega), toBytes_kOfBytes (by simp; omega), ← List.take_add]
  simp

/-- **`H_msg`'s row at the honest words**: a canonical claim's cells, the randomizer `R` as its hint
gives it (`randomizerHint`: `rand[0]` its first sixteen bytes, `rbyte` its last two), the digest's
halves in `d`. -/
theorem sp_dig_honest {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) {R : List UInt8} (hR : R.length = 18)
    (hr0 : ρ (.rand 0) = Prover.cellOfBytes (R.take 16))
    (hrb0 : ρ (.rbyte 0) = word (R.getD 16 0).toNat 0) (hrb1 : ρ (.rbyte 1) = word (R.getD 17 0).toNat 0)
    (hd : (ρ (.d 0), ρ (.d 1)) =
      digestHalves (keccak256 (Sphincs.messageDigestInput R (spP pk) (spPkRoot pk) m.bytes.toList))) :
    Cmd.Sat rd ρ spDigCmd := by
  set b0 := (R.getD 16 0).toNat
  set b1 := (R.getD 17 0).toNat
  have hb0 : b0 < 256 := UInt8.toNat_lt _
  have hb1 : b1 < 256 := UInt8.toNat_lt _
  have hRe : cellBytes (ρ (.rand 0)) ++ [UInt8.ofNat b0, UInt8.ofNat b1] = R := by
    rw [hr0, cellBytes_cellOfBytes (by omega), UInt8.ofNat_toNat, UInt8.ofNat_toNat]
    refine List.ext_getElem (by simp [hR]) fun i h1 h2 => ?_
    by_cases hi : i < 16
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      have hi18 : i < 18 := hR ▸ h2
      simp only [List.length_take, hR, show min 16 18 = 16 from rfl]
      interval_cases i
      · exact List.getD_eq_getElem _ _ h2
      · exact List.getD_eq_getElem _ _ h2
  obtain ⟨-, -, hc2, hc3, hc4, hc5, hc6, hc7⟩ := spCell_canon hc
  have hP := length_spP pk
  have hRt := length_spPkRoot pk
  have hM : m.bytes.toList.length = 36 := by simp
  have h := sphincsDigest_holds hP hRt hM hb0 hb1 hc2 hc3 hc4 (sphincs_frame0 hP hRt hM)
    (sphincs_frame1 hP hRt hM) hc5 hc6 hc7 (o0 := ρ (.d 0)) (o1 := ρ (.d 1)) (r0 := ρ (.rand 0))
    (by rw [hRe]; exact hd)
  rw [← rand_bytes_word hb0 hb1, ← hrb0, ← hrb1] at h
  exact ⟨rfl, rfl, h⟩

/-! ## The accumulators -/

/-- **Step `s`'s honest accumulator of digest cell `q`**: the steps' constants up to `s`, at the
steps' values `k`. -/
def spAccH (k : ℕ → ℕ) (q s : ℕ) : E := wordN (xorL ((List.range (s + 1)).map fun j => spCst j (k j) q))

/-- **The accumulators' equations at the honest words**: each step writing a cell adds its constant
at its value to the accumulator before it (`sp_acc_eqs` back). -/
theorem sp_acc_honest {k : ℕ → ℕ} (hK : ∀ s < 37, spKv ρ s = k s) (hk : ∀ s < 37, k s < 2 ^ spN s)
    (hA : ∀ q < 2, ∀ s < 37, spWrites q s = true → ρ (.acc q s) = spAccH k q s) :
    ∀ s < 37, ∀ q < 2, spWrites q s = true →
      ρ (.acc q s) = (spAccTerm q s (spCst s (spKv ρ s) q)).eval ρ := by
  intro s hs q hq hw
  set c : ℕ → ℕ := fun j => spCst j (k j) q with hc
  have hz : ∀ j < 37, spWrites q j = false → c j = 0 := fun j hj h => spCst_zero j hj _ (hk j hj) q hq h
  have hok := spLastOk_all q hq s hs hw
  rw [hK s hs, show spCst s (k s) q = c s from rfl, hA q hq s hs hw, spAccH, ← hc, xorL_range_succ]
  cases hl : spAccLast q s with
  | none =>
    simp only [spLastOk, hl, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    have h0 := xorL_range_skip c 0 s fun j _ hj => hz j (by omega) (hok j (by omega))
    simp only [Nat.zero_add, List.range_zero, List.map_nil] at h0
    rw [h0]
    simp only [spAccTerm, hl, Tm.eval, xorL, List.foldr_nil, Nat.zero_xor]
  | some s' =>
    simp only [spLastOk, hl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    obtain ⟨⟨hlt, hw'⟩, hmid⟩ := hok
    have hprev := hA q hq s' (by omega) hw'
    have hskip := xorL_range_skip c (s' + 1) (s - s' - 1) fun j h1 h2 => hz j (by omega) (hmid j ⟨h1, h2⟩)
    rw [show s' + 1 + (s - s' - 1) = s by omega] at hskip
    rw [hskip]
    simp only [spAccTerm, hl]
    split
    · rename_i h0
      rw [h0, Nat.xor_zero]
      show _ = ρ (.acc q s')
      rw [hprev, spAccH, ← hc]
    · show _ = ρ (.acc q s') + wordN (c s)
      rw [hprev, spAccH, ← hc, wordN_add]

/-- Which cells a FORS tree's halves write: its low half its cell and, crossing, the next; its high
half its cell. -/
theorem spWrites_fors : ∀ ch < 16, spCellOf ch < 2 ∧ spWrites (spCellOf ch) (2 * ch) = true ∧
    (spCrosses ch = true → spCellOf ch + 1 < 2 ∧ spWrites (spCellOf ch + 1) (2 * ch) = true) ∧
    spWrites (spCellOf ch) (2 * ch + 1) = true := by
  decide +kernel

/-- **A FORS tree's accumulators at the honest words**, as its arms state them. -/
theorem sp_acc_fors_honest {k : ℕ → ℕ} (hK : ∀ s < 37, spKv ρ s = k s) (hk : ∀ s < 37, k s < 2 ^ spN s)
    (hA : ∀ q < 2, ∀ s < 37, spWrites q s = true → ρ (.acc q s) = spAccH k q s) {ch : ℕ} (hch : ch < 16) :
    ρ (.acc (spCellOf ch) (2 * ch)) =
        (spAccTerm (spCellOf ch) (2 * ch) (spMdBits ch 0 (spFwArm ρ (2 * ch)) (spCellOf ch))).eval ρ ∧
      (spCrosses ch = true → ρ (.acc (spCellOf ch + 1) (2 * ch)) =
        (spAccTerm (spCellOf ch + 1) (2 * ch) (spMdBits ch 0 (spFwArm ρ (2 * ch)) (spCellOf ch + 1))).eval ρ) ∧
      ρ (.acc (spCellOf ch) (2 * ch + 1)) =
        (spAccTerm (spCellOf ch) (2 * ch + 1) (spMdBits ch 1 (spFwArm ρ (2 * ch + 1)) (spCellOf ch))).eval ρ := by
  have H := sp_acc_honest hK hk hA
  obtain ⟨hq, hw0, hw1, hw2⟩ := spWrites_fors ch hch
  have e0 : ∀ q, spCst (2 * ch) (spKv ρ (2 * ch)) q = spMdBits ch 0 (spFwArm ρ (2 * ch)) q := fun q => by
    simp only [spCst, spKv, ite_eq_left (show 2 * ch < 32 by omega), show 2 * ch / 2 = ch by omega,
      show 2 * ch % 2 = 0 by omega]
  have e1 : ∀ q, spCst (2 * ch + 1) (spKv ρ (2 * ch + 1)) q = spMdBits ch 1 (spFwArm ρ (2 * ch + 1)) q :=
    fun q => by
      simp only [spCst, spKv, ite_eq_left (show 2 * ch + 1 < 32 by omega), show (2 * ch + 1) / 2 = ch by omega,
        show (2 * ch + 1) % 2 = 1 by omega]
  refine ⟨?_, fun hc => ?_, ?_⟩
  · rw [← e0]; exact H _ (by omega) _ hq hw0
  · rw [← e0]; exact H _ (by omega) _ (hw1 hc).1 (hw1 hc).2
  · rw [← e1]; exact H _ (by omega) _ hq hw2

/-- **A lower layer's window's accumulator at the honest words**, as its arm states it. -/
theorem sp_acc_low_honest {k : ℕ → ℕ} (hK : ∀ s < 37, spKv ρ s = k s) (hk : ∀ s < 37, k s < 2 ^ spN s)
    (hA : ∀ q < 2, ∀ s < 37, spWrites q s = true → ρ (.acc q s) = spAccH k q s) {l : ℕ} (hl : l < 2) :
    ρ (.acc 1 (32 + l)) = (spAccTerm 1 (32 + l) (spWinArm ρ l * 2 ^ (8 * (7 - l)))).eval ρ := by
  have H := sp_acc_honest hK hk hA (32 + l) (by omega) 1 (by omega) (by rw [spWrites, ite_eq_right (by omega)]; rfl)
  interval_cases l <;> simpa [spCst, spKv] using H

/-- **A top window's accumulator at the honest words**, as its arm states it. -/
theorem sp_acc_top_honest {k : ℕ → ℕ} (hK : ∀ s < 37, spKv ρ s = k s) (hk : ∀ s < 37, k s < 2 ^ spN s)
    (hA : ∀ q < 2, ∀ s < 37, spWrites q s = true → ρ (.acc q s) = spAccH k q s) {w : ℕ} (hw : w < 3) :
    ρ (.acc 1 (34 + w)) = (spAccTerm 1 (34 + w) (spWinArm ρ (2 + w) * 2 ^ spTopAt w)).eval ρ := by
  have H := sp_acc_honest hK hk hA (34 + w) (by omega) 1 (by omega) (by rw [spWrites, ite_eq_right (by omega)]; rfl)
  interval_cases w <;> simpa [spCst, spKv, spTopAt] using H

/-! ## The digest's cells -/

/-- **The steps' values are the digest's fields** when the windows hold the digest's bytes `23` to
`20` as the hints split them (`sp_index_windows`) and the FORS halves the leaf indices'
(`sp_fors_windows`). -/
theorem sp_fields_honest (D : List UInt8) (hD : 24 ≤ D.length) {k : ℕ → ℕ}
    (hw : ∀ j < 5, k (32 + j) = [(D.getD 23 0).toNat, (D.getD 22 0).toNat % 2 ^ 5, (D.getD 22 0).toNat / 2 ^ 5,
      (D.getD 21 0).toNat, (D.getD 20 0).toNat].getD j 0)
    (hfw : ∀ c < 16, k (2 * c) = (spMdOf D).2.getD c 0 % 2 ^ 5 ∧ k (2 * c + 1) = (spMdOf D).2.getD c 0 / 2 ^ 5) :
    ∀ s < 37, Sphincs.toNat (D.take 24) / 2 ^ spE s % 2 ^ spN s = k s := by
  generalize hT : Sphincs.toNat (D.take 24) = T
  have hl24 : (D.take 24).length = 24 := by simp; omega
  have hb : ∀ j (hj : 20 ≤ j ∧ j < 24), T / 256 ^ (23 - j) % 256 = (D.getD j 0).toNat := fun j hj => by
    have e := toNat_div_mod (D.take 24) (k := j) (by rw [hl24]; exact hj.2)
    have ex : (D.take 24).length - 1 - j = 23 - j := by rw [hl24]
    rw [ex, List.getElem_take, hT] at e
    rw [e]
    exact congrArg UInt8.toNat (List.getD_eq_getElem D 0 (show j < D.length by omega)).symm
  have b20 := hb 20 (by omega)
  have b21 := hb 21 (by omega)
  have b22 := hb 22 (by omega)
  have b23 := hb 23 (by omega)
  norm_num at b20 b21 b22 b23
  -- `T`'s high part is the first twenty bytes'
  have hX : T / 2 ^ 32 = Sphincs.toNat (D.take 20) := by
    have e : D.take 24 = D.take 20 ++ (D.drop 20).take 4 := by rw [show (24 : ℕ) = 20 + 4 from rfl, List.take_add]
    have hl4 : ((D.drop 20).take 4).length = 4 := by simp; omega
    have hlt := toNat_lt ((D.drop 20).take 4)
    rw [← hT, e, toNat_append, hl4]
    rw [hl4] at hlt
    norm_num at hlt ⊢
    omega
  intro s hs
  by_cases h32 : s < 32
  · obtain ⟨c, w, hw2, rfl⟩ : ∃ c w, w < 2 ∧ s = 2 * c + w :=
      ⟨s / 2, s % 2, Nat.mod_lt _ (by omega), (Nat.div_add_mod s 2).symm⟩
    have hc : c < 16 := by omega
    have hidx : (spMdOf D).2.getD c 0 =
        Sphincs.toNat (D.take 20) / 2 ^ (160 - Sphincs.forsTreeHeight * (c + 1)) % 2 ^ Sphincs.forsTreeHeight := by
      simp [spMdOf, List.getD_eq_getElem?_getD, hc, Sphincs.forsTreeCount]
    have e : Sphincs.toNat (D.take 20) / 2 ^ (160 - Sphincs.forsTreeHeight * (c + 1)) = T / 2 ^ (182 - 10 * c) := by
      rw [← hX, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2
      simp only [Sphincs.forsTreeHeight]
      omega
    obtain ⟨kl, kh⟩ := hfw c hc
    rw [hidx, e, show Sphincs.forsTreeHeight = 10 from rfl] at kl kh
    have eE : spE (2 * c + w) = 182 - 10 * c + 5 * w := by
      unfold spE; rw [ite_eq_left (by omega)]; congr 2 <;> omega
    have eN : spN (2 * c + w) = 5 := by unfold spN; rw [ite_eq_left (by omega)]
    rw [eE, eN]
    interval_cases w
    · show T / 2 ^ (182 - 10 * c + 5 * 0) % 2 ^ 5 = k (2 * c)
      rw [Nat.mul_zero, Nat.add_zero, kl]
      generalize T / 2 ^ (182 - 10 * c) = Y
      omega
    · show T / 2 ^ (182 - 10 * c + 5 * 1) % 2 ^ 5 = k (2 * c + 1)
      rw [kh, show 182 - 10 * c + 5 * 1 = (182 - 10 * c) + 5 by omega, pow_add, ← Nat.div_div_eq_div_mul]
      generalize T / 2 ^ (182 - 10 * c) = Y
      omega
  · have hj := hw (s - 32) (by omega)
    rw [show 32 + (s - 32) = s by omega] at hj
    rw [hj]
    interval_cases s <;> simp [spE, spN] <;> omega

/-- A word of `K` whose bits below `64` are `N`'s is `N`'s. -/
theorem K_eq_ofBits {a : K} {N : ℕ} (h : ∀ i < 64, (kToNat a).testBit i = N.testBit i) : a = K.ofBits N := by
  have e : kToNat a = N % 2 ^ 64 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 64
    · rw [decide_eq_true hi, Bool.true_and, h i hi]
    · rw [decide_eq_false hi, Bool.false_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (kToNat_lt a) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [← ofBits_kToNat a, e, ← kToNat_ofBits, ofBits_kToNat]

/-- **The digest's byte `k < 24`, bit `b`, is its cell's constants' sum's** when the steps' values are
the fields of its first 24 bytes. -/
theorem sp_cells_bits {x z : E} (hk : ∀ s < 37, spKv ρ s < 2 ^ spN s)
    (hf : ∀ s < 37, Sphincs.toNat ((x.toBytes ++ z.toBytes).take 24) / 2 ^ spE s % 2 ^ spN s = spKv ρ s)
    {k b : ℕ} (hk24 : k < 24) (hb : b < 8) :
    ((x.toBytes ++ z.toBytes).getD k 0).toNat.testBit b = (spCellN ρ (k / 16)).testBit (8 * (k % 16) + b) := by
  have ht : 8 * (23 - k) + b < 192 := by omega
  have e1 := testBit_toNat24 (x.toBytes ++ z.toBytes) (by simp [E.toBytes, K.toBytes, wordBytes_eq_map]) ht
  rw [show 23 - (8 * (23 - k) + b) / 8 = k by omega, show (8 * (23 - k) + b) % 8 = b by omega] at e1
  rw [← e1]
  obtain ⟨ho, hlo, hhi⟩ := spOwn_field _ ht
  have hT : (spKv ρ (spOwn (8 * (23 - k) + b))).testBit (8 * (23 - k) + b - spE (spOwn (8 * (23 - k) + b))) =
      (Sphincs.toNat ((x.toBytes ++ z.toBytes).take 24)).testBit (8 * (23 - k) + b) := by
    rw [← hf _ ho, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and,
      Nat.sub_add_cancel hlo]
  rw [← hT, ← sp_cellN_bit hk ht]
  unfold spCellQ spCellR
  rw [show 23 - (8 * (23 - k) + b) / 8 = k by omega, show (8 * (23 - k) + b) % 8 = b by omega]

/-- **The digest's cells are the constants' sums** when the steps' values are the fields of their
first 24 bytes (`sp_field` and `sp_digest_cells` back). -/
theorem sp_cells_honest {x z : E}
    (hf : ∀ s < 37, Sphincs.toNat ((x.toBytes ++ z.toBytes).take 24) / 2 ^ spE s % 2 ^ spN s = spKv ρ s) :
    x = wordN (spCellN ρ 0) ∧ z.limb 0 = K.ofBits (spCellN ρ 1) := by
  have hk : ∀ s < 37, spKv ρ s < 2 ^ spN s := fun s hs => by
    rw [← hf s hs]; exact Nat.mod_lt _ (by positivity)
  have hB := fun {k b : ℕ} (h1 : k < 24) (h2 : b < 8) => sp_cells_bits hk hf h1 h2
  have l0 : x.limb 0 = K.ofBits (spCellN ρ 0 % 2 ^ 64) := K_eq_ofBits fun i hi => by
    have e := testBit_cellsByte x z (k := i / 8) (b := i % 8) (by omega) (Nat.mod_lt _ (by omega))
    rw [ite_eq_left (by omega), show 8 * (i / 8) + i % 8 = i by omega, hB (by omega) (Nat.mod_lt _ (by omega)),
      show i / 8 / 16 = 0 by omega, show 8 * (i / 8 % 16) + i % 8 = i by omega] at e
    rw [← e, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have l1 : x.limb 1 = K.ofBits (spCellN ρ 0 / 2 ^ 64) := K_eq_ofBits fun i hi => by
    have e := testBit_cellsByte x z (k := 8 + i / 8) (b := i % 8) (by omega) (Nat.mod_lt _ (by omega))
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 8 * (8 + i / 8 - 8) + i % 8 = i by omega,
      hB (by omega) (Nat.mod_lt _ (by omega)), show (8 + i / 8) / 16 = 0 by omega,
      show 8 * ((8 + i / 8) % 16) + i % 8 = 64 + i by omega] at e
    rw [← e, Nat.testBit_div_two_pow, Nat.add_comm]
  have l2 : z.limb 0 = K.ofBits (spCellN ρ 1) := K_eq_ofBits fun i hi => by
    have e := testBit_cellsByte x z (k := 16 + i / 8) (b := i % 8) (by omega) (Nat.mod_lt _ (by omega))
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show 8 * (16 + i / 8 - 16) + i % 8 = i by omega,
      hB (by omega) (Nat.mod_lt _ (by omega)), show (16 + i / 8) / 16 = 1 by omega,
      show 8 * ((16 + i / 8) % 16) + i % 8 = i by omega] at e
    exact e.symm
  refine ⟨?_, l2⟩
  rw [eq_ofLimbs x, l0, l1]
  rfl

/-- **The digest's commands at the honest words**: the steps' values the fields of the digest's
first 24 bytes, the accumulators the constants' sums, `junk` the digest's last lane. -/
theorem sp_digest_honest {k : ℕ → ℕ} (hK : ∀ s < 37, spKv ρ s = k s)
    (hf : ∀ s < 37, Sphincs.toNat (((ρ (.d 0)).toBytes ++ (ρ (.d 1)).toBytes).take 24) / 2 ^ spE s % 2 ^ spN s = k s)
    (hA : ∀ q < 2, ∀ s < 37, spWrites q s = true → ρ (.acc q s) = spAccH k q s)
    (hj : ρ .junk = ofK ((ρ (.d 1)).limb 1)) :
    Cmd.SatList rd ρ spDigest := by
  have hf' : ∀ s < 37, _ = spKv ρ s := fun s hs => (hf s hs).trans (hK s hs).symm
  obtain ⟨h0, h1⟩ := sp_cells_honest hf'
  have hk : ∀ s < 37, spKv ρ s < 2 ^ spN s := fun s hs => by
    rw [← hf' s hs]; exact Nat.mod_lt _ (by positivity)
  have hz : ∀ q < 2, ∀ s < 37, spWrites q s = false → spCst s (k s) q = 0 := fun q hq s hs hw =>
    spCst_zero s hs _ (hK s hs ▸ hk s hs) q hq hw
  have hc : ∀ q, spCellN ρ q = xorL ((List.range 37).map fun s => spCst s (k s) q) := fun q => by
    unfold spCellN
    exact congrArg xorL (List.map_congr_left fun s hs => by rw [hK s (List.mem_range.mp hs)])
  have e0 : spAccH k 0 25 = wordN (spCellN ρ 0) := by
    rw [spAccH, hc, show (37 : ℕ) = 26 + 11 from rfl,
      xorL_range_skip _ 26 11 fun j h1 h2 => hz 0 (by omega) j (by omega) (spWrites_late j (by omega) h1)]
  have e1 : spAccH k 1 36 = wordN (spCellN ρ 1) := by rw [spAccH, hc]
  have hN1 : spCellN ρ 1 < 2 ^ 64 := spCellN_lt hk (q := 1) (by omega)
  simp only [spDigest, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval]
  refine ⟨⟨by rw [hj]; exact (isInK_iff _).mpr ⟨_, rfl⟩, by rw [hj]; exact (isInK_iff _).mpr ⟨_, rfl⟩⟩,
    by rw [hA 0 (by omega) 25 (by omega) rfl, e0, h0], ?_⟩
  rw [hA 1 (by omega) 36 (by omega) rfl, e1, hj]
  have hy : yW = word 0 1 := rfl
  rw [hy, mul_comm, show ofK ((ρ (.d 1)).limb 1) = E.ofLimbs ((ρ (.d 1)).limb 1) 0 from rfl, sp_y_mul_low]
  have hk0 : K.ofBits 0 = 0 := rfl
  rw [wordN, word, Nat.mod_eq_of_lt hN1, Nat.div_eq_of_lt hN1, hk0]
  refine E.ext_limbs ?_ ?_ <;> simp [limb_add, h1]

end
end LeanVM.Guest.B1.Sig
