module

import LeanVM.Guest.DecodeR.CoverFacts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.DecodeR.Main
public import LeanVM.Guest.EndFinal
import LeanVM.Guest.B1.Main.Decode
import LeanVM.Guest.Value.Bits

/-!
# The counts the readers read, on a valid execution

On a valid execution, the counts the decoder's readers take off `main`'s words are those
`main`'s checks bound (`counts_valid`): the claims of both schemes and the slots of both regions
below the memory's size, the raw signatures of each scheme too (each count the exponent of an
address of the memory, `assert_gpow`), at most `16` children. Read off a dictionary holding the
lane table, they are `main`'s (`gLogR_mw`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Main LeanVM.Guest.Check LeanVM.Guest.Located LeanVM.Ram LeanVM.Guest.B1.Digest
open LeanVM.Protocol.Verifier

@[expose] public section

/-- A word read at offset `0` through a pointer of a memory of `2^κ` words is `g^e`, `e < 2^κ`. -/
theorem load_gpow_lt {κ : ℕ} (hκ : κ ≤ 30) (L : MemoryImage κ) {x w : E}
    (h : LoadHolds L.read x 0 w) : ∃ e < 2 ^ κ, x = gen ^ e := by
  obtain ⟨hx, hr⟩ := h
  rw [Parameters.addressOfIndex, pow_zero, mul_one] at hr
  obtain ⟨i, hi, -⟩ := (read_some_iff (by omega) L _ _).mp hr
  exact ⟨i, i.2, by rw [eq_ofK_limb hx, hi, gen_pow_eq_ofK]⟩

variable {input : PublicInput} {t : Execution guestProgram} {P : End.DecoderPcs}

/-- **The counts on a valid execution**: the claims of both schemes and both regions' slots
below the memory's size, each scheme's raw signatures too, at most `16` children. -/
theorem counts_valid (hD : End.DecoderObligations P) (hv : ValidExecution guestProgram input t) :
    gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 0)) + gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 3)) <
        2 ^ t.logMemorySize ∧
      gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 22)) +
        gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 23)) < 2 ^ t.logMemorySize ∧
      gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 2)) < 2 ^ t.logMemorySize ∧
      gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 5)) < 2 ^ t.logMemorySize ∧
      gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 6)) ≤ 16 := by
  have MF := mainFacts_valid hD hv
  have hκ : t.logMemorySize ≤ 30 := hv.1.2.1
  have hT := total_lt hκ (L := t.memory) rfl MF
  generalize End.mainValWith (rdG t.memory t.keccakRows) = σ at MF hT ⊢
  have hpow : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hc := fun v hv ↦ MF.counts v hv
  have hlt : ∀ v ∈ [0, 1, 2, 3, 4, 5], lg σ v < 2 ^ t.logMemorySize := by
    intro v hv
    obtain ⟨w, hw⟩ := MF.addr v (by simp only [List.mem_cons] at hv ⊢; tauto)
    obtain ⟨e, he, h⟩ := load_gpow_lt hκ t.memory hw
    have := gen_pow_inj (a := lg σ v) (b := e) (by have := (hc v hv).2; omega) (by omega)
      ((hc v hv).1.symm.trans h)
    omega
  have h0 := (hc 0 (by simp)).2
  have h1 := (hc 1 (by simp)).2
  have h3 := (hc 3 (by simp)).2
  have h4 := (hc 4 (by simp)).2
  have hx : gLog (σ (.n 22)) = lg σ 0 + lg σ 1 := by
    rw [show (22 : ℕ) = val% «main» "lx_slots_g" from rfl, MF.lxs, gLog_gen_pow (by omega)]
  have hs : gLog (σ (.n 23)) = lg σ 3 + lg σ 4 := by
    rw [show (23 : ℕ) = val% «main» "lean_sphincs_slots_g" from rfl, MF.lss,
      gLog_gen_pow (by omega)]
  have h2 := hlt 2 (by simp)
  have h5 := hlt 5 (by simp)
  have hk := MF.kids.2
  rw [lg_eq_gLog] at h2 h5 hk
  unfold LXS LSS at hT
  rw [← lg_eq_gLog, ← lg_eq_gLog, hx, hs]
  refine ⟨by omega, by omega, h2, h5, hk⟩

/-- At most `m` indices below `n` map into `m` cells, injectively: `n ≤ m`. -/
theorem le_of_injOn_range {n m : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < m)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j) : n ≤ m := by
  have := Finset.card_le_card_of_injOn f (s := Finset.range n) (t := Finset.range m)
    (by intro i hi; simpa using hf i (by simpa using hi))
    (by intro i hi j hj h; exact hinj i (by simpa using hi) j (by simpa using hj) h)
  simpa using this

/-- **Each raw signature owns a slot of its region** (`raw_slots`: the slot holds its mark, so
distinct signatures own distinct slots): each scheme's raw signatures are at most its slots. -/
theorem raws_le_slots (hD : End.DecoderObligations P) (hv : ValidExecution guestProgram input t) :
    gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 2)) ≤ gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 22)) ∧
      gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 5)) ≤
        gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 23)) := by
  have MF := mainFacts_valid hD hv
  have hκ : t.logMemorySize ≤ 30 := hv.1.2.1
  have hpow : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hT := total_lt hκ (L := t.memory) rfl MF
  obtain ⟨-, h22, h2, h5, -⟩ := counts_valid hD hv
  generalize End.mainValWith (rdG t.memory t.keccakRows) = σ at MF hT h22 h2 h5 ⊢
  unfold LXS LSS at hT
  obtain ⟨rx, rs, hrx, hrs⟩ := raw_slots MF
  have hx : gLog (σ (.n 22)) = LXS σ := by
    rw [show (22 : ℕ) = val% «main» "lx_slots_g" from rfl, MF.lxs, gLog_gen_pow (by omega)]
  have hs : gLog (σ (.n 23)) = LSS σ := by
    rw [show (23 : ℕ) = val% «main» "lean_sphincs_slots_g" from rfl, MF.lss,
      gLog_gen_pow (by omega)]
  rw [← lg_eq_gLog] at h2 h5
  rw [← lg_eq_gLog σ 2, ← lg_eq_gLog σ 5, hx, hs]
  rw [hx, hs] at h22
  refine ⟨le_of_injOn_range rx (fun i hi ↦ (hrx i hi).1) fun i hi j hj h ↦ ?_,
    le_of_injOn_range rs (fun i hi ↦ (hrs i hi).1) fun i hi j hj h ↦ ?_⟩
  · have := loadHolds_unique (hrx i hi).2 (h ▸ (hrx j hj).2)
    exact gen_pow_inj (by omega) (by omega) this
  · have := loadHolds_unique (hrs i hi).2 (h ▸ (hrs j hj).2)
    have := gen_pow_inj (by omega) (by omega) this
    omega

/-- **`main`'s running counts rise**: on a valid execution, the claims before child `c + 1`
(`written[c + 1]`'s exponent) are at least those before child `c` (`written_eq`). -/
theorem written_mono (hD : End.DecoderObligations P) (hv : ValidExecution guestProgram input t) {c : ℕ}
    (hc : c < gLog (End.mainValWith (rdG t.memory t.keccakRows) (.n 6))) :
    gLog (memAt (rdG t.memory t.keccakRows) (End.mainValWith (rdG t.memory t.keccakRows) (.n (val% «main» "written"))) c) ≤
      gLog (memAt (rdG t.memory t.keccakRows)
        (End.mainValWith (rdG t.memory t.keccakRows) (.n (val% «main» "written"))) (c + 1)) := by
  have hm : MemOk t.memory.read := ⟨t.logMemorySize, hv.1.1,
    (by have := hv.1.2.1; unfold maxLogMem at this; omega), t.memory, rfl⟩
  have MF := mainFacts_valid hD hv
  generalize End.mainValWith (rdG t.memory t.keccakRows) = σ at MF hc ⊢
  obtain ⟨Kr, hK⟩ : ∃ Kr : ℕ → KidRec, ∀ c < lg σ 6, KidOk (Located.RLg t.memory t.keccakRows)
      (rdG t.memory t.keccakRows) σ c (Kr c) := by
    choose! Kr hK using kid_rec hm (KeccakTable.tableReader_free _ _ _)
      (KeccakTable.tableReader_rows _ _ _) hD.childClaimList MF
    exact ⟨Kr, hK⟩
  rw [← lg_eq_gLog] at hc
  have a1 := a_lt MF hK (c := c) (by omega)
  have a2 := a_lt MF hK (c := c + 1) (by omega)
  rw [memAt_of_load (written_eq MF hK c (by omega)),
    memAt_of_load (written_eq MF hK (c + 1) (by omega)), gLog_gen_pow (by omega),
    gLog_gen_pow (by omega), Segs.a_succ]
  omega

/-- A word at cell `c` from `main`'s word `k`, its count, off a dictionary holding the lane
table, is the memory's. -/
theorem gLogR_cell {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) {κ : ℕ}
    (hκ : 2 ^ κ ≤ N) {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) (L : MemoryImage κ)
    (R : KeccakRows) (k c : ℕ) :
    gLogR d dl₀ (wordR d L ((mw cellTabs d L k).limb 0 * addressOfIndex c)) =
      gLog (memAt (End.rowsReader L.read R) (End.mainValWith (End.rowsReader L.read R) (.n k)) c) := by
  rw [mw_eq d L R, gLogR_eq (dlR_spec hd hN hdl), wordR, rdR_eq hd hN hκ]
  rfl

/-- **`main`'s word `k`'s count off a dictionary holding the lane table** is `main`'s. -/
theorem gLogR_mw {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) {κ : ℕ}
    (hκ : 2 ^ κ ≤ N) {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) (L : MemoryImage κ)
    (R : KeccakRows) (k : ℕ) :
    gLogR d dl₀ (mw cellTabs d L k) = gLog (End.mainValWith (End.rowsReader L.read R) (.n k)) := by
  rw [mw_eq d L R, gLogR_eq (dlR_spec hd hN hdl), rdR_eq hd hN hκ]

end

end LeanVM.Guest.DecodeR
