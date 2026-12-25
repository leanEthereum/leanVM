module

import LeanVM.Guest.DecodeR.CoverFacts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.DecodeR.Main
public import LeanVM.Guest.EndFinal
import LeanVM.Guest.B1.Main.Decode
import LeanVM.Guest.B1.Main.Holders
import LeanVM.Core.Value.Bits

/-!
# The counts the readers read, on a valid execution

On a valid execution, the counts the decoder's readers take off `main`'s words are those
`main`'s checks bound (`counts_valid`): the declared entries of the three lists and the slots of
the three regions below the memory's size, each list's raw checks too (each count the exponent of
an address of the memory, `assert_gpow`), at most `32` children. Read off a dictionary holding the
lane table, they are `main`'s (`gLogR_mw`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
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

variable {input : PublicInput} {t : Execution guestProgram}

set_option linter.concreteInstances false

variable [Compiled.Cpl.GuestChecks]

/-- **The counts on a valid execution**: the declared claims and statements of the three lists
and the three regions' slots below the memory's size, each list's raw checks too, at most `32`
children. -/
theorem counts_valid (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) :
    gLog (End.mainValWith t.memory.read (.n 0)) + gLog (End.mainValWith t.memory.read (.n 3)) +
        gLog (End.mainValWith t.memory.read (.n 6)) < 2 ^ t.logMemorySize ∧
      gLog (End.mainValWith t.memory.read (.n (val% «main» "lx_slots_g"))) +
        gLog (End.mainValWith t.memory.read (.n (val% «main» "lean_sphincs_slots_g"))) +
        gLog (End.mainValWith t.memory.read (.n (val% «main» "pc_slots_g"))) <
          2 ^ t.logMemorySize ∧
      gLog (End.mainValWith t.memory.read (.n 2)) < 2 ^ t.logMemorySize ∧
      gLog (End.mainValWith t.memory.read (.n 5)) < 2 ^ t.logMemorySize ∧
      gLog (End.mainValWith t.memory.read (.n 8)) < 2 ^ t.logMemorySize ∧
      gLog (End.mainValWith t.memory.read (.n 9)) ≤ 32 := by
  have MF := mainFacts_valid hD hv
  have hκ : t.logMemorySize ≤ 30 := hv.1.2.1
  have hT := total_lt hκ (L := t.memory) rfl MF
  generalize End.mainValWith t.memory.read = σ at MF hT ⊢
  have hpow : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hc := fun v hv ↦ MF.counts v hv
  have hlt : ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8], lg σ v < 2 ^ t.logMemorySize := by
    intro v hv
    obtain ⟨w, hw⟩ := MF.addr v (by simp only [List.mem_cons] at hv ⊢; tauto)
    obtain ⟨e, he, h⟩ := load_gpow_lt hκ t.memory hw
    have := gen_pow_inj (a := lg σ v) (b := e) (by have := (hc v hv).2; omega) (by omega)
      ((hc v hv).1.symm.trans h)
    omega
  unfold LXS LSS LPS at hT
  have hx : gLog (σ (.n (val% «main» "lx_slots_g"))) = lg σ 0 + lg σ 1 := by
    rw [MF.lxs, gLog_gen_pow (by omega)]
  have hs : gLog (σ (.n (val% «main» "lean_sphincs_slots_g"))) = lg σ 3 + lg σ 4 := by
    rw [MF.lss, gLog_gen_pow (by omega)]
  have hp : gLog (σ (.n (val% «main» "pc_slots_g"))) = lg σ 6 + lg σ 7 := by
    rw [MF.pcs, gLog_gen_pow (by omega)]
  have h2 := hlt 2 (by simp)
  have h5 := hlt 5 (by simp)
  have h8 := hlt 8 (by simp)
  have hk := MF.kids.2
  rw [lg_eq_gLog] at h2 h5 h8 hk
  rw [← lg_eq_gLog, ← lg_eq_gLog, ← lg_eq_gLog, hx, hs, hp]
  refine ⟨by omega, by omega, h2, h5, h8, hk⟩

omit [Compiled.Cpl.GuestChecks] in
/-- At most `m` indices below `n` map into `m` cells, injectively: `n ≤ m`. -/
theorem le_of_injOn_range {n m : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < m)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j) : n ≤ m := by
  have := Finset.card_le_card_of_injOn f (s := Finset.range n) (t := Finset.range m)
    (by intro i hi; simpa using hf i (by simpa using hi))
    (by intro i hi j hj h; exact hinj i (by simpa using hi) j (by simpa using hj) h)
  simpa using this

/-- **Each raw check owns a slot of its region** (`writers`: no two writers share a slot): each list's raw
checks are at most its slots. -/
theorem raws_le_slots (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) :
    gLog (End.mainValWith t.memory.read (.n 2)) ≤
        gLog (End.mainValWith t.memory.read (.n (val% «main» "lx_slots_g"))) ∧
      gLog (End.mainValWith t.memory.read (.n 5)) ≤
        gLog (End.mainValWith t.memory.read (.n (val% «main» "lean_sphincs_slots_g"))) ∧
      gLog (End.mainValWith t.memory.read (.n 8)) ≤
        gLog (End.mainValWith t.memory.read (.n (val% «main» "pc_slots_g"))) := by
  have MF := mainFacts_valid hD hv
  have hκ : t.logMemorySize ≤ 30 := hv.1.2.1
  have hpow : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hT := total_lt hκ (L := t.memory) rfl MF
  obtain ⟨-, h22, h2, h5, h8, -⟩ := counts_valid hD hv
  obtain ⟨wX, wS, rx, rs, rp, hR⟩ := raw_slots_of (memOk_valid hv) MF (rawXOut_valid hv)
    (rawSOut_valid hD hv) (wP := pcsWitV t) (pcsOut_valid hD hv _)
  obtain ⟨Kr, hK⟩ : ∃ Kr : ℕ → KidRec, ∀ c < lg (End.mainValWith t.memory.read) 9,
      KidOk (Located.RLg t.memory) t.memory.read (End.mainValWith t.memory.read) c (Kr c) := by
    choose! Kr hK using kid_rec (memOk_valid hv) hD.childClaimList MF
    exact ⟨Kr, hK⟩
  generalize End.mainValWith t.memory.read = σ at MF hT h22 h2 h5 h8 hR hK ⊢
  have hW := writers MF hK hR
  have hRT := raws_le MF hK
  unfold LXS LSS LPS at hT
  have hx : gLog (σ (.n (val% «main» "lx_slots_g"))) = LXS σ := by
    rw [MF.lxs, gLog_gen_pow (by omega)]
  have hs : gLog (σ (.n (val% «main» "lean_sphincs_slots_g"))) = LSS σ := by
    rw [MF.lss, gLog_gen_pow (by omega)]
  have hp : gLog (σ (.n (val% «main» "pc_slots_g"))) = LPS σ := by
    rw [MF.pcs, gLog_gen_pow (by omega)]
  rw [← lg_eq_gLog] at h2 h5 h8
  rw [← lg_eq_gLog σ 2, ← lg_eq_gLog σ 5, ← lg_eq_gLog σ 8, hx, hs, hp]
  rw [hx, hs, hp] at h22
  refine ⟨le_of_injOn_range (fun i ↦ rx i / slotCells) (fun i hi ↦ ?_) fun i hi j hj h ↦ ?_,
    le_of_injOn_range (fun j ↦ rs j / slotCells) (fun i hi ↦ ?_) fun i hi j hj h ↦ ?_,
    le_of_injOn_range (fun j ↦ rp j / slotCells) (fun i hi ↦ ?_) fun i hi j hj h ↦ ?_⟩
  · have := (hR.x i hi).1.fits
    simp only [slotCells] at *; omega
  · exact hW.inj i (by omega) j (by omega) (by rw [slOf_rx hi, slOf_rx hj]; exact h)
  · have := (hR.s i hi).1.fits
    simp only [slotCells] at *; omega
  · have := hW.inj (lg σ 2 + i) (by omega) (lg σ 2 + j) (by omega) (by
      rw [slOf_rs (by omega) (by omega), slOf_rs (by omega) (by omega), Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left]
      exact congrArg (LXS σ + ·) h)
    omega
  · have := (hR.p i hi).1.fits
    simp only [slotCells] at *; omega
  · have := hW.inj (lg σ 2 + lg σ 5 + i) (by omega) (lg σ 2 + lg σ 5 + j) (by omega) (by
      rw [slOf_rp (by omega) (by omega), slOf_rp (by omega) (by omega),
        show lg σ 2 + lg σ 5 + i - lg σ 2 - lg σ 5 = i by omega,
        show lg σ 2 + lg σ 5 + j - lg σ 2 - lg σ 5 = j by omega]
      exact congrArg (LXS σ + LSS σ + ·) h)
    omega

/-- **`main`'s running counts rise**: on a valid execution, the claims before child `c + 1`
(`written[c + 1]`'s exponent) are at least those before child `c` (`written_eq`). -/
theorem written_mono (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) {c : ℕ}
    (hc : c < gLog (End.mainValWith t.memory.read (.n 9))) :
    gLog (memAt t.memory.read (End.mainValWith t.memory.read (.n (val% «main» "written"))) c) ≤
      gLog (memAt t.memory.read
        (End.mainValWith t.memory.read (.n (val% «main» "written"))) (c + 1)) := by
  have hm : MemOk t.memory.read := ⟨t.logMemorySize, hv.1.1,
    (by have := hv.1.2.1; unfold maxLogMem at this; omega), t.memory, rfl⟩
  have MF := mainFacts_valid hD hv
  generalize End.mainValWith t.memory.read = σ at MF hc ⊢
  obtain ⟨Kr, hK⟩ : ∃ Kr : ℕ → KidRec, ∀ c < lg σ 9, KidOk (Located.RLg t.memory)
      t.memory.read σ c (Kr c) := by
    choose! Kr hK using kid_rec hm hD.childClaimList MF
    exact ⟨Kr, hK⟩
  rw [← lg_eq_gLog] at hc
  have a1 := a_lt MF hK (c := c) (by omega)
  have a2 := a_lt MF hK (c := c + 1) (by omega)
  rw [memAt_of_load (written_eq MF hK c (by omega)),
    memAt_of_load (written_eq MF hK (c + 1) (by omega)), gLog_mark (by omega),
    gLog_mark (by omega), Segs.a_succ]
  omega

omit [Compiled.Cpl.GuestChecks] in
/-- A word at cell `c` from `main`'s word `k`, its count, off a dictionary holding the lane
table, is the memory's. -/
theorem gLogR_cell {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) {κ : ℕ}
    (hκ : 2 ^ κ ≤ N) {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) (L : MemoryImage κ)
    (k c : ℕ) :
    gLogR d dl₀ (wordR d L ((mw cellTabs d L k).limb 0 * addressOfIndex c)) =
      gLog (memAt L.read (End.mainValWith L.read (.n k)) c) := by
  rw [mw_eq d L, gLogR_eq (dlR_spec hd hN hdl), wordR, rdR_eq hd hN hκ]
  rfl

omit [Compiled.Cpl.GuestChecks] in
/-- **`main`'s word `k`'s count off a dictionary holding the lane table** is `main`'s. -/
theorem gLogR_mw {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) {κ : ℕ}
    (hκ : 2 ^ κ ≤ N) {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) (L : MemoryImage κ)
    (k : ℕ) :
    gLogR d dl₀ (mw cellTabs d L k) = gLog (End.mainValWith L.read (.n k)) := by
  rw [mw_eq d L, gLogR_eq (dlR_spec hd hN hdl), rdR_eq hd hN hκ]

end

end LeanVM.Guest.DecodeR
