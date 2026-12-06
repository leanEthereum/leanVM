module

import LeanVM.Ram.Price.Decoder.LinkPre
public import LeanVM.Ram.Price.Decoder.LinkLanes
public import LeanVM.Ram.Price.Decoder.Key
public import LeanVM.Ram.Decoder.CompiledReplay
import LeanVM.Ram.Price.Decoder.Replay
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder compiled: the replay

On a dictionary holding a lane table of at most `2^64 − 1` powers (`LanesSmall`), the pc table
(`PcsOK`) and an entry map of frames plus one (`EntOK`), with no fallback logarithm (every bound
of a precondition is off the lane table):

* an entry's key packed as read (`entryAddrRC_le`): its words pushed (`packWordsR_c0_le`, at most
  `62` arguments and `10` returns);
* a function filed (`fileOne_c0_le`): the key, the map's read, the precondition, the write;
* a state filed (`fileRC_le`): the pc table's read, at most one function (`unpackFns_c0_le`,
  `fileFns_c0_le`);
* **the replay** (`replayR_c0_le`): `(fileB + stepB + 268)·S + fileB + 96` for `S` steps, each
  state filed and stepped, the tables kept (`EntOK.fileR`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

variable {d : Dict} {κ : ℕ}

/-! ## The entry map's key -/

theorem pushWord_c0_le (acc : ℕ) (w : E) :
    LeanVM.Guest.DecodeR.pushWord.c0.price acc w ≤ pushWord.priceModel acc w := by
  rw [LeanVM.Guest.DecodeR.pushWord.c0.price_eq]
  unfold pushWord.priceModel
  simp only [laneCode.priceModel]
  omega

/-- **`n` words packed onto `s` digits**: `1915 + 6s` a word, `6` a word squared, the packing then
`s + 2n` digits. -/
theorem packWordsR_c0_le (hd : LanesSmall d) (hκ : κ < 64) (L : MemoryImage κ) :
    ∀ (n : ℕ) (a : K) (acc s : ℕ), acc < keyBase ^ s → s + 2 * n ≤ 192 →
      LeanVM.Guest.DecodeR.packWordsR.c0.price d L a n acc ≤
          (1915 + 6 * s) * n + 6 * (n * n) + 113 ∧
        (packWordsR d L a n acc).1 < keyBase ^ (s + 2 * n)
  | 0, a, acc, s, h, _ => by
    refine ⟨?_, by simpa [packWordsR] using h⟩
    rw [LeanVM.Guest.DecodeR.packWordsR.c0.price_eq]
    simp only [Nat.rec_zero]
    dl_ops; dl_omega
  | n + 1, a, acc, s, h, hs => by
    obtain ⟨hw, hv⟩ := pushWord.priceModel_le (wordR d L a) h (by omega)
    have hp := pushWord_c0_le acc (wordR d L a)
    have hW := wordRC_le hd hκ L a
    obtain ⟨ih, ihv⟩ := packWordsR_c0_le hd hκ L n (a * Parameters.g)
      (pushWord acc (wordR d L a)) (s + 2) hv (by omega)
    refine ⟨?_, by rw [packWordsR]; rwa [show s + 2 * (n + 1) = s + 2 + 2 * n by omega]⟩
    have e1 : (1915 + 6 * (s + 2)) * n = 1927 * n + 6 * (s * n) := by ring
    have e2 : (1915 + 6 * s) * (n + 1) = 1915 * n + 1915 + 6 * (s * n) + 6 * s := by ring
    have e3 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    rw [LeanVM.Guest.DecodeR.packWordsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    dl_ops; dl_omega

/-- **An entry's key, function `j < nFns`**: `172143`. -/
theorem entryAddrRC_le (hd : LanesSmall d) (hκ : κ < 64) (L : MemoryImage κ) (fp : K) {j : ℕ}
    (hj : j < LeanVM.Guest.nFns) : entryAddrRC.price d L fp j ≤ 172143 := by
  have ha := Guest.DecoderTables.argCount_le j
  have hr := Guest.DecoderTables.retCount_le j
  have hj' := nFns_lt
  have hkb : keyBase = 2 ^ 64 + 1 := rfl
  have hw := Glue.op_le_wide (o := .add) (a := keyBase) (b := j) (by omega) (by omega)
    (by decide) (by decide) (by decide)
  rw [entryAddrRC.price_eq, tagKey_c0_eq]
  generalize Guest.DecoderTables.guestArgCounts.getD j 0 = na at *
  generalize Guest.DecoderTables.guestRetCounts.getD j 0 = nr at *
  have h0 : keyBase + j < keyBase ^ 2 := by
    have : keyBase * 2 ≤ keyBase * keyBase := Nat.mul_le_mul_left _ keyBase_pos
    rw [pow_two]; omega
  obtain ⟨h1, hv1⟩ := packWordsR_c0_le hd hκ L na (fp * Parameters.g * Parameters.g)
    (keyBase + j) 2 h0 (by omega)
  generalize packWordsR d L (fp * Parameters.g * Parameters.g) na (keyBase + j) = p at *
  have hsep : p.1 * keyBase + keySep < keyBase ^ (2 + 2 * na + 1) :=
    push_lt (by unfold keySep; omega) hv1
  have hdg := pushDigit_le (x := keySep) (by unfold keySep; omega) hv1 (by omega)
  obtain ⟨h2, hv2⟩ := packWordsR_c0_le hd hκ L nr p.2 (p.1 * keyBase + keySep)
    (2 + 2 * na + 1) hsep (by omega)
  have hP := keyBase_pow_le (show 2 + 2 * na + 1 + 2 * nr ≤ 192 by omega)
  have hk := tagKey.priceModel_le (t := tagEntries) (m := 2 + 2 * na + 1 + 2 * nr + 3 + 1)
    (k := (packWordsR d L p.2 nr (p.1 * keyBase + keySep)).1) (by decide) (by omega)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (mul256_lt (Nat.lt_of_lt_of_le hv2 hP)))
  clear hv1 hv2 hsep hP h0
  have m1 : na * na ≤ 62 * 62 := Nat.mul_le_mul ha ha
  have m2 : nr * nr ≤ 10 * 10 := Nat.mul_le_mul hr hr
  have m3 : (1915 + 6 * 2) * na ≤ (1915 + 6 * 2) * 62 := Nat.mul_le_mul_left _ ha
  have m4 : (1915 + 6 * (2 + 2 * na + 1)) * nr ≤ (1915 + 6 * (2 + 2 * 62 + 1)) * 10 :=
    Nat.mul_le_mul (by omega) hr
  dl_ops
  simp only [Glue.values] at *
  dl_omega

/-! ## The tables kept -/

/-- **The entry map's values are frames plus one**, at most `2^64`. -/
def EntOK (d : Dict) : Prop := ∀ k, d.get (callAddr k) ≤ 2 ^ 64

theorem EntOK.fileOne {d : Dict} (he : EntOK d) (dl₀ : K → Option ℕ) (L : MemoryImage κ)
    (Pw : Array E) (r : Registers K) (j : ℕ) : EntOK (fileOne d dl₀ L Pw r j) := by
  intro k
  rw [fileOne_eq]
  split
  · exact he k
  · split
    · rw [emSet, Dict.get_set]
      split
      · have := laneCode_lt64 r.fp; omega
      · exact he k
    · exact he k

theorem EntOK.fileFns {d : Dict} (he : EntOK d) (dl₀ : K → Option ℕ) (L : MemoryImage κ)
    (Pw : Array E) (r : Registers K) : ∀ js, EntOK (fileFns d dl₀ L Pw r js) := by
  intro js
  induction js generalizing d with
  | nil => exact he
  | cons j js ih => exact ih (he.fileOne dl₀ L Pw r j)

theorem EntOK.fileR {d : Dict} (he : EntOK d) (dl₀ : K → Option ℕ) (L : MemoryImage κ)
    (Pw : Array E) (r : Registers K) : EntOK (fileR d dl₀ L Pw r) :=
  he.fileFns dl₀ L Pw r _

/-! ## A state filed -/

/-- **A function filed**: `210700`. -/
theorem fileOne_c0_le (hd : LanesSmall d) (he : EntOK d) (hκ : κ < 64) (L : MemoryImage κ)
    (dl₀ : K → Option ℕ) {pdl₀ : K → ℕ} (Pw : Array E) (r : Registers K) {j : ℕ}
    (hj : j < LeanVM.Guest.nFns) :
    LeanVM.Guest.DecodeR.fileOne.c0.price d dl₀ pdl₀ L Pw r j ≤ 210700 := by
  have h1 := entryAddrRC_le hd hκ L r.fp hj
  have h2 := dict_entry_le d L r.fp hj
  have h3 := preRC_le hd hκ L dl₀ (pdl₀ := pdl₀) Pw r.fp hj
  have hv : d.get (entryAddrR d L r.fp j) ≤ 2 ^ 64 := by rw [entryAddrR_eq]; exact he _
  have := laneCode_lt64 r.fp
  rw [LeanVM.Guest.DecodeR.fileOne.c0.price_eq]
  dl_ops; dl_omega

/-- **At most one function filed**: `211100`. -/
theorem fileFns_c0_le (hd : LanesSmall d) (he : EntOK d) (hκ : κ < 64) (L : MemoryImage κ)
    (dl₀ : K → Option ℕ) {pdl₀ : K → ℕ} (Pw : Array E) (r : Registers K) {js : List ℕ}
    (hl : js.length ≤ 1) (hjs : ∀ j ∈ js, j < LeanVM.Guest.nFns) :
    LeanVM.Guest.DecodeR.fileFns.c0.price d dl₀ pdl₀ L Pw r js ≤ 211100 := by
  rcases js with _ | ⟨j, _ | ⟨j', js⟩⟩
  · rw [LeanVM.Guest.DecodeR.fileFns.c0.price_eq]; dl_omega
  · have := fileOne_c0_le hd he hκ L dl₀ (pdl₀ := pdl₀) Pw r (hjs j List.mem_cons_self)
    rw [LeanVM.Guest.DecodeR.fileFns.c0.price_eq]
    simp only [List.length_cons, List.length_nil, Nat.lt_add_one, ↓reduceIte]
    rw [LeanVM.Guest.DecodeR.fileFns.c0.price_eq]
    dl_omega
  · simp at hl

/-- **A pc's functions unpacked**, a word: `364`. -/
theorem unpackFns_c0_le {v : ℕ} (hv : v < 2 ^ 64) :
    LeanVM.Guest.DecodeR.unpackFns.c0.price v ≤ 364 := by
  rw [LeanVM.Guest.DecodeR.unpackFns.c0.price_eq]
  by_cases h0 : v = 0
  · subst h0
    simp only [↓reduceIte]
    dl_ops; dl_omega
  · have hq : v / 2 ^ 64 = 0 := Nat.div_eq_of_lt hv
    simp only [h0, ↓reduceIte, hq, show 0 < v by omega]
    rw [LeanVM.Guest.DecodeR.unpackFns.c0.price_eq]
    simp only [↓reduceIte]
    dl_ops; dl_omega

/-- **A state filed**: `211900`. -/
theorem fileRC_le (hd : LanesSmall d) (hc : PcsOK d) (he : EntOK d) (hκ : κ < 64)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) {pdl₀ : K → ℕ} (Pw : Array E) (r : Registers K) :
    fileRC.price d dl₀ pdl₀ L Pw r ≤ 211900 := by
  have hl := laneCode_lt64 r.pc
  have hu := hc _ hl
  have hlen := pcTable_getD_length_le_one (laneCode r.pc)
  have hlt : ∀ j ∈ pcTable.getD (laneCode r.pc) [], j < LeanVM.Guest.nFns :=
    fun j hj ↦ (mem_pcTable.mp hj).1
  have hv := le_of_unpackFns (hu ▸ hlen) (hu ▸ hlt)
  have hn := nFns_lt
  have h1 := unpackFns_c0_le (v := d.get (pcKey (laneCode r.pc))) (by omega)
  have h2 := fileFns_c0_le hd he hκ L dl₀ (pdl₀ := pdl₀) Pw r (hu ▸ hlen) (hu ▸ hlt)
  have h3 := tagKey_c0_le (t := tagEntries) (by decide) r.pc
  have h4 := (dict_lane_le (t := tagEntries) (by decide) hl).1
  rw [fileRC.price_eq]
  unfold pcKey at *
  dl_omega

/-! ## The replay -/

/-- The replay's invariant: the lane table of at most `2^64 − 1` powers, the pc table, the entry
map's values. -/
def ReplayOK (d : Dict) : Prop :=
  (∃ N ≤ 2 ^ 64 - 1, PowsOK d tagLanes N) ∧ PcsOK d ∧ EntOK d

theorem ReplayOK.fileR {d : Dict} (h : ReplayOK d) (dl₀ : K → Option ℕ) (L : MemoryImage κ)
    (Pw : Array E) (r : Registers K) : ReplayOK (fileR d dl₀ L Pw r) :=
  let ⟨⟨N, hN, hp⟩, hc, he⟩ := h
  ⟨⟨N, hN, powsOK_fileR dl₀ L Pw r hp⟩, pcsOK_fileR dl₀ L Pw r hc, he.fileR dl₀ L Pw r⟩

theorem ReplayOK.lanes {d : Dict} (h : ReplayOK d) : LanesSmall d :=
  let ⟨_, hN, hp⟩ := h.1
  lanesSmall_of_powsOK hp hN

/-- **The replay keeps the tables**: its invariant at its end. -/
theorem ReplayOK.replay (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) (L : MemoryImage κ)
    (Pw : Array E) : ∀ (S : ℕ) {d : Dict} (r : Registers K), ReplayOK d →
      ReplayOK (LeanVM.Guest.DecodeR.replayR dl₀ prog L Pw S d r)
  | 0, _, r, h => h.fileR dl₀ L Pw r
  | S + 1, _, r, h => ReplayOK.replay dl₀ prog L Pw S _ (h.fileR dl₀ L Pw r)

/-- **The replay of `S` steps**: per step a state filed and the step, the last state filed. -/
theorem replayR_c0_le (prog : LeanIsaProgram) (hℓ : prog.logSize < 64) (hκ : κ < 64)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) {pdl₀ : K → ℕ}
    (Pw : Array E) : ∀ (S : ℕ) {d : Dict} (r : Registers K), S < 2 ^ 128 → ReplayOK d →
      LeanVM.Guest.DecodeR.replayR.c0.price dl₀ pdl₀ prog L Pw S d r ≤ 217700 * S + 212100
  | 0, d, r, _, h => by
    have := fileRC_le h.lanes h.2.1 h.2.2 hκ L dl₀ (pdl₀ := pdl₀) Pw r
    rw [LeanVM.Guest.DecodeR.replayR.c0.price_eq]
    simp only [Nat.rec_zero]
    dl_ops; dl_omega
  | S + 1, d, r, hS, h => by
    have h1 := fileRC_le h.lanes h.2.1 h.2.2 hκ L dl₀ (pdl₀ := pdl₀) Pw r
    have h2 := stepRC_le (h.fileR dl₀ L Pw r).lanes hκ L prog hℓ r
    have h3 := replayR_c0_le prog hℓ hκ L dl₀ (pdl₀ := pdl₀) Pw S
      (stepR (fileR d dl₀ L Pw r) prog L r) (by omega) (h.fileR dl₀ L Pw r)
    have e : 217700 * (S + 1) = 217700 * S + 217700 := Nat.mul_add_one _ _
    rw [LeanVM.Guest.DecodeR.replayR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    dl_ops; dl_omega

end

end LeanVM.Ram.Price.Dec
