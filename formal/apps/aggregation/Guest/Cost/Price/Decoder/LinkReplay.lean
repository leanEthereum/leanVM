module

public import Guest.Cost.Price.Decoder.LinkLanes
public import Guest.Cost.Price.Decoder.Key
public import Guest.Cost.Decoder.CompiledReplay
import Guest.Cost.Price.Decoder.Replay
import Guest.Cost.Price.Decoder.LinkKit
import Zkvm.Cost.Price.Extractor.LinkKit
public import Guest.DecoderTables.Bounds
public import Guest.Cost.Price.Decoder.PreShape
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The fast decoder's prices: the precondition's lists

Function `j`'s entry of the preconditions' table (`preTable`) as the lists its test walks
(`preLists`), of the deployed table's shape (`preLists_shape`, from `preTable_shape8`): at most one
entry check, at most `8` bounds and memory cells, offsets and exponents below `2^7`, logarithms'
bounds at most `256` (`laneBound`). The compiled test is bounded below.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Guest.Fast LeanVM.Guest.DecoderTables

@[expose] public section

/-- The lists function `j`'s precondition test walks: its entry of the table (`preTable`), none
when it has nothing to check. -/
noncomputable def preLists (j : ℕ) :
    List (ℕ × Exec.Sym) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) :=
  match preTable.getD j none with
  | none => ([], [], [])
  | some t => (t.env, t.pre, t.mem)

/-- **The lists' shape** (`preTable_shape8`). -/
theorem preLists_shape (j : ℕ) :
    (preLists j).1.length ≤ 1 ∧ (preLists j).2.1.length + (preLists j).2.2.length ≤ 8 ∧
      (∀ p ∈ (preLists j).1, p.1 < 2 ^ 7 ∧ symExp p.2 < 2 ^ 7) ∧
      (∀ p ∈ (preLists j).2.1, p.1 < 2 ^ 7 ∧ p.2 ≤ 256) ∧
      (∀ m ∈ (preLists j).2.2, m.1 < 2 ^ 7 ∧ m.2.1 < 2 ^ 7 ∧ m.2.2 ≤ 256) := by
  unfold preLists
  split
  · simp
  · rename_i t ht
    have hmem : some t ∈ preTable.toList := by
      unfold Array.getD at ht
      split at ht
      · rw [← ht]; exact Array.getElem_mem_toList _
      · cases ht
    have hs := List.all_eq_true.mp preTable_shape8 (some t) hmem
    simp only [Option.all_some, preShape8, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hs
    obtain ⟨⟨⟨⟨he, hpm⟩, hE⟩, hP⟩, hM⟩ := hs
    exact ⟨he, hpm, hE, hP, fun m hm ↦ ⟨(hM m hm).1.1, (hM m hm).1.2, (hM m hm).2⟩⟩

end

end LeanVM.Guest.DecodeR

/-!
# The decoder compiled: the step and the precondition

On a dictionary whose lane values are words (`LanesSmall`), the fallback logarithm priced at most
`Dl`:

* the unchecked step (`stepRC_le`): `5349`;
* the powers `g^o`, `o < 128`, off the table (`gpowAt_c0_le`), a known word's value
  (`symValAt_c0_le`), a read compared (`readIs_c0_le`), a power below a bound
  (`isPowBelowR_c0_le`);
* **a function's precondition** (`preRC_le`): its entry checks, bounds and memory bounds, at most
  one, eight and eight (`preLists_shape`), every bound off the lane table: `37100`.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder Cost.Ram.Auto
open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located
open LeanVM.Guest.Fast LeanVM.Guest.Exec

@[expose] public section

variable {d : Dict} {κ : ℕ}

/-- **The unchecked step**: the fetch, a `JUMP`'s three reads. -/
theorem stepRC_le (hd : LanesSmall d) (hκ : κ < 64) (L : MemoryImage κ) (prog : LeanIsaProgram)
    (hℓ : prog.logSize < 64) (r : Registers K) :
    stepRC.price d prog L r ≤ 5349 := by
  have hf := fetchRC_le hd prog hℓ r.pc
  rw [stepRC.price_eq]
  generalize fetchRC.price d prog r.pc = u at hf ⊢
  rcases fetchR d prog r.pc with _ | i
  · simp only []; bound_ops; dl_omega
  · cases i
    case jump oc od of =>
      simp only []
      have h1 := rdR_c0_le hd hκ L (r.fp * oc)
      have h2 := rdR_c0_le hd hκ L (r.fp * od)
      have h3 := rdR_c0_le hd hκ L (r.fp * of)
      generalize LeanVM.Guest.DecodeR.rdR.c0.price d L (r.fp * oc) = p1 at *
      generalize LeanVM.Guest.DecodeR.rdR.c0.price d L (r.fp * od) = p2 at *
      generalize LeanVM.Guest.DecodeR.rdR.c0.price d L (r.fp * of) = p3 at *
      bound_ops
      rcases rdR d L (r.fp * oc) <;> rcases rdR d L (r.fp * od) <;>
        rcases rdR d L (r.fp * of) <;> simp only [] <;> dl_omega
    all_goals (simp only []; bound_ops; dl_omega)

/-- **`g^o`, `o < 128`, off the table**: `194`. -/
theorem gpowAt_c0_le (Pw : Array E) {o : ℕ} (ho : o < 128) :
    LeanVM.Guest.Fast.gpowAt.c0.price Pw o ≤ 194 := by
  have hs : LeanVM.Guest.Functions.sizeBits = 34 := rfl
  rw [LeanVM.Guest.Fast.gpowAt.c0.price_eq]
  simp only [smallPowBound, ho, ↓reduceIte]
  bound_ops; dl_omega

/-- **A known word's value**: `556`. -/
theorem symValAt_c0_le (Pw : Array E) (fp : K) {v : Sym} (hv : Guest.DecoderTables.symExp v < 128) :
    LeanVM.Guest.Fast.symValAt.c0.price Pw fp v ≤ 556 := by
  rw [LeanVM.Guest.Fast.symValAt.c0.price_eq]
  cases v with
  | zero => simp only []; dl_omega
  | gp e => have := gpowAt_c0_le Pw (o := e) hv; simp only []; dl_omega
  | fpg e => have := gpowAt_c0_le Pw (o := e) hv; simp only []; dl_omega

/-- **A read compared**: `211`. -/
theorem readIs_c0_le (o : Option E) (x : E) : LeanVM.Guest.Fast.readIs.c0.price o x ≤ 211 := by
  rw [LeanVM.Guest.Fast.readIs.c0.price_eq]
  rcases o with _ | w
  · dl_omega
  · simp only []; dl_omega

/-- **A power below a bound** `n ≤ laneBound`, off the lane table alone: `700`. -/
theorem isPowBelowR_c0_le (hd : LanesSmall d) (dl₀ : K → Option ℕ) {pdl₀ : K → ℕ} (w : E)
    {n : ℕ} (hn : n ≤ LeanVM.Guest.DecodeR.laneBound) :
    LeanVM.Guest.DecodeR.isPowBelowR.c0.price d dl₀ pdl₀ w n ≤ 700 := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) (w.limb 0)
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 (w.limb 0))).1
  have hv := hd (w.limb 0)
  have hs : LeanVM.Guest.DecodeR.laneBound = 256 := rfl
  rw [LeanVM.Guest.DecodeR.isPowBelowR.c0.price_eq]
  simp only [hn, ↓reduceIte]
  generalize d.get (tagKey tagLanes (laneCode (w.limb 0))) = v at *
  generalize Cost.Ram.Auto.Cost.Ram.tagKey.c0.price tagLanes (laneCode (w.limb 0)) = u at *
  cases v with
  | zero => simp only [Nat.rec_zero]; bound_ops; dl_omega
  | succ k => simp only []; bound_ops; dl_omega

/-- **The entry checks**: `2553` each. -/
theorem envR_c0_le (hd : LanesSmall d) (hκ : κ < 64) (L : MemoryImage κ) (Pw : Array E) (fp : K) :
    ∀ l : List (ℕ × Sym), (∀ p ∈ l, p.1 < 2 ^ 7 ∧ Guest.DecoderTables.symExp p.2 < 2 ^ 7) →
      LeanVM.Guest.DecodeR.envR.c0.price d L Pw fp l ≤ 2553 * l.length + 54
  | [], _ => by rw [LeanVM.Guest.DecodeR.envR.c0.price_eq]; dl_omega
  | p :: l, h => by
    have ih := envR_c0_le hd hκ L Pw fp l fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have h1 := gpowAt_c0_le Pw (h p List.mem_cons_self).1
    have h2 := symValAt_c0_le Pw fp (h p List.mem_cons_self).2
    have h3 := rdR_c0_le hd hκ L (fp * gpowAt Pw p.1)
    have h4 := readIs_c0_le (rdR d L (fp * gpowAt Pw p.1)) (symValAt Pw fp p.2)
    rw [LeanVM.Guest.DecodeR.envR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    dl_omega

/-- **The bounds**: `2600` each. -/
theorem bndR_c0_le (hd : LanesSmall d) (hκ : κ < 64) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    {pdl₀ : K → ℕ} (Pw : Array E) (fp : K) :
    ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 < 2 ^ 7 ∧ p.2 ≤ 256) →
      LeanVM.Guest.DecodeR.bndR.c0.price d dl₀ pdl₀ L Pw fp l ≤ 2600 * l.length + 54
  | [], _ => by rw [LeanVM.Guest.DecodeR.bndR.c0.price_eq]; dl_omega
  | p :: l, h => by
    have ih := bndR_c0_le hd hκ L dl₀ (pdl₀ := pdl₀) Pw fp l fun q hq ↦
      h q (List.mem_cons_of_mem _ hq)
    have h1 := gpowAt_c0_le Pw (h p List.mem_cons_self).1
    have h3 := rdR_c0_le hd hκ L (fp * gpowAt Pw p.1)
    rw [LeanVM.Guest.DecodeR.bndR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.mul_succ]
    rcases rdR d L (fp * gpowAt Pw p.1) with _ | w
    · simp only []; dl_omega
    · have := isPowBelowR_c0_le hd dl₀ (pdl₀ := pdl₀) w (n := p.2)
        (by have := (h p List.mem_cons_self).2; unfold LeanVM.Guest.DecodeR.laneBound; omega)
      simp only []; dl_omega

/-- **The memory bounds**: `4200` each. -/
theorem memR_c0_le (hd : LanesSmall d) (hκ : κ < 64) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    {pdl₀ : K → ℕ} (Pw : Array E) (fp : K) :
    ∀ l : List (ℕ × ℕ × ℕ), (∀ m ∈ l, m.1 < 2 ^ 7 ∧ m.2.1 < 2 ^ 7 ∧ m.2.2 ≤ 256) →
      LeanVM.Guest.DecodeR.memR.c0.price d dl₀ pdl₀ L Pw fp l ≤ 4200 * l.length + 54
  | [], _ => by rw [LeanVM.Guest.DecodeR.memR.c0.price_eq]; dl_omega
  | m :: l, h => by
    have ih := memR_c0_le hd hκ L dl₀ (pdl₀ := pdl₀) Pw fp l fun q hq ↦
      h q (List.mem_cons_of_mem _ hq)
    have hm := h m List.mem_cons_self
    have h1 := gpowAt_c0_le Pw hm.1
    have h2 := gpowAt_c0_le Pw hm.2.1
    have h3 := rdR_c0_le hd hκ L (fp * gpowAt Pw m.1)
    rw [LeanVM.Guest.DecodeR.memR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.mul_succ]
    rcases rdR d L (fp * gpowAt Pw m.1) with _ | p
    · simp only []; dl_omega
    · have h4 := rdR_c0_le hd hκ L (p.limb 0 * gpowAt Pw m.2.1)
      simp only [ite_self]
      rcases rdR d L (p.limb 0 * gpowAt Pw m.2.1) with _ | w
      · simp only []; dl_omega
      · have := isPowBelowR_c0_le hd dl₀ (pdl₀ := pdl₀) w (n := m.2.2)
          (by unfold LeanVM.Guest.DecodeR.laneBound; omega)
        simp only []; dl_omega

/-- **A function's precondition**: `37100`, every bound off the lane table. -/
theorem preRC_le (hd : LanesSmall d) (hκ : κ < 64) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    {pdl₀ : K → ℕ} (Pw : Array E) (fp : K) {j : ℕ} (hj : j < LeanVM.Guest.nFns) :
    preRC.price d dl₀ pdl₀ L Pw fp j ≤ 37100 := by
  obtain ⟨he, hpm, hE, hP, hM⟩ := preLists_shape j
  have hn := nFns_lt
  rw [preRC.price_eq]
  unfold preLists at he hpm hE hP hM
  generalize preTable.getD j none = o at *
  rcases o with _ | t
  · simp only [] at *
    bound_ops; dl_omega
  · simp only [] at he hpm hE hP hM ⊢
    have h1 := envR_c0_le hd hκ L Pw fp t.env hE
    have h2 := bndR_c0_le hd hκ L dl₀ (pdl₀ := pdl₀) Pw fp t.pre hP
    have h3 := memR_c0_le hd hκ L dl₀ (pdl₀ := pdl₀) Pw fp t.mem hM
    have e1 : 2553 * t.env.length ≤ 2553 := by omega
    have e2 : 2600 * t.pre.length + 4200 * t.mem.length ≤ 4200 * 8 := by omega
    bound_ops; dl_omega

end

end LeanVM.Ram.Price.Dec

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

open Cost.Ram

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder Cost.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located Common.Parameters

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
    obtain ⟨ih, ihv⟩ := packWordsR_c0_le hd hκ L n (a * Common.Parameters.g)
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
  obtain ⟨h1, hv1⟩ := packWordsR_c0_le hd hκ L na (fp * Common.Parameters.g * Common.Parameters.g)
    (keyBase + j) 2 h0 (by omega)
  generalize packWordsR d L (fp * Common.Parameters.g * Common.Parameters.g) na (keyBase + j) = p at *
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
