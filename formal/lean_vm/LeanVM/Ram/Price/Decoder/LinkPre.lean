module

public import LeanVM.Ram.Price.Decoder.LinkLanes
public import LeanVM.Guest.DecoderTables.Bounds
public import LeanVM.Ram.Decoder.CompiledReplay
import LeanVM.Ram.Price.Decoder.Pre
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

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

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located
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
  have hs : LeanVM.Guest.B1.sizeBits = 34 := rfl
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

/-- **A power below a bound** `n ≤ scanBound`, off the lane table alone: `700`. -/
theorem isPowBelowR_c0_le (hd : LanesSmall d) (dl₀ : K → Option ℕ) {pdl₀ : K → ℕ} (w : E)
    {n : ℕ} (hn : n ≤ scanBound) :
    LeanVM.Guest.DecodeR.isPowBelowR.c0.price d dl₀ pdl₀ w n ≤ 700 := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) (w.limb 0)
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 (w.limb 0))).1
  have hv := hd (w.limb 0)
  have hs : scanBound = 34 := rfl
  rw [LeanVM.Guest.DecodeR.isPowBelowR.c0.price_eq]
  simp only [hn, ↓reduceIte]
  generalize d.get (tagKey tagLanes (laneCode (w.limb 0))) = v at *
  generalize LeanVM.Ram.tagKey.c0.price tagLanes (laneCode (w.limb 0)) = u at *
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
    ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 < 2 ^ 7 ∧ p.2 ≤ 34) →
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
        (by have := (h p List.mem_cons_self).2; unfold scanBound; omega)
      simp only []; dl_omega

/-- **The memory bounds**: `4200` each. -/
theorem memR_c0_le (hd : LanesSmall d) (hκ : κ < 64) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    {pdl₀ : K → ℕ} (Pw : Array E) (fp : K) :
    ∀ l : List (ℕ × ℕ × ℕ), (∀ m ∈ l, m.1 < 2 ^ 7 ∧ m.2.1 < 2 ^ 7 ∧ m.2.2 ≤ 34) →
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
          (by unfold scanBound; omega)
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
