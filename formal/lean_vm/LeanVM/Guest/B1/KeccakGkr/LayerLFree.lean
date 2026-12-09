/-
  LeanVM.Guest.B1.KeccakGkr.LayerLFree

  A layer's position rounds, `t` and the local point's lane weights, completely, on a free reader.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerCSpec
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The position rounds, `t` and the lane weights on a free reader

`block_free`: on a free reader, a block of atoms on an evaluated valuation holds once each residual
atom is a `KECCAK` atom, a load through a pointer whose words the memory holds and that is not a
store, or a store, given its stores.

`locS first`: the eleven position rounds, `t`'s three words and the local point's lane weights.
`locS_free`: with the stream words after the pack rounds' messages at the last record's cursor
(`o + 678`), the local point at `o + 680` and each round's challenge stored there, the block holds.
`locS_rounds`: the held block gives each round's facts (`LocalRoundOk`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-! ## Blocks on a free reader -/

/-- A `KECCAK` atom. -/
def keccakB : Atom → Bool
  | .keccak .. => true
  | _ => false

/-- A load through one of the pointers `ps` below its bound. -/
def ldInB (ps : List (V × ℕ)) : Atom → Bool
  | .load _ p off => ps.any fun q ↦ q.1 == p && decide (off < q.2)
  | _ => false

/-- The residual atoms a free reader discharges: `KECCAK` atoms, loads through `ps` that are not
stores, stores. -/
def freeB (S : List Atom) (ps : List (V × ℕ)) (a : Atom) : Bool :=
  keccakB a || (ldInB ps a && !S.contains a) || S.contains a

/-- **A block on a free reader**: its residual atoms `KECCAK` atoms, loads through pointers whose
words the memory holds, or stores, which hold. -/
theorem block_free (hf : rd.free = true) {B : List Stmt} (hall : B.all isAtom = true)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ B, GoodS rd S w σ s) {ps : List (V × ℕ)}
    (hcls : (resid (atomsL B)).all (freeB S ps) = true)
    (hW : ∀ q ∈ ps, ∃ W : List E, ReadsAt rd (σ q.1) W ∧ q.2 ≤ W.length)
    (hst : ∀ a ∈ resid (atomsL B), a ∈ S → a.Holds rd σ) :
    ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ B next kret := by
  refine block_holds hall hσ hg fun a ha ↦ ?_
  have hc := List.all_eq_true.mp hcls a ha
  by_cases hS : a ∈ S
  · exact Or.inl (hst a ha hS)
  · simp only [freeB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_iff_mem, hS, or_false] at hc
    rcases hc with hk | ⟨hl, -⟩
    · cases a with
      | keccak => exact Or.inr (Or.inl hf)
      | _ => simp [keccakB] at hk
    · cases a with
      | load d p off =>
        simp only [ldInB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hl
        obtain ⟨q, hq, rfl, hoff⟩ := hl
        obtain ⟨W, hr, hlen⟩ := hW q hq
        exact Or.inr (side_loadVia hS hr (by omega))
      | _ => simp [ldInB] at hl

/-! ## The position rounds, `t` and the lane weights -/

/-- The position rounds. -/
def localS (first : ℕ) : List Stmt :=
  localRoundsT (.n (layOff first + 678)) (.n (layOff first + 680)) (.n (layOff first + 679))
    (.n (layOff first + 677)) (zeroV first) (layOff first + 681) 11

/-- The local point's lane weights. -/
def eqfS (first : ℕ) : List Stmt := eqfT (.n (layOff first + 680)) 6 5 25 (layOff first + 910)

/-- The position rounds, `t` and the lane weights. -/
def locS (first : ℕ) : List Stmt := localS first ++ (tReadsT (layOff first) ++ eqfS first)

/-- The pointers `locS` reads through: the stream after the pack rounds' messages, the local
point. -/
def locPs (first : ℕ) : List (V × ℕ) :=
  [(.n (layOff first + 678), 36), (.n (layOff first + 680), 11)]

theorem locS_kernel {first : ℕ} (hf : first < 2) :
    (locS first).all isAtom = true ∧
      (resid (atomsL (locS first))).all (freeB (layerSt first) (locPs first)) = true ∧
      ∀ a ∈ resid (atomsL (locS first)), a ∈ layerSt first →
        ∃ i < 11, a = .load (.n (layOff first + 690 + 20 * i)) (.n (layOff first + 680)) i := by
  have h : ∀ first < 2, (resid (atomsL (locS first))).all (fun a ↦
      !(layerSt first).contains a || (List.range 11).any fun i ↦
        a == .load (.n (layOff first + 690 + 20 * i)) (.n (layOff first + 680)) i) = true := by
    intro first hf
    interval_cases first <;> decide +kernel
  refine ⟨by interval_cases first <;> decide +kernel, by interval_cases first <;> decide +kernel,
    fun a ha hS ↦ ?_⟩
  have := List.all_eq_true.mp (h first hf) a ha
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range,
    beq_iff_eq] at this
  rcases this with h0 | h1
  · exact absurd (List.contains_iff_mem.mpr hS) (by rw [h0]; decide)
  · exact h1

/-- **The position rounds, `t` and the lane weights on a free reader**: the stream words after the
pack rounds' messages at the last record's cursor, the local point at `o + 680`, round `i`'s
challenge (`o + 690 + 20i`) its word `i`. -/
theorem locS_free (hf : rd.free = true) {first : ℕ} (hfirst : first < 2)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ locS first, GoodS rd (layerSt first) w σ s)
    {xs : List E} (hxl : 36 ≤ xs.length) (hxs : ReadsAt rd (σ (.n (layOff first + 678))) xs)
    {loc : List E} (hll : loc.length = 11) (hloc : ReadsAt rd (σ (.n (layOff first + 680))) loc)
    (hch : ∀ i < 11, σ (.n (layOff first + 690 + 20 * i)) = loc.getD i 0) :
    ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ (locS first) next kret := by
  obtain ⟨hall, hcls, hst⟩ := locS_kernel hfirst
  refine block_free hf hall hσ hg hcls (fun q hq ↦ ?_) (fun a ha hS ↦ ?_)
  · simp only [locPs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨xs, hxs, hxl⟩
    · exact ⟨loc, hloc, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := hst a ha hS
    show LoadHolds rd _ _ _
    rw [hch i hi, List.getD_eq_getElem _ _ (by omega)]
    exact hloc i (by omega)

/-- The rounds' facts, from the held rounds. -/
theorem localRounds_ok {cur loc vIn tok : V} {z a0 : ℕ} :
    ∀ (n : ℕ) {next : Prop} {kret : List E → Prop},
      Stmt.HoldsList C rd σ (localRoundsT cur loc vIn tok z a0 n) next kret →
      (∀ i < n, LocalRoundOk rd σ cur loc (if i = 0 then vIn else .n (a0 + 20 * (i - 1) + 19))
        (if i = 0 then tok else .n (a0 + 20 * (i - 1) + 11)) z i (a0 + 20 * i)) ∧ next
  | 0, _, _, h => by simpa [localRoundsT, Stmt.HoldsList] using h
  | n + 1, next, kret, h => by
    rw [localRoundsT_succ, holdsList_append] at h
    obtain ⟨hp, h⟩ := localRounds_ok n h
    obtain ⟨ok, hn⟩ := holds_localRoundT h
    refine ⟨fun i hi ↦ ?_, hn⟩
    rcases Nat.lt_or_ge i n with h1 | h1
    · exact hp i h1
    · obtain rfl : i = n := by omega
      exact ok


/-! ## The rounds' claim -/

/-- The claim after position rounds on the challenges `chs`: each round
`polyEval [c₀, claim + c₂ + c₃, c₂, c₃] c`. -/
def locVal : List (E × E × E) → List E → E → E
  | (c0, c2, c3) :: ms, c :: cs, v => locVal ms cs (polyEval [c0, v + sumE [c2, c3], c2, c3] c)
  | _, _, v => v

/-- On the challenges it squeezes, `localRunF`'s claim is `locVal`'s. -/
theorem localRunF_eq_locVal : ∀ (ms : List (E × E × E)) (v : E) (s : Fs),
    (localRunF ms v s).1.2 = locVal ms (localRunF ms v s).1.1 v
  | [], _, _ => rfl
  | (c0, c2, c3) :: ms, v, s => by
    simp only [localRunF, locVal]
    exact localRunF_eq_locVal ms _ _

theorem locVal_snoc : ∀ (ms : List (E × E × E)) (cs : List E) (m : E × E × E) (c v : E),
    ms.length = cs.length →
    locVal (ms ++ [m]) (cs ++ [c]) v = polyEval [m.1, locVal ms cs v + sumE [m.2.1, m.2.2], m.2.1,
      m.2.2] c
  | [], [], (c0, c2, c3), c, v, _ => rfl
  | (d0, d2, d3) :: ms, d :: cs, m, c, v, h => by
    simp only [List.cons_append, locVal]
    exact locVal_snoc ms cs m c _ (by simpa using h)
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp at h

/-- **The rounds' claim**: on the held rounds, the last claim is `locVal` of the words the rounds
read and the challenges they squeeze. -/
theorem localRounds_val {cur loc vIn tok : V} {z a0 : ℕ} :
    ∀ (n : ℕ), 0 < n → (∀ i < n, LocalRoundOk rd σ cur loc
      (if i = 0 then vIn else .n (a0 + 20 * (i - 1) + 19))
      (if i = 0 then tok else .n (a0 + 20 * (i - 1) + 11)) z i (a0 + 20 * i)) →
      σ (.n (a0 + 20 * (n - 1) + 19)) = locVal
        ((List.range n).map fun i ↦ (σ (.n (a0 + 20 * i)), σ (.n (a0 + 20 * i + 3)),
          σ (.n (a0 + 20 * i + 6))))
        ((List.range n).map fun i ↦ σ (.n (a0 + 20 * i + 9))) (σ vIn)
  | 0, h, _ => absurd h (by omega)
  | n + 1, _, hok => by
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      locVal_snoc _ _ _ _ _ (by simp)]
    have ok := hok n (by omega)
    rw [show n + 1 - 1 = n by omega, ok.v, local_value]
    congr 3
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [locVal]
    · simp only [Nat.pos_iff_ne_zero.mp hn, ↓reduceIte]
      rw [localRounds_val n hn fun i hi ↦ hok i (by omega)]


/-! ## The weight section -/

/-- The pointers the weight section loads through: the claim's record, its lanes (and at a later
claim its local point), the local point. -/
def weightPs (first : ℕ) : List (V × ℕ) :=
  [(.n (valf% «keccak_layer» "claim"), 22), (.n (layOff first + 979), if first = 1 then keccakOutputWords else 25),
    (.n (layOff first + 680), 11)] ++ if first = 1 then [] else [(.n (layOff first + 980), 11)]

theorem weight_kernel {first : ℕ} (hf : first < 2) :
    (weightT first (layOff first)).all isAtom = true ∧
      (resid (atomsL (weightT first (layOff first)))).all
        (fun a ↦ freeB (layerSt first) (weightPs first) a && !(layerSt first).contains a) = true := by
  interval_cases first <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- **The weight section on a free reader**, the words its pointers read in memory. -/
theorem weight_free (hf : rd.free = true) {first : ℕ} (hfirst : first < 2)
    (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ weightT first (layOff first), GoodS rd (layerSt first) w σ s)
    (hW : ∀ q ∈ weightPs first, ∃ W : List E, ReadsAt rd (σ q.1) W ∧ q.2 ≤ W.length) :
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (weightT first (layOff first)) next kret := by
  obtain ⟨hall, hk⟩ := weight_kernel hfirst
  have hcls : (resid (atomsL (weightT first (layOff first)))).all
      (freeB (layerSt first) (weightPs first)) = true :=
    List.all_eq_true.mpr fun a ha ↦ by
      have := List.all_eq_true.mp hk a ha
      simp only [Bool.and_eq_true] at this
      exact this.1
  intro next kret hn
  refine block_free hf hall hσ hg hcls hW (fun a ha hS ↦ ?_) hn
  have := List.all_eq_true.mp hk a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact absurd (List.contains_iff_mem.mpr hS) (by rw [this.2]; decide)

end
end LeanVM.Guest.B1.VerifySub
