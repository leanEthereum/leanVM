/-
  LeanVM.Guest.B1.Sig.TopPops

  What both schemes' completeness shares: blocks of atoms, `match`es whose arms pop alike and calls,
  with their pops; the pushes as the guest pops them; a one-time key's stream; the digit groups.
-/

module

public import LeanVM.Guest.B1.Sig.PopsKit
public import LeanVM.Guest.B1.Sig.XmssHonest
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.GetD

/-!
# Blocks, their pops, and the signatures' pushes

An atom pops an item (`atomItem`): a witness hint its stream and destination, a `KECCAK`'s hinted
value its stream and no cells. A block of top-level atoms, `match`es whose arms are atoms popping the
same items (`armsAlike`), and calls (`topOkC`) falls through, under a valuation taking an arm at each
`match`, popping its items with each call's entries spliced in (`topOkC_splicePops`).

The guest pops a `KECCAK`'s hinted value with no words, where the pushes hold its two cells:
`freeMute fr qs` is the pushes `qs` with each entry of a stream of `fr` emptied, which they match
(`freeMute_match`); `sameStreams_of_split` compares the two kinds of streams apart.

Both one-time keys' streams end in their padding's two cells (`wotsStream_pad`, `stream_cells`), and
a digest's digit groups are its bytes in the exponent (`digits_groups`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

@[expose] public section

theorem PopMatch.fst {p q : Pop} (h : PopMatch p q) : p.1 = q.1 := by
  rcases h with rfl | ⟨h, -, -⟩
  · rfl
  · exact h

theorem PopsMatch.filter (s : String) : ∀ {a b : List Pop}, PopsMatch a b →
    PopsMatch (a.filter (·.1 == s)) (b.filter (·.1 == s))
  | [], [], _ => trivial
  | p :: a, q :: b, ⟨h, t⟩ => by
    rw [List.filter_cons, List.filter_cons, PopMatch.fst h]
    split
    · exact ⟨h, PopsMatch.filter s t⟩
    · exact PopsMatch.filter s t
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- **Pops matching pushes entry by entry match them stream by stream.** -/
theorem PopsMatch.sameStreams {a b : List Pop} (h : PopsMatch a b) : SameStreams a b := fun s => h.filter s

end
end LeanVM.Guest.Memory

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Items -/

/-- What an atom pops: a witness hint's stream and destination, a `KECCAK`'s hinted value's stream
and no cells. -/
def atomItem : Atom → Option (String × Dest)
  | .hint (.witness s d) => some (s, d)
  | .hint (.keccakFree s) => some (s, .stack [])
  | _ => none

/-- An item's entry: its stream and its destination's words. -/
def itemPop (rd : Reader) (σ : Val) (p : String × Dest) : Pop := (p.1, p.2.words rd σ)

/-- An arm's items, if it is atoms only. -/
def armItems : List Stmt → Option (List (String × Dest))
  | [] => some []
  | .atom a :: ss => (armItems ss).map ((atomItem a).toList ++ ·)
  | _ :: _ => none

/-- Arms of atoms only, popping the same items. -/
def armsAlike : List (List Stmt) → Bool
  | [] => true
  | a :: as => (armItems a).isSome && as.all fun b => armItems b == armItems a

/-- Top-level atoms, `match`es of arms popping alike, and calls. -/
def topOkC : List Stmt → Bool
  | [] => true
  | .atom _ :: ss => topOkC ss
  | .match_ _ arms :: ss => armsAlike arms && topOkC ss
  | .call .. :: ss => topOkC ss
  | _ :: _ => false

/-- The top-level items, a `match`'s its first arm's, and the calls (`none`), in order. -/
def topItems : List Stmt → List (Option (String × Dest))
  | [] => []
  | .atom a :: ss => (atomItem a).toList.map some ++ topItems ss
  | .match_ _ arms :: ss => ((armItems (arms.headD [])).getD []).map some ++ topItems ss
  | .call .. :: ss => none :: topItems ss
  | _ :: ss => topItems ss

/-- The top-level `match`es: their scrutinees and arm counts. -/
def topMatchesC : List Stmt → List (V × Nat)
  | [] => []
  | .match_ x arms :: ss => (x, arms.length) :: topMatchesC ss
  | _ :: ss => topMatchesC ss

/-- The calls among the items. -/
def nCalls : List (Option (String × Dest)) → Nat
  | [] => 0
  | none :: is => nCalls is + 1
  | some _ :: is => nCalls is

/-- The items' pops, each call's entries from `ks` in turn. -/
def itemPops (rd : Reader) (σ : Val) : List (Option (String × Dest)) → List (List Pop) → List Pop
  | [], _ => []
  | some p :: is, ks => itemPop rd σ p :: itemPops rd σ is ks
  | none :: is, ks => ks.headD [] ++ itemPops rd σ is ks.tail

variable {rd : Reader} {σ : Val}

theorem Atom.pops_item (a : Atom) : a.pops rd σ = (atomItem a).toList.map (itemPop rd σ) := by
  cases a with
  | hint h => cases h <;> rfl
  | _ => rfl

theorem nCalls_some_append (l : List (String × Dest)) (is : List (Option (String × Dest))) :
    nCalls (l.map some ++ is) = nCalls is := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem itemPops_some_append (l : List (String × Dest)) (is : List (Option (String × Dest))) (ks : List (List Pop)) :
    itemPops rd σ (l.map some ++ is) ks = l.map (itemPop rd σ) ++ itemPops rd σ is ks := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

/-- Items without calls pop their entries. -/
theorem itemPops_some (l : List (String × Dest)) (ks : List (List Pop)) :
    itemPops rd σ (l.map some) ks = l.map (itemPop rd σ) := by
  have := itemPops_some_append (rd := rd) (σ := σ) l [] ks
  rwa [List.append_nil, show itemPops rd σ [] ks = [] from rfl, List.append_nil] at this

theorem armItems_fallPops : ∀ (ss : List Stmt) {l : List (String × Dest)}, armItems ss = some l →
    FallPops rd σ ss (l.map (itemPop rd σ))
  | [], _, h => by cases h; exact FallPops.nil
  | .atom a :: ss, l, h => by
    simp only [armItems, Option.map_eq_some_iff] at h
    obtain ⟨l', h', rfl⟩ := h
    rw [List.map_append, ← Atom.pops_item]
    exact (armItems_fallPops ss h').cons_atom
  | .ite .. :: _, _, h | .match_ .. :: _, _, h | .call .. :: _, _, h | .callIf .. :: _, _, h
  | .dispatch .. :: _, _, h | .ret .. :: _, _, h => by simp [armItems] at h

/-- **A `match` of arms popping alike pops its first arm's items**, whichever arm it takes. -/
theorem armsAlike_fallPops {x : V} {arms : List (List Stmt)} (h : armsAlike arms = true) {k : ℕ}
    (hk : k < arms.length) (hk64 : k < 2 ^ 64 - 1) (hx : σ x = ofK (addressOfIndex k)) :
    FallPops rd σ [.match_ x arms] (((armItems (arms.headD [])).getD []).map (itemPop rd σ)) := by
  rcases arms with _ | ⟨a, as⟩
  · exact absurd hk (Nat.not_lt_zero _)
  simp only [armsAlike, Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨l, hl⟩, hall⟩ := h
  have hkl : armItems (a :: as)[k] = some l := by
    cases k with
    | zero => exact hl
    | succ j => rw [List.getElem_cons_succ, hall _ (List.getElem_mem _), hl]
  simp only [List.headD_cons, hl, Option.getD_some]
  exact FallPops.match_ hk hk64 hx (armItems_fallPops _ hkl)

/-- **A block of atoms, `match`es of arms popping alike and calls pops its items**, each call's
entries spliced in, when each `match` takes an arm. -/
theorem topOkC_splicePops : ∀ (ss : List Stmt) (ks : List (List Pop)), topOkC ss = true →
    nCalls (topItems ss) = ks.length →
    (∀ p ∈ topMatchesC ss, ∃ k < p.2, k < 2 ^ 64 - 1 ∧ σ p.1 = ofK (addressOfIndex k)) →
    SplicePops rd σ ss ks (itemPops rd σ (topItems ss) ks)
  | [], ks, _, hn, _ => by
    obtain rfl : ks = [] := List.eq_nil_of_length_eq_zero hn.symm
    exact ⟨[], rfl, rfl, rfl⟩
  | .atom a :: ss, ks, h, hn, hm => by
    simp only [topItems, nCalls_some_append] at hn ⊢
    rw [itemPops_some_append, ← Atom.pops_item]
    exact (SplicePops.of_fallPops (FallPops.atom a)).append
      (topOkC_splicePops ss ks h hn fun p hp => hm p (by simpa [topMatchesC] using hp))
  | .match_ x arms :: ss, ks, h, hn, hm => by
    simp only [topOkC, Bool.and_eq_true] at h
    simp only [topItems, nCalls_some_append] at hn ⊢
    obtain ⟨k, hk, hk64, hx⟩ := hm (x, arms.length) (by simp [topMatchesC])
    rw [itemPops_some_append]
    exact (SplicePops.of_fallPops (armsAlike_fallPops h.1 hk hk64 hx)).append
      (topOkC_splicePops ss ks h.2 hn fun p hp => hm p (by simp [topMatchesC, hp]))
  | .call f args rets :: ss, ks, h, hn, hm => by
    obtain ⟨k, ks, rfl⟩ : ∃ k t, ks = k :: t := List.exists_cons_of_ne_nil (by
      rintro rfl; simp [topItems, nCalls] at hn)
    exact (SplicePops.call f args rets k).append
      (topOkC_splicePops ss ks h (by simpa [topItems, nCalls] using hn) fun p hp => hm p (by simpa [topMatchesC] using hp))
  | .ite .. :: _, _, h, _, _ | .callIf .. :: _, _, h, _, _ | .dispatch .. :: _, _, h, _, _
  | .ret .. :: _, _, h, _, _ => by simp [topOkC] at h

/-- A block with no calls that splices nothing falls through. -/
theorem fallPops_of_splicePops {ss : List Stmt} {ps : List Pop} (h : SplicePops rd σ ss [] ps) :
    FallPops rd σ ss ps := by
  obtain ⟨es, hw, hc, rfl⟩ := h
  have hc' : calls es = [] := List.eq_nil_of_length_eq_zero hc
  exact ⟨es, hw, hc', (splice_nil_of_calls es hc').symm⟩

/-- **A body ending in a `return`** after a block popping `ps` returns popping `ps`. -/
theorem retPops_of_getLast {ss : List Stmt} {vs : List V} {ps : List Pop}
    (h : ss.getLast? = some (.ret vs)) (hf : FallPops rd σ ss.dropLast ps) :
    ∃ es, walk σ ss = .ret es vs ∧ calls es = [] ∧ evPops rd σ es = ps := by
  have e := List.dropLast_append_getLast? _ h
  rw [← e]
  exact retPops_of_fallPops hf

/-- Every entry's term is the map's. -/
def termsOk {X : Type} [DecidableEq X] (m : Map X) (l : List (ℕ × Tm X)) : Bool :=
  l.all fun p => (m.e p.1).1.eqb p.2

theorem termsOk_sound {X : Type} [DecidableEq X] {m : Map X} {l : List (ℕ × Tm X)} (h : termsOk m l = true)
    (ρ : X → E) {k : ℕ} {t : Tm X} (hk : (k, t) ∈ l) : m.sig ρ (.n k) = t.eval ρ := by
  have := Tm.eqb_sound (List.all_eq_true.mp h _ hk)
  show (m.e k).1.eval ρ = _
  rw [this]

/-! ## Pops against pushes -/

section Match

variable {a b : List Pop}

/-- **The pushes as the guest pops them**: each entry of a `KECCAK` hinted value's stream (`fr`) with no words. -/
def freeMute (fr : List String) (qs : List Pop) : List Pop :=
  qs.map fun q => if fr.contains q.1 then (q.1, []) else q

theorem freeMute_append (fr : List String) (qs qs' : List Pop) :
    freeMute fr (qs ++ qs') = freeMute fr qs ++ freeMute fr qs' := List.map_append

/-- An 18-byte value's two cells. -/
theorem valueCells_length (v : HashSig.Digest) : (Prover.valueCells v).length = 2 := by
  simp [Prover.valueCells, Prover.cellsOfBytes, HashSig.littleEndianBytes]

/-- **The guest's pops match the pushes**, each hinted value's two cells. -/
theorem freeMute_match {fr : List String} : ∀ {qs : List Pop},
    (∀ q ∈ qs, fr.contains q.1 = true → q.2.length = 2) → PopsMatch (freeMute fr qs) qs
  | [], _ => trivial
  | q :: qs, h => by
    refine ⟨?_, freeMute_match fun q' hq' => h q' (List.mem_cons_of_mem _ hq')⟩
    show PopMatch (if fr.contains q.1 then (q.1, []) else q) q
    split
    · exact .inr ⟨rfl, rfl, h q (List.mem_cons_self ..) ‹_›⟩
    · exact .inl rfl

/-- The pushes of `fr`'s streams as the guest pops them: their streams, with no words. -/
theorem freeMute_filter (fr : List String) (qs : List Pop) :
    freeMute fr (qs.filter (fr.contains ·.1)) = ((qs.map Prod.fst).filter fr.contains).map fun s => (s, []) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : fr.contains q.1 = true
    · simp only [List.filter_cons, List.map_cons, h, ↓reduceIte, freeMute, List.map_cons] at ih ⊢
      exact congrArg _ ih
    · simp only [List.filter_cons, List.map_cons, h, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih

/-- Each stream of a list is in its part of `fr`'s streams or in the other. -/
theorem filter_split (fr : List String) (a : List Pop) (s : String) :
    a.filter (·.1 == s) =
      if fr.contains s then (a.filter (fr.contains ·.1)).filter (·.1 == s)
      else (a.filter (!fr.contains ·.1)).filter (·.1 == s) := by
  split <;> rw [List.filter_filter] <;> refine List.filter_congr fun p _ => ?_ <;>
    by_cases e : p.1 = s <;> simp_all

/-- **Two lists agree stream by stream** when the entries of `fr`'s streams do and the others do. -/
theorem sameStreams_of_split (fr : List String)
    (hk : SameStreams (a.filter (!fr.contains ·.1)) (b.filter (!fr.contains ·.1)))
    (hf : SameStreams (a.filter (fr.contains ·.1)) (b.filter (fr.contains ·.1))) : SameStreams a b := by
  intro s
  rw [filter_split fr a s, filter_split fr b s]
  split
  · exact hf s
  · exact hk s

end Match

/-! ## A one-time key's stream -/

section Stream
open LeanVM.Protocol.KeccakHash

theorem length_flatMap_le18 (l : List (BitVec (8 * 18))) :
    (l.flatMap (HashSig.littleEndianBytes 18)).length = 18 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h18 : (HashSig.littleEndianBytes 18 a).length = 18 := by simp [HashSig.littleEndianBytes]
    rw [List.flatMap_cons, List.length_append, ih, h18, List.length_cons]
    omega

theorem stream_pad_getD {input : List UInt8} (hl : input.length = 1336) {j : ℕ} (h1 : 1336 ≤ j)
    (h2 : j < 1368) :
    (((input ++ List.replicate ((input.length / rate + 1) * rate + 8 - input.length) 0).modify input.length
        (· ^^^ padFirst)).modify ((input.length / rate + 1) * rate - 1) (· ^^^ padLast)).getD j 0 =
      if j = 1336 then 1 else if j = 1359 then 128 else 0 := by
  rw [hl, List.getD_eq_getElem?_getD]
  simp only [rate, List.getElem?_modify, List.getElem?_append, List.getElem?_replicate, hl]
  rw [ite_eq_right (by omega)]
  by_cases a : j = 1336
  · subst a; simp [padFirst]
  · by_cases b : j = 1359
    · subst b; simp [padLast]
    · simp [a, b, Ne.symm a, Ne.symm b]
      split <;> rfl

theorem lane_of_getD (bs : List UInt8) (i : ℕ) (f : ℕ → UInt8) (h : ∀ k < 8, bs.getD (8 * i + k) 0 = f k) :
    littleEndianLane bs i = littleEndianLane ((List.range 8).map f) 0 := by
  unfold littleEndianLane
  refine List.foldl_ext _ _ _ fun acc k hk => ?_
  have hk := List.mem_range.mp hk
  rw [h k hk, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getElem_range]

/-- **A one-time key's stream**: 83 cells, the last two its padding's. -/
theorem wotsStream_pad {ends : List HashSig.Digest} (he : ends.length = 72) :
    (Prover.wotsStream ends).length = 83 ∧ (Prover.wotsStream ends).getD 81 0 = word 1 0 ∧
      (Prover.wotsStream ends).getD 82 0 = word (2 ^ 63) 0 := by
  have hv : (ends.flatMap (HashSig.littleEndianBytes 18)).length = 1296 :=
    (length_flatMap_le18 ends).trans (congrArg (18 * ·) he)
  have hl : (List.replicate 40 (0 : UInt8) ++ ends.flatMap (HashSig.littleEndianBytes 18)).length = 1336 := by
    simp [hv]
  unfold Prover.wotsStream Prover.packedStream
  simp only [List.length_map, List.length_range, hv]
  have hpad := fun (i : ℕ) (hi1 : 167 ≤ i) (hi2 : i ≤ 170) =>
    lane_of_getD _ i _ fun k hk => stream_pad_getD (j := 8 * i + k) hl (by omega) (by omega)
  refine ⟨rfl, ?_, ?_⟩ <;>
    rw [List.getD_eq_getElem _ _ (by simp [hv, Prover.streamCells, rate]), List.getElem_map, List.getElem_range]
  · rw [hpad 167 (by norm_num) (by norm_num), hpad 168 (by norm_num) (by norm_num)]
    decide
  · rw [hpad 169 (by norm_num) (by norm_num), hpad 170 (by norm_num) (by norm_num)]
    decide

/-- **The stream's cells** as the hint and the padding give them. -/
theorem stream_cells {ends : List HashSig.Digest} (he : ends.length = 72) (ρ : XName → E)
    (hst : ∀ k < 81, ρ (.st k) = (Prover.wotsStream ends).getD k 0) :
    (List.range 83).map (fun k => (stCell k).eval ρ) = Prover.wotsStream ends := by
  obtain ⟨hl, h81, h82⟩ := wotsStream_pad he
  refine List.ext_getElem (by simp [hl]) fun k h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
  simp only [List.length_map, List.length_range] at h1
  unfold stCell
  split_ifs with a b
  · subst a; exact h81.symm
  · subst b; exact h82.symm
  · exact hst k (by omega)

end Stream

/-! ## The digit groups -/

/-- Four digits, most significant first, folded back into their byte. -/
theorem fold4_digits {v : ℕ} (hv : v < 256) :
    [byteDigit v 0, byteDigit v 1, byteDigit v 2, byteDigit v 3].foldl (fun b d => 4 * b + d) 0 = v := by
  simp only [List.foldl, byteDigit]
  norm_num
  omega

/-- **A digest's digit groups**, as the guest hints them, are its bytes in the exponent. -/
theorem digits_groups {n : ℕ} (hn : n = 72) (D : HashSig.Digest) :
    (List.range 18).map (fun g => gen ^ (D.toNat / 2 ^ (8 * g) % 256)) =
      (Prover.digitHints Prover.digitGroup ((List.finRange n).map fun i ↦
        (HashSig.digestDigits D i : HashSig.WinternitzDigit).val)).flatten := by
  subst hn
  set ds := (List.finRange 72).map fun i ↦ (HashSig.digestDigits D i : HashSig.WinternitzDigit).val with hds
  have hlen : ds.length = 72 := by simp [hds]
  have hget : ∀ k (hk : k < 72), ds[k]'(by omega) = byteDigit (D.toNat / 2 ^ (8 * (k / 4)) % 256) (k % 4) := by
    intro k hk
    simp only [hds, List.getElem_map, List.getElem_finRange]
    exact digestDigits_val _ hk
  unfold Prover.digitHints Prover.digitGroup
  have hfl : ∀ (l : List ℕ) (f : ℕ → E), (l.map fun i => [f i]).flatten = l.map f := by
    intro l f; induction l <;> simp_all
  rw [hlen, show (72 + 4 - 1) / 4 = 18 from rfl, hfl]
  refine List.map_congr_left fun g hg => ?_
  have hg := List.mem_range.mp hg
  have e : (ds.drop (4 * g)).take 4 = [ds[4 * g]'(by omega), ds[4 * g + 1]'(by omega), ds[4 * g + 2]'(by omega),
      ds[4 * g + 3]'(by omega)] := by
    refine List.ext_getElem (by simp [hlen]; omega) fun j h1 h2 => ?_
    simp only [List.length_cons, List.length_nil] at h2
    rw [List.getElem_take, List.getElem_drop]
    interval_cases j <;> simp
  rw [e, hget _ (by omega), hget _ (by omega), hget _ (by omega), hget _ (by omega)]
  simp only [show 4 * g / 4 = g by omega, show (4 * g + 1) / 4 = g by omega, show (4 * g + 2) / 4 = g by omega,
    show (4 * g + 3) / 4 = g by omega, show 4 * g % 4 = 0 by omega, show (4 * g + 1) % 4 = 1 by omega,
    show (4 * g + 2) % 4 = 2 by omega, show (4 * g + 3) % 4 = 3 by omega]
  rw [fold4_digits (Nat.mod_lt _ (by norm_num))]
  rfl

end
end LeanVM.Guest.B1.Sig
