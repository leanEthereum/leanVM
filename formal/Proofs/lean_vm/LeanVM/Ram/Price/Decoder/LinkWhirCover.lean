module

public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main

/-!
# The decoder's readers within their bounds: the coverage table

The coverage table's regions (`regionsR`, `Guest/DecodeR/Main.lean`) compiled, under `ReadOK`:
the marks read once (`marksR`), each region's pairs `(mark, slot)` sorted in a map of sorted
levels (`coverKeys`, `SortedMap`). An insertion merges levels like a binary counter
(`carry`): a merge costs its entries, paid by a potential (`pot`): each entry of a level of
weight `2^e` holds `900·(B − e)`, each level `1000`, so `n` insertions cost `O(n·B)`
(`foldl_insert_le`), `B` the bits of the insertions' count. The levels then merged into one list
(`flattenLevels`), at most `B + 1` of them. **`regionsR_le`**: `O((nx + ns + np)·(cW + cL + B))`.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Extraction.Fast
open LeanVM.CostMachine (Op limbs)

@[expose] public section

attribute [local instance] lexOrd

/-- An entry whose key's numbers are below `2^64`. -/
def EntryOK (x : (ℕ × ℕ) × ℕ) : Prop := x.1.1 < 2 ^ 64 ∧ x.1.2 < 2 ^ 64

/-! ## Merging two sorted lists -/

/-- **Two sorted lists merged**: `800` an entry. -/
theorem mergeNewer_le : ∀ (n : ℕ) (a b : List ((ℕ × ℕ) × ℕ)), a.length + b.length ≤ n →
    (∀ x ∈ a, EntryOK x) → (∀ x ∈ b, EntryOK x) →
      Auto.LeanVM.Extraction.Fast.mergeNewer.c0.price a b ≤ (a.length + b.length) * 800 + 200
  | _, [], b, _, _, _ => by
    rw [Auto.LeanVM.Extraction.Fast.mergeNewer.c0.price_eq]
    simp only
    link_norm
    link_omega
  | _, x :: a, [], _, _, _ => by
    rw [Auto.LeanVM.Extraction.Fast.mergeNewer.c0.price_eq]
    simp only
    link_norm
    link_omega
  | 0, x :: a, y :: b, hn, _, _ => by simp at hn
  | n + 1, x :: a, y :: b, hn, ha, hb => by
    obtain ⟨x1, x2⟩ := ha x List.mem_cons_self
    obtain ⟨y1, y2⟩ := hb y List.mem_cons_self
    have ha' : ∀ z ∈ a, EntryOK z := fun z hz ↦ ha z (List.mem_cons_of_mem _ hz)
    have hb' : ∀ z ∈ b, EntryOK z := fun z hz ↦ hb z (List.mem_cons_of_mem _ hz)
    have i1 := mergeNewer_le n a (y :: b) (by simp at hn ⊢; omega) ha' hb
    have i2 := mergeNewer_le n a b (by simp at hn ⊢; omega) ha' hb'
    have i3 := mergeNewer_le n (x :: a) b (by simp at hn ⊢; omega) ha hb'
    rw [Auto.LeanVM.Extraction.Fast.mergeNewer.c0.price_eq]
    simp only [List.length_cons] at i1 i3 ⊢
    simp only [show a.length + (b.length + 1) < a.length + 1 + (b.length + 1) by omega,
      show a.length + b.length < a.length + 1 + (b.length + 1) by omega,
      show a.length + 1 + b.length < a.length + 1 + (b.length + 1) by omega, ↓reduceIte]
    have o1 := op_lt_le_word (a := x.1.1) (b := y.1.1) y1
    have o2 := op_lt_le_word (a := x.1.2) (b := y.1.2) y2
    have o3 := Ext.op_le_word (o := .equal) x1 y1
    have o4 := Ext.op_le_word (o := .equal) x2 y2
    generalize compareOn (fun x ↦ x.1) x.1 y.1 = c1
    generalize compare x.1 y.1 = c2
    cases c1 <;> cases c2 <;> simp only [] <;> split_ifs <;> link_norm <;> link_omega

theorem length_mergeNewer_le :
    ∀ (a b : List ((ℕ × ℕ) × ℕ)), (mergeNewer a b).length ≤ a.length + b.length
  | [], b => by simp [mergeNewer]
  | x :: a, [] => by simp [mergeNewer]
  | x :: a, y :: b => by
    have i1 := length_mergeNewer_le a (y :: b)
    have i2 := length_mergeNewer_le a b
    have i3 := length_mergeNewer_le (x :: a) b
    simp only [List.length_cons] at *
    unfold mergeNewer
    split <;> simp only [List.length_cons] <;> omega

/-! ## Levels -/

/-- A level of the map, as the bounds need it: its entries' keys below `2^64`, at most its
weight of them. -/
def LevelOK (B : ℕ) (l : Level (ℕ × ℕ) ℕ) : Prop :=
  (∃ e ≤ B, l.weight = 2 ^ e) ∧ l.entries.size ≤ l.weight ∧ ∀ x ∈ l.entries.toList, EntryOK x

/-- **A merge's bound**: `900` an entry. -/
theorem merge_le (l l' : Level (ℕ × ℕ) ℕ) (hl : ∀ x ∈ l.entries.toList, EntryOK x)
    (hl' : ∀ x ∈ l'.entries.toList, EntryOK x) (hw : l.weight + l'.weight < 2 ^ 64) :
    Auto.LeanVM.Extraction.Fast.Level.merge.c0.price l l' ≤
      900 * (l.entries.size + l'.entries.size) + 700 := by
  have h1 := mergeNewer_le _ l.entries.toList l'.entries.toList le_rfl hl hl'
  have h2 := length_mergeNewer_le l.entries.toList l'.entries.toList
  have h3 := Ext.op_le_word (o := .add) (a := l.weight) (b := l'.weight) (by omega) (by omega)
  rw [Auto.LeanVM.Extraction.Fast.Level.merge.c0.price_eq]
  simp only [Array.length_toList] at h1 h2
  link_norm
  link_omega

/-- **The levels' potential** for `2^B` insertions: `900·(B − e)` an entry of a level of weight
`2^e`, `1000` a level. -/
def pot (B : ℕ) (ls : List (Level (ℕ × ℕ) ℕ)) : ℕ :=
  (ls.map fun l ↦ 900 * l.entries.size * (B - l.weight.log2) + 1000).sum

/-- The levels' weights, the insertions they hold. -/
def wsum (ls : List (Level (ℕ × ℕ) ℕ)) : ℕ := (ls.map (·.weight)).sum

theorem merge_ok {B : ℕ} {l l' : Level (ℕ × ℕ) ℕ} (hl : LevelOK B l) (hl' : LevelOK B l')
    (he : l.weight = l'.weight) (hB : l.weight + l'.weight ≤ 2 ^ B) : LevelOK B (l.merge l') := by
  obtain ⟨⟨e, -, hwe⟩, hs, hx⟩ := hl
  obtain ⟨-, hs', hx'⟩ := hl'
  refine ⟨⟨e + 1, ?_, ?_⟩, ?_, fun x hx'' ↦ ?_⟩
  · by_contra h
    have : 2 ^ B < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [pow_succ] at this; omega
  · simp only [Level.merge, pow_succ]; omega
  · simp only [Level.merge, List.size_toArray]
    have := length_mergeNewer_le l.entries.toList l'.entries.toList
    simp only [Array.length_toList] at this
    omega
  · simp only [Level.merge, List.toList_toArray] at hx''
    rcases mem_mergeNewer hx'' with h | h
    · exact hx x h
    · exact hx' x h

theorem pow_ge_succ {e f : ℕ} (h : 2 ^ e < 2 ^ f) : 2 ^ (e + 1) ≤ 2 ^ f :=
  Nat.pow_le_pow_right (by omega) ((Nat.pow_lt_pow_iff_right (by omega)).1 h)

theorem merge_size_le (l l' : Level (ℕ × ℕ) ℕ) :
    (l.merge l').entries.size ≤ l.entries.size + l'.entries.size := by
  simp only [Level.merge, List.size_toArray]
  have := length_mergeNewer_le l.entries.toList l'.entries.toList
  simpa using this

/-- **A level carried into the levels**: the merges paid by the potential. -/
theorem carry_le (B : ℕ) (hB64 : B ≤ 62) : ∀ (ls : List (Level (ℕ × ℕ) ℕ)) (a : Level (ℕ × ℕ) ℕ),
    LevelOK B a → (∀ l ∈ ls, LevelOK B l) → ls.Pairwise (·.weight < ·.weight) →
    (∀ l ∈ ls, a.weight ≤ l.weight) → a.weight + wsum ls ≤ 2 ^ B →
      Auto.LeanVM.Extraction.Fast.carry.c0.price a ls + pot B (carry a ls) ≤
        pot B ls + 900 * a.entries.size * (B - a.weight.log2) + 1800
  | [], a, _, _, _, _, _ => by
    rw [Auto.LeanVM.Extraction.Fast.carry.c0.price_eq]
    simp only [carry, pot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    link_norm
    omega
  | l' :: ls, a, ha, hls, hp, hle, hB => by
    have ha' := ha
    obtain ⟨⟨e, heB, hae⟩, has, hax⟩ := ha
    obtain ⟨⟨f, hfB, hlf⟩, hls', hlx⟩ := hls l' List.mem_cons_self
    have hpl := List.pairwise_cons.1 hp
    simp only [wsum, List.map_cons, List.sum_cons] at hB
    have h2B : 2 ^ B ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) hB64
    have hloga : a.weight.log2 = e := by rw [hae, Nat.log2_two_pow]
    have hlogl : l'.weight.log2 = f := by rw [hlf, Nat.log2_two_pow]
    have heo := Ext.op_le_word (o := .equal) (a := a.weight) (b := l'.weight) (by omega) (by omega)
    rw [Auto.LeanVM.Extraction.Fast.carry.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    by_cases heq : a.weight = l'.weight
    · have hef : e = f := by
        rw [hae, hlf] at heq; exact Nat.pow_right_injective (le_refl 2) heq
      subst hef
      have hm := merge_ok ha' (hls l' List.mem_cons_self) heq (by omega)
      have hmw : (a.merge l').weight = 2 ^ (e + 1) := by
        simp only [Level.merge, ← heq, hae, pow_succ]; omega
      have heB1 : e + 1 ≤ B := by
        by_contra h
        have : 2 ^ B < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [pow_succ] at this; omega
      have ih := carry_le B hB64 ls (a.merge l') hm (fun l hl ↦ hls l (List.mem_cons_of_mem _ hl))
        hpl.2 (fun l hl ↦ by
          obtain ⟨⟨g, -, hlg⟩, -⟩ := hls l (List.mem_cons_of_mem _ hl)
          have := hpl.1 l hl
          rw [hmw, hlg]; rw [hlf, hlg] at this; exact pow_ge_succ this)
        (by
          have : wsum ls = (ls.map (·.weight)).sum := rfl
          rw [hmw, this, pow_succ]; omega)
      have hmg := merge_le a l' hax hlx (by omega)
      have hsz := merge_size_le a l'
      have hlogm : (a.merge l').weight.log2 = e + 1 := by rw [hmw, Nat.log2_two_pow]
      rw [show carry a (l' :: ls) = carry (a.merge l') ls by simp [carry, heq]]
      have hite : ∀ x y : ℕ, (if a.weight = l'.weight then x else y) = x := fun x y ↦ by simp [heq]
      simp only [hite, pot, List.map_cons, List.sum_cons] at ih ⊢
      rw [hlogm] at ih
      rw [hloga, hlogl]
      obtain ⟨k, rfl⟩ : ∃ k, B = e + 1 + k := ⟨B - (e + 1), by omega⟩
      rw [show e + 1 + k - (e + 1) = k by omega] at ih
      rw [show e + 1 + k - e = k + 1 by omega]
      generalize a.entries.size = sa at *
      generalize l'.entries.size = sl at *
      generalize (a.merge l').entries.size = sm at *
      have m1 : sm * k ≤ (sa + sl) * k := Nat.mul_le_mul_right k hsz
      have e1 : 900 * sa * (k + 1) = 900 * (sa * k) + 900 * sa := by ring
      have e2 : 900 * sl * (k + 1) = 900 * (sl * k) + 900 * sl := by ring
      have e3 : 900 * sm * k = 900 * (sm * k) := by ring
      have e4 : (sa + sl) * k = sa * k + sl * k := by ring
      link_norm
      link_omega
    · rw [show carry a (l' :: ls) = a :: l' :: ls by simp [carry, heq]]
      have hite : ∀ x y : ℕ, (if a.weight = l'.weight then x else y) = y := fun x y ↦ by simp [heq]
      simp only [hite, pot, List.map_cons, List.sum_cons]
      link_norm
      link_omega

/-- **The carried levels' shape**: levels as the bounds need them, weights increasing, the
insertions' count kept. -/
theorem carry_ok (B : ℕ) : ∀ (ls : List (Level (ℕ × ℕ) ℕ)) (a : Level (ℕ × ℕ) ℕ),
    LevelOK B a → (∀ l ∈ ls, LevelOK B l) → ls.Pairwise (·.weight < ·.weight) →
    (∀ l ∈ ls, a.weight ≤ l.weight) → a.weight + wsum ls ≤ 2 ^ B →
      (∀ l ∈ carry a ls, LevelOK B l) ∧ (carry a ls).Pairwise (·.weight < ·.weight) ∧
        wsum (carry a ls) = a.weight + wsum ls
  | [], a, ha, _, _, _, _ => by
    refine ⟨fun l hl ↦ ?_, by simp [carry], by simp [carry, wsum]⟩
    simp only [carry, List.mem_singleton] at hl
    exact hl ▸ ha
  | l' :: ls, a, ha, hls, hp, hle, hB => by
    have hpl := List.pairwise_cons.1 hp
    simp only [wsum, List.map_cons, List.sum_cons] at hB
    by_cases heq : a.weight = l'.weight
    · obtain ⟨⟨e, -, hae⟩, -⟩ := id ha
      have hm := merge_ok ha (hls l' List.mem_cons_self) heq (by omega)
      have hmw : (a.merge l').weight = 2 ^ (e + 1) := by
        simp only [Level.merge, ← heq, hae, pow_succ]; omega
      obtain ⟨h1, h2, h3⟩ := carry_ok B ls (a.merge l') hm
        (fun l hl ↦ hls l (List.mem_cons_of_mem _ hl)) hpl.2 (fun l hl ↦ by
          obtain ⟨⟨g, -, hlg⟩, -⟩ := hls l (List.mem_cons_of_mem _ hl)
          have := hpl.1 l hl
          rw [hmw, hlg]; rw [← heq, hae, hlg] at this; exact pow_ge_succ this)
        (by simp only [Level.merge, wsum]; omega)
      rw [show carry a (l' :: ls) = carry (a.merge l') ls by simp [carry, heq]]
      refine ⟨h1, h2, ?_⟩
      rw [h3]
      simp only [Level.merge, wsum, List.map_cons, List.sum_cons]
      omega
    · rw [show carry a (l' :: ls) = a :: l' :: ls by simp [carry, heq]]
      refine ⟨fun l hl ↦ ?_, List.pairwise_cons.2 ⟨fun l hl ↦ ?_, hp⟩, by simp [wsum]⟩
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact ha
        · exact hls l hl
      · have := hle l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · omega
        · have := hpl.1 l hl; have := hle l' List.mem_cons_self; omega

/-- **A map whose levels fit `2^B` insertions**, `n` of them made. -/
structure MapOK (B : ℕ) (m : SortedMap (ℕ × ℕ) ℕ) (n : ℕ) : Prop where
  levels : ∀ l ∈ m.levels, LevelOK B l
  sorted : m.levels.Pairwise (·.weight < ·.weight)
  count : wsum m.levels = n

theorem single_ok (B : ℕ) {k : ℕ × ℕ} (hk : k.1 < 2 ^ 64 ∧ k.2 < 2 ^ 64) (v : ℕ) (h) :
    LevelOK B ⟨1, #[(k, v)], h⟩ :=
  ⟨⟨0, Nat.zero_le _, rfl⟩, by simp, fun x hx ↦ by
    simp only [List.mem_singleton] at hx; subst hx; exact hk⟩

theorem levelOK_weight_pos {B : ℕ} {l : Level (ℕ × ℕ) ℕ} (h : LevelOK B l) : 1 ≤ l.weight := by
  obtain ⟨⟨e, -, he⟩, -⟩ := h
  rw [he]; exact Nat.one_le_two_pow

/-- **A pair inserted**: within the potential's drop and `900·B + 3000`. -/
theorem coverInsert_le (B : ℕ) (hB64 : B ≤ 62) {m : SortedMap (ℕ × ℕ) ℕ} {n : ℕ}
    (hm : MapOK B m n) (hn : n + 1 ≤ 2 ^ B) {p : ℕ × ℕ} (hp : p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64) :
    Auto.LeanVM.Guest.Fast.coverKeys.c0.lam1.price m p + pot B (Guest.Fast.coverInsert m p).levels ≤
        pot B m.levels + 900 * B + 3000 ∧ MapOK B (Guest.Fast.coverInsert m p) (n + 1) := by
  have hsp : Ascending #[(p, 0)].toList :=
    ((SortedMap.empty.insert p 0).levels.head (by simp [SortedMap.insert, carry,
      SortedMap.empty])).sorted
  have ha := single_ok B hp 0 (hsp)
  have hpre : ∀ l ∈ m.levels, (1 : ℕ) ≤ l.weight := fun l hl ↦ levelOK_weight_pos (hm.levels l hl)
  have hs : 1 + wsum m.levels ≤ 2 ^ B := by rw [hm.count]; omega
  have hc := carry_le B hB64 m.levels ⟨1, #[(p, 0)], hsp⟩ ha hm.levels
    hm.sorted hpre hs
  obtain ⟨h1, h2, h3⟩ := carry_ok B m.levels ⟨1, #[(p, 0)], hsp⟩ ha
    hm.levels hm.sorted hpre hs
  refine ⟨?_, ⟨h1, h2, ?_⟩⟩
  swap
  · show wsum (carry _ m.levels) = n + 1
    rw [h3, hm.count]
    show 1 + n = n + 1
    omega
  rw [Auto.LeanVM.Guest.Fast.coverKeys.c0.lam1.price_eq,
    Auto.LeanVM.Guest.Fast.coverInsert.c0.price_eq,
    Auto.LeanVM.Extraction.Fast.SortedMap.insert.c0.price_eq]
  show _ + pot B (carry _ m.levels) ≤ _
  have hl1 : Nat.log2 1 = 0 := Nat.log2_two_pow (n := 0)
  have hsz : (⟨1, #[(p, 0)], hsp⟩ : Level (ℕ × ℕ) ℕ).entries.size = 1 :=
    rfl
  have hw1 : (⟨1, #[(p, 0)], hsp⟩ : Level (ℕ × ℕ) ℕ).weight = 1 := rfl
  rw [hsz, hw1, hl1, Nat.sub_zero] at hc
  link_norm
  link_omega

/-! ## The map built, then flattened -/

/-- **`n` pairs inserted**: the potential telescopes, `900·B + 3300` a pair. -/
theorem foldl_insert_le (B : ℕ) (hB64 : B ≤ 62) : ∀ (ps : List (ℕ × ℕ))
    (m : SortedMap (ℕ × ℕ) ℕ) (n : ℕ), MapOK B m n → n + ps.length ≤ 2 ^ B →
    (∀ p ∈ ps, p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64) →
      LeanVM.Ram.Library.listFoldl.price Guest.Fast.coverInsert
          (fun m p ↦ Auto.LeanVM.Guest.Fast.coverKeys.c0.lam1.price m p + capture 0) m ps +
          pot B (ps.foldl Guest.Fast.coverInsert m).levels ≤
        pot B m.levels + ps.length * (900 * B + 3300) + 60 ∧
      MapOK B (ps.foldl Guest.Fast.coverInsert m) (n + ps.length)
  | [], m, n, hm, _, _ => by
    refine ⟨?_, by simpa using hm⟩
    rw [LeanVM.Ram.Library.listFoldl.price_nil]
    simp only [List.foldl_nil, List.length_nil]
    link_norm
    omega
  | p :: ps, m, n, hm, hn, hp => by
    simp only [List.length_cons] at hn
    obtain ⟨h1, hm'⟩ := coverInsert_le B hB64 hm (by omega) (hp p List.mem_cons_self)
    obtain ⟨ih, hok⟩ := foldl_insert_le B hB64 ps (Guest.Fast.coverInsert m p) (n + 1) hm'
      (by omega) fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
    refine ⟨?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hok⟩
    rw [LeanVM.Ram.Library.listFoldl.price_cons]
    simp only [List.foldl_cons, List.length_cons]
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **The levels merged into one list**: each merge within `900` an entry of the result. -/
theorem flatten_le : ∀ (ls : List (Level (ℕ × ℕ) ℕ)) (acc : List ((ℕ × ℕ) × ℕ)) (T : ℕ),
    (∀ x ∈ acc, EntryOK x) → (∀ l ∈ ls, ∀ x ∈ l.entries.toList, EntryOK x) →
    acc.length + (ls.map (·.entries.size)).sum ≤ T →
      LeanVM.Ram.Library.listFoldl.price Guest.Fast.mergeLevel
          (fun acc l ↦ Auto.LeanVM.Guest.Fast.flattenLevels.c0.lam0.price acc l + capture 0) acc
          ls ≤ ls.length * (900 * T + 1000) + 60 ∧
        (ls.foldl Guest.Fast.mergeLevel acc).length ≤ T ∧
        ∀ x ∈ ls.foldl Guest.Fast.mergeLevel acc, EntryOK x
  | [], acc, T, ha, _, hT => by
    refine ⟨?_, by simpa using hT, by simpa using ha⟩
    rw [LeanVM.Ram.Library.listFoldl.price_nil]
    link_norm
    omega
  | l :: ls, acc, T, ha, hl, hT => by
    simp only [List.map_cons, List.sum_cons] at hT
    have hm := mergeNewer_le _ acc l.entries.toList le_rfl ha (hl l List.mem_cons_self)
    have hlen := length_mergeNewer_le acc l.entries.toList
    simp only [Array.length_toList] at hm hlen
    obtain ⟨ih, ih2, ih3⟩ := flatten_le ls (Guest.Fast.mergeLevel acc l) T
      (fun x hx ↦ by
        rcases mem_mergeNewer hx with h | h
        · exact ha x h
        · exact hl l List.mem_cons_self x h)
      (fun l' hl' ↦ hl l' (List.mem_cons_of_mem _ hl'))
      (by simp only [Guest.Fast.mergeLevel]; omega)
    refine ⟨?_, by simpa using ih2, by simpa using ih3⟩
    rw [LeanVM.Ram.Library.listFoldl.price_cons,
      Auto.LeanVM.Guest.Fast.flattenLevels.c0.lam0.price_eq,
      Auto.LeanVM.Guest.Fast.mergeLevel.c0.price_eq]
    simp only [List.length_cons]
    rw [Nat.succ_mul]
    have : acc.length + l.entries.size ≤ T := by omega
    have : l.entries.size ≤ T := by omega
    link_norm
    link_omega

theorem length_le_of_ascending (B : ℕ) : ∀ (l : List ℕ) (lo : ℕ), l.Pairwise (· < ·) →
    (∀ y ∈ l, lo ≤ y ∧ y ≤ B) → l.length ≤ B + 1 - lo
  | [], _, _, _ => by simp
  | x :: l, lo, hp, hy => by
    have hx := hy x List.mem_cons_self
    have := length_le_of_ascending B l (x + 1) (List.pairwise_cons.1 hp).2 fun y hy' ↦
      ⟨(List.pairwise_cons.1 hp).1 y hy', (hy y (List.mem_cons_of_mem _ hy')).2⟩
    simp only [List.length_cons]
    omega

/-- **At most `B + 1` levels**: their weights distinct powers of two up to `2^B`. -/
theorem levels_length_le {B : ℕ} {m : SortedMap (ℕ × ℕ) ℕ} {n : ℕ} (hm : MapOK B m n) :
    m.levels.length ≤ B + 1 := by
  have hlog : ∀ l ∈ m.levels, l.weight = 2 ^ l.weight.log2 ∧ l.weight.log2 ≤ B := fun l hl ↦ by
    obtain ⟨⟨e, he, hw⟩, -⟩ := hm.levels l hl
    rw [hw, Nat.log2_two_pow]; exact ⟨rfl, he⟩
  have := length_le_of_ascending B (m.levels.map (·.weight.log2)) 0
    (List.pairwise_map.2 (hm.sorted.imp_of_mem fun {a b} ha hb h ↦ by
      have h1 := hlog a ha; have h2 := hlog b hb
      rw [h1.1, h2.1] at h
      exact (Nat.pow_lt_pow_iff_right (by omega)).1 h))
    (fun y hy ↦ by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      exact ⟨Nat.zero_le _, (hlog l hl).2⟩)
  simpa using this

theorem sizes_le {B : ℕ} {m : SortedMap (ℕ × ℕ) ℕ} {n : ℕ} (hm : MapOK B m n) :
    (m.levels.map (·.entries.size)).sum ≤ n := by
  rw [← hm.count, wsum]
  exact List.sum_le_sum fun l hl ↦ (hm.levels l hl).2.1

theorem mapOK_empty (B : ℕ) : MapOK B SortedMap.empty 0 :=
  ⟨fun _ h ↦ by simp [SortedMap.empty] at h, List.Pairwise.nil, rfl⟩

/-- **The pairs' keys sorted, `n ≤ 2^B` pairs**: the map built, flattened, its keys. -/
theorem coverKeys_le (B : ℕ) (hB64 : B ≤ 62) (ps : List (ℕ × ℕ)) (hn : ps.length ≤ 2 ^ B)
    (hp : ∀ p ∈ ps, p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64) :
    Auto.LeanVM.Guest.Fast.coverKeys.c0.price ps ≤
        ps.length * (1800 * B + 4700) + 1000 * B + 2000 ∧
      (Guest.Fast.coverKeys ps).length ≤ ps.length := by
  obtain ⟨h1, hm⟩ := foldl_insert_le B hB64 ps SortedMap.empty 0 (mapOK_empty B) (by omega) hp
  simp only [Nat.zero_add] at hm
  have hsz := sizes_le hm
  have hlv := levels_length_le hm
  obtain ⟨h2, h3, h4⟩ := flatten_le (ps.foldl Guest.Fast.coverInsert SortedMap.empty).levels []
    ps.length (by simp) (fun l hl ↦ (hm.levels l hl).2.2) (by simpa using hsz)
  have h5 := map_le Prod.fst
    (fun x ↦ Auto.LeanVM.Guest.Fast.coverKeys.c0.lam0.price x + capture 0) (c := 50)
    (Guest.Fast.flattenLevels (ps.foldl Guest.Fast.coverInsert SortedMap.empty).levels)
    fun x _ ↦ by rw [Auto.LeanVM.Guest.Fast.coverKeys.c0.lam0.price_eq]; link_norm; link_omega
  have hfl : Guest.Fast.flattenLevels (ps.foldl Guest.Fast.coverInsert SortedMap.empty).levels =
      (ps.foldl Guest.Fast.coverInsert SortedMap.empty).levels.foldl Guest.Fast.mergeLevel [] := rfl
  refine ⟨?_, by simpa [Guest.Fast.coverKeys, hfl] using h3⟩
  rw [Auto.LeanVM.Guest.Fast.coverKeys.c0.price_eq,
    Auto.LeanVM.Guest.Fast.flattenLevels.c0.price_eq]
  have hlen :
      (Guest.Fast.flattenLevels (ps.foldl Guest.Fast.coverInsert SortedMap.empty).levels).length ≤
        ps.length := by rw [hfl]; exact h3
  have hp0 : pot B (SortedMap.empty : SortedMap (ℕ × ℕ) ℕ).levels = 0 := rfl
  rw [hp0] at h1
  generalize (ps.foldl Guest.Fast.coverInsert SortedMap.empty).levels.length = nl at *
  generalize ps.length = n at *
  have m1 : nl * (900 * n + 1000) ≤ (B + 1) * (900 * n + 1000) := Nat.mul_le_mul_right _ hlv
  have e1 : (B + 1) * (900 * n + 1000) = 900 * (B * n) + 900 * n + 1000 * B + 1000 := by ring
  have e2 : n * (1800 * B + 4700) = 1800 * (B * n) + 4700 * n := by ring
  have e3 : n * (900 * B + 3300) = 900 * (B * n) + 3300 * n := by ring
  simp only [loop] at h5
  link_norm
  link_omega

/-- **The coverage table of `n ≤ 2^B` pairs**: the keys sorted, their marks and slots. -/
theorem coverTable_le (B : ℕ) (hB64 : B ≤ 62) (ps : List (ℕ × ℕ)) (hn : ps.length ≤ 2 ^ B)
    (hp : ∀ p ∈ ps, p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64) :
    Auto.LeanVM.Guest.Fast.coverTable.c0.price ps ≤
      ps.length * (1800 * B + 5800) + 1000 * B + 3000 := by
  obtain ⟨h1, hl⟩ := coverKeys_le B hB64 ps hn hp
  have h2 := map_le Prod.fst
    (fun x ↦ Auto.LeanVM.Guest.Fast.coverTable.c0.lam0.price x + capture 0) (c := 50)
    (Guest.Fast.coverKeys ps)
    fun x _ ↦ by rw [Auto.LeanVM.Guest.Fast.coverTable.c0.lam0.price_eq]; link_norm; link_omega
  have h3 := map_le Prod.snd
    (fun x ↦ Auto.LeanVM.Guest.Fast.coverTable.c0.lam1.price x + capture 0) (c := 50)
    (Guest.Fast.coverKeys ps)
    fun x _ ↦ by rw [Auto.LeanVM.Guest.Fast.coverTable.c0.lam1.price_eq]; link_norm; link_omega
  rw [Auto.LeanVM.Guest.Fast.coverTable.c0.price_eq]
  simp only [List.length_map]
  generalize (Guest.Fast.coverKeys ps).length = k at *
  have e1 : ps.length * (1800 * B + 5800) = ps.length * (1800 * B + 4700) + 1100 * ps.length := by
    ring
  link_norm
  link_omega

/-- **A region `[lo, lo + len)` of the marks, `len ≤ 2^B`**: its pairs, their table. -/
theorem regionR_le (B : ℕ) (hB64 : B ≤ 62) {ms : Array ℕ} (hms : ∀ i, ms.getD i 0 < 2 ^ 64)
    {lo len : ℕ} (hlo : lo + len < 2 ^ 64) (hlen : len ≤ 2 ^ B) :
    Auto.LeanVM.Guest.DecodeR.regionR.c0.price ms lo len ≤
      len * (1800 * B + 6900) + 1000 * B + 3600 := by
  have h1 := Sharp.rangeLoop_le (n := len) (by omega) []
  have h2 := map_le (fun s ↦ (ms.getD (lo + s) 0, s))
    (fun s ↦ Auto.LeanVM.Guest.DecodeR.regionR.c0.lam0.price ms lo s + capture 2) (c := 130)
    (List.range len) fun s hs ↦ by
      have := List.mem_range.1 hs
      rw [Auto.LeanVM.Guest.DecodeR.regionR.c0.lam0.price_eq]
      bound_ops
      link_norm
      link_omega
  have h3 := coverTable_le B hB64 (Guest.Fast.regionPairs (fun s ↦ ms.getD (lo + s) 0) len)
    (by simp [Guest.Fast.regionPairs]; omega) fun p hp ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
      exact ⟨hms _, by have := List.mem_range.1 hs; omega⟩
  have hrp : (Guest.Fast.regionPairs (fun s ↦ ms.getD (lo + s) 0) len).length = len := by
    simp [Guest.Fast.regionPairs]
  rw [hrp] at h3
  rw [Auto.LeanVM.Guest.DecodeR.regionR.c0.price_eq]
  simp only [List.length_range] at h2
  have e1 : len * (1800 * B + 6900) = len * (1800 * B + 5800) + 1100 * len := by ring
  link_norm
  link_omega

/-! ## The marks and the regions -/

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- **`n` cells a slot apart**, from the cell at `a`. -/
theorem markRunR_le (h : ReadOK d L dl₀ pdl₀ cW cL) : ∀ (n : ℕ) (a : K), n < 2 ^ 64 →
    Auto.LeanVM.Guest.DecodeR.markRunR.c0.price d L a n ≤ n * (cW + 1750) + 100
  | 0, a, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.markRunR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, a, hn => by
    have ih := markRunR_le h n
      (a * Parameters.g * Parameters.g * Parameters.g * Parameters.g * Parameters.g * Parameters.g) (by omega)
    have h1 := h.word a
    rw [Auto.LeanVM.Guest.DecodeR.markRunR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **The mark cells of the three regions.** -/
theorem markWordsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.main) {nx ns np : ℕ}
    (hn : nx + ns + np < 2 ^ 64) :
    Auto.LeanVM.Guest.DecodeR.markWordsR.c0.price T d L nx ns np ≤
      (nx + ns + np) * (cW + 2200) + 3 * cW + 90000 := by
  have h1 := mw_le h hT (k := val% «main» "lx_table") (by omega)
  have h2 := mw_le h hT (k := val% «main» "lean_sphincs_table") (by omega)
  have h2' := mw_le h hT (k := val% «main» "pc_table") (by omega)
  have h3 := cellPow_le (c := 5) (k := 3) (by omega) (by omega)
  have h4 := markRunR_le h nx ((mw T d L (val% «main» "lx_table")).limb 0 * addressOfIndex 5) (by omega)
  have h5 := markRunR_le h ns ((mw T d L (val% «main» "lean_sphincs_table")).limb 0 * addressOfIndex 5) (by omega)
  have h5' := markRunR_le h np ((mw T d L (val% «main» "pc_table")).limb 0 * addressOfIndex 5) (by omega)
  have h6 := append_le (markRunR d L ((mw T d L (val% «main» "pc_table")).limb 0 * addressOfIndex 5) np)
    (markRunR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0 * addressOfIndex 5) ns)
  have h7 := append_le
    (markRunR d L ((mw T d L (val% «main» "lean_sphincs_table")).limb 0 * addressOfIndex 5) ns ++
      markRunR d L ((mw T d L (val% «main» "pc_table")).limb 0 * addressOfIndex 5) np)
    (markRunR d L ((mw T d L (val% «main» "lx_table")).limb 0 * addressOfIndex 5) nx)
  rw [length_markRunR] at h6 h7
  rw [Auto.LeanVM.Guest.DecodeR.markWordsR.c0.price_eq]
  have e1 : (nx + ns + np) * (cW + 2200) =
      nx * (cW + 1750) + ns * (cW + 1750) + np * (cW + 1750) + 450 * nx + 450 * ns + 450 * np := by ring
  link_norm
  link_omega

/-- **The marks of `nx + ns + np` slots**, each read and its logarithm taken, each within `cM`. -/
theorem marksR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.main) {nx ns np cM : ℕ}
    (hn : nx + ns + np < 2 ^ 64)
    (hM : ∀ x ∈ markWordsR T d L nx ns np, dlRC.price d dl₀ pdl₀ (x.limb 0) ≤ cM) :
    Auto.LeanVM.Guest.DecodeR.marksR.c0.price T d L dl₀ pdl₀ nx ns np ≤
      (nx + ns + np) * (cW + cM + 2800) + 3 * cW + 100000 := by
  have h2 := markWordsR_le h hT hn
  have h3 := gLogList_le_of (markWordsR T d L nx ns np) hM
  have hl : (gLogList d dl₀ (markWordsR T d L nx ns np)).length = nx + ns + np := by
    rw [gLogList_eq, List.length_map, length_markWordsR]
  rw [length_markWordsR] at h3
  rw [Auto.LeanVM.Guest.DecodeR.marksR.c0.price_eq, hl]
  have e1 : (nx + ns + np) * (cW + cM + 2800) =
      (nx + ns + np) * (cW + 2200) + (nx + ns + np) * (cM + 520) + 80 * (nx + ns + np) := by
    ring
  link_norm
  link_omega

theorem marksR_getD_lt (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (nx ns np i : ℕ) : (marksR T d L dl₀ nx ns np).getD i 0 < 2 ^ 64 := by
  unfold marksR
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  rcases h : (gLogList d dl₀ (markWordsR T d L nx ns np))[i]? with _ | x
  · simp
  · rw [gLogList_eq] at h
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h)
    exact (gLogR_lt _ _ y).trans (by norm_num)

/-- **The three regions' tables**: `N = nx + ns + np` marks read (`nx`, `ns`, `np` the `gLogR`s of
`main`'s words `lx_slots_g`, `lean_sphincs_slots_g`, `pc_slots_g`), each mark's logarithm within
`cM`, each region sorted in `O(len·B)`, `B = log₂ N + 1`. -/
theorem regionsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.main) {cM : ℕ}
    (hM : ∀ x ∈ markWordsR T d L (gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")))
        (gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")))
        (gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g"))),
      dlRC.price d dl₀ pdl₀ (x.limb 0) ≤ cM) :
    regionsRC.price T d L dl₀ pdl₀ ≤
      (gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")) +
          gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")) +
          gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g"))) *
          (cW + cM + 1800 * ((gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")) +
            gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")) +
            gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g"))).log2 + 1) + 9700) +
        6 * cW + 3 * cL +
        3000 * ((gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")) +
          gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")) +
          gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g"))).log2 + 1) + 150000 := by
  have hx := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L (val% «main» "lx_slots_g"))
  have hs := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L (val% «main» "lean_sphincs_slots_g"))
  have hp := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L (val% «main» "pc_slots_g"))
  have e1 := mw_le h hT (k := val% «main» "lx_slots_g") (by norm_num)
  have e2 := mw_le h hT (k := val% «main» "lean_sphincs_slots_g") (by norm_num)
  have e2' := mw_le h hT (k := val% «main» "pc_slots_g") (by norm_num)
  have e3 := gLogR_le h (mw T d L (val% «main» "lx_slots_g"))
  have e4 := gLogR_le h (mw T d L (val% «main» "lean_sphincs_slots_g"))
  have e4' := gLogR_le h (mw T d L (val% «main» "pc_slots_g"))
  have e5 := marksR_le h hT (nx := gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")))
    (ns := gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")))
    (np := gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g"))) (by omega) hM
  have hN := Nat.lt_log2_self (n := gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")) +
    gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")) +
    gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g")))
  have hB : (gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")) +
      gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")) +
      gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g"))).log2 + 1 ≤ 62 := by
    by_cases hz : gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")) +
        gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")) +
        gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g")) = 0
    · rw [hz]; simp
    · have := (Nat.log2_lt hz (k := 36)).2 (by omega)
      omega
  have hms := marksR_getD_lt T d L dl₀ (gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")))
    (gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")))
    (gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g")))
  have r1 := regionR_le _ hB hms (lo := 0)
    (len := gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g"))) (by omega) (by omega)
  have r2 := regionR_le _ hB hms (lo := gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")))
    (len := gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g"))) (by omega) (by omega)
  have r3 := regionR_le _ hB hms (lo := gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")) +
      gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")))
    (len := gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g"))) (by omega) (by omega)
  have o1 := Ext.op_le_word (o := .add)
    (a := gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")))
    (b := gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g"))) (by omega) (by omega)
  have o2 := Ext.op_le_word (o := .add)
    (a := gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")) +
      gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")))
    (b := gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g"))) (by omega) (by omega)
  rw [regionsRC.price_eq]
  generalize (gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")) +
    gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")) +
    gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g"))).log2 + 1 = B at *
  generalize gLogR d dl₀ (mw T d L (val% «main» "lx_slots_g")) = nx at *
  generalize gLogR d dl₀ (mw T d L (val% «main» "lean_sphincs_slots_g")) = ns at *
  generalize gLogR d dl₀ (mw T d L (val% «main» "pc_slots_g")) = np at *
  have f1 : (nx + ns + np) * (cW + cM + 1800 * B + 9700) =
      (nx + ns + np) * (cW + cM + 2800) + nx * (1800 * B + 6900) + ns * (1800 * B + 6900) +
        np * (1800 * B + 6900) := by ring
  link_norm
  link_omega

end

end LeanVM.Ram.Price.Dec
