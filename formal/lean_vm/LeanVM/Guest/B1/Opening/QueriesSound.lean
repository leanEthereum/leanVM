/-
  LeanVM.Guest.B1.Opening.QueriesSound

  One opened query, assembled: its slot, its row's fold in its record, its walk and its tie.
-/

module

import LeanVM.Guest.B1.Opening.WalkTie
public import LeanVM.Guest.B1.Opening.Witness
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.LeafPops
public import LeanVM.Guest.B1.Opening.WalkPath
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.NormNum

/-!
# One opened query, assembled

* `PathAt`: a path at index `k` of the function's `links`: it opens its slot's query with its mark
  (`PathOpens`), reads the previous run at `links[k]` and stores its own at `links[k + 1]`, which
  the next path reads (`RunHolds`, with its fold); it lands on its cap leaf when the previous run is
  `0`, and is tied to the path whose run it reads or at its position with its fold;
* `oqSlot_sound`, `oqSlotG_sound`, `oqSlotZ_sound`: the slot's statements (`open_query`): a slot
  below `n`, its record, its mark;
* `oqWalk_sound`: a walk's statements, on a record naming a position;
* `oqIter0_sound`: a deeper iteration's body gives its path (`PathAt` of `oqQueryW`);
* `paths_assemble`: paths at the indices `k < D` of `links`, whose first cell is `0`, are
  `MeaningOpeningQueries`' paths: the first lands on its cap leaf, each later one is tied to the
  one before it or at its position with its fold, and all read the same rounds.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {κ : ℕ} {L : MemoryImage κ} {rd : Reader} {σ : Val}

/-! ## The row's lanes -/

theorem extRow_limbs : ∀ cs : List E, extRow (cs.flatMap fun c ↦ [c.limb 0, c.limb 1]) = cs
  | [] => rfl
  | c :: cs => by
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, extRow, extRow_limbs cs,
      ofLimbs_limb]

theorem length_oqRow {s : Oq} (hb : s.base ≠ 1) (b : ℕ) (σ : Val) :
    (oqRow s b σ).length = rowLen s.base s.folds := by
  unfold oqRow rowLen Oq.I
  simp [hb, List.length_flatMap, mul_comm]

/-- The lanes of a deeper row are its cells. -/
theorem lanesOf_oqRow {s : Oq} {b : ℕ} (hb : s.base ≠ 1) :
    lanesOf s.base (oqRow s b σ) = oqCells s b σ := by
  unfold lanesOf oqRow oqCells
  simp only [hb, ↓reduceIte]
  have := extRow_limbs ((List.range s.I).map fun j ↦ σ (.n (b + j)))
  rwa [List.flatMap_map] at this

/-- A record holding the position `q` reads as `q`. -/
theorem recPos_of_load {rd : Reader} {query : E} {q : ℕ} (hq : q < 2 ^ 64)
    (h : LoadHolds rd query 0 (eOfNat q)) : recPos rd query = q := by
  rw [recPos, memRead_of_load h, kToNat_eOfNat hq]

/-! ## A path of a level -/

/-- **A path at index `k` of `links`**: it opens its slot's query, marked `mark`; the previous run is
at `links[k]` and its own at `links[k + 1]`, as the next path reads it, with its fold; it lands on
its cap leaf when the previous run is `0`, and is tied to the path whose run it reads or at its
position with its fold. -/
def PathAt (sh : OqShape) (cd n : ℕ) (rd : Reader) (capL flagsL queries zeros links : E)
    (rounds : List FoldRound) (mark : E) (k slot : ℕ) (w : QW) : Prop :=
  PathOpens sh cd n rd queries zeros rounds mark slot w ∧
    ∃ prev p : E, LoadHolds rd links k prev ∧ LoadHolds rd links (k + 1) p ∧
      RunHolds rd p sh.pd cd w (qwFold sh.base rounds w) ∧
      (prev = 0 → CapPinned rd sh.pd capL flagsL w) ∧
      ∀ (w0 : QW) (f0 : E), w0.1 < 2 ^ (sh.pd + cd) → w0.2.2.length = sh.pd →
        RunHolds rd prev sh.pd cd w0 f0 →
        PathTied rd sh.pd capL flagsL w0 w ∨ SameAt w0 w ∧ qwFold sh.base rounds w = f0

/-! ## The slot -/

/-- **The slot** (`open_query`) but its mark: `g^slot` is range checked below `n_last·g = g^n`, and
the record is `queries·g^slot`. -/
theorem oqSlotA_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {n : ℕ} (hn1 : 1 ≤ n) (hn : n < 2 ^ 32)
    {queries nLast : V}
    {k : ℕ} (hA : ∀ a, Stmt.atom a ∈ oqSlotA queries nLast k → a.Holds rd σ)
    (hnl : σ nLast = gen ^ (n - 1)) :
    ∃ slot < n, σ (.n (k + 5)) = σ queries * gen ^ slot := by
  have hrc := hA (.rangeCheck (.n k) (.n (k + 2)) (.n (k + 3)) (.n (k + 4)) nLast)
    (by simp [oqSlotA])
  obtain ⟨e, he, hxe⟩ := rangeCheck_lt hκ hrd (c := n) (by omega) hrc
    (by rw [hnl, ← pow_succ, Nat.sub_add_cancel hn1])
  have m5 : σ (.n (k + 5)) = σ queries * σ (.n k) := hA (.mul _ _ _) (by simp [oqSlotA])
  exact ⟨e, he, by rw [m5, hxe]⟩

/-- **The slot** (`open_query`) marked `mark`: a slot below `n`, the record `queries·g^slot`, its
mark. -/
theorem oqSlot_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {n : ℕ} (hn1 : 1 ≤ n) (hn : n < 2 ^ 32)
    {queries nLast mark : V}
    {k : ℕ} (hA : ∀ a, Stmt.atom a ∈ oqSlotT queries nLast mark k → a.Holds rd σ)
    (hnl : σ nLast = gen ^ (n - 1)) :
    ∃ slot < n, σ (.n (k + 5)) = σ queries * gen ^ slot ∧
      LoadHolds rd (σ queries) (qMark + slot) (σ mark) := by
  obtain ⟨e, he, m5⟩ := oqSlotA_sound hκ hrd hn1 hn (fun a ha ↦ hA a (by
    simp only [oqSlotT, List.mem_append]; exact Or.inl ha)) hnl
  have l : LoadHolds rd (σ (.n (k + 5))) qMark (σ mark) := hA (.load _ _ _) (by simp [oqSlotT])
  rw [m5, loadHolds_mul_gen_pow, Nat.add_comm] at l
  exact ⟨e, he, m5, l⟩

/-- **The slot** (`open_query`) marked `0`: a slot below `n`, the record `queries·g^slot`, its
mark. -/
theorem oqSlotZ_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {n : ℕ} (hn1 : 1 ≤ n) (hn : n < 2 ^ 32)
    {queries nLast : V}
    {k : ℕ} (hA : ∀ a, Stmt.atom a ∈ oqSlotZT queries nLast k → a.Holds rd σ)
    (hnl : σ nLast = gen ^ (n - 1)) :
    ∃ slot < n, σ (.n (k + 5)) = σ queries * gen ^ slot ∧ LoadHolds rd (σ queries) (qMark + slot) 0 := by
  obtain ⟨e, he, m5⟩ := oqSlotA_sound hκ hrd hn1 hn (fun a ha ↦ hA a (by
    simp only [oqSlotZT, List.mem_append]; exact Or.inl ha)) hnl
  have c6 : σ (.n (k + 6)) = word 0 0 := hA (.const _ _) (by simp [oqSlotZT])
  have l : LoadHolds rd (σ (.n (k + 5))) qMark (σ (.n (k + 6))) := hA (.load _ _ _) (by simp [oqSlotZT])
  rw [m5, loadHolds_mul_gen_pow, Nat.add_comm, c6, word_zero] at l
  exact ⟨e, he, m5, l⟩

/-- **The slot** (`open_query`) marked `mark·g`: a slot below `n`, the record `queries·g^slot`, its
mark. -/
theorem oqSlotG_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {n : ℕ} (hn1 : 1 ≤ n) (hn : n < 2 ^ 32)
    {queries nLast link : V}
    {k : ℕ} (hA : ∀ a, Stmt.atom a ∈ oqSlotGT queries nLast link k → a.Holds rd σ)
    (hnl : σ nLast = gen ^ (n - 1)) :
    ∃ slot < n, σ (.n (k + 5)) = σ queries * gen ^ slot ∧
      LoadHolds rd (σ queries) (qMark + slot) (σ link * gen) := by
  obtain ⟨e, he, m5⟩ := oqSlotA_sound hκ hrd hn1 hn (fun a ha ↦ hA a (by
    simp only [oqSlotGT, List.mem_append]; exact Or.inl ha)) hnl
  have c6 : σ (.n (k + 6)) = word 2 0 := hA (.const _ _) (by simp [oqSlotGT])
  have m7 : σ (.n (k + 7)) = σ link * σ (.n (k + 6)) := hA (.mul _ _ _) (by simp [oqSlotGT])
  have l : LoadHolds rd (σ (.n (k + 5))) qMark (σ (.n (k + 7))) :=
    hA (.load _ _ _) (by simp [oqSlotGT])
  rw [m5, loadHolds_mul_gen_pow, Nat.add_comm, m7, c6] at l
  exact ⟨e, he, m5, l⟩

/-! ## The walk -/

/-- **A walk on a record naming a position**: the record `queries·g^slot` of a slot below `n`
holds a position `q` (the word read at its first cell) and its windows; the walk's run is at
`link[lo + 1]` and the previous one at `link[lo]`; the next path reads the run (`RunHolds`, with
the record's fold `f`), and the tie holds (`oqTie_sound`). -/
theorem oqWalk_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {s : Oq}
    (hpd : s.pd = 6 * oqNpw s) {cd n : ℕ} (hcd8 : cd ≤ 8)
    {query link prev tie tabs cap flags : V} {ld : Bool} {lo d0 pr A : ℕ} {pad : Bool}
    (hW : BlockOk rd σ (oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad))
    (hprev : LoadHolds rd (σ link) lo (σ prev))
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hT : SplitTabs rd (σ tabs)) {queries : E} {slot : ℕ} (hslot : slot < n)
    (hrecs : QueryRecsOk rd queries n (s.pd + cd) cd)
    (hquery : σ query = queries * gen ^ slot) {x f : E} (hx : LoadHolds rd (σ query) 0 x)
    (hf : LoadHolds rd (σ query) qFold f)
    {row : List K} (hleaf : NodeAt σ d0 (merkleLeafDigest row)) :
    ∃ q < 2 ^ (s.pd + cd), x = eOfNat q ∧ LoadHolds rd queries slot (eOfNat q) ∧
      LoadHolds rd (σ link) lo (σ prev) ∧
      LoadHolds rd (σ link) (lo + 1) (σ (.n A)) ∧
      RunHolds rd (σ (.n A)) s.pd cd (q, row, oqSibsOf s.pd A σ) f ∧
      (σ prev = 0 →
        CapPinned rd s.pd (σ cap) (σ flags) (q, row, oqSibsOf s.pd A σ)) ∧
      ∀ (w0 : QW) (f0 : E), w0.1 < 2 ^ (s.pd + cd) → w0.2.2.length = s.pd →
        RunHolds rd (σ prev) s.pd cd w0 f0 →
        PathTied rd s.pd (σ cap) (σ flags) w0 (q, row, oqSibsOf s.pd A σ) ∨
          SameAt w0 (q, row, oqSibsOf s.pd A σ) ∧ f = f0 := by
  have hw : LoadHolds rd (σ query) qWins (σ (.n (oqWp s A))) :=
    hW.atom (oqWalkT_mem_wins (s := s) (query := query) (link := link) (prev := prev) (tie := tie)
      (tabs := tabs) (cap := cap) (flags := flags) (ld := ld) (lo := lo) (d0 := d0) (pr := pr)
      (A := A) (pad := pad))
  rw [hquery, loadHolds_mul_gen_pow] at hw hx
  rw [Nat.add_zero] at hx
  rw [Nat.add_comm] at hw
  obtain ⟨q, hq, rfl, hrun⟩ := hrecs slot hslot x _ hx hw
  have hc := walkCells_of hpd hW hpad hz hrun hf hleaf
  obtain ⟨t0, t1⟩ := oqTie_sound hκ hrd hpd hcd8 hW hT hq hc
  exact ⟨q, hq, rfl, hx, hprev, hW.atom oqWalkT_mem_store, runHolds_of hrd hW hc,
    t0, t1⟩

/-! ## A deeper iteration -/

theorem oqLoop0A_mem_slot {s : Oq} {a : Stmt}
    (h : a ∈ oqSlotT (.n oqQueries) (.n oqNLast) (.n oqX) 11) : a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

theorem oqLoop0A_mem_leaf {s : Oq} {a : Stmt}
    (h : a ∈ oqLeafT s (oqB0 + ·) (oqK1 s oqB0) (oqKL s oqB0 true)) : a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

theorem oqLoop0A_mem_pad {s : Oq} {a : Stmt} (h : a ∈ oqPadT (oqK1 s oqB0)) :
    a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

theorem oqLoop0A_mem_fold {s : Oq} {a : Stmt}
    (h : a ∈ oqFoldT s (.n oqCoefs) (.n (oqX0 s)) oqB0 (oqX0 s + 1)) : a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

theorem oqLoop0A_mem_walk {s : Oq} {a : Stmt}
    (h : a ∈ oqWalkT s (.n 16) (.n 10) (oqPv s (oqA0 s)) (.n 12) (.n oqTabs) (.n oqCap)
      (.n oqFlags) true 0 (oqDig s oqB0 true) (oqK1 s oqB0) (oqA0 s) false) : a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

/-- **A deeper iteration** (`base = 0`): its body, with `n_last = g^(n - 1)`, the records naming
positions, the split tables and its link `links·x = lk·g^k`, gives its path at index `k`, marked
`x`, the position `oqQueryW` reads off its frame. -/
theorem oqIter0_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {sh : OqShape} (hs : sh.oq.RowShape) (hb : sh.base = 0)
    (hpd : sh.pd = 6 * (sh.pd / 6)) (hpd24 : sh.pd ≤ 24) {cd n : ℕ} (hcd8 : cd ≤ 8)
    (hn1 : 1 ≤ n) (hn : n < 2 ^ 32)
    (hA : BlockOk rd σ (oqLoop0A sh.oq)) (hnl : σ (.n oqNLast) = gen ^ (n - 1))
    (hrecs : QueryRecsOk rd (σ (.n oqQueries)) n (sh.pd + cd) cd)
    (hT : SplitTabs rd (σ (.n oqTabs))) {lk : E} {k : ℕ}
    (hlk : σ (.n oqLinks) * σ (.n oqX) = lk * gen ^ k) :
    ∃ (rounds : List FoldRound) (slot : ℕ), rounds.length = sh.folds ∧
      RoundsAt rd (σ (.n oqCoefs)) rounds ∧
      PathAt sh cd n rd (σ (.n oqCap)) (σ (.n oqFlags)) (σ (.n oqQueries)) (σ (.n oqZeros)) lk
        rounds (σ (.n oqX)) k slot (oqQueryW sh.oq rd σ) := by
  set s := sh.oq with hsd
  have hsb : s.base ≠ 1 := by show sh.base ≠ 1; omega
  have hfo : 1 ≤ s.folds := by rcases hs with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  -- the slot
  obtain ⟨slot, hslot, hq16, hmark⟩ := oqSlot_sound hκ hrd hn1 hn
    (fun a ha ↦ hA.atom (oqLoop0A_mem_slot ha)) hnl
  -- the padding run and the leaf
  obtain ⟨hpad, hz⟩ := oqPad_values (fun a ha ↦ hA.atom (oqLoop0A_mem_pad ha))
  have hleaf : (σ (.n (oqOut s (oqKL s oqB0 true) (s.B - 1) 0)),
      σ (.n (oqOut s (oqKL s oqB0 true) (s.B - 1) 1))) =
        digestHalves (merkleLeafDigest (oqRow s oqB0 σ)) := by
    refine oqLeaf_sound hs (fun a ha ↦ hA.atom (oqLoop0A_mem_leaf ha)) hpad hz
      (cs := oqCells s oqB0 σ) (by simp [oqCells, Oq.ncells, hsb])
      (fun j hj ↦ by simp [oqCells, List.getD_eq_getElem?_getD,
        show j < s.I by simpa [Oq.ncells, hsb] using hj]) ?_
    rw [cellsBytes_limbs]
    simp [oqRow, oqCells, List.flatMap_map]
  have hdig1 : oqDig s oqB0 true + 1 = oqOut s (oqKL s oqB0 true) (s.B - 1) 1 := by
    simp only [oqDig, oqOut]; split_ifs <;> omega
  have hnode : NodeAt σ (oqDig s oqB0 true) (merkleLeafDigest (oqRow s oqB0 σ)) := by
    unfold NodeAt; rw [hdig1]; exact hleaf
  -- the fold
  obtain ⟨hRA, hval⟩ := oqFold_sound hfo (fun a ha ↦ hA.atom (oqLoop0A_mem_fold ha))
  have hx0 : LoadHolds rd (σ (.n 16)) 0 (σ (.n (oqX0 s))) :=
    hA.atom (a := .load (.n (oqX0 s)) (.n 16) 0) (by unfold oqLoop0A; simp)
  have hfold : LoadHolds rd (σ (.n 16)) qFold (σ (.n (oqV0 s))) :=
    hA.atom (a := .load (.n (oqV0 s)) (.n 16) qFold) (by unfold oqLoop0A; simp)
  -- the walk
  have hW : BlockOk rd σ (oqWalkT s (.n 16) (.n 10) (oqPv s (oqA0 s)) (.n 12) (.n oqTabs)
      (.n oqCap) (.n oqFlags) true 0 (oqDig s oqB0 true) (oqK1 s oqB0) (oqA0 s) false) :=
    hA.mono fun a ha ↦ oqLoop0A_mem_walk ha
  obtain ⟨q, hq, hxq, hpos, hprev, hstore, hrun, t0, t1⟩ := oqWalk_sound hκ hrd (s := s) hpd hcd8 hW
    (hW.atom oqWalkT_mem_prev) hpad hz hT hslot hrecs hq16 hx0 hfold hnode
  have h10 : σ (.n 10) = σ (.n oqLinks) * σ (.n oqX) :=
    hA.atom (a := .mul (.n 10) (.n oqLinks) (.n oqX)) (by unfold oqLoop0A; simp)
  rw [h10, hlk, loadHolds_mul_gen_pow] at hprev hstore
  rw [Nat.add_zero] at hprev
  have hq64 : q < 2 ^ 64 := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num)
    (show sh.pd + cd ≤ 64 by omega))
  have hw : oqQueryW s rd σ = (q, oqRow s oqB0 σ, oqSibsOf s.pd (oqA0 s) σ) := by
    unfold oqQueryW
    rw [recPos_of_load hq64 (by rw [← hxq]; exact hx0)]
  have e : σ (.n (oqV0 s)) = qwFold sh.base (oqRounds s (oqX0 s + 1) σ)
      (q, oqRow s oqB0 σ, oqSibsOf s.pd (oqA0 s) σ) := by
    show σ (.n (oqVal s (oqX0 s + 1))) = _
    rw [hval, hxq]
    unfold qwFold
    rw [foldRow_eq]
    show _ = foldRowE (lanesOf s.base (oqRow s oqB0 σ)) _ _
    rw [lanesOf_oqRow hsb]
    rfl
  rw [e] at hrun t1
  rw [hq16, loadHolds_mul_gen_pow, Nat.add_comm, e] at hfold
  refine ⟨oqRounds s (oqX0 s + 1) σ, slot, by simp [oqRounds, hsd, OqShape.oq], hRA, ?_⟩
  rw [hw]
  exact ⟨⟨hslot, hq, hpos, hmark, hfold, length_oqRow hsb _ _, oqSibsOf_length _ _ _,
    fun h1 ↦ absurd h1 (by omega)⟩, _, _, hprev, hstore, hrun, t0, t1⟩

/-! ## A level-0 position -/

/-- **A level-0 query** (`base = 1`): a walk on the slot's record, marked `mark`, the row's call
having left the fold in the record (`L0RowOk`, the record's point `x` and fold `v`), is a path at
the index `k + lo` of the links `lk`, the walk's link `lk·g^k`. -/
theorem oqPath1_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {sh : OqShape}
    (hb1 : sh.base = 1) (hf6 : sh.folds = 6)
    (hpd : sh.pd = 6 * (sh.pd / 6)) (hpd24 : sh.pd ≤ 24) {cd n : ℕ} (hcd8 : cd ≤ 8)
    {query link prev tie tabs cap flags : V} {ld : Bool} {lo d0 pr A : ℕ} {pad : Bool}
    (hW : BlockOk rd σ (oqWalkT sh.oq query link prev tie tabs cap flags ld lo d0 pr A pad))
    (hprev : LoadHolds rd (σ link) lo (σ prev))
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hT : SplitTabs rd (σ tabs)) {queries zeros coefs : E} {slot : ℕ} (hslot : slot < n)
    (hrecs : QueryRecsOk rd queries n (sh.pd + cd) cd)
    (hquery : σ query = queries * gen ^ slot)
    {mark : E} (hmark : LoadHolds rd queries (qMark + slot) mark) {lk : E} {k : ℕ} {x v : E}
    (hx : LoadHolds rd (σ query) 0 x) (hv : LoadHolds rd (σ query) qFold v) {z : ℕ}
    (hz32 : z < l0Zeros) (hzeros : zeros = gen ^ z) {row : List K}
    (hrow : L0RowOk rd z coefs x row (σ (.n d0)) (σ (.n (d0 + 1))) v)
    (hlk : σ link = lk * gen ^ k) :
    ∃ (rounds : List FoldRound) (slot' : ℕ), rounds.length = sh.folds ∧
      RoundsAt rd coefs rounds ∧
      PathAt sh cd n rd (σ cap) (σ flags) queries zeros lk rounds mark (k + lo) slot'
        (recPos rd (σ query), row, oqSibsOf sh.pd A σ) := by
  obtain ⟨hrl, hrz, hdig, rounds, hrn, hRA, hfv⟩ := hrow
  obtain ⟨q, hq, hxq, hpos, hprev, hstore, hrun, t0, t1⟩ := oqWalk_sound hκ hrd (s := sh.oq) hpd
    hcd8 hW hprev hpad hz hT hslot hrecs hquery hx hv (row := row) hdig
  rw [hlk, loadHolds_mul_gen_pow] at hprev hstore
  rw [← Nat.add_assoc] at hstore
  have hq64 : q < 2 ^ 64 := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num)
    (show sh.pd + cd ≤ 64 by omega))
  rw [recPos_of_load hq64 (by rw [← hxq]; exact hx)]
  have e : v = qwFold sh.base rounds (q, row, oqSibsOf sh.pd A σ) := by
    rw [hfv, hxq, hb1]
    unfold qwFold
    rw [foldRow_eq]
    rfl
  rw [e] at hrun t1
  rw [hquery, loadHolds_mul_gen_pow, Nat.add_comm, e] at hv
  refine ⟨rounds, slot, by rw [hrn, hf6], hRA, ⟨hslot, hq, hpos, hmark, hv, ?_,
    oqSibsOf_length _ _ _, fun _ ↦ ⟨z, hz32, hzeros, hrz⟩⟩, _, _, hprev, hstore, hrun, t0, t1⟩
  · show row.length = rowLen sh.base sh.folds
    rw [hrl, hb1, hf6]
    rfl

/-! ## The paths of a level -/

/-- **Paths at the indices below `D` of `links`, whose first cell is `0`, are a level's paths**:
with one list of rounds and one of slots, every path opens its slot's query, path `k`'s marked
`mark k`, the first lands on its cap leaf, and each later one is tied to the one before it or at
its position with its fold. -/
theorem paths_assemble {sh : OqShape} {cd n : ℕ} {rd : Reader}
    {capL flagsL coefs queries zeros links : E} {mark : ℕ → E} {ws : List QW}
    (h0 : LoadHolds rd links 0 0)
    (hall : ∀ k < ws.length, ∃ (rounds : List FoldRound) (slot : ℕ), rounds.length = sh.folds ∧
      RoundsAt rd coefs rounds ∧
      PathAt sh cd n rd capL flagsL queries zeros links rounds (mark k) k slot (ws.getD k default)) :
    ∃ (rounds : List FoldRound) (slots : List ℕ), rounds.length = sh.folds ∧
      slots.length = ws.length ∧
      (0 < ws.length → RoundsAt rd coefs rounds ∧
        CapPinned rd sh.pd capL flagsL (ws.getD 0 default)) ∧
      (∀ k < ws.length, PathOpens sh cd n rd queries zeros rounds (mark k)
        (slots.getD k 0) (ws.getD k default)) ∧
      ∀ k, k + 1 < ws.length →
        PathTied rd sh.pd capL flagsL (ws.getD k default) (ws.getD (k + 1) default) ∨
          SameAt (ws.getD k default) (ws.getD (k + 1) default) ∧
            qwFold sh.base rounds (ws.getD (k + 1) default) =
              qwFold sh.base rounds (ws.getD k default) := by
  rcases Nat.eq_zero_or_pos ws.length with hD | hD
  · exact ⟨List.replicate sh.folds ⟨0, 0⟩, [], by simp, by simp [hD], fun h ↦ by omega,
      fun k hk ↦ by omega, fun k hk ↦ by omega⟩
  obtain ⟨rounds, -, hrl, hRA, -⟩ := hall 0 hD
  -- every path reads these rounds
  have hall' : ∀ k < ws.length, ∃ slot : ℕ,
      PathAt sh cd n rd capL flagsL queries zeros links rounds (mark k) k slot (ws.getD k default) := by
    intro k hk
    obtain ⟨r, slot, hl, hR, hp⟩ := hall k hk
    obtain rfl : r = rounds := roundsAt_unique hR hRA (hl.trans hrl.symm)
    exact ⟨slot, hp⟩
  choose! sl hsl using hall'
  have hget : ∀ k < ws.length, ((List.range ws.length).map sl).getD k 0 = sl k := fun k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  refine ⟨rounds, (List.range ws.length).map sl, hrl, by simp, fun _ ↦ ⟨hRA, ?_⟩, fun k hk ↦ ?_,
    fun k hk ↦ ?_⟩
  · obtain ⟨-, prev, p, hprev, -, -, hcap, -⟩ := hsl 0 hD
    exact hcap (loadHolds_unique hprev h0)
  · rw [hget k hk]; exact (hsl k hk).1
  · obtain ⟨ho, -, p, -, hp, hrun, -, -⟩ := hsl k (by omega)
    obtain ⟨-, prev', -, hprev', -, -, -, htie⟩ := hsl (k + 1) hk
    obtain rfl : prev' = p := loadHolds_unique hprev' hp
    exact htie _ _ ho.2.1 ho.2.2.2.2.2.2.1 hrun

end
end LeanVM.Guest.B1
