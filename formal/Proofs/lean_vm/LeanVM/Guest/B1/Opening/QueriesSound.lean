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
import LeanVM.Core.Value.Tower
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
  one before it or at its position with its fold.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {κ : ℕ} {L : MemoryImage κ} {rd : Reader} {σ : Val}

/-! ## The row's cells -/

/-- A deeper row's cells, as hinted. -/
def oqCells (s : Oq) (b : ℕ) (σ : Val) : List E := (List.range s.ncells).map fun j ↦ σ (.n (b + j))

theorem length_oqRow_rowLen {s : Oq} (hb : s.base ≠ 1) (hf : 1 ≤ s.folds) (b : ℕ) (σ : Val) :
    (oqRow s b σ).length = rowLen s.base s.folds := by
  rw [length_oqRow]
  have hI : s.I = 2 ^ s.folds := rfl
  have h2 : 2 ∣ s.I := by
    rw [hI, show s.folds = s.folds - 1 + 1 by omega, pow_succ]; exact dvd_mul_left _ _
  simp only [Oq.ncells, hb, ↓reduceIte, rowLen]
  rw [← hI]
  omega

/-- A record holding the position `q` reads as `q`. -/
theorem recPos_of_load {rd : Reader} {query : E} {q : ℕ} (hq : q < 2 ^ 64)
    (h : LoadHolds rd query 0 (eOfNat q)) : recPos rd query = q := by
  rw [recPos, memRead_of_load h, kToNat_eOfNat hq]

/-! ## A path of a level -/

/-- **A path at index `k` of `links`**: it opens its slot's query, marked `mark`; the previous run is
at `links[k]` and its own at `links[k + 1]`, as the next path reads it, with the fold `f` its record
holds; it lands on its cap leaf when the previous run is `0`, and is tied to the path whose run it
reads or at its position with its fold. -/
def PathAt (sh : Oq) (cd n : ℕ) (rd : Reader) (capL flagsL queries zeros links : E)
    (eqw mark : E) (k slot : ℕ) (w : QW) : Prop :=
  PathOpens sh cd n rd queries zeros eqw mark slot w ∧
    ∃ prev p f : E, LoadHolds rd links k prev ∧ LoadHolds rd links (k + 1) p ∧
      LoadHolds rd queries (qFold + slot) f ∧ RunHolds rd p sh.pd cd w f ∧
      (prev = 0 → CapPinned rd sh.pd capL flagsL w) ∧
      ∀ (w0 : QW) (f0 : E), w0.1 < 2 ^ (sh.pd + cd) → w0.2.2.length = sh.pd →
        RunHolds rd prev sh.pd cd w0 f0 →
        PathTied rd sh.pd capL flagsL w0 w ∨ SameAt w0 w ∧ f = f0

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
holds a position `q` (its first cell's word `eOfNat q`) and its windows; the walk's run is at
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
    (hquery : σ query = queries * gen ^ slot) {f : E} (hf : LoadHolds rd (σ query) qFold f)
    {row : List K} (hleaf : NodeAt σ d0 (merkleLeafDigest row)) :
    ∃ q < 2 ^ (s.pd + cd), LoadHolds rd queries slot (eOfNat q) ∧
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
  rw [hquery, loadHolds_mul_gen_pow, Nat.add_comm] at hw
  obtain ⟨q, hq, hx, hrun⟩ := hrecs slot hslot _ hw
  have hc := walkCells_of hpd hW hpad hz hrun hf hleaf
  obtain ⟨t0, t1⟩ := oqTie_sound hκ hrd hpd hcd8 hW hT hq hc
  exact ⟨q, hq, hx, hprev, hW.atom oqWalkT_mem_store, runHolds_of hrd hW hc, t0, t1⟩

/-! ## A deeper iteration -/

theorem oqLoop0A_mem_slot {s : Oq} {a : Stmt}
    (h : a ∈ oqSlotT (.n oqQueries) (.n oqNLast) (.n oqX) 11) : a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

theorem oqLoop0A_mem_halves {s : Oq} {a : Stmt} (h : a ∈ halvesT (s.B / 2) (oqB0 + ·) (oqK1 s oqB0)) :
    a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

theorem oqLoop0A_mem_leaf {s : Oq} {a : Stmt}
    (h : a ∈ oqLeafT s (oqB0 + ·) (oqK1 s oqB0) (oqK2 s oqB0) (oqKL s oqB0 true)) : a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

theorem oqLoop0A_mem_pad {s : Oq} {a : Stmt} (h : a ∈ oqPadT (oqK2 s oqB0)) :
    a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

theorem oqLoop0A_mem_splits {s : Oq} {a : Stmt} (h : a ∈ oqSplitsT s oqB0 (oqS0 s)) :
    a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

theorem oqLoop0A_mem_dot {s : Oq} {a : Stmt}
    (h : a ∈ dotT (.n oqEqw) (oqD0 s) (oqLane (oqS0 s)) s.I) : a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

theorem oqLoop0A_mem_walk {s : Oq} {a : Stmt}
    (h : a ∈ oqWalkT s (.n 16) (.n 10) (oqPv s (oqA0 s)) (.n 12) (.n oqTabs) (.n oqCap)
      (.n oqFlags) true 0 (oqDig s oqB0 true) (oqK2 s oqB0) (oqA0 s) false) : a ∈ oqLoop0A s := by
  unfold oqLoop0A; simp only [List.mem_append]; tauto

/-- **A deeper iteration** (`base = 0`): its body, with `n_last = g^(n - 1)`, the records naming
positions, the split tables and its link `links·x = lk·g^k`, gives its path at index `k`, marked
`x`, the position `oqQueryW` reads off its frame. -/
theorem oqIter0_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {s : Oq} (hs : s.RowShape) (hb : s.base = 0)
    (hpd : s.pd = 6 * (s.pd / 6)) (hpd24 : s.pd ≤ 24) {cd n : ℕ} (hcd8 : cd ≤ 8)
    (hn1 : 1 ≤ n) (hn : n < 2 ^ 32)
    (hA : BlockOk rd σ (oqLoop0A s)) (hnl : σ (.n oqNLast) = gen ^ (n - 1))
    (hrecs : QueryRecsOk rd (σ (.n oqQueries)) n (s.pd + cd) cd)
    (hT : SplitTabs rd (σ (.n oqTabs))) {lk : E} {k : ℕ}
    (hlk : σ (.n oqLinks) * σ (.n oqX) = lk * gen ^ k) :
    ∃ slot : ℕ, PathAt s cd n rd (σ (.n oqCap)) (σ (.n oqFlags)) (σ (.n oqQueries))
      (σ (.n oqZeros)) lk (σ (.n oqEqw)) (σ (.n oqX)) k slot (oqQueryW s rd σ) := by
  have hsb : s.base ≠ 1 := by omega
  have hfo : 1 ≤ s.folds := by rcases hs with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  -- the slot
  obtain ⟨slot, hslot, hq16, hmark⟩ := oqSlot_sound hκ hrd hn1 hn
    (fun a ha ↦ hA.atom (oqLoop0A_mem_slot ha)) hnl
  -- the padding run and the leaf, its cells' top limbs zero
  obtain ⟨hpad, hz⟩ := oqPad_values (fun a ha ↦ hA.atom (oqLoop0A_mem_pad ha))
  have hLeaf : ∀ a, Stmt.atom a ∈ oqLeafT s (oqB0 + ·) (oqK1 s oqB0) (oqK2 s oqB0) (oqKL s oqB0 true) →
      a.Holds rd σ := fun a ha ↦ hA.atom (oqLoop0A_mem_leaf ha)
  have hHalves : ∀ a, Stmt.atom a ∈ halvesT (s.B / 2) (oqB0 + ·) (oqK1 s oqB0) → a.Holds rd σ := fun a ha ↦
    hA.atom (oqLoop0A_mem_halves ha)
  have hleaf : (σ (.n (oqOut s (oqKL s oqB0 true) (s.B - 1) 0)),
      σ (.n (oqOut s (oqKL s oqB0 true) (s.B - 1) 1))) =
        digestHalves (merkleLeafDigest (oqRow s oqB0 σ)) := by
    refine oqLeaf_sound hs hHalves hLeaf hpad hz (cs := oqCells s oqB0 σ) (by simp [oqCells])
      (fun j hj ↦ by simp [oqCells, List.getD_eq_getElem?_getD, hj]) ?_
    rw [cellsBytes_limbs]
    simp [oqRow, oqCells, List.flatMap_map]
  have htop := oqLeaf_tops hs hHalves hLeaf hpad hz
  have hdig1 : oqDig s oqB0 true + 1 = oqOut s (oqKL s oqB0 true) (s.B - 1) 1 := by
    simp only [oqDig, oqOut]; split_ifs <;> omega
  have hnode : NodeAt σ (oqDig s oqB0 true) (merkleLeafDigest (oqRow s oqB0 σ)) := by
    unfold NodeAt; rw [hdig1]; exact hleaf
  -- the fold
  have hval := fun {alphas : List E} (hal : alphas.length = s.folds) (hE : EqwAt rd (σ (.n oqEqw)) alphas) ↦
    oqFold_sound hsb hfo (fun a ha ↦ hA.atom (oqLoop0A_mem_splits ha))
      (fun a ha ↦ hA.atom (oqLoop0A_mem_dot ha)) htop hal hE
  have hfold : LoadHolds rd (σ (.n 16)) qFold (σ (.n (oqV0 s))) :=
    hA.atom (a := .load (.n (oqV0 s)) (.n 16) qFold) (by unfold oqLoop0A; simp)
  -- the walk
  have hW : BlockOk rd σ (oqWalkT s (.n 16) (.n 10) (oqPv s (oqA0 s)) (.n 12) (.n oqTabs)
      (.n oqCap) (.n oqFlags) true 0 (oqDig s oqB0 true) (oqK2 s oqB0) (oqA0 s) false) :=
    hA.mono fun a ha ↦ oqLoop0A_mem_walk ha
  obtain ⟨q, hq, hpos, hprev, hstore, hrun, t0, t1⟩ := oqWalk_sound hκ hrd (s := s) hpd hcd8 hW
    (hW.atom oqWalkT_mem_prev) hpad hz hT hslot hrecs hq16 hfold hnode
  have h10 : σ (.n 10) = σ (.n oqLinks) * σ (.n oqX) :=
    hA.atom (a := .mul (.n 10) (.n oqLinks) (.n oqX)) (by unfold oqLoop0A; simp)
  rw [h10, hlk, loadHolds_mul_gen_pow] at hprev hstore
  rw [Nat.add_zero] at hprev
  have hq64 : q < 2 ^ 64 := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num)
    (show s.pd + cd ≤ 64 by omega))
  have hx0 : LoadHolds rd (σ (.n 16)) 0 (eOfNat q) := by
    rw [hq16, loadHolds_mul_gen_pow, Nat.add_zero]; exact hpos
  have hw : oqQueryW s rd σ = (q, oqRow s oqB0 σ, oqSibsOf s.pd (oqA0 s) σ) := by
    unfold oqQueryW
    rw [recPos_of_load hq64 hx0]
  rw [hq16, loadHolds_mul_gen_pow, Nat.add_comm] at hfold
  refine ⟨slot, ?_⟩
  rw [hw]
  refine ⟨⟨hslot, hq, hpos, hmark, ?_, fun _ ↦ length_oqRow_rowLen hsb hfo _ _, oqSibsOf_length _ _ _,
    fun h1 ↦ absurd h1 (by omega)⟩, _, _, _, hprev, hstore, hfold, hrun, t0, t1⟩
  intro alphas hal hE
  have e : σ (.n (oqV0 s)) = qwFold s.base alphas (q, oqRow s oqB0 σ, oqSibsOf s.pd (oqA0 s) σ) := by
    rw [qwFold]
    exact hval hal (by simpa [FoldTabAt, hb] using hE)
  rw [← e]
  exact hfold

/-! ## A level-0 query -/

/-- **A level-0 query** (`base = 1`): a walk on the slot's record, marked `mark`, the row's call
having left the fold in the record (`L0RowOk`, the record's fold `v`), is a path at
the index `k + lo` of the links `lk`, the walk's link `lk·g^k`. -/
theorem oqPath1_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {sh : Oq}
    (hb1 : sh.base = 1) (hf6 : sh.folds = 6)
    (hpd : sh.pd = 6 * (sh.pd / 6)) (hpd24 : sh.pd ≤ 24) {cd n : ℕ} (hcd8 : cd ≤ 8)
    {query link prev tie tabs cap flags : V} {ld : Bool} {lo d0 pr A : ℕ} {pad : Bool}
    (hW : BlockOk rd σ (oqWalkT sh query link prev tie tabs cap flags ld lo d0 pr A pad))
    (hprev : LoadHolds rd (σ link) lo (σ prev))
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hT : SplitTabs rd (σ tabs)) {queries zeros eqw : E} {slot : ℕ} (hslot : slot < n)
    (hrecs : QueryRecsOk rd queries n (sh.pd + cd) cd)
    (hquery : σ query = queries * gen ^ slot)
    {mark : E} (hmark : LoadHolds rd queries (qMark + slot) mark) {v : E}
    (hv : LoadHolds rd (σ query) qFold v) {z : ℕ}
    (hz32 : z < zeroLanesCap) (hzeros : zeros = gen ^ z) {row : List K}
    (hrow : L0RowOk rd z eqw row (σ (.n d0)) (σ (.n (d0 + 1))) v) {lk : E} {k : ℕ}
    (hlk : σ link = lk * gen ^ k) :
    ∃ slot' : ℕ, PathAt sh cd n rd (σ cap) (σ flags) queries zeros lk eqw mark (k + lo) slot'
      (recPos rd (σ query), row, oqSibsOf sh.pd A σ) := by
  obtain ⟨hrl, hdig, hfv⟩ := hrow
  obtain ⟨q, hq, hpos, hprev, hstore, hrun, t0, t1⟩ := oqWalk_sound hκ hrd (s := sh) hpd
    hcd8 hW hprev hpad hz hT hslot hrecs hquery hv (row := row) hdig
  rw [hlk, loadHolds_mul_gen_pow] at hprev hstore
  rw [← Nat.add_assoc] at hstore
  have hq64 : q < 2 ^ 64 := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num)
    (show sh.pd + cd ≤ 64 by omega))
  rw [recPos_of_load hq64 (by rw [hquery, loadHolds_mul_gen_pow, Nat.add_zero]; exact hpos)]
  rw [hquery, loadHolds_mul_gen_pow, Nat.add_comm] at hv
  refine ⟨slot, ⟨hslot, hq, hpos, hmark, ?_, ?_,
    oqSibsOf_length _ _ _, fun _ ↦ ⟨z, hz32, hzeros, by rw [hrl, hf6]; rfl⟩⟩, _, _, _, hprev, hstore, hv, hrun,
    t0, t1⟩
  · intro alphas hal hE
    have e : v = qwFold sh.base alphas (q, row, oqSibsOf sh.pd A σ) := by
      rw [hfv alphas (by rw [hal, hf6]) (hb1 ▸ hE), qwFold, hb1, baseIndex_one, hal, hf6]
    rw [← e]
    exact hv
  · exact fun h ↦ absurd hb1 h

/-! ## The paths of a level -/

/-- **Paths at the indices below `D` of `links`, whose first cell is `0`, are a level's paths**:
with one list of slots, every path opens its slot's query, path `k`'s marked `mark k`, the first
lands on its cap leaf, and each later one is tied to the one before it or at its position with its
fold. -/
theorem paths_assemble {sh : Oq} {cd n : ℕ} {rd : Reader}
    {capL flagsL queries zeros links eqw : E} {mark : ℕ → E} {ws : List QW}
    (h0 : LoadHolds rd links 0 0)
    (hall : ∀ k < ws.length, ∃ slot : ℕ,
      PathAt sh cd n rd capL flagsL queries zeros links eqw (mark k) k slot (ws.getD k default)) :
    ∃ slots : List ℕ, slots.length = ws.length ∧
      (0 < ws.length → CapPinned rd sh.pd capL flagsL (ws.getD 0 default)) ∧
      (∀ k < ws.length, PathOpens sh cd n rd queries zeros eqw (mark k)
        (slots.getD k 0) (ws.getD k default)) ∧
      ∀ k, k + 1 < ws.length →
        PathTied rd sh.pd capL flagsL (ws.getD k default) (ws.getD (k + 1) default) ∨
          SameAt (ws.getD k default) (ws.getD (k + 1) default) ∧
            ∀ alphas : List E, alphas.length = sh.folds → FoldTabAt rd sh.base eqw alphas →
              qwFold sh.base alphas (ws.getD (k + 1) default) =
                qwFold sh.base alphas (ws.getD k default) := by
  choose! sl hsl using hall
  have hget : ∀ k < ws.length, ((List.range ws.length).map sl).getD k 0 = sl k := fun k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  refine ⟨(List.range ws.length).map sl, by simp, fun hD ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨-, prev, p, f, hprev, -, -, -, hcap, -⟩ := hsl 0 hD
    exact hcap (loadHolds_unique hprev h0)
  · rw [hget k hk]; exact (hsl k hk).1
  · obtain ⟨ho, -, p, f, -, hp, hf, hrun, -, -⟩ := hsl k (by omega)
    obtain ⟨ho', prev', -, f', hprev', -, hf', -, -, htie⟩ := hsl (k + 1) hk
    obtain rfl : prev' = p := loadHolds_unique hprev' hp
    rcases htie _ _ ho.2.1 ho.2.2.2.2.2.2.1 hrun with ht | ⟨hs, he⟩
    · exact Or.inl ht
    · refine Or.inr ⟨hs, fun alphas hal hE ↦ ?_⟩
      rw [loadHolds_unique (ho'.2.2.2.2.1 alphas hal hE) hf',
        loadHolds_unique (ho.2.2.2.2.1 alphas hal hE) hf]
      exact he

end
end LeanVM.Guest.B1
