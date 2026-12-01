module

public import X86.Auto.ViewFn
public import X86.Pilot.STHLvKit

/-!
# The hints as views

A `Hints` (`aggregation::hints`, `Vec<(String, Vec<Vec<E>>)>`) owned through `&mut`: its 24-byte header an owned
cell, its blocks (`hBlksOf`: the entries' vector, each name, each stream, each stream entry) cells that move with the
memory (`hintsCells d v hs`, those holding bytes). `HintsV d own ro v hs`: the owned cells, the hints' cells and the
read-only cells separated, the hints at `v` holding the streams `hs` (`HintsAt`).

Three rules move the views, each giving every cell it misses unchanged (`SameOn`):
- `HintsV.leaf` (`leafC`): a change inside owned cells that miss the header, the hints' registry entries kept;
- `HintsV.fresh`: the same with a fresh block (`malloc`), which joins the owned cells last;
- `HintsV.push`: a push (`HintsEff`) moving the last owned cell (the entry's block) into the hints, which may move or
  free their blocks.
`HintsV.turn` is a loop turn: `malloc`, writes, `Hints::push`, back to the same owned cells.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit
open X86.Pilot.ADCallees (Strm HintsAt hBlksOf InAny)

@[expose] public section

/-- The hints' blocks at `d` that hold bytes. -/
def hintsCells (d : DataMem) (v : BitVec 64) (hs : List Strm) : List Rng :=
  (hBlksOf d v hs).filter fun b => b.2 != 0

/-- A byte of the hints' blocks. -/
abbrev InHints (d : DataMem) (v : BitVec 64) (hs : List Strm) (a : BitVec 64) : Prop := InAny (hBlksOf d v hs) a

section
variable {d d' : DataMem} {v : BitVec 64} {hs : List Strm}

theorem mem_hintsCells {c : Rng} : c ∈ hintsCells d v hs ↔ c ∈ hBlksOf d v hs ∧ c.2 ≠ 0 := by
  simp [hintsCells]

theorem inHints_cells {a : BitVec 64} (ha : InHints d v hs a) : ∃ c ∈ hintsCells d v hs, In c a := by
  obtain ⟨b, hb, hq⟩ := ha
  refine ⟨b, mem_hintsCells.mpr ⟨hb, fun h0 => ?_⟩, hq⟩
  unfold InRange at hq
  omega

/-- Ranges apart where both are nonempty (`ADCallees.Sep`), from their nonempty ones' cells apart. -/
theorem adSep_of {L : List Rng} (h : (L.filter fun b => b.2 != 0).Pairwise Ap) : ADCallees.Sep L :=
  (List.pairwise_filter.mp h).imp fun hab ha hb =>
    (hab (by simpa using ha) (by simpa using hb)).apart (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)

theorem cells_of_adSep {L : List Rng} (h : ADCallees.Sep L) : (L.filter fun b => b.2 != 0).Pairwise Ap :=
  List.pairwise_filter.mpr (h.imp fun hab ha hb => .inr (.inr (hab (by simpa using ha) (by simpa using hb))))

/-- A middle segment's empty ranges put back. -/
theorem adSep_unfilter {A H C : List Rng} (h : ADCallees.Sep (A ++ H.filter (fun b => b.2 != 0) ++ C)) :
    ADCallees.Sep (A ++ H ++ C) := by
  have e : (A ++ H.filter (fun b => b.2 != 0) ++ C).filter (fun b => b.2 != 0) =
      (A ++ H ++ C).filter (fun b => b.2 != 0) := by
    simp only [List.filter_append, List.filter_filter, Bool.and_self]
  have h1 := cells_of_adSep h
  rw [e] at h1
  exact adSep_of h1

theorem All2.wInApp {L X F : List Rng} {I : List Nat} (h : All2 (WIn L) I F) : All2 (WIn (L ++ X)) I F := by
  induction h with
  | nil => exact .nil
  | cons hw _ ih => exact .cons (wIn_append hw) ih

theorem All2.idx_lt {L F : List Rng} {I : List Nat} (h : All2 (WIn L) I F) : ∀ i ∈ I, i < L.length := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons hw _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨_, hc, -⟩ := hw
      exact (List.getElem?_eq_some_iff.mp hc).1
    · exact ih i hi

/-- A pointwise relation from its pairs at each index. -/
theorem all2_of_get {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β} (_ : l1.length = l2.length), (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
      R l1[i] l2[i]) → All2 R l1 l2
  | [], [], _, _ => .nil
  | _ :: _, [], e, _ => nomatch e
  | [], _ :: _, e, _ => nomatch e
  | a :: l1, b :: l2, e, h => .cons (h 0 (by simp) (by simp)) (all2_of_get (by simpa using e) fun i h1 h2 =>
      h (i + 1) (by simpa using h1) (by simpa using h2))

/-- A list's suffix matched into itself. -/
theorem all2_suffix (L C : List Rng) : All2 (WIn (L ++ C)) ((List.range C.length).map (L.length + ·)) C :=
  all2_of_get (by simp) fun i h1 h2 => ⟨C[i], by
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem h2], wi_refl _⟩

/-- A matching into a list's suffix, shifted. -/
theorem All2.shift {X L C : List Rng} {J : List Nat} (h : All2 (WIn L) J C) :
    All2 (WIn (X ++ L)) (J.map (X.length + ·)) C := by
  induction h with
  | nil => exact .nil
  | cons hw _ ih =>
    obtain ⟨c, hc, hw⟩ := hw
    refine .cons ⟨c, ?_, hw⟩ ih
    show (X ++ L)[X.length + _]? = some c
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hc

end

section
variable [AllocModel] {d d' : DataMem} {own ro F : List Rng} {v : BitVec 64} {hs : List Strm}

/-- Owned cells permuted. -/
theorem Sep.perm {own' : List Rng} (p : own.Perm own') (h : Sep d own ro) : Sep d own' ro :=
  have hm : ∀ c, c ∈ own' ++ ro → c ∈ own ++ ro := fun _ hc => (p.append_right ro).mem_iff.mpr hc
  ⟨fun _ hc => h.map _ (hm _ hc), fun _ hc => h.nw _ (hm _ hc), fun _ hc => h.reg _ (hm _ hc),
    (p.pairwise_iff fun h => ap_symm h).mp h.pw, fun x hx y hy => h.ro x (p.mem_iff.mpr hx) y hy⟩

/-- Owned cells as `ADCallees.Sep` with the registry last. -/
theorem adSep_reg {L : List Rng} (h : Sep d L []) : ADCallees.Sep (L ++ [(base, size)]) :=
  List.pairwise_append.mpr ⟨h.pw.imp fun hab ha hb => hab.apart (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb),
    List.pairwise_singleton _ _, fun a ha b hb _ _ => by
      rw [List.mem_singleton.mp hb]
      exact h.reg a (by simp [ha])⟩

/-- A byte of a cell at an index outside `I` is in none of the cells matched into `I`. -/
theorem Sep.notMatched (h : Sep d own ro) {I : List Nat} (hF : All2 (WIn own) I F) {j : Nat} {c : Rng}
    (hc : (own ++ ro)[j]? = some c) (hj : j ∉ I) {a : BitVec 64} (ha : In c a) : ¬ ∃ f ∈ F, In f a :=
  fun ⟨f, hf, h'⟩ => by
    obtain ⟨i, hi, ⟨X, hX, hw⟩⟩ := forall₂_mem hF hf
    have hXn := h.nw X (mem_own hX)
    exact not_in_ap (h.ap_idx hX hc fun e => hj (e ▸ hi)) hXn (h.nw c (List.mem_of_getElem? hc)) (in_wi hw hXn h') ha

/-- **The hints at `v` holding `hs`** among separated cells: the owned cells (the header among them), the hints'
cells, the read-only cells. -/
structure HintsV (d : DataMem) (own ro : List Rng) (v : BitVec 64) (hs : List Strm) : Prop where
  sep : Sep d (own ++ hintsCells d v hs) ro
  hat : HintsAt d v hs

/-- **A callee's hints views from the caller's**: its owned cells matched into the caller's owned cells (`I`,
injectively), its read-only cells into the caller's read-only cells (`J`). -/
theorem HintsV.sub (hV : HintsV d own ro v hs) {own' ro' : List Rng} {I J : List Nat} (hI : I.Nodup)
    (ho : All2 (WIn own) I own') (hr : All2 (WIn ro) J ro') : HintsV d own' ro' v hs := by
  have hlt := All2.idx_lt ho
  refine ⟨hV.sep.sub (I := I ++ (List.range (hintsCells d v hs).length).map (own.length + ·))
    (J := J.map ((own ++ hintsCells d v hs).length + ·)) ?_ (All2.append (All2.wInApp ho) (all2_suffix _ _))
    (All2.shift hr) ?_, hV.hat⟩
  · refine List.nodup_append.mpr ⟨hI, List.pairwise_map.mpr (List.nodup_range.imp fun h e =>
      h (Nat.add_left_cancel e)), fun a ha b hb e => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hb
    have := hlt a ha
    omega
  · intro j hj hI'
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hj
    rcases List.mem_append.mp hI' with h | h
    · have := hlt _ h
      simp only [List.length_append] at this
      omega
    · obtain ⟨k', hk', e⟩ := List.mem_map.mp h
      have := List.mem_range.mp hk'
      simp only [List.length_append] at e
      omega

/-- **The hints through a change** that keeps their header's bytes, their cells' bytes and their registry entries. -/
theorem hintsAt_keep (hat : HintsAt d v hs) (hpw : (hintsCells d v hs).Pairwise Ap) (hh : SameOn d d' (v, 24))
    (hc : ∀ c ∈ hintsCells d v hs, SameOn d d' c ∧ live d' c.1 = live d c.1) :
    HintsAt d' v hs ∧ hintsCells d' v hs = hintsCells d v hs := by
  obtain ⟨h1, h2⟩ := STHPush.hints_keep hat (adSep_of hpw) (fun k hk => hh _ (in_off v hk)) fun r hr h0 => by
    obtain ⟨hs', hl⟩ := hc r (mem_hintsCells.mpr ⟨hr, h0⟩)
    exact ⟨fun k hk => hs' _ (in_off r.1 hk), hl⟩
  exact ⟨h1, by unfold hintsCells; rw [h2]⟩

/-- **A change inside owned cells `I`** missing the header (owned cell `iH`), every registry entry kept: the views at
the new memory (the hints' cells the same), every other owned cell and every read-only cell unchanged. -/
theorem HintsV.leaf (hV : HintsV d own ro v hs) (he : Eff d d' F) {I : List Nat} (hF : All2 (WIn own) I F)
    {iH : Nat} (hH : own[iH]? = some (v, 24)) (hiH : iH ∉ I) (hlv : ∀ q, live d q ≠ none → live d' q = live d q) :
    HintsV d' own ro v hs ∧ hintsCells d' v hs = hintsCells d v hs ∧
      (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  obtain ⟨hS, hk, hr⟩ := hV.sep.frame he (All2.wInApp hF)
  have hlt := All2.idx_lt hF
  have hown : ∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c := fun i c hc hi =>
    hk i c (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc) hi
  have hcell : ∀ c ∈ hintsCells d v hs, SameOn d d' c := fun c hc => by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
    refine hk (own.length + j) c ?_ fun hI => ?_
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, e]
    · have := hlt _ hI
      omega
  have hpw := (List.pairwise_append.mp hV.sep.pw).2.1
  obtain ⟨ha, hc⟩ := hintsAt_keep hV.hat hpw (hown iH _ hH hiH) fun c hc' => ⟨hcell c hc', hlv c.1 (by
    have := (STHLv.blks_live hV.hat c (mem_hintsCells.mp hc').1 (mem_hintsCells.mp hc').2).2.2.2
    rw [this]
    exact Option.some_ne_none _)⟩
  exact ⟨⟨by rw [hc]; exact hS, ha⟩, hc, hown, hr⟩

/-- `HintsV.leaf` for a leaf: its writes inside owned cells `I`, data memory kept. -/
theorem HintsV.leafC (hV : HintsV d own ro v hs) {I : List Nat} (hF : All2 (WIn own) I F)
    (hso : SameOutside d d' fun a => ∃ c ∈ F, In c a) (hk : Kept d d') {iH : Nat} (hH : own[iH]? = some (v, 24))
    (hiH : iH ∉ I) :
    HintsV d' own ro v hs ∧ hintsCells d' v hs = hintsCells d v hs ∧
      (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  have hfoot := hV.sep.foot (All2.wInApp hF)
  have hl := MallocKit.live_eq hso fun i hi ⟨c, hc, h⟩ =>
    not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h (DispatchKit.inRange_self base_nw hi)
  exact hV.leaf ⟨hso.mono fun _ h => .inl h, hk⟩ hF hH hiH fun q _ => hl q

/-- **A fresh block** (`malloc`'s) joins the owned cells last; its window inside owned cells `I`. -/
theorem HintsV.fresh (hV : HintsV d own ro v hs) (he : Eff d d' F) {I : List Nat} (hF : All2 (WIn own) I F)
    {iH : Nat} (hH : own[iH]? = some (v, 24)) (hiH : iH ∉ I) {p : BitVec 64} {n : Nat} (hf : Fresh d d' p n)
    (ha : Adds d d' p n) :
    HintsV d' (own ++ [(p, n)]) ro v hs ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧
      ∀ c ∈ ro, SameOn d d' c := by
  obtain ⟨hV', hc, hk, hr⟩ := hV.leaf he hF hH hiH fun q hq => ha.keep q fun e => hq (by rw [e]; exact ha.was)
  have hS : Sep d' (own ++ hintsCells d v hs) ro := by rw [← hc]; exact hV'.sep
  refine ⟨⟨Sep.perm ?_ (hV.sep.fresh hS hf), hV'.hat⟩, hk, hr⟩
  rw [hc, List.append_assoc, List.append_assoc]
  exact List.perm_append_comm.append_left own

end

end

end X86.Auto.V
