module

public import X86.Auto.HintsV

/-!
# A push's effect on the hints' views

`HintsEff d d' v hs B F hs'`: what `Hints::push` (and any callee that pushes onto the hints) does to the hints at `v`
(streams `hs` before, `hs'` after), the block `B` (the entry's) moved into them, its other writes inside the cells
`F`. `HintsV.push` crosses it: the views come back without `B`, every other owned cell (outside the matching `I`) and
every read-only cell unchanged. `HintsV.turn`: `malloc`, writes, a push, as one loop turn.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit
open X86.Pilot.ADCallees (Strm HintsAt hBlksOf InAny)

@[expose] public section

section
variable [AllocModel] {d d' : DataMem} {own ro F : List Rng} {v : BitVec 64} {hs hs' : List Strm} {B : Rng}

/-- **How the hints at `v` moved** from `d` to `d'` (streams `hs` to `hs'`, the block `B` moved into them, the cells
`F` written besides): every byte outside the header, the old blocks, `B`, `F`, the registry and bytes not data memory
unchanged; each new cell's bytes the old blocks', `B`'s or not data memory; data memory and registry entries outside
the old blocks kept. It composes (`HintsMov.trans`, `HintsMov.eff`): a function's effect on hints it pushes
onto. -/
structure HintsMov (d d' : DataMem) (v : BitVec 64) (hs : List Strm) (B : Rng) (F : List Rng) (hs' : List Strm) :
    Prop where
  same : SameOutside d d' fun a => In (v, 24) a ∨ InHints d v hs a ∨ In B a ∨ (∃ c ∈ F, In c a) ∨
    InRange base size a ∨ d.get? a = none
  new : ∀ r ∈ hintsCells d' v hs', ∀ i < r.2, InHints d v hs (r.1 + BitVec.ofNat 64 i) ∨
    In B (r.1 + BitVec.ofNat 64 i) ∨ d.get? (r.1 + BitVec.ofNat 64 i) = none
  kept : ∀ a, ¬ InHints d v hs a → (d.get? a).isSome → (d'.get? a).isSome
  live : ∀ a, (d.get? a).isSome → ¬ InHints d v hs a → live d' a = live d a

/-- **A push's effect** on the hints at `v`: the hints at `d'` hold `hs'`, their blocks apart, moved as `HintsMov`
says. -/
structure HintsEff (d d' : DataMem) (v : BitVec 64) (hs : List Strm) (B : Rng) (F : List Rng) (hs' : List Strm) :
    Prop where
  hat : HintsAt d' v hs'
  sep : ADCallees.Sep (hBlksOf d' v hs')
  mov : HintsMov d d' v hs B F hs'

/-- A cell whose bytes are data memory outside the old blocks and `B` is apart from every new cell. -/
theorem HintsEff.apNew (he : HintsEff d d' v hs B F hs') {c : Rng} (hcn : NoWrap c.1 c.2)
    (hc : ∀ a, In c a → ¬ InHints d v hs a ∧ ¬ In B a ∧ (d.get? a).isSome) {b : Rng}
    (hb : b ∈ hintsCells d' v hs') : Ap c b := by
  obtain ⟨hb, hb0⟩ := mem_hintsCells.mp hb
  by_cases h0 : c.2 = 0
  · exact .inl h0
  refine .inr (.inr (apart_of_out hcn (by omega) (by omega) fun i hi h => ?_))
  obtain ⟨h1, h2, h3⟩ := hc _ h
  rcases he.mov.new b (mem_hintsCells.mpr ⟨hb, hb0⟩) i hi with h' | h' | h'
  · exact h1 h'
  · exact h2 h'
  · rw [h'] at h3
    cases h3

/-- **Across a push** moving the last owned cell `B` into the hints, writing the header and the cells `F` (matched
into the owned cells `I`): the views at the new memory without `B`, every other owned cell and every read-only cell
unchanged. -/
theorem HintsV.push (hV : HintsV d (own ++ [B]) ro v hs) (he : HintsEff d d' v hs B F hs') {I : List Nat}
    (hF : All2 (WIn own) I ((v, 24) :: F)) :
    HintsV d' own ro v hs' ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  have hS := hV.sep
  have hpw := hS.pw
  rw [List.pairwise_append, List.pairwise_append] at hpw
  obtain ⟨⟨pO, -, pOB⟩, -, pLC⟩ := hpw
  have hmem : ∀ c, c ∈ own ∨ c ∈ ro → c ∈ own ++ [B] ++ hintsCells d v hs ++ ro := fun c hc => by
    rcases hc with hc | hc <;> simp [hc]
  -- every owned or read-only cell is apart from `B` and the old cells
  have hap : ∀ c, c ∈ own ∨ c ∈ ro → ∀ x, x = B ∨ x ∈ hintsCells d v hs → Ap c x := fun c hc x hx => by
    rcases hc with hc | hc
    · rcases hx with rfl | hx
      · exact pOB c hc _ (List.mem_singleton_self _)
      · exact pLC c (List.mem_append_left _ hc) x hx
    · refine ap_symm (hS.ro x ?_ c hc)
      rcases hx with rfl | hx
      · simp
      · simp [hx]
  have hout : ∀ c, c ∈ own ∨ c ∈ ro → ∀ a, In c a → ¬ InHints d v hs a ∧ ¬ In B a ∧ (d.get? a).isSome :=
    fun c hc a ha => by
      have hcn := hS.nw c (hmem c hc)
      refine ⟨fun h => ?_, fun h => ?_, mapped_at (hS.map c (hmem c hc)) hcn ha⟩
      · obtain ⟨b, hb, h'⟩ := inHints_cells h
        exact not_in_ap (hap c hc b (.inr hb)) hcn (hS.nw b (by simp [hb])) ha h'
      · exact not_in_ap (hap c hc B (.inl rfl)) hcn (hS.nw B (by simp)) ha h
  -- a byte of such a cell (an owned one outside `I`) is in none of the written cells
  have hS0 : Sep d own [] := (Sep.pre (Sep.pre hS))
  have hnot : ∀ c, (∃ i, own[i]? = some c ∧ i ∉ I) ∨ c ∈ ro → ∀ a, In c a → ¬ ∃ f ∈ (v, 24) :: F, In f a :=
    fun c hc a ha => by
      rcases hc with ⟨i, hi, hiI⟩ | hc
      · exact hS0.notMatched hF (j := i) (by rw [List.append_nil]; exact hi) hiI ha
      · intro ⟨f, hf, h'⟩
        obtain ⟨_, _, ⟨X, hX, hw⟩⟩ := forall₂_mem hF hf
        have hXo := List.mem_of_getElem? hX
        have hXn := hS.nw X (hmem X (.inl hXo))
        exact not_in_ap (hS.ro X (by simp [hXo]) c hc) hXn (hS.nw c (hmem c (.inr hc))) (in_wi hw hXn h') ha
  have hsame : ∀ c, (∃ i, own[i]? = some c ∧ i ∉ I) ∨ c ∈ ro → SameOn d d' c := fun c hc a ha => by
    have hc' : c ∈ own ∨ c ∈ ro := by
      rcases hc with ⟨i, hi, -⟩ | hc
      · exact .inl (List.mem_of_getElem? hi)
      · exact .inr hc
    obtain ⟨h1, h2, h3⟩ := hout c hc' a ha
    have h4 := hnot c hc a ha
    refine he.mov.same a fun h => ?_
    rcases h with h | h | h | ⟨f, hf, h⟩ | h | h
    · exact h4 ⟨_, List.mem_cons_self .., h⟩
    · exact h1 h
    · exact h2 h
    · exact h4 ⟨f, List.mem_cons_of_mem _ hf, h⟩
    · exact not_in_apart (hS.nw c (hmem c hc')) base_nw (hS.reg c (hmem c hc')) ha h
    · rw [h] at h3
      cases h3
  -- the new cells
  have hnew : ∀ b ∈ hintsCells d' v hs', Mapped d' b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size :=
    fun b hb => by
      obtain ⟨hb, hb0⟩ := mem_hintsCells.mp hb
      obtain ⟨n1, m1, a1, -⟩ := STHLv.blks_live he.hat b hb hb0
      exact ⟨m1, n1, a1⟩
  have hold : ∀ c, c ∈ own ∨ c ∈ ro → Mapped d' c.1 c.2 := fun c hc i hi => by
    have hcn := hS.nw c (hmem c hc)
    have ha := DispatchKit.inRange_self hcn hi
    exact he.mov.kept _ (hout c hc _ ha).1 (hS.map c (hmem c hc) i hi)
  have hcase : ∀ c ∈ own ++ hintsCells d' v hs' ++ ro, (c ∈ own ∨ c ∈ ro) ∨ c ∈ hintsCells d' v hs' := fun c hc => by
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact .inl (.inl hc)
    · exact .inr hc
    · exact .inl (.inr hc)
  refine ⟨⟨⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, List.pairwise_append.mpr ⟨pO,
    cells_of_adSep he.sep,
    fun c hc b hb => he.apNew (hS.nw c (hmem c (.inl hc))) (hout c (.inl hc)) hb⟩, fun x hx y hy => ?_⟩, he.hat⟩,
    fun i c hc hi => hsame c (.inl ⟨i, hc, hi⟩), fun c hc => hsame c (.inr hc)⟩
  · rcases hcase c hc with hc | hc
    · exact hold c hc
    · exact (hnew c hc).1
  · rcases hcase c hc with hc | hc
    · exact hS.nw c (hmem c hc)
    · exact (hnew c hc).2.1
  · rcases hcase c hc with hc | hc
    · exact hS.reg c (hmem c hc)
    · exact (hnew c hc).2.2
  · rcases List.mem_append.mp hx with hx | hx
    · exact hS.ro x (by simp [hx]) y hy
    · exact ap_symm (he.apNew (hS.nw y (hmem y (.inr hy))) (hout y (.inr hy)) hx)

/-- **A loop turn**: `malloc` (its window inside owned cells `I0`, a fresh block), writes inside owned cells `I1`
and the block, a push moving the block into the hints (its window inside owned cells `I2`): the hints' views at the
turn's start come back at its end, holding the streams pushed. -/
theorem HintsV.turn {d1 d2 d3 : DataMem} {F0 F1 F2 : List Rng} {I0 I1 I2 : List Nat} {iH : Nat} {p : BitVec 64}
    {n : Nat} (hV : HintsV d own ro v hs) (hH : own[iH]? = some (v, 24))
    (he0 : Eff d d1 F0) (hF0 : All2 (WIn own) I0 F0) (h0 : iH ∉ I0) (hf : Fresh d d1 p n) (ha : Adds d d1 p n)
    (hs1 : SameOutside d1 d2 fun a => ∃ c ∈ F1, In c a) (hk1 : Kept d1 d2)
    (hF1 : All2 (WIn (own ++ [(p, n)])) I1 F1) (h1 : iH ∉ I1)
    (he2 : HintsEff d2 d3 v hs (p, n) F2 hs') (hF2 : All2 (WIn own) I2 ((v, 24) :: F2)) :
    HintsV d3 own ro v hs' := by
  obtain ⟨hV1, -, -⟩ := hV.fresh he0 hF0 hH h0 hf ha
  have hH' : (own ++ [(p, n)])[iH]? = some (v, 24) := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hH).1]
    exact hH
  obtain ⟨hV2, -, -, -⟩ := hV1.leafC hF1 hs1 hk1 hH' h1
  exact (hV2.push he2 hF2).1

end

end

end X86.Auto.V
