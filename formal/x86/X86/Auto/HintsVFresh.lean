module

public import X86.Auto.HintsVMov

/-!
# Freshness as an allocator gives it, for the hints' loops

An abstract allocator may hand out a freed cell, so a block `malloc` returns inside a loop is not unmapped at the
function's entry: its bytes are the hints' old cells' there or not data memory (`HintsMov.freshOld`, from the move
since the entry). `HintsMov.trans'` (`HintsMov.trans` with that freshness), `HintsV.turnMov'` (`HintsV.turnMov` with no
freshness hypothesis), `HintsMov.mono'` (drop written cells of a fresh block), `HintsMov.outerB` (a push's block in
the call's dirty ranges), `Eff.trans` (two effects in a row).
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit
open X86.Pilot.ADCallees (Strm HintsAt hBlksOf InAny)

@[expose] public section

section
variable [AllocModel] {d1 d2 d3 : DataMem} {F G : List Rng} {v : BitVec 64} {hs hs' hs'' : List Strm} {B B' : Rng}

/-- **Two effects in a row.** -/
theorem Eff.trans (h1 : Eff d1 d2 F) (h2 : Eff d2 d3 G) : Eff d1 d3 (F ++ G) := by
  refine ⟨fun a ha => ?_, h1.kept.trans h2.kept⟩
  have e1 : d2.get? a = d1.get? a := h1.same a fun h => ha (by
    rcases h with ⟨c, hc, h⟩ | h | h
    · exact .inl ⟨c, List.mem_append_left _ hc, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h))
  rw [← e1]
  refine h2.same a fun h => ha ?_
  rcases h with ⟨c, hc, h⟩ | h | h
  · exact .inl ⟨c, List.mem_append_right _ hc, h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (by rw [← e1]; exact h))

/-- `HintsMov.mono` that drops written cells whose bytes were not data memory at the start or were the hints' old
cells (a loop's fresh block, written before it is pushed). -/
theorem HintsMov.mono' (h : HintsMov d1 d2 v hs B F hs') {F' : List Rng}
    (hF : ∀ a, (∃ c ∈ F, In c a) → (∃ c ∈ F', In c a) ∨ InHints d1 v hs a ∨ d1.get? a = none) :
    HintsMov d1 d2 v hs B F' hs' :=
  ⟨h.same.mono fun a ha => by
    rcases ha with h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rcases hF a h with h | h | h
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h)))), h.new, h.kept, h.live⟩

/-- `HintsMov.outer` for a push whose block `B` stays outside `J` but inside the call's dirty ranges `R`. -/
theorem HintsMov.outerB {J : List (BitVec 64 × Nat)} {R : BitVec 64 → Prop} {W : Rng}
    (h : HintsMov d1 d2 v hs B [W] hs') (hH : ∀ a, In (v, 24) a → InOuter J a)
    (hI : ∀ a, InHints d1 v hs a → InOuter J a) (hB : ∀ a, In B a → InOuter J a ∨ R a) :
    SameOutside d1 d2 (fun a => In W a ∨ InRange base size a ∨ d1.get? a = none ∨ InOuter J a ∨ R a) ∧
      ∀ a, ¬ InOuter J a → (d1.get? a).isSome → (d2.get? a).isSome := by
  refine ⟨h.same.mono fun a ha => ?_, fun a ha => h.kept a fun h' => ha (hI a h')⟩
  rcases ha with h' | h' | h' | ⟨c, hc, h'⟩ | h' | h'
  · exact .inr (.inr (.inr (.inl (hH a h'))))
  · exact .inr (.inr (.inr (.inl (hI a h'))))
  · rcases hB a h' with h'' | h''
    · exact .inr (.inr (.inr (.inl h'')))
    · exact .inr (.inr (.inr (.inr h'')))
  · rw [List.mem_singleton.mp hc] at h'
    exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))


/-- **Two moves in a row**, nothing moved in by the first, the second's block fresh as `malloc`'s. -/
theorem HintsMov.trans' (h1 : HintsMov d1 d2 v hs B F hs') (h2 : HintsMov d2 d3 v hs' B' G hs'')
    (hB : ∀ a, ¬ In B a) (hB' : ∀ a, In B' a → InHints d1 v hs a ∨ d1.get? a = none) :
    HintsMov d1 d3 v hs B (F ++ G) hs'' := by
  have hk : ∀ a, ¬ InHints d1 v hs a → (d1.get? a).isSome →
      ¬ InHints d2 v hs' a ∧ ¬ In B' a ∧ (d2.get? a).isSome := fun a h1' h3 => by
    refine ⟨fun h => ?_, fun h => ?_, h1.kept a h1' h3⟩
    · rcases h1.inNew h with h | h | h
      · exact h1' h
      · exact hB a h
      · rw [h] at h3
        cases h3
    · rcases hB' a h with h | h
      · exact h1' h
      · rw [h] at h3
        cases h3
  refine ⟨fun a ha => ?_, fun r hr i hi => ?_, fun a h1' h3 => ?_, fun a h3 h1' => ?_⟩
  · have e1 : d2.get? a = d1.get? a := h1.same a fun h => ha (by
      rcases h with h | h | h | ⟨c, hc, h⟩ | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl ⟨c, List.mem_append_left _ hc, h⟩)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr h)))))
    rw [← e1]
    refine h2.same a fun h => ha ?_
    rcases h with h | h | h | ⟨c, hc, h⟩ | h | h
    · exact .inl h
    · rcases h1.inNew h with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact (hB' a h).elim (fun h' => .inr (.inl h')) fun h' => .inr (.inr (.inr (.inr (.inr h'))))
    · exact .inr (.inr (.inr (.inl ⟨c, List.mem_append_right _ hc, h⟩)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (by rw [← e1]; exact h)))))
  · rcases h2.new r hr i hi with h | h | h
    · exact h1.inNew h
    · exact (hB' _ h).elim .inl fun h' => .inr (.inr h')
    · by_cases hh : InHints d1 v hs (r.1 + BitVec.ofNat 64 i)
      · exact .inl hh
      cases hx : d1.get? (r.1 + BitVec.ofNat 64 i) with
      | none => exact .inr (.inr rfl)
      | some _ =>
        have := h1.kept _ hh (by rw [hx]; rfl)
        rw [h] at this
        cases this
  · obtain ⟨g1, -, g3⟩ := hk a h1' h3
    exact h2.kept a g1 g3
  · obtain ⟨g1, -, g3⟩ := hk a h1' h3
    rw [h2.live a g3 g1, h1.live a h3 h1']

/-- **A byte not data memory after a move** (`malloc`'s fresh block) was the hints' old cells' or not data memory at
the move's start. -/
theorem HintsMov.freshOld (h : HintsMov d1 d2 v hs B F hs') {a : BitVec 64} (ha : d2.get? a = none) :
    InHints d1 v hs a ∨ d1.get? a = none := by
  by_cases hh : InHints d1 v hs a
  · exact .inl hh
  cases hx : d1.get? a with
  | none => exact .inr rfl
  | some _ =>
    have := h.kept a hh (by rw [hx]; rfl)
    rw [ha] at this
    cases this

end

section
variable [AllocModel] {d d1 d2 d3 : DataMem} {own ro : List Rng} {v : BitVec 64} {hs hs' : List Strm}

/-- **`HintsV.turnMov` with `malloc`'s freshness alone**: the block's bytes need not be unmapped at the entry `d0`. -/
theorem HintsV.turnMov' {d0 : DataMem} {hs0 : List Strm} {Fm F0 F1 F2 : List Rng} {I0 I1 I2 : List Nat}
    {iH : Nat} {p : BitVec 64} {n : Nat} (hV : HintsV d own ro v hs) (hM : HintsMov d0 d v hs0 (base, 0) Fm hs)
    (hH : own[iH]? = some (v, 24))
    (he0 : Eff d d1 F0) (hF0 : All2 (WIn own) I0 F0) (h0 : iH ∉ I0) (hf : Fresh d d1 p n) (hn : 0 < n)
    (ha : Adds d d1 p n)
    (hs1 : SameOutside d1 d2 fun a => ∃ c ∈ F1, In c a) (hk1 : Kept d1 d2)
    (hF1 : All2 (WIn (own ++ [(p, n)])) I1 F1) (h1 : iH ∉ I1)
    (he2 : HintsEff d2 d3 v hs (p, n) F2 hs') (hF2 : All2 (WIn own) I2 ((v, 24) :: F2)) :
    HintsV d3 own ro v hs' ∧ HintsMov d0 d3 v hs0 (base, 0) (Fm ++ F0 ++ F1 ++ F2) hs' := by
  obtain ⟨hV1, hc1, -, -⟩ := hV.leaf he0 hF0 hH h0 fun q hq => ha.keep q fun e => hq (by rw [e]; exact ha.was)
  obtain ⟨hV1', -, -⟩ := hV.fresh he0 hF0 hH h0 hf ha
  have hH' : (own ++ [(p, n)])[iH]? = some (v, 24) := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hH).1]
    exact hH
  obtain ⟨hV2, hc2, -, -⟩ := hV1'.leafC hF1 hs1 hk1 hH' h1
  have hl2 : ∀ a, (d1.get? a).isSome → AllocModel.live d2 a = AllocModel.live d1 a := by
    have hfoot := hV1'.sep.foot (All2.wInApp hF1)
    have hl := MallocKit.live_eq hs1 fun i hi ⟨c, hc, h⟩ =>
      not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h (DispatchKit.inRange_self base_nw hi)
    exact fun a _ => hl a
  have hM2 := (hM.eff he0 hc1 (live_of_adds hf hn ha)).eff ⟨hs1.mono fun _ h => .inl h, hk1⟩ hc2 hl2
  refine ⟨(hV2.push he2 hF2).1, hM2.trans' he2.mov (fun _ => not_in_empty) fun a h => ?_⟩
  obtain ⟨i, hi, rfl⟩ := in_off_eq h
  exact hM.freshOld (hf.2.1 i hi)

end

end

end X86.Auto.V
