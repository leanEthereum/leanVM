module

public import X86.Auto.HintsVEff

/-!
# A function's effect on the hints it pushes onto

`HintsMov` composes, so a function that pushes in a loop carries one from its entry (`HintsMov.refl`) through each
step: a leaf, `malloc` or a callee writing outside the hints (`HintsMov.eff`), a push (`HintsMov.trans`, its block
fresh since the entry). At the return the views give the rest of its `HintsEff` (`HintsEff.ofV`), which a caller
crosses by `HintsV.callE` (nothing moved in: `B = (base, 0)`, an empty cell). `HintsV.turnMov`: one loop turn on both
the views and the effect.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit
open X86.Pilot.ADCallees (Strm HintsAt hBlksOf InAny)

@[expose] public section

/-- A byte of a cell is at an offset below its size. -/
theorem in_off_eq {c : Rng} {a : BitVec 64} (h : In c a) : ∃ i < c.2, a = c.1 + BitVec.ofNat 64 i :=
  ⟨(a - c.1).toNat, h, by
    have h1 := a.isLt
    have h2 := c.1.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
    omega⟩

section
variable [AllocModel] {d d' d1 d2 d3 : DataMem} {own ro F G : List Rng} {v : BitVec 64} {hs hs' hs'' : List Strm}
  {B B' : Rng}

/-- Nothing moved yet. -/
theorem HintsMov.refl (d : DataMem) (v : BitVec 64) (hs : List Strm) (B : Rng) (F : List Rng) :
    HintsMov d d v hs B F hs :=
  ⟨fun _ _ => rfl, fun r hr _ hi => .inl ⟨r, (mem_hintsCells.mp hr).1, in_off r.1 hi⟩, fun _ _ h => h,
    fun _ _ _ => rfl⟩

omit [AllocModel] in
/-- No byte in an empty cell. -/
theorem not_in_empty {x a : BitVec 64} : ¬ In (x, 0) a := fun h => by
  unfold In InRange at h
  omega

/-- A byte of the new cells: the old cells', `B`'s or not data memory. -/
theorem HintsMov.inNew (h : HintsMov d1 d2 v hs B F hs') {a : BitVec 64} (ha : InHints d2 v hs' a) :
    InHints d1 v hs a ∨ In B a ∨ d1.get? a = none := by
  obtain ⟨c, hc, hin⟩ := inHints_cells ha
  obtain ⟨i, hi, rfl⟩ := in_off_eq hin
  exact h.new c hc i hi

/-- **Two moves in a row**, nothing moved in by the first (a function's own effect, `B = (base, 0)`), the second's
block fresh since the first's start. -/
theorem HintsMov.trans (h1 : HintsMov d1 d2 v hs B F hs') (h2 : HintsMov d2 d3 v hs' B' G hs'')
    (hB : ∀ a, ¬ In B a) (hB' : ∀ a, In B' a → d1.get? a = none) : HintsMov d1 d3 v hs B (F ++ G) hs'' := by
  have hk : ∀ a, ¬ InHints d1 v hs a → (d1.get? a).isSome →
      ¬ InHints d2 v hs' a ∧ ¬ In B' a ∧ (d2.get? a).isSome := fun a h1' h3 => by
    refine ⟨fun h => ?_, fun h => ?_, h1.kept a h1' h3⟩
    · rcases h1.inNew h with h | h | h
      · exact h1' h
      · exact hB a h
      · rw [h] at h3
        cases h3
    · rw [hB' a h] at h3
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
    · exact .inr (.inr (.inr (.inr (.inr (hB' a h)))))
    · exact .inr (.inr (.inr (.inl ⟨c, List.mem_append_right _ hc, h⟩)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (by rw [← e1]; exact h)))))
  · rcases h2.new r hr i hi with h | h | h
    · exact h1.inNew h
    · exact .inr (.inr (hB' _ h))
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

/-- The written cells widened: each byte of `F` in a cell of `F'`. -/
theorem HintsMov.mono (h : HintsMov d1 d2 v hs B F hs') {F' : List Rng}
    (hF : ∀ a, (∃ c ∈ F, In c a) → ∃ c ∈ F', In c a) : HintsMov d1 d2 v hs B F' hs' :=
  ⟨h.same.mono fun a ha => by
    rcases ha with h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl (hF a h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h)))), h.new, h.kept, h.live⟩

/-- **A change outside the hints after a move** (a leaf, `malloc`, a callee writing only its cells `G`): the hints'
cells the same, every registry entry at data memory kept. -/
theorem HintsMov.eff (h1 : HintsMov d1 d2 v hs B F hs') (he : Eff d2 d3 G)
    (hc : hintsCells d3 v hs' = hintsCells d2 v hs')
    (hlv : ∀ a, (d2.get? a).isSome → AllocModel.live d3 a = AllocModel.live d2 a) :
    HintsMov d1 d3 v hs B (F ++ G) hs' := by
  refine ⟨fun a ha => ?_, fun r hr i hi => h1.new r (hc ▸ hr) i hi, fun a h1' h3 =>
    he.kept a (h1.kept a h1' h3), fun a h3 h1' => ?_⟩
  · have e1 : d2.get? a = d1.get? a := h1.same a fun h => ha (by
      rcases h with h | h | h | ⟨c, hc, h⟩ | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl ⟨c, List.mem_append_left _ hc, h⟩)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr h)))))
    rw [← e1]
    refine he.same a fun h => ha ?_
    rcases h with ⟨c, hc, h⟩ | h | h
    · exact .inr (.inr (.inr (.inl ⟨c, List.mem_append_right _ hc, h⟩)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (by rw [← e1]; exact h)))))
  · rw [hlv a (h1.kept a h1' h3), h1.live a h3 h1']

/-- **A push as a call that may free outer bytes** (`At2H.callOJ`): the header, the old cells and `B` among the outer
ranges `J`, its other writes the window `W`: what it changes, and data memory outside `J` kept. -/
theorem HintsMov.outer {J : List (BitVec 64 × Nat)} {W : Rng} (h : HintsMov d d' v hs B [W] hs')
    (hH : ∀ a, In (v, 24) a → InOuter J a) (hI : ∀ a, InHints d v hs a → InOuter J a)
    (hB : ∀ a, In B a → InOuter J a) :
    SameOutside d d' (fun a => In W a ∨ InRange base size a ∨ d.get? a = none ∨ InOuter J a) ∧
      ∀ a, ¬ InOuter J a → (d.get? a).isSome → (d'.get? a).isSome := by
  refine ⟨h.same.mono fun a ha => ?_, fun a ha => h.kept a fun h' => ha (hI a h')⟩
  rcases ha with h' | h' | h' | ⟨c, hc, h'⟩ | h' | h'
  · exact .inr (.inr (.inr (hH a h')))
  · exact .inr (.inr (.inr (hI a h')))
  · exact .inr (.inr (.inr (hB a h')))
  · rw [List.mem_singleton.mp hc] at h'
    exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))

/-- The new cells' bytes: outer (`J`) or not data memory at the call, as `At2H.callOJ`'s new outer ranges take them. -/
theorem HintsMov.outerNew {J : List (BitVec 64 × Nat)} (h : HintsMov d d' v hs B F hs')
    (hI : ∀ a, InHints d v hs a → InOuter J a) (hB : ∀ a, In B a → InOuter J a) :
    ∀ a, InHints d' v hs' a → InOuter J a ∨ d.get? a = none := fun a ha => by
  rcases h.inNew ha with h' | h' | h'
  · exact .inl (hI a h')
  · exact .inl (hB a h')
  · exact .inr h'

omit [AllocModel] in
/-- **A byte the cuts' frame cannot account for is outer**: data memory at `d`, not at the erased entry, outside the
frame's other ranges `R` and the outer ranges `O`, so in `J` (the hints' cells and header at a call, as
`At2H.callOJ` asks). -/
theorem inJ_of_frame {m0 : MachineData} {X R : BitVec 64 → Prop} {O J : List (BitVec 64 × Nat)}
    (hf : SameOutside (eraseM m0 X).dmem d fun a => R a ∨ InOuter (O ++ J) a) {a : BitVec 64}
    (he : X a ∨ m0.dmem.get? a = none) (hd : (d.get? a).isSome) (hR : ¬ R a) (hO : ¬ InOuter O a) :
    InOuter J a := by
  by_cases hJ : InOuter J a
  · exact hJ
  have h0 : (eraseM m0 X).dmem.get? a = none := by
    rcases he with h | h
    · exact eraseM_none h
    · rw [eraseM_get]
      split
      · rfl
      · exact h
  rw [hf a fun h => by
    rcases h with h | h
    · exact hR h
    · rcases inOuter_append.mp h with h | h
      · exact hO h
      · exact hJ h, h0] at hd
  cases hd

/-- **The hints' cells since the entry**: each byte the entry's (erased by `X`) or not data memory there. -/
theorem HintsMov.erased {m0 : MachineData} {X : BitVec 64 → Prop} {hs0 : List Strm}
    (hm : HintsMov m0.dmem d v hs0 (base, 0) F hs) (hX : ∀ a, InHints m0.dmem v hs0 a → X a) {a : BitVec 64}
    (ha : InHints d v hs a) : X a ∨ m0.dmem.get? a = none := by
  rcases hm.inNew ha with h | h | h
  · exact .inl (hX a h)
  · unfold In InRange at h
    omega
  · exact .inr h

/-- **The erased set misses every other cell**: a byte of an owned cell other than the header (index `iH`) or of a
read-only cell is neither the header's nor the hints' (`At2H.erase`'s side conditions at a hints caller's entry, `X`
the header and the hints' cells). -/
theorem HintsV.outX (hV : HintsV d own ro v hs) {iH : Nat} (hH : own[iH]? = some (v, 24)) {c : Rng}
    (hc : (∃ i, own[i]? = some c ∧ i ≠ iH) ∨ c ∈ ro) {a : BitVec 64} (ha : In c a) :
    ¬ (In (v, 24) a ∨ InHints d v hs a) := by
  have hS := hV.sep
  have hpw := hS.pw
  rw [List.pairwise_append] at hpw
  have hH' : (own ++ hintsCells d v hs)[iH]? = some (v, 24) :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hH).1).trans hH
  have hcm : c ∈ own ++ hintsCells d v hs ++ ro := by
    rcases hc with ⟨i, hi, -⟩ | hc
    · simp [List.mem_of_getElem? hi]
    · simp [hc]
  have hcn := hS.nw c hcm
  rintro (h | h)
  · have hap : Ap c (v, 24) := by
      rcases hc with ⟨i, hi, hne⟩ | hc
      · exact hS.ap_own ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1).trans hi) hH' hne
      · exact ap_symm (hS.ro _ (List.mem_of_getElem? hH') c hc)
    exact not_in_ap hap hcn (hS.nw _ (List.mem_append_left _ (List.mem_of_getElem? hH'))) ha h
  · obtain ⟨b, hb, h'⟩ := inHints_cells h
    have hap : Ap c b := by
      rcases hc with ⟨i, hi, -⟩ | hc
      · exact hpw.2.2 c (List.mem_of_getElem? hi) b hb
      · exact ap_symm (hS.ro b (List.mem_append_right _ hb) c hc)
    exact not_in_ap hap hcn (hS.nw b (by simp [hb])) ha h'

/-- `malloc`'s registry: every entry at data memory kept. -/
theorem live_of_adds {p : BitVec 64} {n : Nat} (hf : Fresh d d' p n) (hn : 0 < n) (ha : Adds d d' p n) :
    ∀ a, (d.get? a).isSome → live d' a = live d a := fun a h => ha.keep a fun e => by
  have := hf.2.1 0 hn
  rw [BitVec.add_zero, ← e] at this
  rw [this] at h
  cases h

/-- **The effect at the return**: the views' hints and the moves since the entry. -/
theorem HintsEff.ofV (hV : HintsV d2 own ro v hs') (hm : HintsMov d1 d2 v hs B F hs') : HintsEff d1 d2 v hs B F hs' :=
  ⟨hV.hat, adSep_of (List.pairwise_append.mp hV.sep.pw).2.1, hm⟩

/-- An empty cell at the registry's base joins the owned cells. -/
theorem Sep.empty (h : Sep d own ro) : Sep d (own ++ [(base, 0)]) ro := by
  have hm : ∀ c ∈ own ++ [(base, 0)] ++ ro, c ∈ own ++ ro ∨ c = (base, 0) := fun c hc => by
    simp only [List.mem_append, List.mem_singleton] at hc ⊢
    rcases hc with (hc | hc) | hc
    · exact .inl (.inl hc)
    · exact .inr hc
    · exact .inl (.inr hc)
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, List.pairwise_append.mpr ⟨h.pw,
    List.pairwise_singleton _ _, fun _ _ y hy => by rw [List.mem_singleton.mp hy]; exact .inr (.inl rfl)⟩,
    fun x hx y hy => ?_⟩
  · rcases hm c hc with hc | rfl
    · exact h.map c hc
    · exact fun _ hi => absurd hi (Nat.not_lt_zero _)
  · rcases hm c hc with hc | rfl
    · exact h.nw c hc
    · show base.toNat + 0 ≤ 2 ^ 64
      have := base.isLt
      omega
  · rcases hm c hc with hc | rfl
    · exact h.reg c hc
    · exact .inl (by show base.toNat + 0 ≤ base.toNat; omega)
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.ro x hx y hy
    · rw [List.mem_singleton.mp hx]
      exact .inl rfl

/-- **Across a callee that pushes onto the hints** (its effect moving nothing in, `B = (base, 0)`), writing the
header and the cells `F` (matched into the owned cells `I`). -/
theorem HintsV.callE (hV : HintsV d own ro v hs) (he : HintsEff d d' v hs (base, 0) F hs') {I : List Nat}
    (hF : All2 (WIn own) I ((v, 24) :: F)) :
    HintsV d' own ro v hs' ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  have hS : Sep d (own ++ [(base, 0)] ++ hintsCells d v hs) ro := by
    refine Sep.perm ?_ hV.sep.empty
    rw [List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left own
  exact (HintsV.push ⟨hS, hV.hat⟩ he hF)

/-- **A loop turn on the views and the effect**: `malloc` (its window inside owned cells `I0`, a fresh block of `n > 0`
bytes), writes inside owned cells `I1` and the block, a push moving the block in (its window inside owned cells
`I2`). The views come back with the streams pushed; the function's move since its entry `d0` extends by the turn. -/
theorem HintsV.turnMov {d0 : DataMem} {hs0 : List Strm} {Fm F0 F1 F2 : List Rng} {I0 I1 I2 : List Nat}
    {iH : Nat} {p : BitVec 64} {n : Nat} (hV : HintsV d own ro v hs) (hM : HintsMov d0 d v hs0 (base, 0) Fm hs)
    (hH : own[iH]? = some (v, 24))
    (he0 : Eff d d1 F0) (hF0 : All2 (WIn own) I0 F0) (h0 : iH ∉ I0) (hf : Fresh d d1 p n) (hn : 0 < n)
    (ha : Adds d d1 p n) (hp : ∀ a, In (p, n) a → d0.get? a = none)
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
  exact ⟨(hV2.push he2 hF2).1, hM2.trans he2.mov (fun _ => not_in_empty) hp⟩

end

end

end X86.Auto.V
