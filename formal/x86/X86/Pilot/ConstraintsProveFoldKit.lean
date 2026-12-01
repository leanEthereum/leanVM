module

public import X86.Pilot.ConstraintsProveFoldDefs
public import X86.Pilot.ConstraintsProveTailKit
public import X86.Pilot.ConstraintsProveShrinkKit

/-!
# `constraints::prove`: a fold's kit

`midM d d' X`: `d'` on `X`, `d` elsewhere, splitting a write over two parts into two (`so_split`, `kept_split`).
`stateAt_fold`: a state folded in its low half is the folded state at half the length (but at eight rows, where the
binary unpacks). `inRounds_tw2`: what the rounds keep through writes inside table `t`'s bytes 16 to 72, its new
`TabAt` given.
-/

namespace X86.Pilot.ConstraintsProveFoldKit

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveFoldDefs
open X86.Pilot.StackOpenDefs (PsBytes at')

@[expose] public section

/-! ## A write split in two -/

/-- `d'` on `X`, `d` elsewhere. -/
noncomputable def midM (d d' : DataMem) (X : BitVec 64 → Prop) : DataMem :=
  d.filter (fun p _ => @decide (¬X p) (Classical.propDecidable _)) ∪
    d'.filter (fun p _ => @decide (X p) (Classical.propDecidable _))

theorem midM_in {d d' : DataMem} {X : BitVec 64 → Prop} {p : BitVec 64} (h : X p) :
    (midM d d' X).get? p = d'.get? p := by
  unfold midM
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_filter', Std.ExtHashMap.getElem?_filter', Std.ExtHashMap.get?_eq_getElem?]
  cases d[p]? <;> cases d'[p]? <;> simp [h]

theorem midM_out {d d' : DataMem} {X : BitVec 64 → Prop} {p : BitVec 64} (h : ¬X p) :
    (midM d d' X).get? p = d.get? p := by
  unfold midM
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_filter', Std.ExtHashMap.getElem?_filter', Std.ExtHashMap.get?_eq_getElem?]
  cases d[p]? <;> cases d'[p]? <;> simp [h]

/-- **A write over `X ∨ Y` as a write over `X`, then one over `Y`.** -/
theorem so_split {d d' : DataMem} {X Y : BitVec 64 → Prop} (h : SameOutside d d' fun p => X p ∨ Y p) :
    SameOutside d (midM d d' X) X ∧ SameOutside (midM d d' X) d' Y := by
  refine ⟨fun p hp => midM_out hp, fun p hp => ?_⟩
  by_cases hx : X p
  · rw [midM_in hx]
  · rw [midM_out hx]
    exact h p fun h' => h'.elim hx hp

theorem kept_split {d d' : DataMem} {X : BitVec 64 → Prop} (hk : Kept d d') :
    Kept d (midM d d' X) ∧ Kept (midM d d' X) d' := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · by_cases hx : X p
    · rw [midM_in hx]; exact hk p hp
    · rw [midM_out hx]; exact hp
  · by_cases hx : X p
    · rwa [midM_in hx] at hp
    · rw [midM_out hx] at hp; exact hk p hp

/-! ## The folded state -/

theorem getD_map_lt {α β : Type} {l : List α} {f : α → β} {c : Nat} (hc : c < l.length) (a : α) (b : β) :
    (l.map f).getD c b = f (l.getD c a) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc,
    Option.map_some, Option.getD_some, Option.getD_some]

theorem foldCol_len (r : V) (col : List V) : (foldCol r col).length = col.length / 2 := by
  unfold foldCol
  rw [List.length_map, List.length_range]

theorem halfCol_len (r : V) (col : List V) : (halfCol r col).length = col.length := by
  unfold halfCol
  rw [List.length_append, foldCol_len, List.length_drop]
  omega

theorem halfCol_get (r : V) {col : List V} {i : Nat} (hi : i < col.length / 2) :
    (halfCol r col).getD i 0 = (foldCol r col).getD i 0 := by
  unfold halfCol
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [foldCol_len]; exact hi)]

/-- **A state folded in its low half** is the folded state at half the length, unless it has eight rows left (then
the binary unpacks it). -/
theorem stateAt_fold {d : DataMem} {p : BitVec 64} {L w mm : Nat} {r : V} {st : State}
    (h : StateAt d p L w (2 ^ (mm + 1)) (halfSt r st)) (h3 : mm ≠ 3) :
    StateAt d p (L / 2) w (2 ^ mm) (st.map (foldCol r)) := by
  obtain ⟨h1, h2, h4⟩ := h
  have hl : st.length = w := by rw [← h1]; unfold halfSt; rw [List.length_map]
  have hc : ∀ c < w, (st.getD c []).length = 2 * 2 ^ mm := by
    intro c hcw
    have := h2 c hcw
    unfold halfSt at this
    rw [getD_map_lt (l := st) (f := halfCol r) (c := c) (by omega) [] [], halfCol_len, Nat.pow_succ] at this
    omega
  have hv : ∀ c < w, ∀ i < 2 ^ mm, stAt (halfSt r st) c i = stAt (st.map (foldCol r)) c i := by
    intro c hcw i hi
    unfold stAt halfSt
    rw [getD_map_lt (l := st) (f := halfCol r) (c := c) (by omega) [] [],
      getD_map_lt (l := st) (f := foldCol r) (c := c) (by omega) [] [],
      halfCol_get r (col := st.getD c []) (i := i) (by rw [hc c hcw]; omega)]
  refine ⟨by rw [List.length_map, hl], fun c hcw => ?_, ?_⟩
  · rw [getD_map_lt (l := st) (f := foldCol r) (c := c) (by omega) [] [], foldCol_len, hc c hcw]
    omega
  · have hp2 : 2 ^ (mm + 1) = 2 * 2 ^ mm := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp2] at h4
    by_cases hm : 4 ≤ mm
    · have e8 : 2 ^ mm = 8 * 2 ^ (mm - 3) := by
        rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hp : 0 < 2 ^ (mm - 3) := Nat.two_pow_pos _
      have g1 : 8 < 2 * 2 ^ mm := by omega
      have g2 : 8 < 2 ^ mm := by
        have : 2 ≤ 2 ^ (mm - 3) := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ mm - 3 by omega)
          simpa using this
        omega
      simp only [g1, g2, ↓reduceIte] at h4 ⊢
      obtain ⟨hL, hw⟩ := h4
      have d1 : 2 * 2 ^ mm / 8 = 2 * 2 ^ (mm - 3) := by omega
      have d2 : 2 ^ mm / 8 = 2 ^ (mm - 3) := by omega
      refine ⟨by rw [hL, d1, d2, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)], fun c hcw i hi => ?_⟩
      rw [← hv c hcw i hi]
      exact hw c hcw i (by omega)
    · have hm3 : mm ≤ 2 := by omega
      have hle : 2 ^ mm ≤ 4 := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hm3
        simpa using this
      have g1 : ¬8 < 2 * 2 ^ mm := by omega
      have g2 : ¬8 < 2 ^ mm := by omega
      simp only [g1, g2, ↓reduceIte] at h4 ⊢
      obtain ⟨hL, hw⟩ := h4
      refine ⟨by rw [hL, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)], fun c hcw i hi => ?_⟩
      rw [← hv c hcw i hi]
      exact hw c hcw i (by omega)

/-- A joined table's state is not empty. -/
theorem len_pos {d0 d : DataMem} {p a : BitVec 64} {tb : Tab} {rows : Nat} (h : TabAt d0 d p a tb rows) {st : State}
    (hs : tb.state = some st) (hr : 0 < rows) : 0 < lenAt d p := by
  have hst := h.state
  rw [hs] at hst
  obtain ⟨-, -, -, -, -, h4⟩ := hst
  have hw1 : 0 < tb.air.form.width := by unfold Form.width; omega
  split at h4
  · rename_i h8
    obtain ⟨hL, -⟩ := h4
    rw [hL]
    exact Nat.mul_pos (Nat.div_pos (by omega) (by decide)) hw1
  · obtain ⟨hL, -⟩ := h4
    rw [hL]
    exact Nat.mul_pos hr hw1

/-! ## Table `t`'s words from 16 -/

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **What the rounds keep, through writes inside table `t`'s bytes 16 to 72**, its new table given (its words 0
and 8 are kept, so its state's block is the same). -/
theorem inRounds_tw2 (hpre : Pre K Kc D m) {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows rows' : Nat → Nat}
    {eqr chi : List V} (hR : InRounds K m tp d ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i) {t : Nat}
    (ht : t < nA m) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → (tabA tp t).toNat + 16 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 72) (hk : Kept d d')
    {tb : Tab} (hT : TabAt m.dmem d' (tabA tp t) (airA m t) tb (rows' t))
    (hj : tb.state.isSome ↔ kj t < tb.air.tau) (hrw : ∀ i, i ≠ t → rows' i = rows i) :
    InRounds K m tp d' (ts.set t tb) kj rows' eqr chi := by
  have hT0 : (tp, 72 * nA m) ∈ blks m d tp := by simp [blks]
  have htn := (hR.hp.map _ hT0).2
  unfold NoWrap at htn
  have eT : ∀ i, i < nA m → (tabA tp i).toNat = tp.toNat + 72 * i := fun i hi =>
    toNat_add_ofNat _ _ (by simp only at htn; omega)
  have hX' : ∀ q, X q → InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 q := fun q hq => by
    have := hX q hq
    rw [eT t ht] at this
    rw [inRange_iff htn]
    simp only
    have : 72 * t + 72 ≤ 72 * nA m := by omega
    omega
  have hfw : ∀ o, o + 8 ≤ 800 → word d' (fa m o) = word d (fa m o) := fun o ho =>
    fw_blk hpre hR.hp hT0 hf hX' ho
  have hs : List.Pairwise (fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2)
      ((tp, 72 * nA m) :: blkR d (fa m 472) 16 :: blkR d (fa m 584) 16 :: (stBlks d tp (nA m) ++ wrL K m)) :=
    hR.hp.sep
  obtain ⟨hT1, -⟩ := List.pairwise_cons.mp hs
  have hE : KeepB d d' (blkR d (fa m 472) 16) :=
    keepB_apart hf hX' htn (hR.hp.map _ (by simp [blks])).2 fun a b => (hT1 _ (by simp) b a).symm
  have hC : KeepB d d' (blkR d (fa m 584) 16) :=
    keepB_apart hf hX' htn (hR.hp.map _ (by simp [blks])).2 fun a b => (hT1 _ (by simp) b a).symm
  have hS : ∀ r ∈ stBlks d tp (nA m), KeepB d d' r := fun r hr =>
    keepB_apart hf hX' htn (hR.hp.map _ (List.mem_append_right _ hr)).2 fun a b =>
      (hT1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) b a).symm
  have hlv : ∀ q, live d' q = live d q := live_eq hf fun i hi hx => by
    have hq := hX' _ hx
    have bn := AllocModel.base_nw
    have hA := hT1 (base, size)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [wrL]))))
    unfold NoWrap at bn
    have h1 : (tp, 72 * nA m).2 ≠ 0 := by intro h0; unfold InRange at hq; omega
    have hA := hA h1 (by show size ≠ 0; omega)
    unfold Apart at hA
    rw [inRange_iff htn, toNat_add_ofNat _ _ (by omega)] at hq
    simp only at hA hq
    omega
  have hFK : FrameKept m d d' := fun o ho => hfw o (by obtain ⟨r, hr, -, b⟩ := ho; have := protR_le r hr; omega)
  have hwd : ∀ i < nA m, ∀ o, o + 8 ≤ 72 → (i ≠ t ∨ o + 8 ≤ 16) →
      word d' (at' (tabA tp i) o) = word d (at' (tabA tp i) o) := fun i hi o ho hio =>
    word_congr fun c hc => hf _ fun hx => by
      have hq := hX _ hx
      rw [eT t ht, at', BitVec.add_assoc, ← BitVec.ofNat_add,
        toNat_add_ofNat _ _ (by rw [eT i hi]; simp only at htn; omega), eT i hi] at hq
      have : 72 * i + 72 ≤ 72 * nA m := by omega
      rcases hio with h1 | h1
      · rcases Nat.lt_or_gt_of_ne h1 with h2 | h2
        · have : 72 * i + 72 ≤ 72 * t := by omega
          omega
        · have : 72 * t + 72 ≤ 72 * i := by omega
          omega
      · omega
  have hw08 : ∀ i < nA m, word d' (tabA tp i) = word d (tabA tp i) ∧
      word d' (tabA tp i + BitVec.ofNat 64 8) = word d (tabA tp i + BitVec.ofNat 64 8) := fun i hi => by
    have h0 := hwd i hi 0 (by decide) (.inr (by decide))
    rw [at', add_ofNat_zero] at h0
    exact ⟨h0, hwd i hi 8 (by decide) (.inr (by decide))⟩
  have hst : ∀ i < nA m, word d (tabA tp i) ≠ BitVec.allOnes 64 → lenAt d (tabA tp i) ≤ capAt d (tabA tp i) →
      ∀ o, o + 16 ≤ 128 * lenAt d (tabA tp i) →
      word128 d' (at' (ptrAt d (tabA tp i)) o) = word128 d (at' (ptrAt d (tabA tp i)) o) := by
    intro i hi hne hle o ho
    have hmem := mem_stBlks (d := d) (tp := tp) hi hne
    have hc0 : capAt d (tabA tp i) ≠ 0 := by omega
    have hb : (blkR d (tabA tp i) 128).2 = capAt d (tabA tp i) * 128 := by
      simp only [blkR, blkAt, hc0, ↓reduceIte]
    exact keepB_word128 (hR.hp.map _ (List.mem_append_right _ hmem)).2 (hS _ hmem) (by rw [hb]; omega)
  have hlen : ts.length = nA m := hR.tabs.len
  have hget : ∀ i, (ts.set t tb).getD i tab0 = if i = t then tb else ts.getD i tab0 := by
    intro i
    by_cases hi : i = t
    · subst hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (show i < ts.length by omega), Option.getD_some,
        ↓reduceIte]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi), hi, ↓reduceIte]
  refine ⟨ConstraintsProveInit.ws_blk hpre hR.hp hT0 hR.ws (by simp [wsS]) hf hX',
    ⟨by rw [List.length_set, hlen], fun i hi => ?_, fun i hi => ?_⟩, ?_,
    vec_keep hR.hp hk hFK hlv (o := 472) (by decide) (by simp [blks]) hE hR.eqV,
    vec_keep hR.hp hk hFK hlv (o := 584) (by decide) (by simp [blks]) hC hR.chiV, hR.chiL⟩
  · rw [hget i]
    by_cases hit : i = t
    · subst hit
      simp only [↓reduceIte]
      exact hT
    · simp only [hit, ↓reduceIte]
      rw [hrw i hit]
      exact TabAt.keep (hR.tabs.tab i hi) (h8 _) (fun o ho => hwd i hi o ho (.inl hit)) (hst i hi)
  · rw [hget i]
    by_cases hit : i = t
    · subst hit
      simp only [↓reduceIte]
      exact hj
    · simp only [hit, ↓reduceIte]
      exact hR.tabs.joined i hi
  · rw [blks_tw hFK hw08]
    exact heap_blk hR.hp hT0 hf hX' hk

omit [XHostV] in
/-- **Table `t` with its length word halved**: its state folded (but at eight rows), from the state folded in its
low half. -/
theorem tabAt_fold {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat} {eqr chi : List V}
    (hR : InRounds K m tp d ts kj rows eqr chi) {t : Nat} (ht : t < nA m) {r : V} {tb : Tab} {mm : Nat}
    (hT : TabAt m.dmem d (tabA tp t) (airA m t) (tabH r tb) (2 ^ (mm + 1))) (hjs : tb.state.isSome) (h3 : mm ≠ 3)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → (tabA tp t).toNat + 16 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24)
    (hlen : word d' (at' (tabA tp t) 16) = BitVec.ofNat 64 (lenAt d (tabA tp t) / 2)) :
    TabAt m.dmem d' (tabA tp t) (airA m t) (tb.bind r) (2 ^ mm) := by
  have hT0 : (tp, 72 * nA m) ∈ blks m d tp := by simp [blks]
  have htn := (hR.hp.map _ hT0).2
  unfold NoWrap at htn
  have eT : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by simp only at htn; omega)
  have hX' : ∀ q, X q → InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 q := fun q hq => by
    have := hX q hq
    rw [eT] at this
    rw [inRange_iff htn]
    simp only
    have : 72 * t + 72 ≤ 72 * nA m := by omega
    omega
  have hw : ∀ o, o + 8 ≤ 72 → (o + 8 ≤ 16 ∨ 24 ≤ o) →
      word d' (at' (tabA tp t) o) = word d (at' (tabA tp t) o) := fun o ho hio =>
    word_congr fun c hc => hf _ fun hx => by
      have hq := hX _ hx
      rw [at', BitVec.add_assoc, ← BitVec.ofNat_add,
        toNat_add_ofNat _ _ (by rw [eT]; simp only at htn; omega)] at hq
      omega
  obtain ⟨st0, hs0⟩ := Option.isSome_iff_exists.mp hjs
  have e1 : (tabH r tb).state = some (halfSt r st0) := by simp [tabH, hs0]
  obtain ⟨n1, n2, na, n3⟩ : word d (tabA tp t) ≠ BitVec.allOnes 64 ∧ lenAt d (tabA tp t) ≤ capAt d (tabA tp t) ∧
      (ptrAt d (tabA tp t)).toNat % 32 = 0 ∧
      StateAt d (ptrAt d (tabA tp t)) (lenAt d (tabA tp t)) tb.air.form.width (2 ^ (mm + 1)) (halfSt r st0) := by
    have := hT.state
    rw [e1] at this
    exact this
  have w0 : word d' (tabA tp t) = word d (tabA tp t) := by
    have := hw 0 (by decide) (.inl (by decide))
    rwa [at', add_ofNat_zero] at this
  have hp8 : ptrAt d' (tabA tp t) = ptrAt d (tabA tp t) := hw 8 (by decide) (.inl (by decide))
  have hl' : lenAt d' (tabA tp t) = lenAt d (tabA tp t) / 2 := by
    show (word d' (at' (tabA tp t) 16)).toNat = _
    rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := (word d (tabA tp t + BitVec.ofNat 64 16)).isLt
    unfold lenAt
    omega
  have hc' : capAt d' (tabA tp t) = capAt d (tabA tp t) := congrArg BitVec.toNat w0
  have w128 : word128 d' (at' (tabA tp t) 56) = word128 d (at' (tabA tp t) 56) := by
    unfold word128
    have e : at' (tabA tp t) 56 + BitVec.ofNat 64 8 = at' (tabA tp t) 64 := by
      simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, hw 56 (by decide) (.inr (by decide)), hw 64 (by decide) (.inr (by decide))]
  -- The state's block is kept.
  have hmem := mem_stBlks (d := d) (tp := tp) ht n1
  have hs : List.Pairwise (fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2)
      ((tp, 72 * nA m) :: blkR d (fa m 472) 16 :: blkR d (fa m 584) 16 :: (stBlks d tp (nA m) ++ wrL K m)) :=
    hR.hp.sep
  obtain ⟨hT1, -⟩ := List.pairwise_cons.mp hs
  have hS : KeepB d d' (blkR d (tabA tp t) 128) :=
    keepB_apart hf hX' htn (hR.hp.map _ (List.mem_append_right _ hmem)).2 fun a b =>
      (hT1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hmem))) b a).symm
  have hc0 : capAt d (tabA tp t) ≠ 0 := by
    intro h0
    have hpos : 0 < lenAt d (tabA tp t) := by
      have h4 := n3.2.2
      have hw1 : 0 < tb.air.form.width := by unfold Form.width; omega
      split at h4
      · rename_i h8
        obtain ⟨hL, -⟩ := h4
        rw [hL]
        exact Nat.mul_pos (Nat.div_pos (by omega) (by decide)) hw1
      · obtain ⟨hL, -⟩ := h4
        rw [hL]
        exact Nat.mul_pos (Nat.two_pow_pos _) hw1
    omega
  have hb : (blkR d (tabA tp t) 128).2 = capAt d (tabA tp t) * 128 := by
    simp only [blkR, blkAt, hc0, ↓reduceIte]
  have hS2 : StateAt d' (ptrAt d (tabA tp t)) (lenAt d (tabA tp t) / 2) tb.air.form.width (2 ^ mm)
      (st0.map (foldCol r)) :=
    StateAt.keep (stateAt_fold n3 h3) (fun h => ConstraintsProveRoundHead.pow_dvd8 h) fun o ho =>
      keepB_word128 (hR.hp.map _ (List.mem_append_right _ hmem)).2 hS (by rw [hb]; omega)
  have e2 : (tb.bind r).state = some (st0.map (foldCol r)) := by simp [Tab.bind, hs0]
  refine ⟨hT.air, (hw 24 (by decide) (.inr (by decide))).trans hT.form,
    ⟨(hw 32 (by decide) (.inr (by decide))).trans hT.cols.1, (hw 40 (by decide) (.inr (by decide))).trans hT.cols.2⟩,
    (hw 48 (by decide) (.inr (by decide))).trans hT.tau, w128.trans hT.weight, ?_⟩
  rw [e2]
  exact ⟨by rw [w0]; exact n1, by rw [hl', hc']; omega, by rw [hp8]; exact na, by rw [hp8, hl']; exact hS2⟩

end

end

end X86.Pilot.ConstraintsProveFoldKit
