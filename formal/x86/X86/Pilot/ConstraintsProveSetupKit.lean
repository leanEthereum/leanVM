module

public import X86.Pilot.ConstraintsProveCall
public import X86.Pilot.ConstraintsProveKit3
public import X86.Pilot.ConstraintsProveInit

/-!
# `constraints::prove`: what the setup's steps keep

The owned blocks in any order (`heap_perm`), with an empty block (`heap_cons0`); an owned block through a call
(`keepB_call`); the new tables (no state) through writes keeping their block (`tabs_keep0`), and for any thresholds
above their `tau` and any rows (`tabs_new`); the frame's words through a call that also writes a frame range they miss
(`ws_callF`); region-0 writes below the saves (`xof_lo`, `fr_lo`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts
open X86.Pilot.StackOpenDefs (PsBytes at')

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] in
/-- **The owned blocks, in any order.** -/
theorem heap_perm {d : DataMem} {l l' : List (BitVec 64 × Nat)} (h : Heap K m d l) (hp : l.Perm l') :
    Heap K m d l' :=
  ⟨(hp.append_right (wrL K m)).pairwise h.sep fun hab ha hb => (hab hb ha).symm,
    fun r hr => h.new r (hp.mem_iff.mpr hr), fun r hr => h.map r (hp.mem_iff.mpr hr),
    fun r hr => h.live r (hp.mem_iff.mpr hr), fun r hr => h.ps r (hp.mem_iff.mpr hr),
    fun r hr => h.pc r (hp.mem_iff.mpr hr), fun r hr => h.rg r (hp.mem_iff.mpr hr)⟩

omit [XHostV] in
/-- **An empty block added to the owned ones.** -/
theorem heap_cons0 {d : DataMem} {bs : List (BitVec 64 × Nat)} (h : Heap K m d bs) (p : BitVec 64) :
    Heap K m d ((p, 0) :: bs) := by
  refine ⟨List.Pairwise.cons (fun _ _ h0 => absurd rfl h0) h.sep, fun r hr i hi => ?_, fun r hr => ?_,
    fun r hr hn => ?_, fun r hr q hq => ?_, fun r hr q hq => ?_, fun r hr hn => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd hi (Nat.not_lt_zero _)
    · exact h.new r hr i hi
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), by unfold NoWrap; have := p.isLt; omega⟩
    · exact h.map r hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hn
    · exact h.live r hr hn
  · rcases List.mem_cons.mp hr with rfl | hr
    · intro hin; unfold InRange at hin; omega
    · exact h.ps r hr q hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · intro hin; unfold InRange at hin; omega
    · exact h.pc r hr q hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hn
    · exact h.rg r hr hn

/-- **An owned block, through a call** (`CallX`). -/
theorem keepB_call (hpre : Pre K Kc D m) {d d' : DataMem} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs)
    {r : BitVec 64 × Nat} (hr : r ∈ bs) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → CallX K m d q) : KeepB d d' r := fun q hq => by
  obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
  have hnw := (hH.map r hr).2
  unfold NoWrap at hnw
  have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
  refine hf q (callX_not hX ?_ ?_ ?_)
  · have e : r.1 + BitVec.ofNat 64 (q - r.1).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have := (hH.map r hr).1 _ hq
    rwa [e] at this
  · intro hb
    have bnw := AllocModel.base_nw
    unfold NoWrap at bnw
    have hs0 : size ≠ 0 := by intro h0; unfold InRange at hb; omega
    have hA := blk_wr hH hr (w := (base, size)) (by simp [wrL]) hr0 hs0
    unfold Apart at hA
    rw [inRange_iff hnw] at hq
    rw [inRange_iff bnw] at hb
    simp only at hA
    omega
  · rintro ⟨a, b⟩
    have hA := blk_wr hH hr (w := Stack K m) (by simp [wrL]) hr0 (by show stack + K + 8 ≠ 0; omega)
    unfold Apart at hA
    rw [inRange_iff hnw] at hq
    simp only [Stack] at hA
    omega

omit [XHostV] [AllocModel] in
/-- **The tables without a state, their block kept.** -/
theorem tabs_keep0 {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    (h : TabsAt m d tp ts kj rows) (hn : ∀ i < nA m, (ts.getD i tab0).state = none) (hnw : NoWrap tp (72 * nA m))
    (hT : KeepB d d' (tp, 72 * nA m)) : TabsAt m d' tp ts kj rows := by
  refine ⟨h.len, fun i hi => ?_, h.joined⟩
  have hw : ∀ o, o + 8 ≤ 72 → word d' (at' (tabA tp i) o) = word d (at' (tabA tp i) o) := fun o ho => by
    have e : at' (tabA tp i) o = tp + BitVec.ofNat 64 (72 * i + o) := by
      simp only [tabA, at', BitVec.add_assoc, BitVec.ofNat_add]
    rw [e]
    exact keepB_word hnw hT (by simp only; omega)
  have ht := h.tab i hi
  have hst := ht.state
  rw [hn i hi] at hst
  have w128 : word128 d' (at' (tabA tp i) 56) = word128 d (at' (tabA tp i) 56) := by
    unfold word128
    have e : at' (tabA tp i) 56 + BitVec.ofNat 64 8 = at' (tabA tp i) 64 := by
      simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, hw 56 (by decide), hw 64 (by decide)]
  refine ⟨ht.air, (hw 24 (by decide)).trans ht.form, ⟨(hw 32 (by decide)).trans ht.cols.1,
    (hw 40 (by decide)).trans ht.cols.2⟩, (hw 48 (by decide)).trans ht.tau, w128.trans ht.weight, ?_⟩
  rw [hn i hi]
  have h0 := hw 0 (by decide)
  rw [at', add_ofNat_zero] at h0
  exact h0.trans hst

omit [XHostV] [AllocModel] in
/-- The new tables: table `i` is air `i`'s, without a state. -/
theorem getD_new (m : MachineData) {i : Nat} (hi : i < nA m) :
    ((airsOf m).map Tab.new).getD i tab0 = Tab.new ((airsOf m).getD i tab0.air) := by
  simp only [airsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]

omit [XHostV] [AllocModel] in
/-- **The new tables for other thresholds above their `tau`, any rows.** -/
theorem tabs_new {d : DataMem} {tp : BitVec 64} {kj rows kj' rows' : Nat → Nat}
    (h : TabsAt m d tp ((airsOf m).map Tab.new) kj rows)
    (hk : ∀ i < nA m, ((airsOf m).getD i tab0.air).tau ≤ kj' i) :
    TabsAt m d tp ((airsOf m).map Tab.new) kj' rows' := by
  refine ⟨h.len, fun i hi => ?_, fun i hi => ?_⟩
  · have ht := h.tab i hi
    rw [getD_new m hi] at ht ⊢
    exact ⟨ht.air, ht.form, ht.cols, ht.tau, ht.weight, ht.state⟩
  · rw [getD_new m hi]
    have := hk i hi
    simp only [Tab.new, Option.isSome_none, Bool.false_eq_true, false_iff]
    omega

/-- **The frame's words, through a call from the frame that also writes the frame's bytes `[a, a + n)`**, which the
words miss; `d` the memory at the call, after `st`'s. -/
theorem ws_callF (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d : DataMem}
    (hk : Kept st.data.dmem d) {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws) {d' : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a n : Nat} (han : a + n ≤ 800)
    (hX : ∀ q, X q → CallG K m d q ∨ InRange (fa m a) n q)
    (hws : ∀ p ∈ ws, p.1 + 8 ≤ 800 ∧ (p.1 + 8 ≤ a ∨ a + n ≤ p.1)) : WordsAt d' (G m) ws := by
  obtain ⟨h1, h2, h3, hw, hs, hg, -⟩ := geo hpre
  refine h.keep hf fun p hp i hi hx => ?_
  obtain ⟨ho, hao⟩ := hws p hp
  have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (G m).toNat + p.1 + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have hb := stk_byte hpre hB (q := G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ⟨by omega, by omega⟩
  rcases hX _ hx with (⟨-, b⟩ | h' | h') | h'
  · rw [e] at b; omega
  · exact hb.2 h'
  · have := hk _ hb.1; rw [h'] at this; exact absurd this (by simp)
  · have hf' : (fa m a).toNat = (G m).toNat + a := fa_nat hpre (by omega)
    rw [inRange_iff (by rw [hf']; omega), hf', e] at h'
    omega

/-- Region-0 writes inside the region lie below the saves. -/
theorem xof_lo (hpre : Pre K Kc D m) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (p.2.2 ≤ 832)) = true) {q : BitVec 64} (hq : Xof m lim q) : Lo K m q := by
  obtain ⟨h1, h2, h3, hw, hs, hg, hr, -⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  obtain ⟨p, hp, a, b⟩ := hq
  have := of_decide_eq_true (List.all_eq_true.mp hl p hp)
  exact ⟨by omega, by omega⟩

/-- The entry's bytes outside `Wr`, through writes below the saves. -/
theorem fr_lo (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d' X) (hX : ∀ q, X q → Lo K m q) : SameOutside m.dmem d' (Wr K m) := by
  obtain ⟨h1, -, h3, hw, hs, -⟩ := geo hpre
  refine (hB.fr.trans hf).mono fun q h => h.elim id fun hx => .inl ⟨Stack K m, by simp [wrL], ?_⟩
  obtain ⟨a, b⟩ := hX q hx
  show InRange (W K m) (stack + K + 8) q
  rw [inRange_iff (by omega)]
  omega

omit [XHostV] [AllocModel] in
/-- No joined state among the tables when none is joined. -/
theorem stBlks_nil {d : DataMem} {tp : BitVec 64} {n : Nat} (h : ∀ i < n, word d (tabA tp i) = BitVec.allOnes 64) :
    stBlks d tp n = [] := by
  unfold stBlks stBlksIn
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  have hi := List.mem_range'_1.mp hi
  simp only [h i (by omega), ↓reduceIte]

omit [XHostV] [AllocModel] in
/-- The new tables' words at 0: `-1`, no state. -/
theorem tab_none {d : DataMem} {tp : BitVec 64} {kj rows : Nat → Nat}
    (h : TabsAt m d tp ((airsOf m).map Tab.new) kj rows) {i : Nat} (hi : i < nA m) :
    word d (tabA tp i) = BitVec.allOnes 64 := by
  have hs := (h.tab i hi).state
  rw [getD_new m hi] at hs
  exact hs

omit [XHostV] in
/-- **A vector through a call** keeping its header words, its block, data memory and its registry. -/
theorem vec_callK {d d' : DataMem} {v : BitVec 64} {xs : List V} (h : VecAt d v 16 ∧ vecV d v = xs)
    (hk : Kept d d') (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) (h0 : word d' v = word d v)
    (h8 : word d' (v + BitVec.ofNat 64 8) = word d (v + BitVec.ofNat 64 8))
    (h16 : word d' (v + BitVec.ofNat 64 16) = word d (v + BitVec.ofNat 64 16)) (hb : KeepB d d' (blkR d v 16)) :
    VecAt d' v 16 ∧ vecV d' v = xs := by
  refine ⟨vec_call h.1 (by decide) hk hlv h0 h8 h16, ?_⟩
  rw [← h.2]
  unfold vecV elV
  have hp : ptrAt d' v = ptrAt d v := h8
  have hl : lenAt d' v = lenAt d v := by unfold lenAt; rw [h16]
  rw [hp, hl]
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.mp ht
  have hle := h.1.le
  have hc0 : capAt d v ≠ 0 := by omega
  have hbs : (blkR d v 16).2 = capAt d v * 16 := by simp only [blkR, blkAt, hc0, ↓reduceIte]
  have hnw : NoWrap (blkR d v 16).1 (blkR d v 16).2 := by rw [hbs]; exact (h.1.own hc0).2.2.2.1
  exact keepB_word128 hnw hb (by rw [hbs]; omega)

omit [XHostV] [AllocModel] in
/-- Air `i`'s `tau` is at most `n`. -/
theorem tau_le (m : MachineData) {i : Nat} (hi : i < nA m) : ((airsOf m).getD i tab0.air).tau ≤ nOf m := by
  have hlen : i < (airsOf m).length := by simp [airsOf]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  exact le_maxTau (List.getElem_mem hlen)

/-- A frame word missed by region-0 writes, kept. -/
theorem kw (hpre : Pre K Kc D m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (Xof m lim))
    {o : Nat} (ho : o + 8 ≤ 800) (hm : missW lim o = true) : word d' (fa m o) = word d (fa m o) :=
  word_congr fun _ hi => hf _ (miss_word hpre ho hm hi)

omit [XHostV] [AllocModel] in
/-- The owned blocks' list, no table joined, the vectors' headers kept. -/
theorem blks_eq {d d' : DataMem} {tp : BitVec 64} (hT : ∀ i < nA m, word d (tabA tp i) = BitVec.allOnes 64)
    (hT' : ∀ i < nA m, word d' (tabA tp i) = BitVec.allOnes 64) (h472 : word d' (fa m 472) = word d (fa m 472))
    (h480 : word d' (fa m 480) = word d (fa m 480)) (h584 : word d' (fa m 584) = word d (fa m 584))
    (h592 : word d' (fa m 592) = word d (fa m 592)) : blks m d' tp = blks m d tp := by
  unfold blks blkR blkAt capAt ptrAt
  rw [stBlks_nil hT, stBlks_nil hT', fa_add, fa_add, h472, h480, h584, h592]

end

/-- An unsigned comparison of numbers. -/
theorem ultNN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

end

end X86.Pilot.ConstraintsProveKit
