module

public import X86.Pilot.ConstraintsProveKit2
public import X86.Cfg.Tac2Kit

/-!
# `constraints::prove`: the steps' kit, part 3

What the rounds keep (`InRounds`) from what a write keeps (`inRounds_core`: the frame bytes it reads, `protR`, and
the blocks, `KeepB`); through writes below the saves missing `protR` (`inRounds_keep`), for a walk's writes in region
0 (`Xof`, decided `avoidP`) `inRounds_walk`. Frame words a walk's writes miss (`wordsAt_miss`, decided `missW`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts
open X86.Pilot.StackOpenDefs (PSOk PsBytes at')

@[expose] public section

/-- The frame bytes `InRounds` reads (frame offsets `[lo, hi)`): `wsS`'s words, the `eq` table's and `chi`'s
headers. -/
def protR : List (Nat × Nat) := [(72, 80), (168, 192), (280, 288), (312, 320), (472, 496), (584, 624)]

/-- Region-0 intervals (frame offset plus 32) within the region, missing the protected bytes. -/
def avoidP (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => decide (p.2.2 ≤ 832) && protR.all fun r => decide (p.2.2 ≤ r.1 + 32) || decide (r.2 + 32 ≤ p.2.1)

/-- Region-0 intervals missing the frame word at `o`. -/
def missW (lim : List (Nat × Nat × Nat)) (o : Nat) : Bool :=
  lim.all fun p => decide (p.2.2 ≤ o + 32) || decide (o + 40 ≤ p.2.1)

theorem filterMap_congr' {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons.mpr (.inl rfl)),
      filterMap_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem protR_le : ∀ r ∈ protR, r.2 ≤ 624 := by decide

/-- The block of the joined state of table `i`. -/
theorem mem_stBlks {d : DataMem} {tp : BitVec 64} {n i : Nat} (hi : i < n)
    (hne : word d (tabA tp i) ≠ BitVec.allOnes 64) : blkR d (tabA tp i) 128 ∈ stBlks d tp n := by
  unfold stBlks stBlksIn
  refine List.mem_filterMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
  simp only [hne, ↓reduceIte]

theorem fa_add (m : MachineData) (o k : Nat) : fa m o + BitVec.ofNat 64 k = fa m (o + k) := by
  unfold fa
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The bytes of a range kept. -/
def KeepB (d d' : DataMem) (r : BitVec 64 × Nat) : Prop := ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q

theorem keepB_word {d d' : DataMem} {r : BitVec 64 × Nat} (hnw : NoWrap r.1 r.2) (hk : KeepB d d' r) {o : Nat}
    (ho : o + 8 ≤ r.2) : word d' (r.1 + BitVec.ofNat 64 o) = word d (r.1 + BitVec.ofNat 64 o) := by
  unfold NoWrap at hnw
  refine word_congr fun i hi => hk _ ?_
  rw [inRange_iff hnw, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

theorem keepB_word128 {d d' : DataMem} {r : BitVec 64 × Nat} (hnw : NoWrap r.1 r.2) (hk : KeepB d d' r) {o : Nat}
    (ho : o + 16 ≤ r.2) : word128 d' (r.1 + BitVec.ofNat 64 o) = word128 d (r.1 + BitVec.ofNat 64 o) := by
  unfold NoWrap at hnw
  refine word128_congr fun i hi => hk _ ?_
  rw [inRange_iff hnw, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A joined state, through writes missing its words.** -/
theorem StateAt.keep {d d' : DataMem} {p : BitVec 64} {len w rows : Nat} {st : State}
    (h : StateAt d p len w rows st) (h8 : 8 < rows → 8 ∣ rows)
    (hw : ∀ o, o + 16 ≤ 128 * len → word128 d' (at' p o) = word128 d (at' p o)) : StateAt d' p len w rows st := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  by_cases hr : 8 < rows
  · simp only [hr, ↓reduceIte] at h3 ⊢
    obtain ⟨hl, hv⟩ := h3
    refine ⟨hl, fun c hc i hi => ?_⟩
    obtain ⟨a, ha⟩ := h8 hr
    have hi8 : i / 8 + 1 ≤ rows / 8 := by omega
    have e1 : (i / 8 + 1) * w ≤ rows / 8 * w := Nat.mul_le_mul_right _ hi8
    have e2 : i / 8 * w + c + 1 ≤ (i / 8 + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
    have : i % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [hw _ (by rw [hl]; omega)]
    exact hv c hc i hi
  · simp only [hr, ↓reduceIte] at h3 ⊢
    obtain ⟨hl, hv⟩ := h3
    refine ⟨hl, fun c hc i hi => ?_⟩
    have e1 : (i + 1) * w ≤ rows * w := Nat.mul_le_mul_right _ hi
    have e2 : i * w + c + 1 ≤ (i + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hw _ (by rw [hl]; omega)]
    exact hv c hc i hi

/-- **A table, through writes missing its 72 bytes and its state's words.** -/
theorem TabAt.keep {d0 d d' : DataMem} {p a : BitVec 64} {t : Tab} {rows : Nat} (h : TabAt d0 d p a t rows)
    (h8 : 8 < rows → 8 ∣ rows) (hw : ∀ o, o + 8 ≤ 72 → word d' (at' p o) = word d (at' p o))
    (hs : word d p ≠ BitVec.allOnes 64 → lenAt d p ≤ capAt d p → ∀ o, o + 16 ≤ 128 * lenAt d p →
      word128 d' (at' (ptrAt d p) o) = word128 d (at' (ptrAt d p) o)) : TabAt d0 d' p a t rows := by
  have w0 : word d' p = word d p := by
    have := hw 0 (by decide)
    rwa [at', add_ofNat_zero] at this
  have hp : ptrAt d' p = ptrAt d p := hw 8 (by decide)
  have hl : lenAt d' p = lenAt d p := congrArg BitVec.toNat (hw 16 (by decide))
  have hc : capAt d' p = capAt d p := congrArg BitVec.toNat w0
  have w128 : word128 d' (at' p 56) = word128 d (at' p 56) := by
    unfold word128
    have e : at' p 56 + BitVec.ofNat 64 8 = at' p 64 := by
      simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, hw 56 (by decide), hw 64 (by decide)]
  refine ⟨h.air, (hw 24 (by decide)).trans h.form, ⟨(hw 32 (by decide)).trans h.cols.1,
    (hw 40 (by decide)).trans h.cols.2⟩, (hw 48 (by decide)).trans h.tau, w128.trans h.weight, ?_⟩
  have hst := h.state
  revert hst
  rcases t.state with _ | st <;> intro hst
  · exact w0.trans hst
  · obtain ⟨n1, n2, na, n3⟩ := hst
    refine ⟨by rw [w0]; exact n1, by rw [hl, hc]; exact n2, by rw [hp]; exact na, ?_⟩
    rw [hp, hl]
    exact StateAt.keep n3 h8 (hs n1 n2)

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A walk's writes in region 0, as intervals. -/
def Xof (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ p ∈ lim, (R0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + p.2.2

/-- A byte the rounds read in the frame. -/
def InP (m : MachineData) (q : BitVec 64) : Prop :=
  ∃ r ∈ protR, (G m).toNat + r.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + r.2

/-- **Region-0 writes missing the protected bytes**: below the saves, off `InP`. -/
theorem lo_avoid (hpre : Pre K Kc D m) {lim : List (Nat × Nat × Nat)} (hav : avoidP lim = true) {q : BitVec 64}
    (hq : Xof m lim q) : Lo K m q ∧ ¬InP m q := by
  obtain ⟨h1, h2, h3, hw, hs, hg, hr, -⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  obtain ⟨p, hp, a, b⟩ := hq
  have hl := List.all_eq_true.mp hav p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hl
  refine ⟨⟨by omega, by omega⟩, fun ⟨r, hr', c, e⟩ => ?_⟩
  rcases hl.2 r hr' with h | h <;> omega

/-- A frame word missed by region-0 writes. -/
theorem miss_word (hpre : Pre K Kc D m) {lim : List (Nat × Nat × Nat)} {o : Nat} (ho : o + 8 ≤ 800)
    (hm : missW lim o = true) {i : Nat} (hi : i < 8) : ¬Xof m lim (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, hw, hs, hg, hr, -⟩ := geo hpre
  rintro ⟨p, hp, a, b⟩
  have hl := List.all_eq_true.mp hm p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at a b
  rcases hl with h | h <;> omega

/-- **Frame words missed by region-0 writes**, their offsets `os` decided. -/
theorem wordsAt_miss (hpre : Pre K Kc D m) {d d' : DataMem} {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws)
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (Xof m lim)) {os : List Nat}
    (hos : ws.map Prod.fst = os) (hm : os.all (fun o => decide (o + 8 ≤ 800) && missW lim o) = true) :
    WordsAt d' (G m) ws := by
  refine h.keep hf fun p hp i hi => ?_
  have hmem : p.1 ∈ os := hos ▸ List.mem_map_of_mem hp
  have := List.all_eq_true.mp hm _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact miss_word hpre this.1 this.2 hi

/-- A byte at frame offset `o + i` inside a protected range. -/
theorem prot_in (hpre : Pre K Kc D m) {o n : Nat} (ho : ∃ r ∈ protR, r.1 ≤ o ∧ o + n ≤ r.2) {i : Nat} (hi : i < n) :
    InP m (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, hw, hs, hg, hr, -⟩ := geo hpre
  obtain ⟨r, hr', a, b⟩ := ho
  have := protR_le r hr'
  refine ⟨r, hr', ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A protected frame word, kept. -/
theorem prot_word (hpre : Pre K Kc D m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → ¬InP m q) {o : Nat} (ho : ∃ r ∈ protR, r.1 ≤ o ∧ o + 8 ≤ r.2) :
    word d' (fa m o) = word d (fa m o) :=
  word_congr fun _ hi => hf _ fun hx => hX _ hx (prot_in hpre ho hi)

/-- **A byte of an owned block is kept** by writes below the saves. -/
theorem blk_keep (hpre : Pre K Kc D m) {d d' : DataMem} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → Lo K m q) {r : BitVec 64 × Nat} (hr : r ∈ bs) :
    KeepB d d' r := fun q hq => by
  refine hf q fun hx => ?_
  obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
  have hnw := (hH.map r hr).2
  unfold NoWrap at hnw
  have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
  have hA := blk_wr hH hr (w := Stack K m) (by simp [wrL]) hr0 (by show stack + K + 8 ≠ 0; omega)
  unfold Apart at hA
  obtain ⟨a, b⟩ := hX q hx
  rw [inRange_iff hnw] at hq
  simp only [Stack] at hA
  omega

omit [XHostV] [AllocModel] in
/-- **A block apart from the written one is kept.** -/
theorem keepB_apart {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {r0 r : BitVec 64 × Nat}
    (hX : ∀ q, X q → InRange r0.1 r0.2 q) (hn0 : NoWrap r0.1 r0.2) (hn : NoWrap r.1 r.2)
    (hA : r.2 ≠ 0 → r0.2 ≠ 0 → Apart r.1 r.2 r0.1 r0.2) : KeepB d d' r := fun q hq => hf q fun hx => by
  have hq0 := hX q hx
  unfold NoWrap at hn0 hn
  have h1 : r.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
  have h2 : r0.2 ≠ 0 := by intro h0; unfold InRange at hq0; omega
  have hA := hA h1 h2
  unfold Apart at hA
  rw [inRange_iff hn] at hq
  rw [inRange_iff hn0] at hq0
  omega

omit [XHostV] in
/-- A word of table `i`, kept with the tables' block. -/
theorem tab_word {d d' : DataMem} {tp : BitVec 64} (hH : Heap K m d (blks m d tp))
    (hT : KeepB d d' (tp, 72 * nA m)) {i : Nat} (hi : i < nA m) {o : Nat} (ho : o + 8 ≤ 72) :
    word d' (at' (tabA tp i) o) = word d (at' (tabA tp i) o) := by
  have e : at' (tabA tp i) o = tp + BitVec.ofNat 64 (72 * i + o) := by
    simp only [tabA, at', BitVec.add_assoc, BitVec.ofNat_add]
  rw [e]
  exact keepB_word (hH.map _ (by simp [blks])).2 hT (by simp only; omega)

omit [XHostV] in
/-- **The tables, with the tables' block and the states' blocks kept.** -/
theorem TabsAt.keep {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    (h : TabsAt m d tp ts kj rows) (hH : Heap K m d (blks m d tp)) (hT : KeepB d d' (tp, 72 * nA m))
    (hS : ∀ r ∈ stBlks d tp (nA m), KeepB d d' r) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i) :
    TabsAt m d' tp ts kj rows := by
  refine ⟨h.len, fun i hi => TabAt.keep (h.tab i hi) (h8 _) (fun o ho => tab_word hH hT hi ho)
    (fun hne hle o ho => ?_), h.joined⟩
  have hmem := mem_stBlks (d := d) (tp := tp) hi hne
  have hc0 : capAt d (tabA tp i) ≠ 0 := by omega
  have hb : (blkR d (tabA tp i) 128).2 = capAt d (tabA tp i) * 128 := by
    simp only [blkR, blkAt, hc0, ↓reduceIte]
  exact keepB_word128 (hH.map _ (List.mem_append_right _ hmem)).2 (hS _ hmem) (by rw [hb]; omega)

/-- The protected frame words kept. -/
def FrameKept (m : MachineData) (d d' : DataMem) : Prop :=
  ∀ o, (∃ r ∈ protR, r.1 ≤ o ∧ o + 8 ≤ r.2) → word d' (fa m o) = word d (fa m o)

omit [XHostV] in
/-- The owned blocks' list, with the protected frame words and the tables' block kept. -/
theorem blks_keep {d d' : DataMem} {tp : BitVec 64} (hH : Heap K m d (blks m d tp)) (hT : KeepB d d' (tp, 72 * nA m))
    (hfw : FrameKept m d d') : blks m d' tp = blks m d tp := by
  have hv : ∀ o, (∃ r ∈ protR, r.1 ≤ o ∧ o + 16 ≤ r.2) → blkR d' (fa m o) 16 = blkR d (fa m o) 16 := by
    intro o ho
    obtain ⟨r, hr, a, b⟩ := ho
    have hc : capAt d' (fa m o) = capAt d (fa m o) := congrArg BitVec.toNat (hfw o ⟨r, hr, a, by omega⟩)
    have hp : ptrAt d' (fa m o) = ptrAt d (fa m o) := by
      unfold ptrAt
      rw [fa_add]
      exact hfw _ ⟨r, hr, by omega, by omega⟩
    unfold blkR blkAt
    rw [hc, hp]
  have hs : stBlks d' tp (nA m) = stBlks d tp (nA m) := by
    unfold stBlks stBlksIn
    refine filterMap_congr' fun i hi => ?_
    have hi : i < nA m := by have := List.mem_range'_1.mp hi; omega
    have w0 : word d' (tabA tp i) = word d (tabA tp i) := by
      have := tab_word hH hT hi (o := 0) (by decide)
      rwa [at', add_ofNat_zero] at this
    have hb : blkR d' (tabA tp i) 128 = blkR d (tabA tp i) 128 := by
      unfold blkR blkAt capAt ptrAt
      rw [w0, show word d' (tabA tp i + BitVec.ofNat 64 8) = word d (tabA tp i + BitVec.ofNat 64 8) from
        tab_word hH hT hi (o := 8) (by decide)]
    rw [w0, hb]
  unfold blks
  rw [hv 472 (by decide), hv 584 (by decide), hs]

omit [XHostV] in
/-- **A vector whose header words are kept and whose block is kept.** -/
theorem vec_keep {d d' : DataMem} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs) (hk : Kept d d')
    (hfw : FrameKept m d d') (hlv : ∀ q, live d' q = live d q) {o : Nat}
    (ho : ∃ r ∈ protR, r.1 ≤ o ∧ o + 24 ≤ r.2) (hb : blkR d (fa m o) 16 ∈ bs)
    (hkb : KeepB d d' (blkR d (fa m o) 16)) {xs : List V} (hv : VecAt d (fa m o) 16 ∧ vecV d (fa m o) = xs) :
    VecAt d' (fa m o) 16 ∧ vecV d' (fa m o) = xs := by
  obtain ⟨r, hr, a, b⟩ := ho
  have w0 : word d' (fa m o) = word d (fa m o) := hfw o ⟨r, hr, a, by omega⟩
  have hp : ptrAt d' (fa m o) = ptrAt d (fa m o) := by
    unfold ptrAt
    rw [fa_add]
    exact hfw _ ⟨r, hr, by omega, by omega⟩
  have hl : lenAt d' (fa m o) = lenAt d (fa m o) := by
    unfold lenAt
    rw [fa_add, hfw _ ⟨r, hr, by omega, by omega⟩]
  refine ⟨hv.1.keep w0 hp hl hlv hk, ?_⟩
  rw [← hv.2]
  unfold vecV elV
  rw [hp, hl]
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.mp ht
  have hle := hv.1.le
  have hc0 : capAt d (fa m o) ≠ 0 := by omega
  have hbs : (blkR d (fa m o) 16).2 = capAt d (fa m o) * 16 := by simp only [blkR, blkAt, hc0, ↓reduceIte]
  exact keepB_word128 (hH.map _ hb).2 hkb (by rw [hbs]; omega)

omit [XHostV] in
/-- **What the rounds keep**, from what a write keeps: the protected frame words, the tables', the states' and
`chi`'s blocks, the registry, the owned blocks (`hp`); the `eq` table's vector given (`heq`). -/
theorem inRounds_core {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    {eqr eqr' chi : List V} (hR : InRounds K m tp d ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i)
    (hk : Kept d d') (hfw : FrameKept m d d') (hT : KeepB d d' (tp, 72 * nA m))
    (hS : ∀ r ∈ stBlks d tp (nA m), KeepB d d' r) (hC : KeepB d d' (blkR d (fa m 584) 16))
    (hlv : ∀ q, live d' q = live d q) (hp : Heap K m d' (blks m d tp))
    (heq : VecAt d' (fa m 472) 16 ∧ vecV d' (fa m 472) = eqr') : InRounds K m tp d' ts kj rows eqr' chi := by
  have hoffs : ∀ p ∈ wsS m tp, p.1 ∈ [72, 168, 176, 184, 280, 312, 608, 616] := by
    intro p hp
    simp only [wsS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hd : ∀ o ∈ [72, 168, 176, 184, 280, 312, 608, 616], ∃ r ∈ protR, r.1 ≤ o ∧ o + 8 ≤ r.2 := by decide
  refine ⟨fun p hp => (hfw p.1 (hd _ (hoffs p hp))).trans (hR.ws p hp), TabsAt.keep hR.tabs hR.hp hT hS h8, ?_,
    heq, vec_keep hR.hp hk hfw hlv (o := 584) (by decide) (by simp [blks]) hC hR.chiV, hR.chiL⟩
  rw [blks_keep hR.hp hT hfw]
  exact hp

/-- **What the rounds keep, through writes below the saves missing the protected bytes**, the states' rows multiples
of eight above eight. -/
theorem inRounds_keep (hpre : Pre K Kc D m) {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    {eqr chi : List V} (hR : InRounds K m tp d ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → Lo K m q ∧ ¬InP m q) (hk : Kept d d')
    (hps : ∀ q, PsBytes d (psP m) q → ¬Lo K m q) : InRounds K m tp d' ts kj rows eqr chi := by
  have hP : ∀ q, X q → ¬InP m q := fun q h => (hX q h).2
  have hL : ∀ q, X q → Lo K m q := fun q h => (hX q h).1
  have hfw : FrameKept m d d' := fun o ho => prot_word hpre hf hP ho
  have hb : ∀ r ∈ blks m d tp, KeepB d d' r := fun r hr => blk_keep hpre hR.hp hf hL hr
  have hlv : ∀ q, live d' q = live d q := live_eq hf fun i hi hx => lo_reg hpre (hL _ hx) i hi rfl
  exact inRounds_core hR h8 hk hfw (hb _ (by simp [blks])) (fun r hr => hb r (List.mem_append_right _ hr))
    (hb _ (by simp [blks])) hlv (heap_lo hpre hR.hp hf hL hk hps)
    (vec_keep hR.hp hk hfw hlv (o := 472) (by decide) (by simp [blks]) (hb _ (by simp [blks])) hR.eqV)

/-- `InRounds` through a walk's region-0 writes (decided `avoidP`). -/
theorem inRounds_walk (hpre : Pre K Kc D m) {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    {eqr chi : List V} (hR : InRounds K m tp d ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i)
    {lim : List (Nat × Nat × Nat)} (hav : avoidP lim = true) (hf : SameOutside d d' (Xof m lim)) (hk : Kept d d')
    (hps : ∀ q, PsBytes d (psP m) q → ¬Lo K m q) : InRounds K m tp d' ts kj rows eqr chi :=
  inRounds_keep hpre hR h8 hf (fun _ hq => lo_avoid hpre hav hq) hk hps

end

end

end X86.Pilot.ConstraintsProveKit
