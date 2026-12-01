module

public import X86.Pilot.WdcKit2

/-!
# `derive_config`'s loop: a vector's element as a region, a sum's offset, the frame's bytes through `grow_one`
-/

namespace X86.Pilot.WdcLoopKit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Pilot.WdcModel X86.Pilot.WdcKit
open X86.Pilot.WdcEntryKit X86.Pilot.WdcKit2

@[expose] public section

/-- A sum's offset split. -/
theorem add_split (p : BitVec 64) {a b c : Nat} (h : a = b + c) :
    p + BitVec.ofNat 64 a = p + BitVec.ofNat 64 b + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]


/-- An `if` whose condition fails. -/
theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]

/-- An `if` whose condition holds. -/
theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]

/-- The head's `-3` or `-1`: by RAX against 2. -/
theorem flagv (x : BitVec 64) : BinOp.apply .or .W64 (UnOp.apply .neg .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if (!CmpOp.apply .eq .W64 x (BitVec.ofNat 64 2)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
    (BitVec.ofNat 64 18446744073709551613) =
    if x = BitVec.ofNat 64 2 then BitVec.ofNat 64 18446744073709551613 else BitVec.ofNat 64 18446744073709551615 := by
  by_cases h : x = BitVec.ofNat 64 2
  · subst h
    decide +kernel
  · have hc : CmpOp.apply .eq .W64 x (BitVec.ofNat 64 2) = false := by
      rw [eqN, decide_eq_false_iff_not]
      exact fun h' => h (BitVec.eq_of_toNat_eq h')
    rw [hc, ite_f h]
    decide +kernel

theorem foldAt_pos {i : Nat} (h : 1 ≤ i) : foldAt i = 4 := by
  unfold foldAt
  rw [ite_f (by omega)]

/-- **The rate pushed at the head** of the turn with `L` of each. -/
theorem rateV {r L : Nat} (hL1 : 1 ≤ L) (hL : L ≤ 5) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 (foldAt (L - 1))) (BinOp.apply .add .W64
      (BitVec.ofNat 64 (rateAt r (L - 1))) (if BitVec.ofNat 64 (L + 1) = BitVec.ofNat 64 2 then
        BitVec.ofNat 64 18446744073709551613 else BitVec.ofNat 64 18446744073709551615)) =
      BitVec.ofNat 64 (rateAt r L) := by
  have rv : ∀ i, rateAt r i = r + 3 * i := fun _ => rfl
  rcases Nat.lt_or_ge L 2 with h | h
  · obtain rfl : L = 1 := by omega
    rw [ite_t rfl, addN, addN]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show foldAt (1 - 1) = 6 from rfl, rv, rv]
    exact mod_shift (by omega)
  · have hne : BitVec.ofNat 64 (L + 1) ≠ BitVec.ofNat 64 2 := fun h' => by
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    rw [ite_f hne, addN, addN]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, foldAt_pos (by omega), rv, rv]
    exact mod_shift (by omega)

/-- `L + 1 - 1`. -/
theorem decv (L : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 (L + 1)) (BitVec.ofNat 64 18446744073709551615) =
    BitVec.ofNat 64 L := by
  rw [addN]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact mod_shift (by omega)

/-- An equality test of numbers. -/
theorem eqv (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  rw [eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- An equality test against a number. -/
theorem eqv' (x : BitVec 64) (b : Nat) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 b) = decide (x.toNat = b) := by
  rw [eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

/-- The loop's exit test, for each small `L` and `(log_n - 12) / 4`. -/
theorem loop_tab : ∀ a : Fin 6, ∀ b : Fin 5, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64
    (BitVec.ofNat 64 (a.val + 1)) (BitVec.ofNat 64 (2 ^ 64 - 1 - b.val))) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 2) =
    decide (a.val = b.val + 1) := by
  decide +kernel

theorem loopv {L q : Nat} (hL : L ≤ 5) (hq : q ≤ 4) : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64
    (BitVec.ofNat 64 (L + 1)) (BitVec.ofNat 64 (2 ^ 64 - 1 - q))) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 2) =
    decide (L = q + 1) :=
  loop_tab ⟨L, by omega⟩ ⟨q, by omega⟩

/-- An element's address as the binary indexes it: `p + 8 j` split. -/
theorem aliasv (p : BitVec 64) (j c o : Nat) (h : j * 8 = c + o) :
    BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)) =
      p + BitVec.ofNat 64 c + BitVec.ofNat 64 o := by
  rw [mulN, ← add_split p h]
  simp only [BinOp.apply, low_W64, ext_W64]


/-- A table's offsets, each satisfying `P`. -/
theorem offs_all {ws : List (Nat × BitVec 64)} (os : List Nat) (he : ws.map Prod.fst = os) {P : Nat → Bool}
    (h : os.all P = true) : ∀ q ∈ ws, P q.1 = true := fun q hq =>
  List.all_eq_true.mp h q.1 (he ▸ List.mem_map_of_mem hq)

/-- The loop's words: 40 and from 72 below the return address's end. -/
theorem ws_off [AllocModel] [XHostV] {m : MachineData} :
    ∀ q ∈ ws m, 40 ≤ q.1 ∧ q.1 + 8 ≤ 208 ∧ (q.1 = 40 ∨ 72 ≤ q.1) := by
  intro q hq
  have h := offs_all [152, 160, 168, 176, 184, 192, 200, 40, 72, 80, 88] rfl
    (P := fun o => decide (40 ≤ o) && decide (o + 8 ≤ 208) && (decide (o = 40) || decide (72 ≤ o))) rfl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The vectors' headers, word by word. -/
theorem hdr_at {d : DataMem} {B : BitVec 64} {cF lF cL lL : Nat} {pF pL : BitVec 64}
    (h : WordsAt d B (hdr cF pF lF cL pL lL)) : word d (B + BitVec.ofNat 64 16) = BitVec.ofNat 64 cF ∧
      word d (B + BitVec.ofNat 64 24) = pF ∧ word d (B + BitVec.ofNat 64 32) = BitVec.ofNat 64 lF ∧
      word d (B + BitVec.ofNat 64 48) = BitVec.ofNat 64 cL ∧ word d (B + BitVec.ofNat 64 56) = pL ∧
      word d (B + BitVec.ofNat 64 64) = BitVec.ofNat 64 lL :=
  ⟨h (16, BitVec.ofNat 64 cF) (by simp [hdr]), h (24, pF) (by simp [hdr]), h (32, BitVec.ofNat 64 lF) (by simp [hdr]),
    h (48, BitVec.ofNat 64 cL) (by simp [hdr]), h (56, pL) (by simp [hdr]), h (64, BitVec.ofNat 64 lL) (by simp [hdr])⟩

theorem hdr_of {d : DataMem} {B : BitVec 64} {cF lF cL lL : Nat} {pF pL : BitVec 64}
    (h16 : word d (B + BitVec.ofNat 64 16) = BitVec.ofNat 64 cF) (h24 : word d (B + BitVec.ofNat 64 24) = pF)
    (h32 : word d (B + BitVec.ofNat 64 32) = BitVec.ofNat 64 lF)
    (h48 : word d (B + BitVec.ofNat 64 48) = BitVec.ofNat 64 cL) (h56 : word d (B + BitVec.ofNat 64 56) = pL)
    (h64 : word d (B + BitVec.ofNat 64 64) = BitVec.ofNat 64 lL) : WordsAt d B (hdr cF pF lF cL pL lL) := by
  intro p hp
  simp only [hdr, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- A walk's frame, from each written range. -/
theorem walkFr [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {Y : BitVec 64 → Prop} (hY : ∀ q ∈ lim, ∀ b sz, R[q.1]? = some (b, sz) → ∀ a : BitVec 64,
      b.toNat + q.2.1 ≤ a.toNat → a.toNat < b.toNat + q.2.2 → Y a) : SameOutside d.dmem st.data.dmem Y :=
  (hm.sameOutside_within hwf hw).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => hY q hq b sz hb a h1 h2

section
variable [AllocModel]

/-- Element `i` of a block, a word: data memory, not wrapping, at its offset. -/
theorem blkPart {m : MachineData} {d : DataMem} {p : BitVec 64} {c : Nat} (hb : Blk m d p c) {i : Nat} (hi : i < c) :
    Mapped d (p + BitVec.ofNat 64 (8 * i)) 8 ∧ NoWrap (p + BitVec.ofNat 64 (8 * i)) 8 ∧
      (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := by
  have hn := hb.nw
  unfold NoWrap at hn
  have e : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hm, hw⟩ := part_ok hb.map hb.nw (Kept.refl _) (b := p + BitVec.ofNat 64 (8 * i)) (n := 8)
    (by rw [e]; omega) (by rw [e]; omega)
  exact ⟨hm, hw, e⟩

omit [AllocModel] in
/-- The words of a block through a change outside it. -/
theorem vals_keep {d d' : DataMem} {p : BitVec 64} {c L : Nat} {f : Nat → Nat}
    (hL : L ≤ c) (hv : ∀ i < L, word d (p + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (f i)) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ i < c * 8, ¬X (p + BitVec.ofNat 64 i)) :
    ∀ i < L, word d' (p + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (f i) := by
  intro i hi
  refine (hf.word fun j hj => ?_).trans (hv i hi)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hX _ (by omega)

omit [AllocModel] in
/-- The words of a block moved: the new block's first words the old's. -/
theorem vals_copy {d d' : DataMem} {p p2 : BitVec 64} {n L : Nat} {f : Nat → Nat}
    (hc : ∀ i < n, d'.get? (p2 + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) (hL : 8 * L ≤ n)
    (hv : ∀ i < L, word d (p + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (f i)) :
    ∀ i < L, word d' (p2 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (f i) := by
  intro i hi
  refine (PushKit.word_shift fun j hj => ?_).trans (hv i hi)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hc _ (by omega)

/-- **What a loop point keeps, through a change of no byte.** -/
theorem body_same [XHostV] {m d d' : MachineData} {cF lF cL lL : Nat} {pF pL : BitVec 64}
    (hb : Body m cF pF lF cL pL lL d) (h : SameOutside d.dmem d'.dmem fun _ => False) (hdf : d'.df = d.df) :
    Body m cF pF lF cL pL lL d' := by
  have hk : Kept d.dmem d'.dmem := fun q hq => by rw [h q id]; exact hq
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq h fun _ _ h => h
  exact ⟨hb.sh, hb.cf.keep h (fun _ _ _ _ h => h) hdf hk, hb.hd.keep h (fun _ _ _ _ h => h), blk_keep hb.bF hk (hl _),
    blk_keep hb.bL hk (hl _), hb.ap, hb.hlF, hb.hlL, hb.cF16, hb.cL16,
    vals_keep hb.hlF hb.vF h fun _ _ h => h, vals_keep hb.hlL hb.vL h fun _ _ h => h,
    hb.fr.trans h |>.mono fun q hq => hq.elim id False.elim⟩

end


section
variable [AllocModel] [XHostV]

/-- A frame byte outside a frame range. -/
theorem nfrA {m : MachineData} (hpre : Pre m) {a n o i : Nat} (ha : a + n ≤ 200) (ho : o + 8 ≤ 208) (hi : i < 8)
    (hd : a + n ≤ o + i ∨ o + i < a) :
    ¬InRange (B m + BitVec.ofNat 64 a) n (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, -, h0, h8, -⟩ := geo hpre
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A block's byte outside a frame range. -/
theorem blk_nfrA {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64} {c : Nat} (hb : Blk m d p c)
    {a n i : Nat} (ha : a + n ≤ 200) (hi : i < c * 8) :
    ¬InRange (B m + BitVec.ofNat 64 a) n (p + BitVec.ofNat 64 i) := by
  obtain ⟨hB, -, h0, h8, -⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have ap := blk_out hb fm fn (by decide) (by omega)
  have hn := hb.nw
  unfold Apart at ap
  unfold NoWrap at hn
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame byte outside a block's element. -/
theorem frm_nelem {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64} {c : Nat} (hb : Blk m d p c)
    {j o i : Nat} (hj : j < c) (ho : o + 8 ≤ 208) (hi : i < 8) :
    ¬InRange (p + BitVec.ofNat 64 (8 * j)) 8 (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, -, h0, h8, -⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have ap := blk_out hb fm fn (by decide) (by omega)
  have hn := hb.nw
  unfold Apart at ap
  unfold NoWrap at hn
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
/-- Another block's byte outside an element. -/
theorem blk_nelem {m : MachineData} {d : DataMem} {p q : BitVec 64} {c c' : Nat} (hp : Blk m d p c)
    (hq : Blk m d q c') (hap : Apart q (c' * 8) p (c * 8)) {j i : Nat} (hj : j < c) (hi : i < c' * 8) :
    ¬InRange (p + BitVec.ofNat 64 (8 * j)) 8 (q + BitVec.ofNat 64 i) := by
  have hn := hp.nw
  have hn' := hq.nw
  unfold Apart at hap
  unfold NoWrap at hn hn'
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
/-- Another element's byte. -/
theorem elem_nelem {m : MachineData} {d : DataMem} {p : BitVec 64} {c : Nat} (hp : Blk m d p c) {j j' i : Nat}
    (hj : j < c) (hj' : j' < c) (hne : j' ≠ j) (hi : i < 8) :
    ¬InRange (p + BitVec.ofNat 64 (8 * j)) 8 (p + BitVec.ofNat 64 (8 * j') + BitVec.ofNat 64 i) := by
  have hn := hp.nw
  unfold NoWrap at hn
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
/-- An element's bytes are in `Wr`. -/
theorem elemWr {m : MachineData} {d : DataMem} {p : BitVec 64} {c j : Nat} (hp : Blk m d p c) (hj : j < c)
    {q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 (8 * j)) 8 q) : Wr m q := by
  have hn := hp.nw
  unfold NoWrap at hn
  refine .inr (.inr (.inr (WdcKit2.fresh_byte hp.fr ?_)))
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  exact (inRange_iff (by omega)).mpr (by omega)

/-- A frame range's bytes are in `Wr`. -/
theorem frWr {m : MachineData} (hpre : Pre m) {a n : Nat} (ha : a + n ≤ 200) {q : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 a) n q) : Wr m q := by
  obtain ⟨hB, -, h0, h8, -⟩ := geo hpre
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  exact b_win hpre ((inRange_iff (by omega)).mpr (by omega))

/-- A registry byte outside a frame range. -/
theorem reg_nfrA {m : MachineData} (hpre : Pre m) {a n i : Nat} (ha : a + n ≤ 200) (hi : i < size) :
    ¬InRange (B m + BitVec.ofNat 64 a) n (base + BitVec.ofNat 64 i) := by
  obtain ⟨hB, -, h0, h8, -⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at fg
  unfold NoWrap at b0
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **What a loop point keeps, through a walk writing the return address's slot.** -/
theorem body_frame {m d d' : MachineData} (hpre : Pre m) {cF lF cL lL : Nat} {pF pL : BitVec 64}
    (hb : Body m cF pF lF cL pL lL d)
    (h : SameOutside d.dmem d'.dmem fun q => InRange (B m + BitVec.ofNat 64 8) 8 q) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) : Body m cF pF lF cL pL lL d' := by
  obtain ⟨h16, h24, h32, h48, h56, h64⟩ := hdr_at hb.hd
  have fX : ∀ o, 16 ≤ o → o + 8 ≤ 208 → ∀ i < 8,
      ¬InRange (B m + BitVec.ofNat 64 8) 8 (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o h1 h2 i hi => nfrA hpre (a := 8) (n := 8) (by decide) h2 hi (by omega)
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq h fun i hi => reg_nfrA hpre (a := 8) (n := 8) (by decide) hi
  exact ⟨hb.sh, hb.cf.keep h (fun q hq i hi => fX q.1 (by have := ws_off (m := m) q hq; omega)
      (ws_off q hq).2.1 i hi) hdf hk,
    hdr_of ((h.word (fX 16 (by decide) (by decide))).trans h16) ((h.word (fX 24 (by decide) (by decide))).trans h24)
      ((h.word (fX 32 (by decide) (by decide))).trans h32) ((h.word (fX 48 (by decide) (by decide))).trans h48)
      ((h.word (fX 56 (by decide) (by decide))).trans h56) ((h.word (fX 64 (by decide) (by decide))).trans h64),
    blk_keep hb.bF hk (hl _), blk_keep hb.bL hk (hl _), hb.ap, hb.hlF, hb.hlL, hb.cF16, hb.cL16,
    vals_keep hb.hlF hb.vF h fun i hi => blk_nfrA hpre hb.bF (a := 8) (n := 8) (by decide) hi,
    vals_keep hb.hlL hb.vL h fun i hi => blk_nfrA hpre hb.bL (a := 8) (n := 8) (by decide) hi,
    (hb.fr.trans h).mono fun q hq => hq.elim id (frWr hpre (a := 8) (n := 8) (by decide))⟩

/-- The predicate a push's walk writes: the return address's slot, a length word, an element. -/
def PushX (m : MachineData) (o : Nat) (p : BitVec 64) (j : Nat) (q : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 8) 8 q ∨ InRange (B m + BitVec.ofNat 64 o) 8 q ∨
    InRange (p + BitVec.ofNat 64 (8 * j)) 8 q

/-- A frame word from 16 outside a push's writes (length word at `o`). -/
theorem pushX_fr {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o + 8 ≤ 200) {p : BitVec 64} {c j : Nat}
    {d : DataMem} (hb : Blk m d p c) (hj : j < c) {w : Nat} (h1 : 16 ≤ w) (h2 : w + 8 ≤ 208)
    (h3 : w + 8 ≤ o ∨ o + 8 ≤ w) : ∀ i < 8, ¬PushX m o p j (B m + BitVec.ofNat 64 w + BitVec.ofNat 64 i) :=
  fun i hi hx => hx.elim (nfrA hpre (a := 8) (n := 8) (by decide) h2 hi (by omega)) fun hx =>
    hx.elim (nfrA hpre (a := o) (n := 8) ho h2 hi (by omega)) (frm_nelem hpre hb hj h2 hi)

/-- Another block's byte outside a push's writes. -/
theorem pushX_blk {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o + 8 ≤ 200) {p q : BitVec 64} {c c' j : Nat}
    {d : DataMem} (hb : Blk m d p c) (hq : Blk m d q c') (hap : Apart q (c' * 8) p (c * 8)) (hj : j < c) :
    ∀ i < c' * 8, ¬PushX m o p j (q + BitVec.ofNat 64 i) :=
  fun i hi hx => hx.elim (blk_nfrA hpre hq (a := 8) (n := 8) (by decide) hi) fun hx =>
    hx.elim (blk_nfrA hpre hq (a := o) (n := 8) ho hi) (blk_nelem hb hq hap hj hi)

/-- The push's own block: the elements before `j` outside its writes. -/
theorem pushX_own {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o + 8 ≤ 200) {p : BitVec 64} {c j : Nat}
    {d : DataMem} (hb : Blk m d p c) (hj : j < c) {f : Nat → Nat} {d' : DataMem} (h : SameOutside d d' (PushX m o p j))
    (hv : ∀ i < j, word d (p + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (f i))
    (hw : word d' (p + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (f j)) :
    ∀ i < j + 1, word d' (p + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (f i) := by
  intro i hi
  rcases Nat.lt_or_ge i j with hi' | hi'
  · refine (h.word fun k hk hx => ?_).trans (hv i hi')
    rcases hx with hx | hx | hx
    · exact blk_nfrA hpre hb (a := 8) (n := 8) (i := 8 * i + k) (by decide) (by omega)
        (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx)
    · exact blk_nfrA hpre hb (a := o) (n := 8) (i := 8 * i + k) ho (by omega)
        (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx)
    · exact elem_nelem hb hj (by omega) (by omega) hk hx
  · obtain rfl : i = j := by omega
    exact hw

/-- A push's writes are in `Wr`. -/
theorem pushX_wr {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o + 8 ≤ 200) {p : BitVec 64} {c j : Nat}
    {d : DataMem} (hb : Blk m d p c) (hj : j < c) {q : BitVec 64} (h : PushX m o p j q) : Wr m q :=
  h.elim (frWr hpre (a := 8) (n := 8) (by decide)) fun h => h.elim (frWr hpre (a := o) (n := 8) ho) (elemWr hb hj)

/-- **A loop point through the rates' push**: `rates[L]` and its length written. -/
theorem bodyP {m d d' : MachineData} (hpre : Pre m) {cF lF cL L : Nat} {pF pL : BitVec 64}
    (hb : Body m cF pF lF cL pL L d) (hlt : L < cL) (h : SameOutside d.dmem d'.dmem (PushX m 64 pL L))
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) (hl : ∀ q, live d'.dmem q = live d.dmem q)
    (h64 : word d'.dmem (B m + BitVec.ofNat 64 64) = BitVec.ofNat 64 (L + 1))
    (hv : word d'.dmem (pL + BitVec.ofNat 64 (8 * L)) = BitVec.ofNat 64 (rateAt (rOf m) L)) :
    Body m cF pF lF cL pL (L + 1) d' := by
  obtain ⟨h16, h24, h32, h48, h56, -⟩ := hdr_at hb.hd
  have fX := fun w h1 h2 h3 => pushX_fr hpre (o := 64) (by decide) hb.bL hlt (w := w) h1 h2 h3
  exact ⟨hb.sh, hb.cf.keep h (fun q hq => fX q.1 (by have := ws_off (m := m) q hq; omega) (ws_off q hq).2.1
      (by have := ws_off (m := m) q hq; omega)) hdf hk,
    hdr_of ((h.word (fX 16 (by decide) (by decide) (by decide))).trans h16)
      ((h.word (fX 24 (by decide) (by decide) (by decide))).trans h24)
      ((h.word (fX 32 (by decide) (by decide) (by decide))).trans h32)
      ((h.word (fX 48 (by decide) (by decide) (by decide))).trans h48)
      ((h.word (fX 56 (by decide) (by decide) (by decide))).trans h56) h64,
    blk_keep hb.bF hk (hl _), blk_keep hb.bL hk (hl _), hb.ap, hb.hlF, hlt, hb.cF16, hb.cL16,
    vals_keep hb.hlF hb.vF h (pushX_blk hpre (o := 64) (by decide) hb.bL hb.bF hb.ap hlt),
    pushX_own hpre (o := 64) (by decide) hb.bL hlt h hb.vL hv,
    (hb.fr.trans h).mono fun q hq => hq.elim id (pushX_wr hpre (o := 64) (by decide) hb.bL hlt)⟩

/-- **A loop point through the folds' push**: `folds[L]` and its length written. -/
theorem bodyQ {m d d' : MachineData} (hpre : Pre m) {cF cL L lL : Nat} {pF pL : BitVec 64}
    (hb : Body m cF pF L cL pL lL d) (hlt : L < cF) (h : SameOutside d.dmem d'.dmem (PushX m 32 pF L))
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) (hl : ∀ q, live d'.dmem q = live d.dmem q)
    (h32 : word d'.dmem (B m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (L + 1))
    (hv : word d'.dmem (pF + BitVec.ofNat 64 (8 * L)) = BitVec.ofNat 64 (foldAt L)) :
    Body m cF pF (L + 1) cL pL lL d' := by
  obtain ⟨h16, h24, -, h48, h56, h64⟩ := hdr_at hb.hd
  have fX := fun w h1 h2 h3 => pushX_fr hpre (o := 32) (by decide) hb.bF hlt (w := w) h1 h2 h3
  exact ⟨hb.sh, hb.cf.keep h (fun q hq => fX q.1 (by have := ws_off (m := m) q hq; omega) (ws_off q hq).2.1
      (by have := ws_off (m := m) q hq; omega)) hdf hk,
    hdr_of ((h.word (fX 16 (by decide) (by decide) (by decide))).trans h16)
      ((h.word (fX 24 (by decide) (by decide) (by decide))).trans h24) h32
      ((h.word (fX 48 (by decide) (by decide) (by decide))).trans h48)
      ((h.word (fX 56 (by decide) (by decide) (by decide))).trans h56)
      ((h.word (fX 64 (by decide) (by decide) (by decide))).trans h64),
    blk_keep hb.bF hk (hl _), blk_keep hb.bL hk (hl _), hb.ap, hlt, hb.hlL, hb.cF16, hb.cL16,
    pushX_own hpre (o := 32) (by decide) hb.bF hlt h hb.vF hv,
    vals_keep hb.hlL hb.vL h (pushX_blk hpre (o := 32) (by decide) hb.bF hb.bL (apart_symm hb.ap) hlt),
    (hb.fr.trans h).mono fun q hq => hq.elim id (pushX_wr hpre (o := 32) (by decide) hb.bF hlt)⟩

end

end

end X86.Pilot.WdcLoopKit
