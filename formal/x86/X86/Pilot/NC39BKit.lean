module

public import X86.Pilot.NC39Defs

/-!
# `eq_sums`' fold block task: the kit of the fold-index and store steps

The frame's places (`gp`, `mapG`), a walk's frame writes as ranges of offsets (`FrL`, `frL_walk`) and the words they
keep (`words_keepL`); what every point keeps through frame writes (`bs_keepF`, `bk_keepF`, `rw_keepF`, `vi_keepF`)
and through the store of an output slot (`done_keep`); the read-only inputs (`ro_word`).
-/

namespace X86.Pilot.NC39BKit

open X86.Sym X86.Model X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel

@[expose] public section

/-- A byte of a mapped range is data memory. -/
theorem some_of_mapped {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hn : NoWrap a n)
    (h1 : a.toNat ≤ q.toNat) (h2 : q.toNat < a.toNat + n) : (d.get? q).isSome := by
  unfold NoWrap at hn
  have e : q = a + BitVec.ofNat 64 (q.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e]
  exact h _ (by omega)

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem add_off (a : BitVec 64) (o j : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem w128_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64}
    (ha : ∀ i < 16, ¬X (a + BitVec.ofNat 64 i)) : word128 d' a = word128 d a := by
  unfold word128
  rw [hf.word fun i hi => by rw [add_off]; exact ha _ (by omega), hf.word fun i hi => ha i (by omega)]

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- Bytes of the frame in the ranges `lim`, offsets from `G`. -/
def FrL [AllocModel] (m : MachineData) (lim : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ q ∈ lim, (G m).toNat + q.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2

/-- The words at the offsets miss the ranges. -/
def avoidL (offs : List Nat) (lim : List (Nat × Nat)) : Bool :=
  offs.all fun o => lim.all fun q => decide (o + 8 ≤ q.1) || decide (q.2 ≤ o)

/-- The ranges lie in the frame. -/
def inFr (lim : List (Nat × Nat)) : Bool := lim.all fun q => decide (q.2 ≤ 336)

/-- The frame's words a block's points keep. -/
def bkO : List Nat := [16, 24, 32, 104, 120, 128]

/-- The frame's words a fold index's points keep besides. -/
def rwO : List Nat := [112, 152, 160, 176]

/-- The frame words' offsets. -/
def wsO : List Nat := [40, 136, 144, 280, 288, 296, 304, 312, 320, 328]

theorem ws_fst [AllocModel] {m : MachineData} : (ws m).map Prod.fst = wsO := rfl

section
variable [AllocModel]

theorem inFr_mem {m : MachineData} {lim : List (Nat × Nat)} (hin : inFr lim = true) {p : BitVec 64}
    (h : FrL m lim p) : (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 336 := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := of_decide_eq_true (List.all_eq_true.mp hin q hq)
  omega

/-- A walk's writes, all in the frame (region 0 at `G`), as ranges. -/
theorem frL_walk [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : R[0]? = some (G m, 336)) (hl : lim.all (fun p => p.1 == 0) = true) :
    SameOutside d.dmem st'.data.dmem (FrL m (lim.map fun p => (p.2.1, p.2.2))) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
    have h0 : p.1 = 0 := beq_iff_eq.mp (List.all_eq_true.mp hl p hp)
    simp only [Env.ofMachine_regions] at hbq
    rw [h0, hr] at hbq
    cases hbq
    exact ⟨(p.2.1, p.2.2), List.mem_map.mpr ⟨p, hp, rfl⟩, h1, h2⟩

/-- **Frame words a write misses**, decided by `avoidL`. -/
theorem words_keepL {m : MachineData} (hg : (G m).toNat + 336 ≤ 2 ^ 64) {d d' : DataMem}
    {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws) {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hav : avoidL (ws.map Prod.fst) lim = true)
    (hws : (ws.map Prod.fst).all (fun o => decide (o + 8 ≤ 336)) = true) :
    WordsAt d' (G m) ws :=
  h.keep hf fun p hp i hi ⟨q, hq, h1, h2⟩ => by
    have hpm : p.1 ∈ ws.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h8 := of_decide_eq_true (List.all_eq_true.mp hws p.1 hpm)
    have hq' := List.all_eq_true.mp (List.all_eq_true.mp hav p.1 hpm) q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq'
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

/-- A frame word a write misses. -/
theorem word_keepL {m : MachineData} (hg : (G m).toNat + 336 ≤ 2 ^ 64) {d d' : DataMem} {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) {o : Nat} (hav : avoidL [o] lim = true) (ho : o + 8 ≤ 336) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := by
  have h := words_keepL hg (ws := [(o, word d (G m + BitVec.ofNat 64 o))]) (d' := d')
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl) hf hav
    (by simp only [List.map, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]; omega)
  exact h _ (List.mem_singleton_self _)

/-! ## The places -/

variable [XHostV]

theorem gp {m : MachineData} (hpre : Pre m) :
    (G m).toNat + 328 = (rspOf m).toNat ∧ (T m).toNat + stack + 72 = (G m).toNat ∧ (G m).toNat % 16 = 0 ∧
      (G m).toNat + 336 ≤ 2 ^ 64 := by
  have hs := hpre.sp
  have ha := hpre.al
  have hk := hpre.kNw
  unfold NoWrap at hk
  simp only [← Nat.add_assoc] at hk
  have h1 : (G m).toNat = (rspOf m).toNat - 328 := toNat_below (show 328 ≤ (rspOf m).toNat by omega)
  have h2 : (T m).toNat = (rspOf m).toNat - (stack + 400) := toNat_below hs
  omega

omit [AllocModel] [XHostV] in
theorem g_add (m : MachineData) : G m + BitVec.ofNat 64 328 = rspOf m := BitVec.sub_add_cancel _ _

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 336 ∧ NoWrap (G m) 336 := by
  obtain ⟨_, h1, h2, h3⟩ := gp hpre
  have hn := hpre.kNw
  unfold NoWrap at hn
  simp only [← Nat.add_assoc] at hn
  have e1 : (T m).toNat ≤ (G m).toNat := by omega_only [h1]
  have e2 : (G m).toNat + 336 ≤ (T m).toNat + (stack + 408) := by omega_only [h1]
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (b := G m) (n' := 336) e1 e2).of_kept hk, by unfold NoWrap; omega_only [h3]⟩

/-- A read-only input and the frame are apart. -/
theorem ro_apartG {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hr : Ro m a n) :
    Apart (G m) 336 a n := by
  obtain ⟨_, h1, h2, h3⟩ := gp hpre
  have hk := hr.k
  unfold Apart at hk ⊢
  omega

/-- Frame bytes are in the stack window. -/
theorem frL_T {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat)} (hin : inFr lim = true) {p : BitVec 64}
    (h : FrL m lim p) : InRange (T m) (stack + 408) p := by
  obtain ⟨_, h1, _, _⟩ := gp hpre
  have hk := hpre.kNw
  unfold NoWrap at hk
  have := inFr_mem hin h
  rw [inRange_iff hk]
  omega

/-- Output slot `b`'s byte `o`, as a number. -/
theorem out_nat {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) {o : Nat}
    (ho : o < 24) :
    (outE m b + BitVec.ofNat 64 o).toNat = (outE m (sOf m)).toNat + 24 * (b - sOf m) + o := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have e : outE m b + BitVec.ofNat 64 o = outE m (sOf m) + BitVec.ofNat 64 (24 * (b - sOf m) + o) := by
    unfold outE
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
/-- A block allocated since the entry and a byte of data memory at the entry: the byte is not the block's. -/
theorem blk_notM {m : MachineData} {d : DataMem} {p q : BitVec 64} {n : Nat} (hB : Blk m d p n)
    (hq : (m.dmem.get? q).isSome) : ¬InRange p n q := by
  intro h
  have hn := hB.nw
  unfold NoWrap at hn
  rw [inRange_iff hn] at h
  have := hB.fresh (q.toNat - p.toNat) (by omega)
  rw [show p + BitVec.ofNat 64 (q.toNat - p.toNat) = q from by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  rw [this] at hq
  exact absurd hq (by decide)

/-- The stack window's bytes miss a block allocated since the entry. -/
theorem T_notBlk {m : MachineData} (hpre : Pre m) {d : DataMem} {p q : BitVec 64} {n : Nat} (hB : Blk m d p n)
    (hq : InRange (T m) (stack + 408) q) : ¬InRange p n q := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  rw [inRange_iff k0] at hq
  exact blk_notM hB (some_of_mapped hpre.kMap hpre.kNw (by omega) (by omega))

/-- Output slot `b`'s bytes miss a block allocated since the entry. -/
theorem out_notBlk {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) {d : DataMem}
    {p q : BitVec 64} {n : Nat} (hB : Blk m d p n) (hq : InRange (outE m b) 24 q) : ¬InRange p n q := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have hO := out_nat hpre h1 h2 (o := 0) (by decide)
  rw [BitVec.add_zero] at hO
  have hie : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  rw [inRange_iff (by omega), hO] at hq
  exact blk_notM hB (some_of_mapped hpre.oMap hpre.oNw (by omega) (by omega))

/-! ## What a step may write -/

/-- The bytes a step of block `b` may write: the stack, output slot `b`. -/
def WOk (m : MachineData) (b : Nat) (q : BitVec 64) : Prop :=
  InRange (T m) (stack + 408) q ∨ InRange (outE m b) 24 q

/-- An output byte of a slot before `b` is not one a step of block `b` may write. -/
theorem out_notW {m : MachineData} (hpre : Pre m) {b b' : Nat} (h1 : sOf m ≤ b') (h2 : b' < b) (hb : b < eOf m)
    {o : Nat} (ho : o < 24) : ¬WOk m b (outE m b' + BitVec.ofNat 64 o) := by
  have oK := hpre.oK
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  unfold Apart at oK
  unfold NoWrap at o0 k0
  have hq := out_nat hpre h1 (by omega) ho
  rintro (h | h)
  · rw [inRange_iff k0] at h; omega
  · have hq' := out_nat hpre (by omega) hb (o := 0) (by decide)
    rw [BitVec.add_zero] at hq'
    have : 24 * (b' - sOf m) + 24 ≤ 24 * (b - sOf m) := by omega
    have : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
    rw [inRange_iff (show (outE m b).toNat + 24 ≤ 2 ^ 64 by omega), hq'] at h
    omega

/-- A byte of a block allocated since the entry is not one a step may write. -/
theorem blk_notW {m : MachineData} (hpre : Pre m) {d : DataMem} {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m)
    {p : BitVec 64} {n : Nat} (hB : Blk m d p n) {i : Nat} (hi : i < n) : ¬WOk m b (p + BitVec.ofNat 64 i) := by
  have hn := hB.nw
  unfold NoWrap at hn
  have hin : InRange p n (p + BitVec.ofNat 64 i) := by
    rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
    omega
  rintro (h | h)
  · exact T_notBlk hpre hB h hin
  · exact out_notBlk hpre hs hb hB h hin

/-- An output word of a slot before `b`, kept. -/
theorem out_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {b b' : Nat}
    (h1 : sOf m ≤ b') (h2 : b' < b) (hb : b < eOf m) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → WOk m b q) {o : Nat} (ho : o + 8 ≤ 24) :
    word d' (outE m b' + BitVec.ofNat 64 o) = word d (outE m b' + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => out_notW hpre h1 h2 hb (o := o + j) (by omega) (hX _ (by rwa [add_off] at hx))

/-- A word of a block allocated since the entry, kept. -/
theorem blk_keep {m : MachineData} (hpre : Pre m) {d d' d0 : DataMem} {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m)
    {p : BitVec 64} {n : Nat} (hB : Blk m d0 p n) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → WOk m b q) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => blk_notW hpre hs hb hB (i := o + j) (by omega) (hX _ (by rwa [add_off] at hx))

/-- A 16-byte word of a block allocated since the entry, kept. -/
theorem blk_keep128 {m : MachineData} (hpre : Pre m) {d d' d0 : DataMem} {b : Nat} (hs : sOf m ≤ b)
    (hb : b < eOf m) {p : BitVec 64} {n : Nat} (hB : Blk m d0 p n) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → WOk m b q) {o : Nat} (ho : o + 16 ≤ n) :
    word128 d' (p + BitVec.ofNat 64 o) = word128 d (p + BitVec.ofNat 64 o) := by
  unfold word128
  rw [add_off, blk_keep hpre hs hb hB hf hX (o := o + 8) (by omega), blk_keep hpre hs hb hB hf hX (o := o) (by omega)]

omit [XHostV] in
theorem Blk.keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n) (hk : Kept d d')
    (hl : live d' p = live d p) : Blk m d' p n :=
  ⟨h.ne, h.al, h.nw, h.map.of_kept hk, h.rg, h.fresh, hl.trans h.lv⟩

/-- **The done slots, through a step** whose writes it may make, the registry kept. -/
theorem done_keep {m : MachineData} (hpre : Pre m) {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m) {d d' : DataMem}
    (h : Done m d b) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → WOk m b q) (hk : Kept d d') (hlv : ∀ q, live d' q = live d q) : Done m d' b := by
  have hP : ∀ b', sOf m ≤ b' → b' < b → slotP m d' b' = slotP m d b' := fun b' h1 h2 =>
    out_keep hpre h1 h2 hb hf hX (o := 8) (by decide)
  refine ⟨fun b' h1 h2 => ?_, fun b1 b2 h1 h2 h3 hw => ?_⟩
  · have hS := h.slot b' h1 h2
    refine ⟨?_, (out_keep hpre h1 h2 hb hf hX (o := 16) (by decide)).trans hS.len, fun hw => ?_, fun hw => ?_,
      fun t ht => ?_⟩
    · have := out_keep hpre h1 h2 hb hf hX (o := 0) (by decide)
      simp only [BitVec.add_zero] at this
      exact this.trans hS.cap
    · rw [hP b' h1 h2]; exact hS.z hw
    · rw [hP b' h1 h2]; exact Blk.keep (hS.blk hw) hk (hlv _)
    · have hw : nA m ≠ 0 := by omega
      rw [hP b' h1 h2, blk_keep128 hpre hs hb (hS.blk hw) hf hX (by omega)]
      exact hS.val t ht
  · rw [hP b1 h1 (by omega), hP b2 (by omega) h3]
    exact h.ap b1 b2 h1 h2 h3 hw

/-- A read-only input's word, as the entry had it. -/
theorem ro_word {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : DataMem}
    (hfr : SameOutside m.dmem d (XT m b)) {a : BitVec 64} {n : Nat} (hr : Ro m a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  have hk := hr.k
  have hO := hr.o
  have hg := hr.g
  have hn := hr.nw
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at hk hO hg
  unfold NoWrap at hn o0 k0 b0
  have h24 : 24 * (b - sOf m) ≤ 24 * (eOf m - sOf m) := by omega
  refine hfr.word fun j hj hx => ?_
  rw [add_off] at hx
  have hq : (a + BitVec.ofNat 64 (o + j)).toNat = a.toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
  rcases hx with hx | hx | hx | hx
  · rw [inRange_iff (by omega), hq] at hx; omega
  · rw [inRange_iff b0, hq] at hx; omega
  · rw [inRange_iff k0, hq] at hx; omega
  · have := hr.map (o + j) (by omega)
    rw [hx] at this
    exact absurd this (by decide)

theorem ro_word0 {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : DataMem}
    (hfr : SameOutside m.dmem d (XT m b)) {a : BitVec 64} {n : Nat} (hr : Ro m a n) (ho : 8 ≤ n) :
    word d a = word m.dmem a := by
  have := ro_word hpre hb hfr hr (o := 0) ho
  rwa [BitVec.add_zero] at this

/-- The registry, through frame writes. -/
theorem live_frL {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hin : inFr lim = true) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun i hi hq => by
    have h1 := frL_T hpre hin hq
    have k0 := hpre.kG
    have k1 := hpre.kNw
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at k0
    unfold NoWrap at k1 b0
    rw [inRange_iff k1, toNat_add_ofNat _ _ (by omega)] at h1
    omega

/-- The task's frame, through frame writes. -/
theorem xt_keepF {m : MachineData} (hpre : Pre m) {b : Nat} {d d' : DataMem}
    (hfr : SameOutside m.dmem d (XT m b)) {lim : List (Nat × Nat)} (hf : SameOutside d d' (FrL m lim))
    (hin : inFr lim = true) : SameOutside m.dmem d' (XT m b) :=
  (hfr.trans hf).mono fun _ hq => hq.elim id fun h => .inr (.inr (.inl (frL_T hpre hin h)))

/-! ## What every point keeps through frame writes -/

/-- **What every point keeps, through frame writes** that miss the frame's words. -/
theorem bs_keepF {m : MachineData} (hpre : Pre m) {b : Nat} {d d' : MachineData} (h : Bs m b d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hav : avoidL wsO lim = true) (hs : sOf m ≤ b) (hb : b < eOf m) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) : Bs m b d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  refine ⟨⟨words_keepL hg h.cf.words hf (by rw [ws_fst]; exact hav) (by rw [ws_fst]; decide), hdf.trans h.cf.df,
    h.cf.kept.trans hk⟩, done_keep hpre hs hb h.done hf (fun q hq => .inl (frL_T hpre hin hq)) hk
    (live_frL hpre hf hin), xt_keepF hpre h.frame hf hin⟩

/-- **The vector, through frame writes** that miss its words. -/
theorem acc_keepF {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b < eOf m) {p : BitVec 64}
    {d d' : DataMem} (h : Acc m b p d) {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hin : inFr lim = true) (hav : avoidL bkO lim = true)
    (hk : Kept d d') : Acc m b p d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  have hav' : ∀ o ∈ bkO, avoidL [o] lim = true := fun o ho => by
    simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true]
    exact List.all_eq_true.mp hav o ho
  have hP : ∀ b', sOf m ≤ b' → b' < b → slotP m d' b' = slotP m d b' := fun b' h1 h2 =>
    out_keep hpre h1 h2 hb hf (fun q hq => .inl (frL_T hpre hin hq)) (o := 8) (by decide)
  refine ⟨(word_keepL hg hf (hav' 16 (by simp [bkO])) (by decide)).trans h.ptr,
    (word_keepL hg hf (hav' 24 (by simp [bkO])) (by decide)).trans h.len,
    (word_keepL hg hf (hav' 32 (by simp [bkO])) (by decide)).trans h.cap, h.z,
    fun hw => Blk.keep (h.blk hw) hk (live_frL hpre hf hin p), fun b' h1 h2 hw => ?_⟩
  rw [hP b' h1 h2]
  exact h.ap b' h1 h2 hw

/-- **A block's point, through frame writes** that miss its words. -/
theorem bk_keepF {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d d' : MachineData} (h : Bk m b p d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hav : avoidL wsO lim = true) (hav2 : avoidL bkO lim = true)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) (hrg : Rg m d') : Bk m b p d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  have hav' : ∀ o ∈ bkO, avoidL [o] lim = true := fun o ho => by
    simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true]
    exact List.all_eq_true.mp hav2 o ho
  exact ⟨h.ge, h.lt, bs_keepF hpre h.bs hf hin hav h.ge h.lt hdf hk, hrg,
    acc_keepF hpre h.lt h.acc hf hin hav2 hk,
    (word_keepL hg hf (hav' 104 (by simp [bkO])) (by decide)).trans h.w104,
    (word_keepL hg hf (hav' 120 (by simp [bkO])) (by decide)).trans h.w120,
    (word_keepL hg hf (hav' 128 (by simp [bkO])) (by decide)).trans h.w128⟩

/-- **A fold index's point, through frame writes** that miss its words. -/
theorem rw_keepF {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d d' : MachineData} (h : Rw m b p d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hav : avoidL wsO lim = true) (hav2 : avoidL bkO lim = true) (hav3 : avoidL rwO lim = true)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) (hrg : Rg m d') : Rw m b p d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  have hav' : ∀ o ∈ rwO, avoidL [o] lim = true := fun o ho => by
    simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true]
    exact List.all_eq_true.mp hav3 o ho
  exact ⟨bk_keepF hpre h.bk hf hin hav hav2 hdf hk hrg,
    (word_keepL hg hf (hav' 112 (by simp [rwO])) (by decide)).trans h.w112, h.lohi,
    (word_keepL hg hf (hav' 152 (by simp [rwO])) (by decide)).trans h.w152,
    (word_keepL hg hf (hav' 160 (by simp [rwO])) (by decide)).trans h.w160,
    (word_keepL hg hf (hav' 176 (by simp [rwO])) (by decide)).trans h.w176⟩

/-- **The vector's slots, through frame writes.** -/
theorem vi_keepF {m : MachineData} (hpre : Pre m) {p : BitVec 64} {d d' : DataMem} {f : Nat → V}
    (hblk : nA m ≠ 0 → Blk m d p (16 * nA m)) (h : ∀ t < nA m, word128 d (p + BitVec.ofNat 64 (16 * t)) = f t)
    {lim : List (Nat × Nat)} (hf : SameOutside d d' (FrL m lim)) (hin : inFr lim = true) :
    ∀ t < nA m, word128 d' (p + BitVec.ofNat 64 (16 * t)) = f t := fun t ht => by
  have hB := hblk (by omega)
  have hn := hB.nw
  unfold NoWrap at hn
  have h16 : 16 * t + 16 ≤ 16 * nA m := by omega
  rw [w128_keep hf fun j hj hx => T_notBlk hpre hB (frL_T hpre hin hx) (by
    rw [add_off, inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
    omega)]
  exact h t ht

end

end

end X86.Pilot.NC39BKit
