module

public import X86.Pilot.NC39AKit
public import X86.Pilot.NC39AW
public import X86.Pilot.RustAllocKit
public import X86.Pilot.RustAlloc

/-!
# `eq_sums`' fold block task: what every point keeps

The done slots (`done_keep`), the read-only inputs (`ro_word`), the task's frame (`xt_keep`), the frame's words and
everything a block keeps through frame writes (`bs_keepF`); fresh blocks (`fresh_ap`, `none_of_fresh`).
-/

namespace X86.Pilot.NC39A

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel
open X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [XHostV] in
theorem Blk.keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n) (hk : Kept d d')
    (hl : live d' p = live d p) : Blk m d' p n :=
  ⟨h.ne, h.al, h.nw, h.map.of_kept hk, h.rg, h.fresh, hl.trans h.lv⟩

omit [AllocModel] [XHostV] in
theorem add_off (a : BitVec 64) (o j : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- An output word of a slot before `b`, kept. -/
theorem out_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hkm : Kept m.dmem d) {b b' : Nat}
    (h1 : sOf m ≤ b') (h2 : b' < b) (hb : b < eOf m) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → WOk m d b q) {o : Nat} (ho : o + 8 ≤ 24) :
    word d' (outE m b' + BitVec.ofNat 64 o) = word d (outE m b' + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => out_notW hpre hkm h1 h2 hb (o := o + j) (by omega) (hX _ (by rwa [add_off] at hx))

/-- A word of a block allocated since the entry, apart from the vector's, kept. -/
theorem blk_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m)
    {p' : BitVec 64} (hB : Blk m d p' (16 * nA m)) (hap : ∀ q, AccB m d b q → ¬InRange p' (16 * nA m) q)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → WOk m d b q) {o : Nat}
    (ho : o + 8 ≤ 16 * nA m) : word d' (p' + BitVec.ofNat 64 o) = word d (p' + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => blk_notW hpre hs hb hB hap (i := o + j) (by omega) (hX _ (by rwa [add_off] at hx))

omit [XHostV] in
/-- A done slot's block is apart from the vector's. -/
theorem done_ap {m : MachineData} {d : DataMem} {b b' : Nat} (h1 : sOf m ≤ b') (h2 : b' < b)
    (hB : Blk m d (slotP m d b') (16 * nA m)) : ∀ q, AccB m d b q → ¬InRange (slotP m d b') (16 * nA m) q := by
  rintro q ⟨p, -, hin, hP, hap⟩ hq
  have a := hap b' h1 h2
  have n1 := hB.nw
  have n2 := hP.nw
  unfold NoWrap at n1 n2
  unfold Apart at a
  rw [inRange_iff n1] at hq
  rw [inRange_iff n2] at hin
  omega

/-- **The done slots, through a step** whose writes it may make, the done blocks' registry entries kept. -/
theorem done_keep {m : MachineData} (hpre : Pre m) {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m) {d d' : DataMem}
    (hkm : Kept m.dmem d) (h : Done m d b) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → WOk m d b q) (hk : Kept d d')
    (hlv : ∀ b', sOf m ≤ b' → b' < b → nA m ≠ 0 → live d' (slotP m d b') = live d (slotP m d b')) :
    Done m d' b := by
  have hP : ∀ b', sOf m ≤ b' → b' < b → slotP m d' b' = slotP m d b' := fun b' h1 h2 =>
    out_keep hpre hkm h1 h2 hb hf hX (o := 8) (by decide)
  refine ⟨fun b' h1 h2 => ?_, fun b1 b2 h1 h2 h3 hw => ?_⟩
  · have hS := h.slot b' h1 h2
    refine ⟨?_, (out_keep hpre hkm h1 h2 hb hf hX (o := 16) (by decide)).trans hS.len, fun hw => ?_, fun hw => ?_,
      fun t ht => ?_⟩
    · have := out_keep hpre hkm h1 h2 hb hf hX (o := 0) (by decide)
      simp only [BitVec.add_zero] at this
      exact this.trans hS.cap
    · rw [hP b' h1 h2]; exact hS.z hw
    · rw [hP b' h1 h2]; exact Blk.keep (hS.blk hw) hk (hlv b' h1 h2 hw)
    · have hw : nA m ≠ 0 := by omega
      have hv := hS.val t ht
      unfold word128 at hv ⊢
      rw [hP b' h1 h2, add_off, blk_keep hpre hs hb (hS.blk hw) (done_ap h1 h2 (hS.blk hw)) hf hX (by omega),
        blk_keep hpre hs hb (hS.blk hw) (done_ap h1 h2 (hS.blk hw)) hf hX (by omega), ← add_off]
      exact hv
  · rw [hP b1 h1 (by omega), hP b2 (by omega) h3]
    exact h.ap b1 b2 h1 h2 h3 hw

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

/-- **The stack window's bytes miss a block** allocated since the entry. -/
theorem T_notBlk {m : MachineData} (hpre : Pre m) {d : DataMem} {p q : BitVec 64} {n : Nat} (hB : Blk m d p n)
    (hq : InRange (T m) (stack + 408) q) : ¬InRange p n q := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  simp only [← Nat.add_assoc] at k0
  rw [inRange_iff (show (T m).toNat + (stack + 408) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega)] at hq
  exact blk_notM hB (some_of_mapped hpre.kMap hpre.kNw (by omega) (by aomega))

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
  simp only [← Nat.add_assoc] at hk k0
  have h24 : 24 * (b - sOf m) ≤ 24 * (eOf m - sOf m) := by omega
  refine hfr.word fun j hj hx => ?_
  rw [add_off] at hx
  have hq : (a + BitVec.ofNat 64 (o + j)).toNat = a.toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
  rcases hx with hx | hx | hx | hx
  · rw [inRange_iff (by omega), hq] at hx; omega
  · rw [inRange_iff b0, hq] at hx; omega
  · rw [inRange_iff (show (T m).toNat + (stack + 408) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega), hq] at hx; omega
  · have := hr.map (o + j) (by omega)
    rw [hx] at this
    exact absurd this (by decide)

/-- An input word through `Bs`. -/
theorem ro_wd {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : MachineData} (h : Bs m b d)
    {a : BitVec 64} {n : Nat} (hr : Ro m a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := ro_word hpre hb h.frame hr ho

theorem ro_wd0 {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : MachineData} (h : Bs m b d)
    {a : BitVec 64} {n : Nat} (hr : Ro m a n) (ho : 8 ≤ n) : word d.dmem a = word m.dmem a := by
  have := ro_wd hpre hb h hr (o := 0) ho
  rwa [BitVec.add_zero] at this

/-- An input stays mapped. -/
theorem ro_map {m : MachineData} {b : Nat} {d : MachineData} (h : Bs m b d) {a : BitVec 64} {n : Nat}
    (hr : Ro m a n) : Mapped d.dmem a n := hr.map.of_kept h.cf.kept

omit [XHostV] in
/-- **The task's frame, through a step** whose writes it may make (bar output slot `b`). -/
theorem xt_keep {m : MachineData} {b : Nat} {d d' : DataMem} (hkm : Kept m.dmem d)
    (hfr : SameOutside m.dmem d (XT m b)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (T m) (stack + 408) q ∨ InRange base size q ∨ d.get? q = none ∨ AccB m d b q) :
    SameOutside m.dmem d' (XT m b) := (hfr.trans hf).mono fun q hq => by
  rcases hq with hq | hq
  · exact hq
  · rcases hX q hq with h | h | h | ⟨p, -, hin, hB, -⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · refine .inr (.inr (.inr ?_))
      rcases hm : m.dmem.get? q with _ | x
      · rfl
      · have := hkm q (by rw [hm]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    · refine .inr (.inr (.inr ?_))
      rcases hm : m.dmem.get? q with _ | x
      · rfl
      · exact absurd hin (blk_notM hB (by rw [hm]; rfl))

end

section
variable [AllocModel]

/-- A fresh nonempty block is apart from data memory. -/
theorem fresh_ap {d d' : DataMem} {p a : BitVec 64} {n k : Nat} (hF : Fresh d d' p n) (hn : 0 < n)
    (hm : Mapped d a k) (hk : 0 < k) (ha : NoWrap a k) : Apart p n a k := by
  have hp := hF.1
  unfold NoWrap at hp ha
  unfold Apart
  rcases Nat.lt_or_ge (p.toNat + n) (a.toNat + 1) with h1 | h1
  · exact .inl (by omega)
  rcases Nat.lt_or_ge (a.toNat + k) (p.toNat + 1) with h2 | h2
  · exact .inr (by omega)
  exfalso
  rcases Nat.lt_or_ge a.toNat p.toNat with h | h
  · refine RustAlloc.not_fresh hF (hm (p.toNat - a.toNat) (by omega)) ?_
    rw [inRange_iff hF.1, toNat_add_ofNat _ _ (by omega)]
    omega
  · refine RustAlloc.not_fresh hF (hm 0 (by omega)) ?_
    rw [inRange_iff hF.1, BitVec.add_zero]
    omega

/-- A byte of a fresh block was not data memory. -/
theorem none_of_fresh {d d' : DataMem} {p q : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (h : InRange p n q) :
    d.get? q = none := by
  have hn := hF.1
  unfold NoWrap at hn
  rw [inRange_iff hn] at h
  have := hF.2.1 (q.toNat - p.toNat) (by omega)
  rwa [show p + BitVec.ofNat 64 (q.toNat - p.toNat) = q from by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

end

theorem regs_of {S : SState} {l : List (Reg64 × Sym)} (h : regsAre S l = true) {q : Reg64} {s : Sym}
    (hq : (q, s) ∈ l) : S.reg q = some s := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem mem_of {S : SState} {r : Nat} {l : List (Nat × Sym)} (h : memIs S r l = true) {o : Nat} {s : Sym}
    (hq : (o, s) ∈ l) : loadSym S.mem r o 8 = s := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem kp_of {S : SState} {qs : List Reg64} (h : kp S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem ptrs_of {S : SState} (h : regsAre S ptrs = true) :
    S.reg .r12 = some (.ptr 0 264) ∧ S.reg .r13 = some (.ptr 0 80) ∧ S.reg .rsp = some (.ptr 0 16) :=
  ⟨regs_of h (by simp [ptrs]), regs_of h (by simp [ptrs]), regs_of h (by simp [ptrs])⟩

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
/-- The frame's registers after a walk from a point that had them. -/
theorem rg_of [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data) (hr : R[0]? = some (G m, 336))
    (h : regsAre S ptrs = true) : Rg m st.data := by
  obtain ⟨h12, h13, hsp⟩ := ptrs_of h
  have hR : (Env.ofMachine d R vars ret).regions[0]? = some (G m, 336) := hr
  exact ⟨(hm.regs .rsp _ hsp).trans (eval_ptr hR 16), (hm.regs .r12 _ h12).trans (eval_ptr hR 264),
    (hm.regs .r13 _ h13).trans (eval_ptr hR 80)⟩

/-- Nothing is done before the range's start. -/
theorem done_le {m : MachineData} {d : DataMem} {b : Nat} (h : b ≤ sOf m) : Done m d b :=
  ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩

omit [AllocModel] [XHostV] in
theorem ws_le {m : MachineData} : ∀ p ∈ ws m, p.1 + 8 ≤ 336 := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

omit [AllocModel] [XHostV] in
theorem ws_fst {m : MachineData} : (ws m).map Prod.fst = wsO := rfl

/-- **What every point keeps, through frame writes** that miss the frame's words. -/
theorem bs_keepF {m : MachineData} (hpre : Pre m) {b : Nat} {d d' : MachineData} (h : Bs m b d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hav : avoidL wsO lim = true) (hs : sOf m ≤ b) (hb : b < eOf m) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) : Bs m b d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  have hX : ∀ q, FrL m lim q → InRange (T m) (stack + 408) q := fun q hq => frL_T hpre hin hq
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := MallocKit.live_eq hf fun i hi hq => by
    have h1 := hX _ hq
    have k0 := hpre.kG
    have k1 := hpre.kNw
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at k0
    unfold NoWrap at k1 b0
    simp only [← Nat.add_assoc] at k0 k1
    rw [inRange_iff (show (T m).toNat + (stack + 408) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega),
      toNat_add_ofNat _ _ (by omega)] at h1
    omega
  refine ⟨⟨words_keepL hg h.cf.words hf (by rw [ws_fst]; exact hav) (by rw [ws_fst]; decide), hdf.trans h.cf.df,
    h.cf.kept.trans hk⟩, done_keep hpre hs hb h.cf.kept h.done hf (fun q hq => .inl (hX q hq)) hk
    (fun b' _ _ _ => hlv _), xt_keep h.cf.kept h.frame hf (fun q hq => .inl (hX q hq))⟩

end

end

end X86.Pilot.NC39A
