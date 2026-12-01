module

public import X86.Pilot.BSNz22a
public import X86.Pilot.NC15Steps7

/-!
# `deferred::bytecode_sums`: facts for the nonzero branch's steps

Blocks allocated since the entry (`NBlk`) against the stack and through callees; frame bytes against a callee's
region (`fbyte_miss`); `JA`'s condition as numbers (`ja_lt`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [AllocModel]

/-- A block allocated since the entry is apart from the stack. -/
theorem NBlk.apW [XHostV] {D : Nat} {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {n : Nat} {d : DataMem}
    (h : NBlk m p n d) (hn : 0 < n) : Apart p n (W D m) (Kw D + 232) :=
  fresh_apart h.fresh hn hpre.wMap (by unfold Kw; omega) hpre.wNw

/-- A block through a step keeping data memory and its registry entry. -/
theorem NBlk.keep {m : MachineData} {p : BitVec 64} {n : Nat} {d d' : DataMem} (h : NBlk m p n d) (hk : Kept d d')
    (hl : live d' p = live d p) : NBlk m p n d' :=
  ⟨h.ne, ⟨h.fresh.1, h.fresh.2.1, h.fresh.2.2.1.of_kept hk, h.fresh.2.2.2⟩, hl.trans h.lv⟩

omit [AllocModel] in
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hm : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hm]; rfl)
    rw [h] at this
    exact absurd this (by decide)

/-- A block a callee made fresh is a block allocated since the entry. -/
theorem NBlk.of_fresh {m : MachineData} {d d' : DataMem} (hk : Kept m.dmem d) {p : BitVec 64} {n : Nat}
    (hF : Fresh d d' p n) (hne : p ≠ 0) (hl : live d' p = some n) : NBlk m p n d' :=
  ⟨hne, ⟨hF.1, fun i hi => none_of_kept hk (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩, hl⟩

/-- A byte of a fresh block was not data memory. -/
theorem fresh_in {d d' : DataMem} {p q : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (h : InRange p n q) :
    d.get? q = none := by
  obtain ⟨i, hi, rfl⟩ := DispatchAlloc.inRange_rep h
  exact hF.2.1 i hi

/-- The registry's other entries through a callee adding a fresh block. -/
theorem live_adds {d d' : DataMem} {p q : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (hn : 0 < n)
    (hA : Adds d d' p n) (hq : (d.get? q).isSome) : live d' q = live d q :=
  hA.2 q fun he => by
    have := hF.2.1 0 hn
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq
    exact absurd hq (by decide)

variable [XHostV]

/-- **A frame byte misses a callee's region**: bytes not data memory, the registry, a range ending below it, a frame
range `[a, a + c)` apart from it. -/
theorem fbyte_miss {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem) {o j a c : Nat}
    (h2 : o + j < 240) (hac : o + j < a ∨ a + c ≤ o + j) (hc : a + c ≤ 240) (ha : a < 240) {lo : BitVec 64} {n : Nat}
    (hlo : lo.toNat + n ≤ (B m).toNat + o) :
    ¬(d.dmem.get? (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) = none ∨
      InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange lo n (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (B m + BitVec.ofNat 64 a) c (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  rintro (hq | hq | hq | hq)
  · exact word_miss2 hpre hk h2 hlo (.inl hq)
  · exact word_miss2 hpre hk h2 hlo (.inr (.inl hq))
  · exact word_miss2 hpre hk h2 hlo (.inr (.inr hq))
  · obtain ⟨hB, hW, h0, h1⟩ := geo hpre
    have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
    rw [inRange_iff (by rw [fa0 hpre ha]; omega_only [h0, h1, hc, hk0]), fa0 hpre ha, fa hpre h2] at hq
    omega_only [hq, hac]

/-- A frame word misses a callee's region (`fbyte_miss` for each byte). -/
theorem fword_keep {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem) {d' : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d' X) {o a c : Nat} (h2 : o + 8 ≤ 240)
    (hac : o + 8 ≤ a ∨ a + c ≤ o) (hc : a + c ≤ 240) (ha : a < 240) {lo : BitVec 64} {n : Nat}
    (hlo : lo.toNat + n ≤ (B m).toNat + o)
    (hX : ∀ q, X q → d.dmem.get? q = none ∨ InRange base size q ∨ InRange lo n q ∨
      InRange (B m + BitVec.ofNat 64 a) c q) :
    word d' (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx =>
    fbyte_miss hpre hk (j := j) (by omega_only [h2, hj]) (by omega_only [hac, hj]) hc ha hlo (hX _ hx)

omit [XHostV] [AllocModel] in
/-- `JA`'s condition (`a > b` unsigned) as numbers. -/
theorem ja_lt [Labels] {E : Env} {a b : Sym}
    (h : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval E = true) :
    (b.eval E).toNat < (a.eval E).toNat := by
  have h' : (!(CmpOp.apply .ult .W64 (a.eval E) (b.eval E)) && !(CmpOp.apply .eq .W64 (a.eval E) (b.eval E))) =
    true := h
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne] at h'
  obtain ⟨h1, h2⟩ := h'
  have h3 : (a.eval E).toNat ≠ (b.eval E).toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
  omega

/-- The rows per slot are below `2^46`. -/
theorem ps_lt {D : Nat} {m : MachineData} (hpre : Pre D m) : ps m < 2 ^ 46 := by
  have := hpre.t60
  unfold ps
  omega

end

end X86.Pilot.BS
