module

public import X86.Pilot.NC39Defs

/-!
# `eq_sums`' fold block task: what a column's turn keeps

The frame's places (`gp`), read-only inputs as the entry had them (`ro_word`), and the invariant of a row (`Hc`) and
the vector's slots (`VT`) through a walk that writes frame words only (`Fr`), away from the words they read
(`hc_keep`, `vt_keep`), or one that writes nothing (`hc_eq`).
-/

namespace X86.Pilot.NC39DKit

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC39Model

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

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem add_eq (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

variable [AllocModel] [XHostV]

/-- Bytes of the frame in the ranges `lim` (region 0's, offsets from `G`). -/
def Fr (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ p ∈ lim, (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2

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

theorem gk {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 336) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨-, -, -, h⟩ := gp hpre
  exact toNat_add_ofNat _ _ (by omega)

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 336 ∧ NoWrap (G m) 336 := by
  obtain ⟨_, h1, h2, h3⟩ := gp hpre
  have hn := hpre.kNw
  unfold NoWrap at hn
  simp only [← Nat.add_assoc] at hn
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (b := G m) (n' := 336) (by omega_only [h1]) (by omega_only [h1])).of_kept hk,
    by unfold NoWrap; omega_only [h3]⟩

/-- A frame byte is in the stack window, and was data memory at the entry. -/
theorem fr_T {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (p.2.2 ≤ 336)) = true) {q : BitVec 64} (h : Fr m lim q) :
    InRange (T m) (stack + 408) q ∧ (m.dmem.get? q).isSome := by
  obtain ⟨_, h1, h2, h3⟩ := gp hpre
  have hn := hpre.kNw
  unfold NoWrap at hn
  simp only [← Nat.add_assoc] at hn
  obtain ⟨p, hp, hq1, hq2⟩ := h
  have := List.all_eq_true.mp hl p hp
  simp only [decide_eq_true_eq] at this
  have e : (T m).toNat + (stack + 408) ≤ 2 ^ 64 := by omega_only [hn]
  refine ⟨by rw [inRange_iff e]; omega_only [h1, hq1, hq2, this],
    some_of_mapped hpre.kMap hpre.kNw (by omega_only [h1, hq1]) (by omega_only [h1, hq2, this])⟩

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
  · rw [inRange_iff (by omega_only [o0, h24]), hq] at hx; omega_only [hx, hO, hj, ho, h24]
  · rw [inRange_iff b0, hq] at hx; omega_only [hx, hg, hj, ho]
  · rw [inRange_iff (show (T m).toNat + (stack + 408) ≤ 2 ^ 64 by omega_only [k0]), hq] at hx
    omega_only [hx, hk, hj, ho]
  · have := hr.map (o + j) (by omega)
    rw [hx] at this
    exact absurd this (by decide)

/-- A word apart from the stack window, through a frame write. -/
theorem keep_far {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (p.2.2 ≤ 336)) = true) {d d' : DataMem} (hf : SameOutside d d' (Fr m lim))
    {a : BitVec 64} (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hT : a.toNat + 8 ≤ (T m).toNat ∨ (T m).toNat + (stack + 408) ≤ a.toNat) : word d' a = word d a := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  refine hf.word fun j hj hx => ?_
  have := (fr_T hpre hl hx).1
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- A word of a block allocated since the entry, through a frame write. -/
theorem keep_blk {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (p.2.2 ≤ 336)) = true) {d d' : DataMem} (hf : SameOutside d d' (Fr m lim))
    {d0 : DataMem} {p : BitVec 64} {n : Nat} (hB : Blk m d0 p n) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) := by
  refine hf.word fun j hj hx => ?_
  have := (fr_T hpre hl hx).2
  rw [add_off, hB.fresh (o + j) (by omega)] at this
  exact absurd this (by decide)

/-- A frame word missing the ranges `lim`. -/
theorem keep_fr {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} {d d' : DataMem}
    (hf : SameOutside d d' (Fr m lim)) {o : Nat} (ho : o + 8 ≤ 336)
    (hl : lim.all (fun p => decide (p.2.2 ≤ o) || decide (o + 8 ≤ p.2.1)) = true) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := by
  obtain ⟨-, -, -, g3⟩ := gp hpre
  refine hf.word fun j hj ⟨p, hp, h1, h2⟩ => ?_
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rw [add_off, toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

/-- The registry through a frame write. -/
theorem keep_live {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (p.2.2 ≤ 336)) = true) {d d' : DataMem} (hf : SameOutside d d' (Fr m lim)) :
    ∀ q, live d' q = live d q := MallocKit.live_eq hf fun j hj hx => by
  have kG := hpre.kG
  have k0 := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at kG
  unfold NoWrap at k0 b0
  have := (fr_T hpre hl hx).1
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

omit [XHostV] in
theorem Blk.keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n) (hk : Kept d d')
    (hl : ∀ q, live d' q = live d q) : Blk m d' p n :=
  ⟨h.ne, h.al, h.nw, h.map.of_kept hk, h.rg, h.fresh, by rw [hl]; exact h.lv⟩

/-- Output slot `b'`'s word `o`, apart from the stack window. -/
theorem out_far {m : MachineData} (hpre : Pre m) {b' : Nat} (h1 : sOf m ≤ b') (h2 : b' < eOf m) {o : Nat}
    (ho : o + 8 ≤ 24) : (outE m b' + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64 ∧
      ((outE m b' + BitVec.ofNat 64 o).toNat + 8 ≤ (T m).toNat ∨
        (T m).toNat + (stack + 408) ≤ (outE m b' + BitVec.ofNat 64 o).toNat) := by
  have oK := hpre.oK
  have o0 := hpre.oNw
  unfold Apart at oK
  unfold NoWrap at o0
  have e : outE m b' + BitVec.ofNat 64 o = outE m (sOf m) + BitVec.ofNat 64 (24 * (b' - sOf m) + o) := by
    unfold outE
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  have h24 : 24 * (b' - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The words the invariants read miss the ranges: `[16, 48)`, `[104, 216)`, `[280, 336)`. -/
def avoids (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => decide (p.2.2 ≤ 336) && (decide (p.2.2 ≤ 16) || (decide (48 ≤ p.2.1) && decide (p.2.2 ≤ 104)) ||
    (decide (216 ≤ p.2.1) && decide (p.2.2 ≤ 280)))

omit [AllocModel] [XHostV] in
theorem avoids_in {lim : List (Nat × Nat × Nat)} (h : avoids lim = true) :
    lim.all (fun p => decide (p.2.2 ≤ 336)) = true :=
  List.all_eq_true.mpr fun p hp => by
    have := List.all_eq_true.mp h p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this ⊢
    exact this.1

omit [AllocModel] [XHostV] in
theorem avoids_off {lim : List (Nat × Nat × Nat)} (h : avoids lim = true) {o : Nat}
    (ho : 16 ≤ o ∧ o + 8 ≤ 48 ∨ 104 ≤ o ∧ o + 8 ≤ 216 ∨ 280 ≤ o ∧ o + 8 ≤ 336) :
    lim.all (fun p => decide (p.2.2 ≤ o) || decide (o + 8 ≤ p.2.1)) = true :=
  List.all_eq_true.mpr fun p hp => by
    have := List.all_eq_true.mp h p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this ⊢
    omega

/-- A frame word the invariants read, through a write that avoids them. -/
theorem keep_rd {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (h : avoids lim = true)
    {d d' : DataMem} (hf : SameOutside d d' (Fr m lim)) {o : Nat}
    (ho : 16 ≤ o ∧ o + 8 ≤ 48 ∨ 104 ≤ o ∧ o + 8 ≤ 216 ∨ 280 ≤ o ∧ o + 8 ≤ 336) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) :=
  keep_fr hpre hf (by omega) (avoids_off h ho)

omit [AllocModel] [XHostV] in
theorem ws_offs (m : MachineData) : (ws m).map Prod.fst = [40, 136, 144, 280, 288, 296, 304, 312, 320, 328] := rfl

end

end X86.Pilot.NC39DKit
