module

public import X86.Pilot.STEApp
public import X86.Pilot.STHHit2

/-!
# `Hints::extend`: a turn's append, the context

`ACtx`: the hints at `v` hold `H`, at `o` hold `O`, their headers and blocks and the ranges `Ex` separated; `other`'s
stream `t` appended onto `self`'s stream `i` (`VApp`, `X` missing the headers and blocks). `perm_old`: the blocks from
the old block `Y`'s point of view; `kept_of`, `live_of`, `bk_of`: what survives.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

variable [AllocModel]

/-- **A turn's append**: `other`'s stream `t` (at `o`) appended onto `self`'s stream `i` (at `v`). -/
structure ACtx (d d' : DataMem) (v o : BitVec 64) (H O : List Strm) (i t : Nat) (Ex : List (BitVec 64 × Nat))
    (X : BitVec 64 → Prop) : Prop where
  hv : HintsAt d v H
  ho : HintsAt d o O
  hi : i < H.length
  ht : t < O.length
  sep : Sep ((v, 24) :: (o, 24) :: hBlksOf d v H ++ hBlksOf d o O ++ Ex)
  vM : Mapped d v 24
  vN : NoWrap v 24
  vG : Apart v 24 base size
  oM : Mapped d o 24
  oN : NoWrap o 24
  oG : Apart o 24 base size
  exM : ∀ r ∈ Ex, r.2 ≠ 0 → Mapped d r.1 r.2 ∧ NoWrap r.1 r.2
  va : VApp (sA d v i) (sA d o t) (O[t]'ht).2.length d d' X
  hX : ∀ r ∈ (v, 24) :: (o, 24) :: hBlksOf d v H ++ hBlksOf d o O, ∀ u < r.2, ¬X (r.1 + BitVec.ofNat 64 u)

/-- `other`'s blocks but its vector's. -/
def Ro (d : DataMem) (o : BitVec 64) (O : List Strm) (t : Nat) : List (BitVec 64 × Nat) :=
  Ab d o O t ++ (blkR d (hEnt d o t) 1 :: blkR d (sA d o t) 24 :: rI d o O t) ++ Bb d o O t

/-- The ranges but the old block. -/
def Q (d : DataMem) (v o : BitVec 64) (H O : List Strm) (i t : Nat) (Ex : List (BitVec 64 × Nat)) :
    List (BitVec 64 × Nat) :=
  (v, 24) :: (o, 24) :: blkR d v 48 :: blkR d o 48 :: (Rb d v H i ++ Ro d o O t ++ Ex)

omit [AllocModel] in
theorem decO {d : DataMem} {o : BitVec 64} {O : List Strm} {t : Nat} (ht : t < O.length) :
    hBlksOf d o O = blkR d o 48 :: Ro d o O t := dec ht

omit [AllocModel] in
theorem perm_old {d : DataMem} {v o : BitVec 64} {H O : List Strm} {i t : Nat} {Ex : List (BitVec 64 × Nat)}
    (hi : i < H.length) (ht : t < O.length) :
    ((v, 24) :: (o, 24) :: hBlksOf d v H ++ hBlksOf d o O ++ Ex).Perm
      (blkR d (sA d v i) 24 :: Q d v o H O i t Ex) := by
  rw [dec hi, decO ht]
  unfold Q Rb
  refine List.perm_iff_count.mpr fun x => ?_
  simp only [List.count_cons, List.count_append, List.cons_append]
  omega

/-- A hints' vector block as numbers, entry `j`'s place. -/
theorem hgeo {d : DataMem} {v : BitVec 64} {H : List Strm} (h : HintsAt d v H) {i : Nat} (hi : i < H.length) :
    capAt d v ≠ 0 ∧ lenAt d v = H.length ∧ H.length ≤ capAt d v ∧ blkR d v 48 = (ptrAt d v, capAt d v * 48) ∧
      Mapped d (ptrAt d v) (capAt d v * 48) ∧ (ptrAt d v).toNat + capAt d v * 48 ≤ 2 ^ 64 ∧
      Apart (ptrAt d v) (capAt d v * 48) base size ∧ (sA d v i).toNat = (ptrAt d v).toNat + 48 * i + 24 := by
  obtain ⟨hv, hl, -⟩ := hintsAt_iff.mp h
  have hle := hv.le
  have h0 : capAt d v ≠ 0 := by omega
  have hb := blk_of (e := 48) h0
  obtain ⟨m1, m2, m3⟩ := own_of hv (by rw [hb]; exact Nat.mul_ne_zero h0 (by decide))
  rw [hb] at m1 m2 m3
  dsimp only at m1 m2 m3
  unfold NoWrap at m2
  refine ⟨h0, hl, by omega, hb, m1, m2, m3, ?_⟩
  unfold sA hEnt
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]

theorem hEnt_nat {d : DataMem} {v : BitVec 64} {H : List Strm} (h : HintsAt d v H) {j : Nat} (hj : j < H.length) :
    (hEnt d v j).toNat = (ptrAt d v).toNat + 48 * j ∧ NoWrap (hEnt d v j) 48 := by
  obtain ⟨-, -, hle, -, -, m2, -, -⟩ := hgeo h hj
  have e1 : (hEnt d v j).toNat = (ptrAt d v).toNat + 48 * j := toNat_add_ofNat _ _ (by omega)
  exact ⟨e1, by unfold NoWrap; omega⟩

/-- A range apart from the vector's block misses entry `i`'s stream header. -/
theorem srS {d : DataMem} {v : BitVec 64} {H : List Strm} (h : HintsAt d v H) {i : Nat} (hi : i < H.length)
    {r : BitVec 64 × Nat} (hr : SR r (blkR d v 48)) : SR r (sA d v i, 24) := by
  obtain ⟨-, -, hle, hb, -, -, -, hS⟩ := hgeo h hi
  rw [hb] at hr
  exact sr_sub hr (by omega) (by omega)

theorem sN {d : DataMem} {v : BitVec 64} {H : List Strm} (h : HintsAt d v H) {i : Nat} (hi : i < H.length) :
    NoWrap (sA d v i) 24 := by
  obtain ⟨-, -, hle, -, -, m2, -, hS⟩ := hgeo h hi
  unfold NoWrap
  omega

section
variable {d d' : DataMem} {v o : BitVec 64} {H O : List Strm} {i t : Nat} {Ex : List (BitVec 64 × Nat)}
  {X : BitVec 64 → Prop}

/-- The separation from the old block's point of view. -/
theorem ACtx.sr (c : ACtx d d' v o H O i t Ex X) :
    (∀ x ∈ Q d v o H O i t Ex, SR (blkR d (sA d v i) 24) x) ∧ Sep (Q d v o H O i t Ex) :=
  sep_cons.mp (sep_perm (perm_old c.hi c.ht) c.sep)

/-- The separation of the rest: the headers', the vectors' blocks'. -/
theorem ACtx.sr2 (c : ACtx d d' v o H O i t Ex X) :
    (∀ x ∈ (o, 24) :: blkR d v 48 :: blkR d o 48 :: (Rb d v H i ++ Ro d o O t ++ Ex), SR (v, 24) x) ∧
      (∀ x ∈ blkR d v 48 :: blkR d o 48 :: (Rb d v H i ++ Ro d o O t ++ Ex), SR (o, 24) x) ∧
      (∀ x ∈ blkR d o 48 :: (Rb d v H i ++ Ro d o O t ++ Ex), SR (blkR d v 48) x) ∧
      (∀ x ∈ Rb d v H i ++ Ro d o O t ++ Ex, SR (blkR d o 48) x) ∧ Sep (Rb d v H i ++ Ro d o O t ++ Ex) := by
  obtain ⟨h1, h2⟩ := sep_cons.mp c.sr.2
  obtain ⟨h3, h4⟩ := sep_cons.mp h2
  obtain ⟨h5, h6⟩ := sep_cons.mp h4
  obtain ⟨h7, h8⟩ := sep_cons.mp h6
  exact ⟨h1, h3, h5, h7, h8⟩

theorem ACtx.yN (c : ACtx d d' v o H O i t Ex X) : blkAt d (sA d v i) 24 ≠ 0 →
    NoWrap (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24) :=
  fun h0 => (blks_own c.hv _ (mem_O c.hi) h0).2.1

/-- The new block: its bytes in the old block or not data memory. -/
theorem ACtx.newb (c : ACtx d d' v o H O i t Ex X) : ∀ u < capAt d' (sA d v i) * 24,
    InRange (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24) (ptrAt d' (sA d v i) + BitVec.ofNat 64 u) ∨
      d.get? (ptrAt d' (sA d v i) + BitVec.ofNat 64 u) = none := fun u hu => by
  obtain ⟨-, -, -, vNb, -⟩ := c.va
  by_cases ho : InRange (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24) (ptrAt d' (sA d v i) + BitVec.ofNat 64 u)
  · exact .inl ho
  · exact .inr (vNb u hu ho)

/-- **A byte that survives**: data memory, outside both stream headers, the old block, the registry and `X`. -/
theorem ACtx.kept_of (c : ACtx d d' v o H O i t Ex X) {q : BitVec 64} (hq : (d.get? q).isSome)
    (hS : ¬InRange (sA d v i) 24 q) (hZ : ¬InRange (sA d o t) 24 q)
    (hO : ¬InRange (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24) q) (hG : ¬InRange base size q) (hXq : ¬X q) :
    d'.get? q = d.get? q := by
  obtain ⟨-, -, -, -, -, -, -, -, hfr, -⟩ := c.va
  refine hfr q fun h => ?_
  rcases h with h | h | h | h | h | h
  · exact hS h
  · exact hZ h
  · exact hO h
  · obtain ⟨u, hu, rfl⟩ := PushSiteKit.of_inRange h
    rcases c.newb u hu with h' | h'
    · exact hO h'
    · rw [h'] at hq
      exact absurd hq (by decide)
  · exact hG h
  · exact hXq h

/-- **A registry entry that survives**: at a byte of data memory outside the old block. -/
theorem ACtx.live_of (c : ACtx d d' v o H O i t Ex X) {a : BitVec 64} (ha : (d.get? a).isSome)
    (hO : ¬InRange (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24) a) : live d' a = live d a := by
  obtain ⟨-, -, -, -, lv, -⟩ := c.va
  refine lv a (fun h0 h => hO ?_) fun hc h => ?_
  · rw [h]
    unfold InRange
    rw [BitVec.sub_self]
    exact Nat.pos_of_ne_zero h0
  · have := c.newb 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide))
    rw [BitVec.add_zero, ← h] at this
    rcases this with h' | h'
    · exact hO h'
    · rw [h'] at ha
      exact absurd ha (by decide)

/-- **A block that survives**: data memory apart from the registry, `X`, both stream headers and the old block. -/
theorem ACtx.bk_of (c : ACtx d d' v o H O i t Ex X) {r : BitVec 64 × Nat}
    (hr : r.2 ≠ 0 → Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Apart r.1 r.2 base size)
    (hXr : ∀ u < r.2, ¬X (r.1 + BitVec.ofNat 64 u)) (hS : SR r (sA d v i, 24)) (hZ : SR r (sA d o t, 24))
    (hO : SR r (blkR d (sA d v i) 24)) : BK d d' r := fun h0 => by
  obtain ⟨m1, m2, m3⟩ := hr h0
  have nO := notIn_of_sr (a := r.1) (n := r.2) hO m2 c.yN
  have nS := notIn_of_sr (a := r.1) (n := r.2) hS m2 fun _ => sN c.hv c.hi
  have nZ := notIn_of_sr (a := r.1) (n := r.2) hZ m2 fun _ => sN c.ho c.ht
  have hb := base_nw (self := ‹AllocModel›)
  refine ⟨fun u hu => c.kept_of (m1 u hu) (nS u hu) (nZ u hu) (nO u hu) (not_inRange_of_apart m3 m2 hb hu)
    (hXr u hu), ?_⟩
  have := c.live_of (m1 0 (Nat.pos_of_ne_zero h0)) (nO 0 (Nat.pos_of_ne_zero h0))
  rwa [BitVec.add_zero] at this

end

end

end X86.Pilot.STE
