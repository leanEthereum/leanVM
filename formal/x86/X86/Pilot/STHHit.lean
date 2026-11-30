module

public import X86.Pilot.STHStr

/-!
# `Hints::push`'s postcondition: a push into stream `i`, the setting

`Ctx`: the hints at `v` hold `hs`, the entry's header words pushed onto stream `i`'s vector (`STPush.VPush`), from `d`
to `d'`, `X` missing the hints, the entry and their blocks. What survives: a byte of data memory outside stream `i`'s
header and old block, the registry and `X` (`kept_of`); a registry entry at such a byte (`live_of`); so every block
apart from those (`bk_of`). `blks_own`: the hints' blocks are data memory apart from the registry.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

variable [AllocModel]

/-- Stream `i`'s vector's header. -/
def sA (d : DataMem) (v : BitVec 64) (i : Nat) : BitVec 64 := hEnt d v i + BitVec.ofNat 64 24

/-- **A push into stream `i`**: the hints at `v` hold `hs`, separated with their header and the entry's block; the
entry's header words pushed onto stream `i`'s vector; `X` misses the header, the entry's block and the hints' blocks;
data memory outside the stream's old block kept. -/
structure Ctx (d d' : DataMem) (v e : BitVec 64) (hs : List Strm) (i : Nat) (X : BitVec 64 → Prop) : Prop where
  hints : HintsAt d v hs
  hi : i < hs.length
  sep : Sep ((v, 24) :: blkR d e 16 :: hBlksOf d v hs)
  vM : Mapped d v 24
  vN : NoWrap v 24
  vG : Apart v 24 base size
  ev : VecAt d e 16
  vp : STPush.VPush (sA d v i) (hw3 d e) d d' X
  hX : ∀ r ∈ (v, 24) :: blkR d e 16 :: hBlksOf d v hs, ∀ t < r.2, ¬X (r.1 + BitVec.ofNat 64 t)
  ko : KeptOut d d' (InRange (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24))

/-- The hints' blocks: data memory, not wrapping, apart from the registry. -/
theorem blks_own {d : DataMem} {v : BitVec 64} {hs : List Strm} (h : HintsAt d v hs) :
    ∀ r ∈ hBlksOf d v hs, r.2 ≠ 0 → Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Apart r.1 r.2 base size := by
  obtain ⟨hv, hl, he⟩ := hintsAt_iff.mp h
  intro r hr h0
  rw [hBlksOf_eq] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact own_of hv h0
  obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
  have hj' := List.mem_range.mp hj
  obtain ⟨n1, -, s1, s2, s3⟩ := he j hj'
  rw [cnt_of hj'] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact own_of n1 h0
  rcases List.mem_cons.mp hr with rfl | hr
  · exact own_of s1 h0
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  exact own_of (s3 k (List.mem_range.mp hk)).1 h0

omit [AllocModel] in
theorem mem_O {d : DataMem} {v : BitVec 64} {hs : List Strm} {i : Nat} (hi : i < hs.length) :
    blkR d (sA d v i) 24 ∈ hBlksOf d v hs := STHPush.mem_blkS hi

section
variable {d d' : DataMem} {v e : BitVec 64} {hs : List Strm} {i : Nat} {X : BitVec 64 → Prop}

theorem Ctx.oN (c : Ctx d d' v e hs i X) : blkAt d (sA d v i) 24 ≠ 0 →
    NoWrap (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24) :=
  fun h0 => (blks_own c.hints _ (mem_O c.hi) h0).2.1

/-- The new block: nonempty, not wrapping, its bytes in the old block or not data memory. -/
theorem Ctx.newb (c : Ctx d d' v e hs i X) : capAt d' (sA d v i) ≠ 0 ∧
    NoWrap (ptrAt d' (sA d v i)) (capAt d' (sA d v i) * 24) ∧ ∀ t < capAt d' (sA d v i) * 24,
      InRange (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24) (ptrAt d' (sA d v i) + BitVec.ofNat 64 t) ∨
        d.get? (ptrAt d' (sA d v i) + BitVec.ofNat 64 t) = none := by
  obtain ⟨vV, vL, -, vNb, -, -, -⟩ := c.vp
  have hle := vV.le
  have hc : capAt d' (sA d v i) ≠ 0 := by omega
  refine ⟨hc, (vV.own hc).2.2.2.1, fun t ht => ?_⟩
  by_cases ho : InRange (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24) (ptrAt d' (sA d v i) + BitVec.ofNat 64 t)
  · exact .inl ho
  · exact .inr (vNb t ht ho)

/-- **A byte that survives**: data memory, outside the stream's header and old block, the registry and `X`. -/
theorem Ctx.kept_of (c : Ctx d d' v e hs i X) {q : BitVec 64} (hq : (d.get? q).isSome)
    (hS : ¬InRange (sA d v i) 24 q) (hO : ¬InRange (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24) q)
    (hG : ¬InRange base size q) (hXq : ¬X q) : d'.get? q = d.get? q := by
  obtain ⟨-, -, nb⟩ := c.newb
  refine c.vp.2.2.2.2.2.2 q fun h => ?_
  rcases h with h | h | h | h | h
  · exact hS h
  · exact hO h
  · obtain ⟨t, ht, rfl⟩ := PushSiteKit.of_inRange h
    rcases nb t ht with h' | h'
    · exact hO h'
    · rw [h'] at hq
      exact absurd hq (by decide)
  · exact hG h
  · exact hXq h

/-- **A registry entry that survives**: at a byte of data memory outside the stream's old block. -/
theorem Ctx.live_of (c : Ctx d d' v e hs i X) {a : BitVec 64} (ha : (d.get? a).isSome)
    (hO : ¬InRange (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24) a) : live d' a = live d a := by
  obtain ⟨hc, -, nb⟩ := c.newb
  refine c.vp.2.2.2.2.2.1 a (fun h0 h => hO ?_) fun h => ?_
  · rw [h]
    unfold InRange
    rw [BitVec.sub_self]
    exact Nat.pos_of_ne_zero h0
  · have := nb 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide))
    rw [BitVec.add_zero, ← h] at this
    rcases this with h' | h'
    · exact hO h'
    · rw [h'] at ha
      exact absurd ha (by decide)

/-- **A block that survives**: data memory apart from the registry, `X`, the stream's header and old block. -/
theorem Ctx.bk_of (c : Ctx d d' v e hs i X) {r : BitVec 64 × Nat}
    (hr : r.2 ≠ 0 → Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Apart r.1 r.2 base size)
    (hXr : ∀ t < r.2, ¬X (r.1 + BitVec.ofNat 64 t)) (hS : r.2 ≠ 0 → Apart r.1 r.2 (sA d v i) 24)
    (hSN : NoWrap (sA d v i) 24) (hO : SR r (blkR d (sA d v i) 24)) : BK d d' r := fun h0 => by
  obtain ⟨m1, m2, m3⟩ := hr h0
  have nO := notIn_of_sr (a := r.1) (n := r.2) hO m2 c.oN
  have hb := base_nw (self := ‹AllocModel›)
  refine ⟨fun t ht => c.kept_of (m1 t ht) (not_inRange_of_apart (hS h0) m2 hSN ht) (nO t ht)
    (not_inRange_of_apart m3 m2 hb ht) (hXr t ht), ?_⟩
  have := c.live_of (m1 0 (Nat.pos_of_ne_zero h0)) (nO 0 (Nat.pos_of_ne_zero h0))
  rwa [BitVec.add_zero] at this

end

end

end X86.Pilot.STHPush
