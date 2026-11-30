module

public import X86.Pilot.STHMiss2

/-!
# `Hints::extend`: `Hints::stream`'s push

`MC`: `STHPush.MCtx` with other ranges `R` (data memory, separated with the hints) in place of `Hints::push`'s entry:
the hints at `v` hold `hs`; `Hints::stream` pushed the name's copy `q` and an empty stream (`PPq`) from `m1` to `mS`.
What survives (`MC.kept_of`, `live_of`, `bk_of`); the old entries copied (`MC.ent_old`).
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

variable [AllocModel]

/-- **`Hints::stream`'s push**, from `m1` to `mS`: the hints at `v` hold `hs`, separated with their header and the
ranges `R` (data memory), the header and blocks missing its window. -/
structure MC (m1 mS : MachineData) (hs : List Strm) (R : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop where
  hints : HintsAt m1.dmem (STStream.vOf m1) hs
  sep : Sep ((STStream.vOf m1, 24) :: hBlksOf m1.dmem (STStream.vOf m1) hs ++ R)
  vM : Mapped m1.dmem (STStream.vOf m1) 24
  vN : NoWrap (STStream.vOf m1) 24
  vG : Apart (STStream.vOf m1) 24 base size
  rOk : ∀ r ∈ R, r.2 ≠ 0 → Mapped m1.dmem r.1 r.2 ∧ NoWrap r.1 r.2
  win : ∀ r ∈ (STStream.vOf m1, 24) :: hBlksOf m1.dmem (STStream.vOf m1) hs,
    ∀ t < r.2, ¬InRange (STStream.W m1) (stack + 280) (r.1 + BitVec.ofNat 64 t)
  pp : PPq m1 mS q
  n63 : STStream.nOf m1 < 2 ^ 63

variable {m1 mS : MachineData} {hs : List Strm} {R : List (BitVec 64 × Nat)} {q : BitVec 64}

theorem MC.len (c : MC m1 mS hs R q) : STStream.lenM m1 = hs.length := (hintsAt_iff.mp c.hints).2.1

theorem MC.oN (c : MC m1 mS hs R q) : STStream.blkM m1 ≠ 0 → NoWrap (STStream.ptrM m1) (STStream.blkM m1) :=
  fun h0 => (blks_own c.hints _ mem_blk0 h0).2.1

/-- The new block: its bytes in the old block or not data memory. -/
theorem MC.newb (c : MC m1 mS hs R q) : ∀ t < capAt mS.dmem (STStream.vOf m1) * 48,
    InRange (STStream.ptrM m1) (STStream.blkM m1) (ptrAt mS.dmem (STStream.vOf m1) + BitVec.ofNat 64 t) ∨
      m1.dmem.get? (ptrAt mS.dmem (STStream.vOf m1) + BitVec.ofNat 64 t) = none := fun t ht => by
  obtain ⟨-, -, -, -, nb, -⟩ := c.pp
  by_cases ho : InRange (STStream.ptrM m1) (STStream.blkM m1) (ptrAt mS.dmem (STStream.vOf m1) + BitVec.ofNat 64 t)
  · exact .inl ho
  · exact .inr (nb t ht ho)

/-- **A byte that survives**: data memory, outside the header, the old block, the registry and the window. -/
theorem MC.kept_of (c : MC m1 mS hs R q) {p : BitVec 64} (hp : (m1.dmem.get? p).isSome)
    (hv : ¬InRange (STStream.vOf m1) 24 p) (hO : ¬InRange (STStream.ptrM m1) (STStream.blkM m1) p)
    (hG : ¬InRange base size p) (hW : ¬InRange (STStream.W m1) (stack + 280) p) : mS.dmem.get? p = m1.dmem.get? p := by
  obtain ⟨-, hq1, -, -, -, -, -, hfr, -⟩ := c.pp
  refine hfr p fun h => ?_
  rcases h with h | h | h | h | h | h
  · exact hv h
  · exact hO h
  · obtain ⟨t, ht, rfl⟩ := PushSiteKit.of_inRange h
    rcases c.newb t ht with h' | h'
    · exact hO h'
    · rw [h'] at hp
      exact absurd hp (by decide)
  · by_cases hn : STStream.nOf m1 = 0
    · rw [hn] at h
      unfold InRange at h
      omega
    · exact STStream.notFresh (hq1 hn).1 hp h
  · exact hG h
  · exact hW h

/-- **A registry entry that survives**: at a byte of data memory outside the old block. -/
theorem MC.live_of (c : MC m1 mS hs R q) {a : BitVec 64} (ha : (m1.dmem.get? a).isSome)
    (hO : ¬InRange (STStream.ptrM m1) (STStream.blkM m1) a) : live mS.dmem a = live m1.dmem a := by
  obtain ⟨-, hq1, hV, hel, -, -, lv, -, -⟩ := c.pp
  have hL : lenAt mS.dmem (STStream.vOf m1) = STStream.lenM m1 + 1 := by
    have := congrArg List.length hel
    rw [STPush.elems_len, List.length_append, STStream.xsOf, STPush.elems_len] at this
    simpa using this
  have hle := hV.le
  refine lv a (fun h0 h => hO ?_) (fun h => ?_) fun hn h => ?_
  · rw [h]
    unfold InRange
    rw [BitVec.sub_self]
    exact Nat.pos_of_ne_zero h0
  · have := c.newb 0 (by omega)
    rw [BitVec.add_zero, ← h] at this
    rcases this with h' | h'
    · exact hO h'
    · rw [h'] at ha
      exact absurd ha (by decide)
  · have := (hq1 hn).1.2.1 0 (by omega)
    rw [BitVec.add_zero, ← h] at this
    rw [this] at ha
    exact absurd ha (by decide)

/-- **A range that survives**: data memory apart from the header, the old block, the registry and the window. -/
theorem MC.bk_of (c : MC m1 mS hs R q) {r : BitVec 64 × Nat}
    (hr : r.2 ≠ 0 → Mapped m1.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Apart r.1 r.2 base size)
    (hv : SR r (STStream.vOf m1, 24)) (hO : SR r (blkR m1.dmem (STStream.vOf m1) 48))
    (hW : ∀ t < r.2, ¬InRange (STStream.W m1) (stack + 280) (r.1 + BitVec.ofNat 64 t)) : BK m1.dmem mS.dmem r :=
  fun h0 => by
    obtain ⟨m1', m2, m3⟩ := hr h0
    have nO := notIn_of_sr (a := r.1) (n := r.2) hO m2 c.oN
    have nv := notIn_of_sr (a := r.1) (n := r.2) hv m2 fun _ => c.vN
    have hb := base_nw (self := ‹AllocModel›)
    refine ⟨fun t ht => c.kept_of (m1' t ht) (nv t ht) (nO t ht) (not_inRange_of_apart m3 m2 hb ht) (hW t ht), ?_⟩
    have := c.live_of (m1' 0 (Nat.pos_of_ne_zero h0)) (nO 0 (Nat.pos_of_ne_zero h0))
    rwa [BitVec.add_zero] at this

/-- The new block as numbers, its elements. -/
theorem MC.geo (c : MC m1 mS hs R q) : lenAt mS.dmem (STStream.vOf m1) = hs.length + 1 ∧
    capAt mS.dmem (STStream.vOf m1) ≠ 0 ∧ hs.length + 1 ≤ capAt mS.dmem (STStream.vOf m1) ∧
    Mapped mS.dmem (ptrAt mS.dmem (STStream.vOf m1)) (capAt mS.dmem (STStream.vOf m1) * 48) ∧
    (ptrAt mS.dmem (STStream.vOf m1)).toNat + capAt mS.dmem (STStream.vOf m1) * 48 ≤ 2 ^ 64 ∧
    elems mS.dmem (ptrAt mS.dmem (STStream.vOf m1)) 6 (hs.length + 1) =
      elems m1.dmem (STStream.ptrM m1) 6 hs.length ++ [[STStream.capW m1, q, reg m1 .rdx, 0, 8, 0]] := by
  obtain ⟨-, -, hV, hel, -⟩ := c.pp
  have hn := c.len
  have hL : lenAt mS.dmem (STStream.vOf m1) = hs.length + 1 := by
    have := congrArg List.length hel
    rw [STPush.elems_len, List.length_append, STStream.xsOf, STPush.elems_len] at this
    simp only [List.length_singleton] at this
    omega
  rw [hL] at hel
  have hle := hV.le
  have h0 : capAt mS.dmem (STStream.vOf m1) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, -, -⟩ := hV.own h0
  unfold NoWrap at o4
  refine ⟨hL, h0, by omega, o3, o4, ?_⟩
  rw [hel]
  unfold STStream.xsOf
  rw [hn]

/-- The separation, from the header's and the old block's points of view. -/
theorem MC.sr (c : MC m1 mS hs R q) :
    (∀ x ∈ hBlksOf m1.dmem (STStream.vOf m1) hs ++ R, SR (STStream.vOf m1, 24) x) ∧
      (∀ x ∈ ((List.range hs.length).flatMap fun j => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j)) ++
        R, SR (blkR m1.dmem (STStream.vOf m1) 48) x) ∧
      Sep (((List.range hs.length).flatMap fun j => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j)) ++
        R) := by
  obtain ⟨h1, h2⟩ := sep_cons.mp c.sep
  have h2' : Sep (blkR m1.dmem (STStream.vOf m1) 48 :: (((List.range hs.length).flatMap fun j =>
      eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j)) ++ R)) := h2
  obtain ⟨h3, h4⟩ := sep_cons.mp h2'
  exact ⟨h1, h3, h4⟩

/-- A range data memory apart from the old block misses the new block's entries. -/
theorem MC.apN (c : MC m1 mS hs R q) {r : BitVec 64 × Nat} (hm : r.2 ≠ 0 → Mapped m1.dmem r.1 r.2 ∧
    NoWrap r.1 r.2) (hO : SR r (blkR m1.dmem (STStream.vOf m1) 48)) {j : Nat} (hj : j ≤ hs.length) :
    SR r (hEnt mS.dmem (STStream.vOf m1) j, 48) := fun h0 _ => by
  obtain ⟨-, -, hle, -, n4, -⟩ := c.geo
  obtain ⟨m1', m2⟩ := hm h0
  refine apart_new m1' m2 (Nat.pos_of_ne_zero h0) (by dsimp only; omega) (fun t ht => ?_) (notIn_of_sr hO m2 c.oN)
  have e1 : hEnt mS.dmem (STStream.vOf m1) j + BitVec.ofNat 64 t =
      ptrAt mS.dmem (STStream.vOf m1) + BitVec.ofNat 64 (48 * j + t) := by
    unfold hEnt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e1]
  exact c.newb _ (by omega)

/-- **The old entries**, copied into the new block. -/
theorem MC.ent_old (c : MC m1 mS hs R q) {j : Nat} (hj : j < hs.length) :
    EntAt mS.dmem (hEnt mS.dmem (STStream.vOf m1) j) hs[j] ∧
      eBlks mS.dmem (hEnt mS.dmem (STStream.vOf m1) j) (cnt hs j) =
        eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j) := by
  obtain ⟨-, -, hle, -, n4, hel⟩ := c.geo
  obtain ⟨s1, sH', -⟩ := c.sr
  have hj1 := elem_of hel (Nat.lt_succ_of_lt hj)
  rw [List.getElem?_append_left (by simp [elems, hj])] at hj1
  have hj2 := elem_of (L := elems m1.dmem (STStream.ptrM m1) 6 hs.length) rfl hj
  obtain ⟨c1, p1, l1, c2, p2, l2⟩ := ent6 (Option.some.inj (hj1.trans hj2.symm))
  have mem : ∀ r ∈ eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) hs[j].2.length,
      r ∈ (List.range hs.length).flatMap fun i => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) i) (cnt hs i) :=
    fun r hr => List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by rw [cnt_of hj]; exact hr⟩
  have mem' : ∀ r ∈ eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) hs[j].2.length,
      r ∈ hBlksOf m1.dmem (STStream.vOf m1) hs := fun r hr => by
    rw [hBlksOf_eq]
    exact List.mem_cons_of_mem _ (mem r hr)
  have e1 : (hEnt mS.dmem (STStream.vOf m1) j).toNat = (ptrAt mS.dmem (STStream.vOf m1)).toNat + 48 * j :=
    toNat_add_ofNat _ _ (by omega)
  rw [cnt_of hj]
  have sH : ∀ r ∈ (List.range hs.length).flatMap fun i => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) i)
      (cnt hs i), SR (blkR m1.dmem (STStream.vOf m1) 48) r := fun r hr => sH' r (List.mem_append_left _ hr)
  refine ent_move_w ((hintsAt_iff.mp c.hints).2.2 j hj) c1 p1 l1 c2 p2 l2 (fun r hr => c.bk_of
    (blks_own c.hints r (mem' r hr)) (s1 r (List.mem_append_left _ (mem' r hr))).symm
    (sH r (mem r hr)).symm (c.win r (List.mem_cons_of_mem _ (mem' r hr)))) (by unfold NoWrap; omega) fun r hr =>
    c.apN (fun h0 => (blks_own c.hints r (mem' r hr) h0).imp_right fun h => h.1) (sH r (mem r hr)).symm
      (Nat.le_of_lt hj)

end

end X86.Pilot.STE
