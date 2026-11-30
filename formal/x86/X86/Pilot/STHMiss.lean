module

public import X86.Pilot.STHKeep
public import X86.Pilot.STPushMiss

/-!
# `Hints::push`'s postcondition: a miss, `Hints::stream`'s push

`MCtx`: the hints at `v` hold `hs`, separated with their header and the entry; `Hints::stream` pushed the name's copy
`q` and an empty stream (`PPq`, `STStream.PushPost` with its `q`) from `m1` to `mS`. What survives (`MCtx.kept_of`,
`live_of`, `bk_of`): a byte of data memory outside the header, the old block, the registry and `Hints::stream`'s
window. `ent6v`: an entry's six words as two headers.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

/-- An entry's six words as its name's header and its stream's. -/
theorem ent6v {d : DataMem} {p : BitVec 64} {j : Nat} {a b c a' b' c' : BitVec 64}
    (h : elem d p 6 j = [a, b, c, a', b', c']) :
    word d (p + BitVec.ofNat 64 (48 * j)) = a ∧ ptrAt d (p + BitVec.ofNat 64 (48 * j)) = b ∧
      lenAt d (p + BitVec.ofNat 64 (48 * j)) = c.toNat ∧
      word d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24) = a' ∧
      ptrAt d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24) = b' ∧
      lenAt d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24) = c'.toNat := by
  rw [STStream.elem6] at h
  simp only [List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  refine ⟨h1, h2, by unfold lenAt; rw [h3], h4, ?_, ?_⟩
  · unfold ptrAt
    rw [BitVec.add_assoc (p + _), ← BitVec.ofNat_add]
    exact h5
  · unfold lenAt
    rw [BitVec.add_assoc (p + _), ← BitVec.ofNat_add, h6]

section
variable [AllocModel]

open STStream in
/-- `STStream.PushPost` with its name's copy `q`. -/
def PPq (m m' : MachineData) (q : BitVec 64) : Prop :=
  (nOf m = 0 → q = 1) ∧
    (nOf m ≠ 0 → Fresh m.dmem m'.dmem q (nOf m) ∧ live m'.dmem q = some (nOf m) ∧
      bytesOf m'.dmem q (nOf m) = bytesOf m.dmem (nmOf m) (nOf m) ∧
      Apart (ptrAt m'.dmem (vOf m)) (capAt m'.dmem (vOf m) * 48) q (nOf m) ∧ q ≠ 0) ∧
    VecAt m'.dmem (vOf m) 48 ∧
    elems m'.dmem (ptrAt m'.dmem (vOf m)) 6 (lenAt m'.dmem (vOf m)) =
      xsOf m ++ [[capW m, q, reg m .rdx, 0, 8, 0]] ∧
    (∀ i < capAt m'.dmem (vOf m) * 48, ¬InRange (ptrM m) (blkM m) (ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 i) →
      m.dmem.get? (ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 i) = none) ∧
    (blkM m ≠ 0 → ptrM m ≠ ptrAt m'.dmem (vOf m) → live m'.dmem (ptrM m) = none) ∧
    (∀ a, (blkM m ≠ 0 → a ≠ ptrM m) → a ≠ ptrAt m'.dmem (vOf m) → (nOf m ≠ 0 → a ≠ q) →
      live m'.dmem a = live m.dmem a) ∧
    SameOutside m.dmem m'.dmem (Fr m m'.dmem q) ∧
    reg m' .rax = ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 (48 * lenM m + 24)

theorem pp_iff {m m' : MachineData} : STStream.PushPost m m' ↔ ∃ q, PPq m m' q := Iff.rfl

/-- **`Hints::stream`'s push**, from `m1` to `mS`: the hints at `v` hold `hs`, separated with their header and the
entry's header and block, all missing its window. -/
structure MCtx (m1 mS : MachineData) (hs : List Strm) (e q : BitVec 64) : Prop where
  hints : HintsAt m1.dmem (STStream.vOf m1) hs
  sep : Sep ((STStream.vOf m1, 24) :: (e, 24) :: blkR m1.dmem e 16 :: hBlksOf m1.dmem (STStream.vOf m1) hs)
  vM : Mapped m1.dmem (STStream.vOf m1) 24
  vN : NoWrap (STStream.vOf m1) 24
  vG : Apart (STStream.vOf m1) 24 base size
  eM : Mapped m1.dmem e 24
  eN : NoWrap e 24
  eG : Apart e 24 base size
  ev : VecAt m1.dmem e 16
  win : ∀ r ∈ (STStream.vOf m1, 24) :: (e, 24) :: blkR m1.dmem e 16 :: hBlksOf m1.dmem (STStream.vOf m1) hs,
    ∀ t < r.2, ¬InRange (STStream.W m1) (stack + 280) (r.1 + BitVec.ofNat 64 t)
  pp : PPq m1 mS q
  n63 : STStream.nOf m1 < 2 ^ 63

variable {m1 mS : MachineData} {hs : List Strm} {e q : BitVec 64}

theorem MCtx.len (c : MCtx m1 mS hs e q) : STStream.lenM m1 = hs.length := (hintsAt_iff.mp c.hints).2.1

theorem MCtx.oN (c : MCtx m1 mS hs e q) : STStream.blkM m1 ≠ 0 → NoWrap (STStream.ptrM m1) (STStream.blkM m1) :=
  fun h0 => (blks_own c.hints _ mem_blk0 h0).2.1

/-- The new block: its bytes in the old block or not data memory. -/
theorem MCtx.newb (c : MCtx m1 mS hs e q) : ∀ t < capAt mS.dmem (STStream.vOf m1) * 48,
    InRange (STStream.ptrM m1) (STStream.blkM m1) (ptrAt mS.dmem (STStream.vOf m1) + BitVec.ofNat 64 t) ∨
      m1.dmem.get? (ptrAt mS.dmem (STStream.vOf m1) + BitVec.ofNat 64 t) = none := fun t ht => by
  obtain ⟨-, -, -, -, nb, -⟩ := c.pp
  by_cases ho : InRange (STStream.ptrM m1) (STStream.blkM m1) (ptrAt mS.dmem (STStream.vOf m1) + BitVec.ofNat 64 t)
  · exact .inl ho
  · exact .inr (nb t ht ho)

/-- **A byte that survives**: data memory, outside the header, the old block, the registry and the window. -/
theorem MCtx.kept_of (c : MCtx m1 mS hs e q) {p : BitVec 64} (hp : (m1.dmem.get? p).isSome)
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
theorem MCtx.live_of (c : MCtx m1 mS hs e q) {a : BitVec 64} (ha : (m1.dmem.get? a).isSome)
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
theorem MCtx.bk_of (c : MCtx m1 mS hs e q) {r : BitVec 64 × Nat}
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

end

end

end X86.Pilot.STHPush
