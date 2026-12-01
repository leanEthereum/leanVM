module

public import X86.Pilot.TmRet
public import X86.Pilot.TryMapLvMso

/-!
# `[&[Block]; 3]::map(layout)` with the registry kept: the invariant

`LvE m d`: every registry entry at a data byte of the entry as at the entry. `LvL m d a t`: layout `t`'s block, its
pointer at `a + 8`, live with its `8 n` bytes when the slice is not empty. `Lv m i d`: `LvE` and the first `i` slots'
`LvL`, what a point of turn `i` carries. `PostLv`: `Post`, `LvE` and the three layouts' blocks live at `out`. The walks
write the frame and `out` (`Lv.walk`); `__rust_alloc` and `stack_offsets` add a fresh block, `free` drops the
temporary, new since the entry (`Lv.call`).
-/

namespace X86.Pilot.TryMapLv

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.TryMap

@[expose] public section

variable [AllocModel]

/-- Every registry entry at a data byte of the entry as at the entry. -/
def LvE (m : MachineData) (d : DataMem) : Prop := ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

/-- Layout `t`'s block at `a`'s pointer word live, when the slice is not empty. -/
def LvL (m : MachineData) (d : DataMem) (a : BitVec 64) (t : Nat) : Prop :=
  nT m t ≠ 0 → live d (word d (a + BitVec.ofNat 64 8)) = some (8 * nT m t)

/-- What a point of turn `i` carries: the first `i` slots' blocks live and pairwise apart. -/
structure Lv (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  e : LvE m d
  l : ∀ t < i, LvL m d (slot m t) t
  ap : ∀ t < i, ∀ t' < t, nT m t ≠ 0 → nT m t' ≠ 0 →
    Apart (blkW m d t) (8 * nT m t) (blkW m d t') (8 * nT m t')

/-- Layout `i`'s output block (at `B + 40`) apart from the first `i` slots' blocks. -/
def OA (m : MachineData) (d : DataMem) (i : Nat) : Prop :=
  nT m i ≠ 0 → ∀ t < i, nT m t ≠ 0 →
    Apart (word d (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8)) (8 * nT m i) (blkW m d t) (8 * nT m t)

omit [AllocModel] in
theorem OA.keep {m : MachineData} {d d' : DataMem} {i : Nat} (h : OA m d i)
    (hw : word d' (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) =
      word d (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8))
    (hb : ∀ t < i, blkW m d' t = blkW m d t) : OA m d' i := fun hn t ht hn' => by
  rw [hw, hb t ht]
  exact h hn t ht hn'

/-- `Post`, every registry entry at a data byte of the entry kept, the three layouts' blocks live and pairwise
apart. -/
def PostLv [XHostV] (m m' : MachineData) : Prop :=
  Post m m' ∧ LvE m m'.dmem ∧ (∀ t < 3, LvL m m'.dmem (outOf m + BitVec.ofNat 64 (32 * t)) t) ∧
    ∀ t < 3, ∀ t' < t, nT m t ≠ 0 → nT m t' ≠ 0 →
      Apart (word m'.dmem (outOf m + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8)) (8 * nT m t)
        (word m'.dmem (outOf m + BitVec.ofNat 64 (32 * t') + BitVec.ofNat 64 8)) (8 * nT m t')

/-- The layouts at `a + 32 t` from `j` on: their blocks pairwise apart, when not empty. -/
def LAp (m : MachineData) (d : DataMem) (a : BitVec 64) (j : Nat) : Prop :=
  ∀ t < 3, ∀ t' < t, j ≤ t' → nT m t ≠ 0 → nT m t' ≠ 0 →
    Apart (word d (a + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8)) (8 * nT m t)
      (word d (a + BitVec.ofNat 64 (32 * t') + BitVec.ofNat 64 8)) (8 * nT m t')

theorem Lv.start (m : MachineData) : Lv m 0 m.dmem :=
  ⟨fun _ _ => rfl, fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩

theorem LvL.keep {m : MachineData} {d d' : DataMem} {a : BitVec 64} {t : Nat} (h : LvL m d a t)
    (hw : word d' (a + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8))
    (hl : live d' (word d (a + BitVec.ofNat 64 8)) = live d (word d (a + BitVec.ofNat 64 8))) : LvL m d' a t :=
  fun hn => by rw [hw, hl]; exact h hn

/-- A layout's words copied to `b`. -/
theorem LvL.copy {m : MachineData} {d : DataMem} {a b : BitVec 64} {t : Nat} (h : LvL m d a t)
    (hw : word d (b + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8)) : LvL m d b t :=
  fun hn => by rw [hw]; exact h hn

/-- **Through a walk** keeping the registry and the earlier slots' pointers. -/
theorem Lv.walk {m : MachineData} {i : Nat} {d d' : DataMem} (h : Lv m i d) (hl : ∀ q, live d' q = live d q)
    (hb : ∀ t < i, blkW m d' t = blkW m d t) : Lv m i d' :=
  ⟨fun q hq => (hl q).trans (h.e q hq), fun t ht => (h.l t ht).keep (hb t ht) (hl _),
    fun t ht t' ht' hn hn' => by rw [hb t ht, hb t' (by omega)]; exact h.ap t ht t' ht' hn hn'⟩

omit [AllocModel] in
/-- A fresh byte is not one that was data memory. -/
theorem ne_fresh {d : DataMem} {p q : BitVec 64} {n : Nat} (hn : 0 < n)
    (hF : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (hq : (d.get? q).isSome) : q ≠ p := fun e => by
  have := hF 0 hn
  rw [BitVec.add_zero, ← e] at this
  rw [this] at hq
  exact absurd hq (by decide)

/-- **Through a call** changing the registry at `p` alone, `p` new since the entry and not an earlier block. -/
theorem Lv.call {m : MachineData} {i : Nat} {d d' : DataMem} (h : Lv m i d) {p : BitVec 64}
    (hl : ∀ q, q ≠ p → live d' q = live d q) (hpE : ∀ q, (m.dmem.get? q).isSome → q ≠ p)
    (hpB : ∀ t < i, nT m t ≠ 0 → blkW m d t ≠ p) (hb : ∀ t < i, blkW m d' t = blkW m d t) : Lv m i d' :=
  ⟨fun q hq => (hl q (hpE q hq)).trans (h.e q hq), fun t ht hn => by
    show live d' (blkW m d' t) = _
    rw [hb t ht, hl _ (hpB t ht hn)]
    exact h.l t ht hn, fun t ht t' ht' hn hn' => by rw [hb t ht, hb t' (by omega)]; exact h.ap t ht t' ht' hn hn'⟩

/-- An earlier layout's block is not a byte that was not data memory at `d`. -/
theorem blk_ne {m : MachineData} {d : DataMem} {t : Nat} (hl : LayAt m d (slot m t) t) (hn : nT m t ≠ 0)
    {p : BitVec 64} {n : Nat} (h0 : 0 < n) (hF : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) :
    blkW m d t ≠ p := by
  have := hl.blk_map hn (i := 0) (by omega)
  rw [BitVec.add_zero] at this
  exact ne_fresh h0 hF this

omit [AllocModel] in
/-- Blocks apart, both nonempty, start at different addresses. -/
theorem ne_of_apart {p q : BitVec 64} {n k : Nat} (h : Apart p n q k) (hn : 0 < n) (hk : 0 < k) : p ≠ q :=
  fun e => by
  subst e
  unfold Apart at h
  omega

omit [AllocModel] in
/-- The earlier slots' pointers through a change off the slots. -/
theorem blkW_walk {m : MachineData} {i : Nat} {d d' : DataMem} {P : BitVec 64 → Prop}
    (hf : SameOutside d d' fun q => P q ∧ ∀ t < i, ∀ j < 32, q ≠ slot m t + BitVec.ofNat 64 j) :
    ∀ t < i, blkW m d' t = blkW m d t :=
  fun t ht => hf.word fun j hj hx => hx.2 t ht (8 + j) (by omega) (by rw [add_ofNat_add])

omit [AllocModel] in
/-- The earlier slots' pointers through a change off them. -/
theorem blkW_off {m : MachineData} {i : Nat} {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hS : ∀ t < i, ∀ j < 32, ¬X (slot m t + BitVec.ofNat 64 j)) : ∀ t < i, blkW m d' t = blkW m d t :=
  fun t ht => hf.word fun j hj hx => hS t ht (8 + j) (by omega) (by rwa [add_ofNat_add])

/-- **A walk's frame** in the frame keeps the registry. -/
theorem fr_live' {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' fun q => ∃ p ∈ lim, (B m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B m).toNat + p.2.2)
    (hl : lim.all (fun p => decide (p.2.2 ≤ 216)) = true) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun j hj ⟨p, hp, h1, h2⟩ => by
    obtain ⟨-, -, -, w0, wG, b0, -, -, -, -, -, -⟩ := geo hpre
    have hBW := B_W hpre
    have hp2 := of_decide_eq_true (List.all_eq_true.mp hl p hp)
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega_only [b0, hj])
    rw [e] at h1 h2
    omega_only [h1, h2, hp2, hBW, w0, wG, hj]

end

end X86.Pilot.TryMapLv
