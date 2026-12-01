module

public import X86.Std.Vec
public import X86.Cfg.Rec

/-!
# Std: `Vec::push`

A push is inlined at each site: `if len == cap { grow_one(&mut v) }`, a store of the item at `ptr + e * len`, then
`len + 1` stored back (68 sites in `fv_entry`, over 25 `grow_one` copies).

- The store and the length (`pushStore`), a segment summary: whatever registers and stack slots the site uses, a
  walk's leaf that wrote only the slot and the length word (its frame `SameOutside`) took the vector to one more item,
  the header's capacity and pointer kept. Stated over memory only, so one lemma serves every site.
- `grow_one`, out of line: `growOne_vec` turns any copy's program theorem (`GrowNN.growOne*`, `Spec` over
  `GrowOne.PreNN a e` and `GrowOne.Post a e`) into the vector's contract, `GrowSite` to `Grown`: the caller gives the
  vector, its header's place and its stack range (`StackRange`), and gets the vector with the new capacity, the same
  length and items, the block moved.
-/

namespace X86.RustStd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Pilot.GrowKit

@[expose] public section

/-- **A push** under any frame that misses the first `n` items. -/
theorem itemsAt_push' {α : Type} {D : Dec α} {d d' : DataMem} {p : BitVec 64} {n : Nat} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ i < D.e * n, ¬X (p + BitVec.ofNat 64 i)) :
    itemsAt D d' p (n + 1) = itemsAt D d p n ++ [D.get d' (p + BitVec.ofNat 64 (D.e * n))] := by
  unfold itemsAt
  rw [List.range_succ, List.map_append]
  congr 1
  exact itemsAt_keep hf hX

section
variable [AllocModel]

/-- **The push's store and length** (`len < cap`): a write of the slot `ptr + e * len` and of the length word
`len + 1`, data memory kept; the header 24 bytes apart from the registry. -/
theorem pushStore {α : Type} {D : Dec α} {d d' : DataMem} {v : BitVec 64} (hV : VecAt d v D.e) (he : 0 < D.e)
    (hlt : lenAt d v < capAt d v) (hvn : NoWrap v 24) (hvG : Apart v 24 base size)
    (hf : SameOutside d d' fun q => InRange (ptrAt d v + BitVec.ofNat 64 (D.e * lenAt d v)) D.e q ∨
      InRange (v + BitVec.ofNat 64 16) 8 q)
    (hlen : lenAt d' v = lenAt d v + 1) (hk : Kept d d') :
    VecAt d' v D.e ∧ word d' v = word d v ∧ ptrAt d' v = ptrAt d v ∧ (∀ q, live d' q = live d q) ∧
      items D d' v = items D d v ++ [D.get d' (ptrAt d v + BitVec.ofNat 64 (D.e * lenAt d v))] := by
  have hc0 : capAt d v ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hV.own hc0
  have hcap := hV.capOk
  have hsl : D.e * lenAt d v + D.e ≤ capAt d v * D.e := by
    rw [Nat.mul_comm (capAt d v), ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hlt
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at o4 hvn b0
  unfold Apart at o5 o6 hvG
  have hs : (ptrAt d v + BitVec.ofNat 64 (D.e * lenAt d v)).toNat = (ptrAt d v).toNat + D.e * lenAt d v :=
    toNat_add_ofNat _ _ (by omega)
  have h16 : (v + BitVec.ofNat 64 16).toNat = v.toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have hout : ∀ q : BitVec 64, (q.toNat < (ptrAt d v).toNat + D.e * lenAt d v ∨
      (ptrAt d v).toNat + D.e * lenAt d v + D.e ≤ q.toNat) → (q.toNat < v.toNat + 16 ∨ v.toNat + 24 ≤ q.toNat) →
      ¬(InRange (ptrAt d v + BitVec.ofNat 64 (D.e * lenAt d v)) D.e q ∨ InRange (v + BitVec.ofNat 64 16) 8 q) :=
    fun q h1 h2 h => by
      rcases h with h | h
      · rw [inRange_iff (by omega), hs] at h; omega
      · rw [inRange_iff (by omega), h16] at h; omega
  have hw : ∀ o, o + 8 ≤ 16 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) := fun o ho =>
    word_shift fun i hi => hf _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have e := toNat_add_ofNat v (o + i) (by omega)
      exact hout _ (by omega) (by omega))
  have hc : word d' v = word d v := by
    have := hw 0 (by decide)
    simpa only [BitVec.add_zero] using this
  have hp : ptrAt d' v = ptrAt d v := hw 8 (by decide)
  have hcap' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi => by
    have e := toNat_add_ofNat base i (by omega)
    exact hout _ (by omega) (by omega)
  refine ⟨⟨by rw [hlen, hcap']; omega, by rw [hcap']; exact hcap, fun _ => ?_⟩, hc, hp, hlv, ?_⟩
  · rw [hcap', hp]
    exact ⟨o1, by rw [hlv]; exact o2, o3.of_kept hk, by unfold NoWrap; omega, by unfold Apart; omega,
      by unfold Apart; omega⟩
  · unfold items
    rw [hp, hlen]
    exact itemsAt_push' hf fun i hi => by
      have e := toNat_add_ofNat (ptrAt d v) i (by omega)
      exact hout _ (by omega) (by omega)

/-- **A push site's `grow_one` call**: `self` the full vector at `v` (24 header bytes, data memory, apart from the
registry and the caller's stack range `(W, N)`, which holds `grow_one`'s window of `stack + 216` bytes and the return
address); the stack aligned as at a call; the new layout valid. -/
structure GrowSite (a e : Nat) (v W : BitVec 64) (N : Nat) (m : MachineData) : Prop where
  rdi : reg m .rdi = v
  vec : VecAt m.dmem v e
  full : lenAt m.dmem v = capAt m.dmem v
  fit : ncap e (capAt m.dmem v) * e ≤ 2 ^ 63 - a
  stk : StackRange m.dmem W N
  lo : W.toNat + (stack + 216) ≤ (rspOf m).toNat
  hi : (rspOf m).toNat + 8 ≤ W.toNat + N
  al : (rspOf m).toNat % 16 = 8
  hM : Mapped m.dmem v 24
  hN : NoWrap v 24
  hG : Apart v 24 base size
  hW : Apart v 24 W N
  bW : capAt m.dmem v ≠ 0 → Apart (ptrAt m.dmem v) (capAt m.dmem v * e) W N
  df : m.df = false

/-- **Back from `grow_one`**: still a vector, the new capacity, the length and the items kept, the block moved; the
call's frame and `SavedOut` over the old block. -/
def Grown (a e w : Nat) (v : BitVec 64) (m m' : MachineData) : Prop :=
  VecAt m'.dmem v e ∧ capAt m'.dmem v = ncap e (capAt m.dmem v) ∧ lenAt m'.dmem v = lenAt m.dmem v ∧
    elems m'.dmem (ptrAt m'.dmem v) w (lenAt m.dmem v) = elems m.dmem (ptrAt m.dmem v) w (lenAt m.dmem v) ∧
    Moved m.dmem m'.dmem (ptrAt m.dmem v) (blkAt m.dmem v e) (ptrAt m'.dmem v) (ncap e (capAt m.dmem v) * e) a ∧
    SameOutside m.dmem m'.dmem (fun q => InRange v 16 q ∨ InRange (ptrAt m.dmem v) (blkAt m.dmem v e) q ∨
      InRange (ptrAt m'.dmem v) (ncap e (capAt m.dmem v) * e) q ∨ InRange base size q ∨
      InRange (GrowOne.W m) (stack + 216) q) ∧
    SavedOut m m' (InRange (ptrAt m.dmem v) (blkAt m.dmem v e))

/-- `grow_one`'s window as a number. -/
theorem GrowSite.wNat {a e N : Nat} {v W : BitVec 64} {m : MachineData} (h : GrowSite a e v W N m) :
    (GrowOne.W m).toNat = (rspOf m).toNat - (stack + 216) := by
  unfold GrowOne.W
  exact toNat_below (by have := h.lo; omega)

/-- `grow_one`'s window and return address, part of the caller's stack range. -/
theorem GrowSite.range {a e N : Nat} {v W : BitVec 64} {m : MachineData} (h : GrowSite a e v W N m) :
    StackRange m.dmem (GrowOne.W m) (stack + 224) :=
  h.stk.sub (by have := h.wNat; have := h.lo; omega) (by have := h.wNat; have := h.hi; have := h.lo; omega)

/-- **`grow_one`'s precondition** at a push site. -/
theorem GrowSite.pre {a e N : Nat} {v W : BitVec 64} {m : MachineData} (h : GrowSite a e v W N m) :
    GrowOne.PreNN a e m := by
  have e1 := h.wNat
  have lo := h.lo
  have hi := h.hi
  have s := h.range
  refine growPre h.rdi h.vec h.fit (by omega) h.al s.map s.nw s.rg h.hM h.hN h.hG ?_ (fun h0 => ?_) h.df
  · have := h.hW; unfold Apart at this ⊢; omega
  · have := h.bW h0; unfold Apart at this ⊢; omega

/-- **`Vec::grow_one`'s contract** from any copy's program theorem. -/
theorem growOne_vec [XHostV] {ent : Int64} {a e w N : Nat} {v W : BitVec 64}
    (hg : Spec ent (GrowOne.PreNN a e) (GrowOne.Post a e)) (ha : 0 < a) (he : e = 8 * w) (hw : 0 < w) :
    Spec ent (GrowSite a e v W N) (Grown a e w v) :=
  (Spec.pre hg fun _ h => h.pre).post fun _ _ h hq =>
    growPost h.rdi h.vec h.full h.fit ha he hw h.hM h.hN h.hG
      (by have := h.wNat; have := h.lo; have := h.hi; have := h.hW; unfold Apart at this ⊢; omega) h.range.nw hq

end

end

end X86.RustStd
