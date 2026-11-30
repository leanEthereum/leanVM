module

public import X86.Pilot.LeafBalanceStepKit

/-!
# `prove_balance`'s steps: the cuts' values through writes

`Ag d d' a n`: the memories agree on the `n` bytes at `a`. A vector, a tree's values and runs, a vector of levels and
a tree's fields read only their headers and their blocks: each is kept by memories agreeing there (`LvAt.move` with
the header moved, `LevelsAt.take` with the length cut, `TreeAt.congr`). `Own` holds of any list whose nonempty
blocks are a permutation of its list's (`Own.perm`); its blocks agree through writes to the stack, the prover state,
the registry and bytes not data memory (`Own.ag`).
-/

namespace X86.Pilot.LeafBalanceCongr

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.StackOpenDefs (esAt vecE at' PsBytes PSOk)
open X86.Pilot.StackOpenPs (inR inR_shift word_in)

@[expose] public section

section
variable [AllocModel]

/-- Two memories agree on the `n` bytes at `a`. -/
def Ag (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop := ∀ q, InRange a n q → d'.get? q = d.get? q

omit [AllocModel] in
theorem Ag.trans {d1 d2 d3 : DataMem} {a : BitVec 64} {n : Nat} (h1 : Ag d1 d2 a n) (h2 : Ag d2 d3 a n) :
    Ag d1 d3 a n := fun q hq => (h2 q hq).trans (h1 q hq)

omit [AllocModel] in
theorem Ag.sub {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Ag d d' a n) {o w : Nat} (hw : o + w ≤ n) :
    Ag d d' (at' a o) w := fun q hq => h q (inR_shift hq hw)

omit [AllocModel] in
theorem Ag.word {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Ag d d' a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (at' a o) = word d (at' a o) := word_in ho h

omit [AllocModel] in
theorem Ag.of_same {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64} {n : Nat}
    (h : ∀ q, InRange a n q → ¬X q) : Ag d d' a n := fun q hq => hf q (h q hq)

omit [AllocModel] in
theorem Ag.mapped {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Ag d d' a n) (hm : Mapped d a n) : Mapped d' a n :=
  fun i hi => by rw [h _ (inR hi)]; exact hm i hi

omit [AllocModel] in
theorem at_at (a : BitVec 64) (o o' : Nat) : at' (at' a o) o' = at' a (o + o') := by
  simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]

omit [AllocModel] in
theorem at_zero (a : BitVec 64) : at' a 0 = a := BitVec.add_zero a

omit [AllocModel] in
theorem blkAt_eq (d : DataMem) (v : BitVec 64) (e : Nat) : blkAt d v e = capAt d v * e := by
  unfold blkAt
  by_cases h : capAt d v = 0 <;> simp [h]

/-! ## Vectors -/

/-- The registry's live entries kept at the bytes data memory in both. -/
def LiveK (d d' : DataMem) : Prop :=
  ∀ q, (d.get? q).isSome → (d'.get? q).isSome → live d q ≠ none → live d' q = live d q

theorem LiveK.of_eq {d d' : DataMem} (h : ∀ q, live d' q = live d q) : LiveK d d' := fun q _ _ _ => h q

theorem LiveK.trans {d1 d2 d3 : DataMem} (h1 : LiveK d1 d2) (hk : Kept d1 d2) (h2 : LiveK d2 d3) : LiveK d1 d3 :=
  fun q hs hs3 hq => (h2 q (hk q hs) hs3 (by rw [h1 q hs (hk q hs) hq]; exact hq)).trans (h1 q hs (hk q hs) hq)

/-- An allocation's registry: a fresh block added, every live entry at data memory kept. -/
theorem LiveK.of_adds {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Adds d d' p n) (hf : Fresh d d' p n)
    (hn : 0 < n) : LiveK d d' := fun q hs _ _ => h.2 q fun he => by
  have := hf.2.1 0 hn
  rw [BitVec.add_zero, ← he] at this
  rw [this] at hs
  exact absurd hs (by decide)

/-- A free's registry: the block's entry gone, its bytes no longer data memory, every other entry kept. -/
theorem LiveK.of_free {d d' : DataMem} {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hb : ∀ i < n, d'.get? (p + BitVec.ofNat 64 i) = none) (hl : ∀ q, q ≠ p → live d' q = live d q) :
    LiveK d d' := fun q _ hs' _ => hl q fun he => by
  have := hb 0 hn
  rw [BitVec.add_zero, ← he] at this
  rw [this] at hs'
  exact absurd hs' (by decide)

/-- **A vector moved**: its header's words at `v'` in `d'` those at `v` in `d`, the registry and its block kept, its
block apart from the new header. -/
theorem vecAt_move {d d' : DataMem} {v v' : BitVec 64} {e : Nat} (h : VecAt d v e) (_he : 0 < e)
    (h0 : word d' v' = word d v) (h8 : ptrAt d' v' = ptrAt d v) (h16 : lenAt d' v' ≤ lenAt d v)
    (hl : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) (hb : Ag d d' (ptrAt d v) (capAt d v * e))
    (hap : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * e) v' 24) : VecAt d' v' e := by
  have hc : capAt d' v' = capAt d v := by unfold capAt; rw [h0]
  refine ⟨by rw [hc]; exact Nat.le_trans h16 h.le, by rw [hc]; exact h.capOk, fun h0' => ?_⟩
  rw [hc] at h0' ⊢
  rw [h8]
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := h.own h0'
  exact ⟨o1, by rw [hl h0']; exact o2, hb.mapped o3, o4, o5, hap h0'⟩

/-- A vector's block's entry from the blocks' entries kept. -/
theorem liveV {d d' : DataMem} {L : List (BitVec 64 × Nat)} (hl : ∀ r ∈ L, r.2 ≠ 0 → live d' r.1 = live d r.1)
    {v : BitVec 64} {e : Nat} (hr : blkR d v e ∈ L) (he : 0 < e) :
    capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v) := fun hc =>
  hl _ hr (by simp only [blkR, blkAt_eq]; exact Nat.mul_ne_zero hc (by omega))

/-- **The blocks' entries kept** from the registry kept at data memory: owned blocks agreeing. -/
theorem liveB {K : Nat} {m : MachineData} {d d' : DataMem} {rs : List (BitVec 64 × Nat)} (hl : LiveK d d')
    (hown : Own K m d rs) (hag : ∀ r ∈ rs, Ag d d' r.1 r.2) : ∀ r ∈ rs, r.2 ≠ 0 → live d' r.1 = live d r.1 :=
  fun r hr h0 => by
    obtain ⟨o1, o2, -⟩ := hown.live r hr h0
    have hs : (d.get? r.1).isSome := by have := o2 0 (Nat.pos_of_ne_zero h0); rwa [BitVec.add_zero] at this
    have hs' : (d'.get? r.1).isSome := by
      have := (hag r hr).mapped o2 0 (Nat.pos_of_ne_zero h0); rwa [BitVec.add_zero] at this
    exact hl _ hs hs' (by rw [o1]; simp)

omit [AllocModel] in
theorem ag_comm {d d' : DataMem} {a : BitVec 64} {n e : Nat} (h : Ag d d' a (e * n)) : Ag d d' a (n * e) := by
  rwa [Nat.mul_comm]

omit [AllocModel] in
/-- Values within a block on which the memories agree. -/
theorem esAt_ag {d d' : DataMem} {p : BitVec 64} {n c : Nat} (hn : n ≤ c) (h : Ag d d' p (16 * c)) :
    esAt d' p n = esAt d p n :=
  StackOpenHead.esAt_congr fun o ho => word_congr fun i hi => h _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inR (by omega))

omit [AllocModel] in
/-- Pairs within a block on which the memories agree. -/
theorem pairs_ag {d d' : DataMem} {p : BitVec 64} {n c : Nat} (hn : n ≤ c) (h : Ag d d' p (16 * c)) :
    (List.range n).map (LeafBalanceCallees.pairAt d' p) = (List.range n).map (LeafBalanceCallees.pairAt d p) := by
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  unfold LeafBalanceCallees.pairAt
  rw [Ag.word h (o := 16 * i) (by omega), Ag.word h (o := 16 * i + 8) (by omega)]

/-- A vector's values moved with its header. -/
theorem vecE_move {d d' : DataMem} {v v' : BitVec 64} (h : VecAt d v 16) (h8 : ptrAt d' v' = ptrAt d v)
    (h16 : lenAt d' v' = lenAt d v) (hb : Ag d d' (ptrAt d v) (16 * capAt d v)) : vecE d' v' = vecE d v := by
  unfold vecE
  rw [h8, h16]
  exact esAt_ag h.le hb

/-- The six words of a tree's values and runs moved from `v` to `v'`. -/
def Moved6 (d d' : DataMem) (v v' : BitVec 64) : Prop := ∀ o < 6, word d' (at' v' (8 * o)) = word d (at' v (8 * o))

/-- **A tree's values and runs moved** with their header, their blocks kept and apart from the new header. -/
theorem LvAt.move {d d' : DataMem} {v v' : BitVec 64} {lv : List V × Ones} (h : LvAt d v lv) (hw : Moved6 d d' v v')
    (hnw : NoWrap v' 48)
    (hb : ∀ r ∈ lvBlks d v, Ag d d' r.1 r.2) (hl : ∀ r ∈ lvBlks d v, r.2 ≠ 0 → live d' r.1 = live d r.1)
    (hap : ∀ r ∈ lvBlks d v, r.2 ≠ 0 → Apart r.1 r.2 v' 48) : LvAt d' v' lv ∧ lvBlks d' v' = lvBlks d v := by
  obtain ⟨hv, he, ho, hp⟩ := h
  have w0 : word d' v' = word d v := by have := hw 0 (by decide); rwa [at_zero, at_zero] at this
  have w8 : ptrAt d' v' = ptrAt d v := hw 1 (by decide)
  have w16 : lenAt d' v' = lenAt d v := by
    unfold lenAt; rw [show v' + BitVec.ofNat 64 16 = at' v' (8 * 2) from rfl, hw 2 (by decide)]
  have w24 : word d' (at' v' 24) = word d (at' v 24) := hw 3 (by decide)
  have w32 : ptrAt d' (at' v' 24) = ptrAt d (at' v 24) := by
    unfold ptrAt; rw [show at' v' 24 + BitVec.ofNat 64 8 = at' v' (8 * 4) from at_at _ _ _,
      show at' v 24 + BitVec.ofNat 64 8 = at' v (8 * 4) from at_at _ _ _, hw 4 (by decide)]
  have w40 : lenAt d' (at' v' 24) = lenAt d (at' v 24) := by
    unfold lenAt; rw [show at' v' 24 + BitVec.ofNat 64 16 = at' v' (8 * 5) from at_at _ _ _,
      show at' v 24 + BitVec.ofNat 64 16 = at' v (8 * 5) from at_at _ _ _, hw 5 (by decide)]
  have hc1 : capAt d' v' = capAt d v := by unfold capAt; rw [w0]
  have hc2 : capAt d' (at' v' 24) = capAt d (at' v 24) := by unfold capAt; rw [w24]
  have hb1 : Ag d d' (ptrAt d v) (16 * capAt d v) := by
    have := hb _ (List.mem_cons_self ..); simp only [blkR, blkAt_eq] at this; rwa [Nat.mul_comm]
  have hb2 : Ag d d' (ptrAt d (at' v 24)) (16 * capAt d (at' v 24)) := by
    have := hb _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simp only [blkR, blkAt_eq] at this
    rwa [Nat.mul_comm]
  have ha1 := hap _ (List.mem_cons_self ..)
  have ha2 := hap _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [blkR, blkAt_eq] at ha1 ha2
  refine ⟨⟨vecAt_move hv (by decide) w0 w8 (Nat.le_of_eq w16) (liveV hl (List.mem_cons_self ..) (by decide))
    (ag_comm hb1) fun hc => ?_, by rw [vecE_move hv w8 w16 hb1]; exact he,
    vecAt_move ho (by decide) w24 w32 (Nat.le_of_eq w40)
      (liveV hl (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)) (ag_comm hb2) fun hc => ?_, ?_⟩, ?_⟩
  · have := ha1 (Nat.mul_ne_zero hc (by decide))
    unfold Apart at this ⊢
    omega
  · have := ha2 (Nat.mul_ne_zero hc (by decide))
    have e : (at' v' 24).toNat = v'.toNat + 24 := X86.Sym.toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)
    unfold Apart at this ⊢
    rw [e]
    omega
  · rw [w32, w40, pairs_ag ho.le hb2]; exact hp
  · simp only [lvBlks, blkR, blkAt_eq, w8, hc1, w32, hc2]

/-- **A tree's values and runs in place**, their header and blocks kept. -/
theorem LvAt.congr {d d' : DataMem} {v : BitVec 64} {lv : List V × Ones} (h : LvAt d v lv) (hh : Ag d d' v 48)
    (hb : ∀ r ∈ lvBlks d v, Ag d d' r.1 r.2) (hl : ∀ r ∈ lvBlks d v, r.2 ≠ 0 → live d' r.1 = live d r.1) :
    LvAt d' v lv ∧ lvBlks d' v = lvBlks d v := by
  obtain ⟨hv, he, ho, hp⟩ := h
  have hw : ∀ o, o + 8 ≤ 48 → word d' (at' v o) = word d (at' v o) := fun o ho => hh.word ho
  have w0 : word d' v = word d v := by have := hw 0 (by decide); rwa [at_zero] at this
  have w8 : ptrAt d' v = ptrAt d v := hw 8 (by decide)
  have w16 : lenAt d' v = lenAt d v := by
    unfold lenAt; rw [show v + BitVec.ofNat 64 16 = at' v 16 from rfl, hw 16 (by decide)]
  have w24 : word d' (at' v 24) = word d (at' v 24) := hw 24 (by decide)
  have w32 : ptrAt d' (at' v 24) = ptrAt d (at' v 24) := by
    unfold ptrAt; rw [show at' v 24 + BitVec.ofNat 64 8 = at' v 32 from at_at _ _ _, hw 32 (by decide)]
  have w40 : lenAt d' (at' v 24) = lenAt d (at' v 24) := by
    unfold lenAt; rw [show at' v 24 + BitVec.ofNat 64 16 = at' v 40 from at_at _ _ _, hw 40 (by decide)]
  have hc1 : capAt d' v = capAt d v := by unfold capAt; rw [w0]
  have hc2 : capAt d' (at' v 24) = capAt d (at' v 24) := by unfold capAt; rw [w24]
  have hb1 : Ag d d' (ptrAt d v) (16 * capAt d v) := by
    have := hb _ (List.mem_cons_self ..); simp only [blkR, blkAt_eq] at this; rwa [Nat.mul_comm]
  have hb2 : Ag d d' (ptrAt d (at' v 24)) (16 * capAt d (at' v 24)) := by
    have := hb _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simp only [blkR, blkAt_eq] at this
    rwa [Nat.mul_comm]
  refine ⟨⟨vecAt_move hv (by decide) w0 w8 (Nat.le_of_eq w16) (liveV hl (List.mem_cons_self ..) (by decide))
    (ag_comm hb1) fun hc => (hv.own hc).2.2.2.2.2, by rw [vecE_move hv w8 w16 hb1]; exact he,
    vecAt_move ho (by decide) w24 w32 (Nat.le_of_eq w40)
      (liveV hl (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)) (ag_comm hb2)
      fun hc => (ho.own hc).2.2.2.2.2, ?_⟩, ?_⟩
  · rw [w32, w40, pairs_ag ho.le hb2]; exact hp
  · simp only [lvBlks, blkR, blkAt_eq, w8, hc1, w32, hc2]

omit [AllocModel] in
theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **A vector of levels cut to its first `n`**: its capacity and pointer kept, its length `n`, its block and the first
`n` levels' blocks kept. -/
theorem LevelsAt.take {d d' : DataMem} {v : BitVec 64} {ls : List (List V × Ones)} (h : LevelsAt d v ls) {n : Nat}
    (hn : n ≤ ls.length) (h0 : word d' v = word d v) (h8 : ptrAt d' v = ptrAt d v) (h16 : lenAt d' v = n)
    (hb : Ag d d' (ptrAt d v) (48 * capAt d v))
    (he : ∀ i < n, ∀ r ∈ lvBlks d (at' (ptrAt d v) (48 * i)), Ag d d' r.1 r.2)
    (hlv : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hle : ∀ i < n, ∀ r ∈ lvBlks d (at' (ptrAt d v) (48 * i)), r.2 ≠ 0 → live d' r.1 = live d r.1) :
    LevelsAt d' v (ls.take n) ∧
      levBlks d' v = blkR d v 48 :: (List.range n).flatMap fun i => lvBlks d (at' (ptrAt d v) (48 * i)) := by
  obtain ⟨hv, hlen, hel⟩ := h
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [h0]
  have hlc : ls.length ≤ capAt d v := hlen ▸ hv.le
  have hE : ∀ i (hi : i < n), LvAt d' (at' (ptrAt d v) (48 * i)) ls[i] ∧
      lvBlks d' (at' (ptrAt d v) (48 * i)) = lvBlks d (at' (ptrAt d v) (48 * i)) := fun i hi =>
    LvAt.congr (hel i (by omega)) (hb.sub (by omega)) (he i hi) (hle i hi)
  refine ⟨⟨vecAt_move hv (by decide) h0 h8 (by omega) hlv (ag_comm hb) fun hc0 => (hv.own hc0).2.2.2.2.2, by
    rw [h16, List.length_take]; omega, fun i hi => ?_⟩, ?_⟩
  · rw [List.length_take] at hi
    rw [h8, List.getElem_take]
    exact (hE i (by omega)).1
  · simp only [levBlks, blkR, blkAt_eq, hc, h8, h16]
    exact congrArg _ (flatMap_congr' fun i hi => (hE i (List.mem_range.mp hi)).2)

/-! ## A tree's fields -/

/-- **A tree's fields in place**, their 88 bytes and two blocks kept. -/
theorem TreeAt.congr {d d' : DataMem} {m : MachineData} {I : In} {al : List V} {be : V} {a : BitVec 64} {t : Nat}
    (h : TreeAt d m I al be a t) (hh : Ag d d' a 88) (hb1 : Ag d d' (ptrAt d a) (8 * capAt d a))
    (hb2 : Ag d d' (ptrAt d (at' a 32)) (16 * capAt d (at' a 32)))
    (hl1 : capAt d a ≠ 0 → live d' (ptrAt d a) = live d (ptrAt d a))
    (hl2 : capAt d (at' a 32) ≠ 0 → live d' (ptrAt d (at' a 32)) = live d (ptrAt d (at' a 32))) :
    TreeAt d' m I al be a t ∧ blkR d' a 8 = blkR d a 8 ∧ blkR d' (at' a 32) 16 = blkR d (at' a 32) 16 := by
  have hw : ∀ o, o + 8 ≤ 88 → word d' (at' a o) = word d (at' a o) := fun o ho => hh.word ho
  have w0 : word d' a = word d a := by have := hw 0 (by decide); rwa [at_zero] at this
  have w8 : ptrAt d' a = ptrAt d a := hw 8 (by decide)
  have w16 : lenAt d' a = lenAt d a := by
    unfold lenAt; rw [show a + BitVec.ofNat 64 16 = at' a 16 from rfl, hw 16 (by decide)]
  have w32 : word d' (at' a 32) = word d (at' a 32) := hw 32 (by decide)
  have w40 : ptrAt d' (at' a 32) = ptrAt d (at' a 32) := by
    unfold ptrAt; rw [show at' a 32 + BitVec.ofNat 64 8 = at' a 40 from at_at _ _ _, hw 40 (by decide)]
  have w48 : lenAt d' (at' a 32) = lenAt d (at' a 32) := by
    unfold lenAt; rw [show at' a 32 + BitVec.ofNat 64 16 = at' a 48 from at_at _ _ _, hw 48 (by decide)]
  have hc1 : capAt d' a = capAt d a := by unfold capAt; rw [w0]
  have hc2 : capAt d' (at' a 32) = capAt d (at' a 32) := by unfold capAt; rw [w32]
  obtain ⟨⟨o1, o2, o3, o4⟩, hmu, ⟨a1, a2⟩, ⟨b1, b2⟩, hbe⟩ := h
  have m1 : (word d' (at' a 24)).toNat = (layoutOf (I.tr 0)).mu := by rw [hw 24 (by decide)]; exact hmu
  have m2 : vecE d' (at' a 32) = alphaT al t := by rw [vecE_move a1 w40 w48 hb2]; exact a2
  have m3 : word d' (at' a 56) = bpT m t := by rw [hw 56 (by decide)]; exact b1
  have m4 : (word d' (at' a 64)).toNat = bnT m t := by rw [hw 64 (by decide)]; exact b2
  have m5 : pair (word d' (at' a 80)) (word d' (at' a 72)) = betaT be t := by
    rw [hw 80 (by decide), hw 72 (by decide)]; exact hbe
  have m6 : capAt d' a = (I.tr t).length := by rw [hc1]; exact o2
  have m7 : lenAt d' a = (I.tr t).length := by rw [w16]; exact o3
  refine ⟨⟨⟨vecAt_move o1 (by decide) w0 w8 (Nat.le_of_eq w16) hl1 (ag_comm hb1) fun hc => (o1.own hc).2.2.2.2.2,
    m6, m7, ?_⟩, m1,
    ⟨vecAt_move a1 (by decide) w32 w40 (Nat.le_of_eq w48) hl2 (ag_comm hb2) fun hc => (a1.own hc).2.2.2.2.2, m2⟩,
    ⟨m3, m4⟩, m5⟩, ?_, ?_⟩
  · rw [w8, ← o4]
    congr 1
    unfold StackOpenDefs.wsAt
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    exact hb1.word (o := 8 * i) (by have := o1.le; omega)
  · simp only [blkR, blkAt_eq, w8, hc1]
  · simp only [blkR, blkAt_eq, w40, hc2]

/-- **The three trees' fields in place**, their 264 bytes and blocks kept. -/
theorem TreesAt.congr {d d' : DataMem} {m : MachineData} {I : In} {al : List V} {be : V}
    (h : TreesAt d m I al be) (hh : Ag d d' (fa m 2080) 264)
    (hb : ∀ r ∈ treeBlks d (fa m 2080), Ag d d' r.1 r.2)
    (hl : ∀ r ∈ treeBlks d (fa m 2080), r.2 ≠ 0 → live d' r.1 = live d r.1) :
    TreesAt d' m I al be ∧ treeBlks d' (fa m 2080) = treeBlks d (fa m 2080) := by
  have ea : ∀ t, fa m (2080 + 88 * t) = at' (fa m 2080) (88 * t) := fun t => by
    simp only [fa, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e32 : ∀ t, at' (at' (fa m 2080) (88 * t)) 32 = at' (fa m 2080) (88 * t + 32) := fun t => at_at _ _ _
  have hT : ∀ t < 3, TreeAt d' m I al be (at' (fa m 2080) (88 * t)) t ∧
      blkR d' (at' (fa m 2080) (88 * t)) 8 = blkR d (at' (fa m 2080) (88 * t)) 8 ∧
      blkR d' (at' (fa m 2080) (88 * t + 32)) 16 = blkR d (at' (fa m 2080) (88 * t + 32)) 16 := fun t ht => by
    have m1 : blkR d (at' (fa m 2080) (88 * t)) 8 ∈ treeBlks d (fa m 2080) := by
      simp only [treeBlks, List.mem_flatMap, List.mem_range]; exact ⟨t, ht, List.mem_cons_self ..⟩
    have m2 : blkR d (at' (fa m 2080) (88 * t + 32)) 16 ∈ treeBlks d (fa m 2080) := by
      simp only [treeBlks, List.mem_flatMap, List.mem_range]
      exact ⟨t, ht, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    have l1 := liveV hl m1 (by decide)
    have l2 := liveV hl m2 (by decide)
    have h1 := hb _ m1
    have h2 := hb _ m2
    simp only [blkR, blkAt_eq] at h1 h2
    rw [← e32] at h2 l2 ⊢
    have ht' := h t ht
    rw [ea] at ht'
    exact TreeAt.congr ht' (hh.sub (by omega)) (by rw [Nat.mul_comm 8]; exact h1)
      (by rw [Nat.mul_comm 16]; exact h2) l1 l2
  refine ⟨fun t ht => by rw [ea]; exact (hT t ht).1, ?_⟩
  unfold treeBlks
  exact flatMap_congr' fun t ht => by
    have ht := List.mem_range.mp ht
    rw [(hT t ht).2.1, (hT t ht).2.2]

/-! ## Owned blocks -/

/-- The relation `Own.sep` asks of each pair. -/
def SepR (a b : BitVec 64 × Nat) : Prop := a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2

omit [AllocModel] in
theorem sepR_symm {a b : BitVec 64 × Nat} (h : SepR a b) : SepR b a := fun hb ha => (h ha hb).symm

/-- The nonempty blocks of a list. -/
def nz (rs : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := rs.filter fun r => r.2 != 0

omit [AllocModel] in
theorem pairwise_nz {l : List (BitVec 64 × Nat)} : (nz l).Pairwise SepR ↔ l.Pairwise SepR := by
  unfold nz
  rw [List.pairwise_filter]
  refine ⟨fun h => h.imp fun {a b} hab ha hb => hab (by simpa using ha) (by simpa using hb) ha hb,
    fun h => h.imp fun {a b} hab _ _ => hab⟩

omit [AllocModel] in
theorem mem_nz {l : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat} : r ∈ nz l ↔ r ∈ l ∧ r.2 ≠ 0 := by
  simp [nz]

/-- **`Own` over a list whose nonempty blocks are a permutation of the list's.** -/
theorem Own.perm {K : Nat} {m : MachineData} {d : DataMem} {rs rs' : List (BitVec 64 × Nat)} (h : Own K m d rs)
    (hp : (nz rs).Perm (nz rs')) : Own K m d rs' := by
  have hin : ∀ r ∈ rs', r.2 ≠ 0 → r ∈ rs := fun r hr h0 =>
    (mem_nz.mp (hp.symm.mem_iff.mp (mem_nz.mpr ⟨hr, h0⟩))).1
  refine ⟨fun r hr h0 => h.live r (hin r hr h0) h0, fun r hr i hi => h.new r (hin r hr (by omega)) i hi, ?_,
    fun r hr i hi => h.ps r (hin r hr (by omega)) i hi, fun r hr i hi => h.pc r (hin r hr (by omega)) i hi⟩
  have hs := h.sep
  have e : ∀ l : List (BitVec 64 × Nat), (l ++ [(outOf m, 312), Stack K m, (base, size), (psR m, 280)]).Pairwise
      (fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2) ↔
      (nz l ++ nz [(outOf m, 312), Stack K m, (base, size), (psR m, 280)]).Pairwise SepR := fun l =>
    Iff.trans pairwise_nz.symm (by unfold nz; rw [List.filter_append])
  rw [e] at hs ⊢
  exact hs.perm (hp.append (List.Perm.refl _)) sepR_symm

/-- **`Own` through a change** keeping the registry's live entries, the blocks, the prover state's bytes and its
vectors' blocks. -/
theorem Own.keep {K : Nat} {m : MachineData} {d d' : DataMem} {rs : List (BitVec 64 × Nat)} (h : Own K m d rs)
    (hl : ∀ r ∈ rs, r.2 ≠ 0 → live d' r.1 = live d r.1) (hag : ∀ r ∈ rs, Ag d d' r.1 r.2)
    (hps : ∀ q, PsBytes d' (psR m) q → PsBytes d (psR m) q)
    (hpc : ∀ q, PsCap d' (psR m) q → PsCap d (psR m) q) : Own K m d' rs := by
  refine ⟨fun r hr h0 => ?_, h.new, h.sep, fun r hr i hi hp => h.ps r hr i hi (hps _ hp),
    fun r hr i hi hp => h.pc r hr i hi (hpc _ hp)⟩
  obtain ⟨o1, o2, o3⟩ := h.live r hr h0
  exact ⟨by rw [hl r hr h0]; exact o1, (hag r hr).mapped o2, o3⟩

/-- An owned nonempty block is apart from the slot, the stack, the registry and the prover state's 280 bytes. -/
theorem Own.apart {K : Nat} {m : MachineData} {d : DataMem} {rs : List (BitVec 64 × Nat)} (h : Own K m d rs)
    {r : BitVec 64 × Nat} (hr : r ∈ rs) (h0 : r.2 ≠ 0) {b : BitVec 64 × Nat}
    (hb : b ∈ [(outOf m, 312), Stack K m, (base, size), (psR m, 280)]) (hb0 : b.2 ≠ 0) : Apart r.1 r.2 b.1 b.2 :=
  (List.pairwise_append.mp h.sep).2.2 r hr b hb h0 hb0

/-- **An owned block agrees** through writes to the stack, the prover state's 280 bytes, the registry and bytes not
data memory. -/
theorem Own.ag {K : Nat} {m : MachineData} {d d' : DataMem} {rs : List (BitVec 64 × Nat)} (h : Own K m d rs)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange (psR m) 280 q ∨ InRange base size q ∨
      d.get? q = none)
    (hs : NoWrap (Stack K m).1 (Stack K m).2) (hpn : NoWrap (psR m) 280) : ∀ r ∈ rs, Ag d d' r.1 r.2 := by
  intro r hr q hq
  have h0 : r.2 ≠ 0 := by unfold InRange at hq; omega
  obtain ⟨-, hmap, hnw⟩ := h.live r hr h0
  refine hf q fun hx => ?_
  rcases hX q hx with hx | hx | hx | hx
  · have hb0 : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
    exact LeafBalanceStepKit.apart_notIn (Own.apart h hr h0 (b := Stack K m) (by simp) hb0) hnw hs hq hx
  · exact LeafBalanceStepKit.apart_notIn (Own.apart h hr h0 (b := (psR m, 280)) (by simp) (by simp)) hnw hpn hq hx
  · have hb0 : size ≠ 0 := by unfold InRange at hx; omega
    exact LeafBalanceStepKit.apart_notIn (Own.apart h hr h0 (b := (base, size)) (by simp) hb0) hnw base_nw hq hx
  · have e : r.1 + BitVec.ofNat 64 (q - r.1).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have := hmap _ hq
    rw [e, hx] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.LeafBalanceCongr
