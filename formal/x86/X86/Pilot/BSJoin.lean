module

public import X86.Pilot.BSFam3

/-!
# `deferred::bytecode_sums`' dispatch: the join

`slot15`: a task's accumulator, read from its entry, is the model's (`slotB`): its blocks, weights and rows are
`bytecode_sums`'. `slotRun`: slot `b` over the join's memory, from the run of its range: its header, its block (fresh
against the entry, live, not data memory at the call), its words. `slotsB`: `Slots` for every block.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (stackWin)

@[expose] public section

theorem xsC : ∀ {n : Nat} {f g : Nat → BitVec 64}, (∀ k < n, f k = g k) → NC15Model.xs n f = NC15Model.xs n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by rw [NC15Model.xs, NC15Model.xs, xsC fun k hk => h k (by omega), h n (by omega)]

/-- Block `b`'s slots' vector, read from the join. -/
def spJ (d' : MachineData) (bb : BitVec 64) (b : Nat) : BitVec 64 := word d'.dmem (bb + BitVec.ofNat 64 (24 * b + 8))

section
variable [XHostV] [AllocModel] {D : Nat} {m d d' m1 : MachineData} {w bb : BitVec 64} {s e : Nat}

/-- A table word at the call, as at the entry. -/
theorem tword (hpre : Pre D m) (hA : AtC D m w bb d) {o : Nat} (ho : o + 8 ≤ 8 * tN m) :
    word d.dmem (tP m + BitVec.ofNat 64 o) = word m.dmem (tP m + BitVec.ofNat 64 o) :=
  hA.fr.word fun i hi h => by
    rw [bo] at h
    have tn := hpre.tNw
    unfold NoWrap at tn
    have ea : (tP m + BitVec.ofNat 64 (o + i)).toNat = (tP m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
    rcases h with h | h | h
    · have t := hpre.tW
      have wn := hpre.wNw
      unfold NoWrap at wn
      unfold Apart at t
      rw [inRange_iff (hpre.wNw.mono (by omega) : NoWrap (W D m) (Kw D + 224)), ea] at h
      omega
    · have t := hpre.tG
      have bn := base_nw (self := ‹AllocModel›)
      unfold NoWrap at bn
      unfold Apart at t
      rw [inRange_iff base_nw, ea] at h
      omega
    · have := hpre.tMap (o + i) (by omega)
      rw [h] at this
      exact absurd this (by decide)

/-- **A task's accumulator is the model's.** -/
theorem slot15 (hpre : Pre D m) (hA : AtC D m w bb d) (hti : TaskInA (famB m w bb) d s e m1) (hs : s < e)
    (he : e ≤ nB m) {b t j : Nat} (hb : b < nB m) (ht : t < 1024) (hj : j < 4) :
    NC15Model.slotV m1 b t j = slotB m b t j := by
  have hS := same15 hpre hA hti hs he
  have hnb := nB_le m
  have hp := ps_lt hpre
  have hz := hpre.nz hA.nz
  have wn := hA.wts.bk.fresh.1
  obtain ⟨-, rn, -⟩ := rows_ok hpre
  unfold NC15Model.slotV NC15Model.accV slotB
  rw [hi15 hpre hS (by omega), lo15 hpre hS (by omega)]
  refine xsC fun k hk => ?_
  have hi : loB m b + k < nW m := Nat.lt_of_lt_of_le (by omega) (loB_le m hb)
  unfold NC15Model.termW termB
  rw [hS.qwF]
  simp only [ht, ite_true]
  have hw : NC15Model.wt m1 (loB m b + k) (j / 2) = wt m (loB m b + k) (j / 2) := by
    unfold NC15Model.wt
    rw [hS.qwP, word_of_agree wn (by omega) fun p hp => hti.toIn.shared p (.inl (.inr (.inl hp)))]
    exact hA.wts.val _ hi _ (by omega)
  have hr : NC15Model.row m1 (loB m b + k) t = row m (loB m b + k) t := by
    unfold NC15Model.row row tw
    rw [hS.qrP, hS.qwF, word_of_agree (o := 8 * (1024 * (loB m b + k) + t)) rn (by unfold rN nW at *; omega)
      fun p hp => hti.toIn.shared p (.inl (.inr (.inr hp))), rowsP, bo,
      show 8 * (3072 * ps m) + 8 * (1024 * (loB m b + k) + t) = 8 * (1024 * (3 * ps m + (loB m b + k)) + t) by
        omega]
    have h1 : 1024 * (loB m b + k + 1) ≤ 1024 * nW m := Nat.mul_le_mul_left 1024 hi
    unfold nW at h1
    exact tword hpre hA (by unfold ps at h1 ⊢; omega)
  rw [hw, hr]

/-- Slot `b` from its range's run `r`. -/
structure SRun (m d d' : MachineData) (bb : BitVec 64) (r : MachineData × MachineData) (b : Nat) : Prop where
  cap : word d'.dmem (bb + BitVec.ofNat 64 (24 * b)) = BitVec.ofNat 64 1024
  len : word d'.dmem (bb + BitVec.ofNat 64 (24 * b + 16)) = BitVec.ofNat 64 1024
  blk : NBlk m (spJ d' bb b) 32768 d'.dmem
  val : ∀ t < 1024, ∀ j < 4, word d'.dmem (spJ d' bb b + BitVec.ofNat 64 (32 * t + 8 * j)) = slotB m b t j
  new : ∀ i < 32768, NewIn r.1 r.2 (spJ d' bb b + BitVec.ofNat 64 i)
  ptr : spJ d' bb b = NC15Model.slotP r.1 r.2.dmem b
  none : ∀ i < 32768, d.dmem.get? (spJ d' bb b + BitVec.ofNat 64 i) = none

/-- **Slot `b` from its range's run.** -/
theorem slotRun (hpre : Pre D m) (hA : AtC D m w bb d) {t : Nat × Nat} {r : MachineData × MachineData}
    (h : TileRun (famB m w bb) d d' t r) (hs : t.1 < t.2) (he : t.2 ≤ nB m) {b : Nat} (h1 : t.1 ≤ b)
    (h2 : b < t.2) : SRun m d d' bb r b := by
  have hti := h.entry
  have hq : NC15Model.Post r.1 r.2 := h.ret.1
  have hS := same15 hpre hA hti hs he
  have hsl := hq.1.slot b (by rw [hS.qs]; exact h1) (by rw [hS.qe]; exact h2)
  have hO : NC15Model.outE r.1 b = bb + BitVec.ofNat 64 (24 * b) := by unfold NC15Model.outE; rw [hS.qout]
  have anw := hA.bk.fresh.1
  unfold NoWrap at anw
  have hnb := nB_le m
  have hout : ∀ o, o + 8 ≤ 24 → word d'.dmem (bb + BitVec.ofNat 64 (24 * b + o)) =
      word r.2.dmem (bb + BitVec.ofNat 64 (24 * b + o)) := fun o ho =>
    word_congr fun j hj => h.out _ ⟨he, by
      have e1 : (bb + BitVec.ofNat 64 (24 * t.1)).toNat = bb.toNat + 24 * t.1 := toNat_add_ofNat _ _ (by omega)
      have e2 : (bb + BitVec.ofNat 64 (24 * b + o) + BitVec.ofNat 64 j).toNat = bb.toNat + (24 * b + o + j) := by
        rw [bo, toNat_add_ofNat _ _ (by omega)]
      rw [inRange_iff (by rw [e1]; omega), e1, e2]
      omega⟩
  have hptr : spJ d' bb b = NC15Model.slotP r.1 r.2.dmem b := by
    unfold spJ NC15Model.slotP
    rw [hout 8 (by decide), hO, bo]
  have hc0 : NC15Model.wA r.1 ≠ 0 := by rw [hS.qwA]; decide
  have Bl := hsl.blk hc0
  rw [hS.qwA, ← hptr] at Bl
  have hnew : ∀ i < 32768, NewIn r.1 r.2 (spJ d' bb b + BitVec.ofNat 64 i) :=
    newIn_of_block Bl.nw Bl.rg Bl.fresh Bl.map
  have hnone : ∀ i < 32768, d.dmem.get? (spJ d' bb b + BitVec.ofNat 64 i) = none := fun i hi =>
    h.fresh _ (hnew i hi)
  have hn0 := hnew 0 (by decide)
  rw [add0] at hn0
  have e0 := hout 0 (by decide)
  rw [Nat.add_zero] at e0
  refine ⟨?_, ?_, ⟨Bl.ne, ⟨Bl.nw, fun i hi => none_of_kept hA.cf.kept (hnone i hi), fun i hi => ?_, Bl.rg⟩,
    by rw [h.reg _ hn0]; exact Bl.lv⟩, fun t' ht' j hj => ?_, hnew, hptr, hnone⟩
  · rw [e0, ← hO, hsl.cap, hS.qwAW]
  · rw [hout 16 (by decide), ← bo, ← hO, hsl.len, hS.qwAW]
  · rw [h.new _ (hnew i hi)]
    exact Bl.map i hi
  · have hv := hsl.val t' (by rw [hS.qwA]; exact ht') j hj
    rw [← hptr, slot15 hpre hA hti hs he (by omega) ht' hj] at hv
    rw [← hv]
    exact word_congr fun i hi => by
      rw [bo]
      exact h.new _ (hnew _ (by omega))

/-- **Every block's slots** over the join. -/
theorem slotsB (hpre : Pre D m) (hA : AtC D m w bb d) (hj : AJoined (famB m w bb) d d') :
    Slots m w bb (spJ d' bb) d'.dmem 0 := by
  have hn := nOf_eq hA
  have hz := hpre.nz hA.nz
  have hnw : 0 < 16 * nW m := by have := hz.ps0; unfold nW; omega
  have hbn : 0 < 24 * nB m := by have := hz.ps0; unfold nB nW; omega
  have each : ∀ b, b < nB m → ∃ r, SRun m d d' bb r b := fun b hb =>
    hj.each (Res := fun b => ∃ r, SRun m d d' bb r b)
      (fun t r hs he h i h1 h2 => ⟨r, slotRun hpre hA h hs (hn ▸ he) h1 h2⟩) b (hn ▸ hb)
  have fr : ∀ b, b < nB m → Fresh d.dmem d'.dmem (spJ d' bb b) 32768 := fun b hb => by
    obtain ⟨r, S⟩ := each b hb
    exact ⟨S.blk.fresh.1, S.none, S.blk.fresh.2.2.1, S.blk.fresh.2.2.2⟩
  refine ⟨fun b _ hb => (each b hb).choose_spec.cap, fun b _ hb => rfl, fun b _ hb => (each b hb).choose_spec.len,
    fun b _ hb => (each b hb).choose_spec.blk, fun b _ hb => (each b hb).choose_spec.val,
    fun b1 b2 _ h12 hb2 => ?_,
    fun b _ hb => fresh_apart (fr b hb) (by decide) hA.wts.bk.fresh.2.2.1 hnw hA.wts.bk.fresh.1,
    fun b _ hb => fresh_apart (fr b hb) (by decide) hA.bk.fresh.2.2.1 hbn hA.bk.fresh.1⟩
  obtain ⟨t, r, t', r', h1, h2, he, h, h1', h2', he', h', hor⟩ :=
    hj.pair (i := b1) (j := b2) (by rw [hn]; omega) (by rw [hn]; exact hb2)
  rw [hn] at he he'
  have S1 := slotRun hpre hA h (by omega) he h1 h2
  have S2 := slotRun hpre hA h' (by omega) he' h1' h2'
  rcases hor with ⟨rfl, rfl⟩ | hd
  · have hti := h.entry
    have hq : NC15Model.Post r.1 r.2 := h.ret.1
    have hS := same15 hpre hA hti (by omega) he
    have := hq.1.ap b1 b2 (by rw [hS.qs]; exact h1) h12 (by rw [hS.qe]; exact h2') (by rw [hS.qwA]; decide)
    rw [hS.qwA, ← S1.ptr, ← S2.ptr] at this
    exact this
  · exact apart_of_newIn hd (by decide) (by decide) S1.new S2.new

end

end

end X86.Pilot.BS
