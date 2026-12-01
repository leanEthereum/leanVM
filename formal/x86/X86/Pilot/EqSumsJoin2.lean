module

public import X86.Pilot.EqSumsJoin

/-!
# `multilinear::eq_sums`' dispatch: every slot

`slotRun`: slot `b` over the join's memory, from the run of its range: its header, its vector's block (fresh against
`eq_sums`' entry, live, bytes not data memory at the call), its sums. `slotsE`: `Slots` for every slot.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.EqTableSerial (El TblAt toV)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m0 d d' : MachineData} {lo hi a : BitVec 64}

/-- Slot `b`'s vector, read from the join. -/
def psJ (d' : MachineData) (a : BitVec 64) (b : Nat) : BitVec 64 := word d'.dmem (sa a b + n64 8)

/-- Slot `b` from its range's run `r`. -/
structure SRun (m0 d d' : MachineData) (a : BitVec 64) (r : MachineData × MachineData) (b : Nat) : Prop where
  cap : word d'.dmem (sa a b) = reg m0 .r8
  len : word d'.dmem (sa a b + n64 16) = reg m0 .r8
  blk : 0 < cN m0 → Bk m0 d'.dmem (psJ d' a b) (16 * cN m0)
  val : ∀ t < cN m0, word128 d'.dmem (psJ d' a b + n64 (16 * t)) = (insE m0).slotV b t
  new : ∀ i < 16 * cN m0, NewIn r.1 r.2 (psJ d' a b + BitVec.ofNat 64 i)
  ptr : psJ d' a b = NC39Model.slotP r.1 r.2.dmem b
  none : ∀ i < 16 * cN m0, d.dmem.get? (psJ d' a b + BitVec.ofNat 64 i) = none

/-- **Slot `b` from its range's run.** -/
theorem slotRun (hpre : Pre D m0) (hA : AtD D m0 lo hi a d) {t : Nat × Nat} {r : MachineData × MachineData}
    (h : TileRun (famE m0 lo hi a) d d' t r) (hs : t.1 < t.2) (he : t.2 ≤ bk m0) {b : Nat} (h1 : t.1 ≤ b)
    (h2 : b < t.2) : SRun m0 d d' a r b := by
  have hti := h.entry
  have hq : NC39Model.Post r.1 r.2 := h.ret.1
  have hS := same39 hpre hA hti hs he
  have hsl := hq.1.slot b (by rw [hS.qsOf]; exact h1) (by rw [hS.qeOf]; exact h2)
  have hO : NC39Model.outE r.1 b = sa a b := by unfold NC39Model.outE sa; rw [hS.qoutP]; rfl
  have hnA : NC39Model.nA r.1 = cN m0 := by unfold NC39Model.nA; rw [hS.qnW]; rfl
  have anw := hA.ab.blk.fresh.1
  unfold NoWrap at anw
  have hbk := bk_le m0
  have hout : ∀ o, o + 8 ≤ 24 → word d'.dmem (sa a b + n64 o) = word r.2.dmem (sa a b + n64 o) := fun o ho =>
    word_congr fun j hj => h.out _ ⟨he, by
      have e1 : (sa a t.1).toNat = a.toNat + 24 * t.1 := toNat_add_ofNat _ _ (by omega)
      have e0 : (sa a b).toNat = a.toNat + 24 * b := toNat_add_ofNat _ _ (by omega)
      have e1' : (sa a b + n64 o).toNat = a.toNat + 24 * b + o := by
        rw [n64, toNat_add_ofNat _ _ (by rw [e0]; omega), e0]
      have e2 : (sa a b + n64 o + BitVec.ofNat 64 j).toNat = a.toNat + 24 * b + o + j := by
        rw [toNat_add_ofNat _ _ (by rw [e1']; omega), e1']
      rw [inRange_iff (by rw [e1]; omega), e1, e2]
      omega⟩
  have hptr : psJ d' a b = NC39Model.slotP r.1 r.2.dmem b := by
    unfold psJ NC39Model.slotP
    rw [hout 8 (by decide), hO]
    rfl
  have hBl : 0 < cN m0 → NC39Model.Blk r.1 r.2.dmem (psJ d' a b) (16 * cN m0) := fun hc0 => by
    have Bl := hsl.blk (by rw [hnA]; omega)
    rw [hnA, ← hptr] at Bl
    exact Bl
  have hnew : ∀ i < 16 * cN m0, NewIn r.1 r.2 (psJ d' a b + BitVec.ofNat 64 i) := fun i hi =>
    have Bl := hBl (by omega)
    newIn_of_block Bl.nw Bl.rg Bl.fresh Bl.map i hi
  have hnone : ∀ i < 16 * cN m0, d.dmem.get? (psJ d' a b + BitVec.ofNat 64 i) = none := fun i hi =>
    h.fresh _ (hnew i hi)
  refine ⟨?_, ?_, fun hc0 => ?_, fun t' ht' => ?_, hnew, hptr, hnone⟩
  · have e0 := hout 0 (by decide)
    rw [n64, add0] at e0
    rw [e0, ← hO, hsl.cap, hS.qnW]
  · rw [hout 16 (by decide), ← hO, n64, hsl.len, hS.qnW]
  · have Bl := hBl hc0
    have hn0 := hnew 0 (by omega)
    rw [add0] at hn0
    refine ⟨Bl.ne, Bl.al, ⟨Bl.nw, fun i hi => none_of_kept hA.fm.cf.kept (hnone i hi), fun i hi => ?_, Bl.rg⟩,
      by rw [h.reg _ hn0]; exact Bl.lv⟩
    rw [h.new _ (hnew i hi)]
    exact Bl.map i hi
  · have hv := hsl.val t' (by rw [hnA]; exact ht')
    rw [← hptr, slotV_ins, (agree39 hpre hA hti hs he).slotV_eq] at hv
    rw [← hv]
    exact word128_congr fun i hi => by
      rw [n64, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h.new _ (hnew _ (by omega))

/-- **Every slot** over the join: the capacities; with a column, the vectors. -/
theorem slotsE (hpre : Pre D m0) (hA : AtD D m0 lo hi a d) (hj : AJoined (famE m0 lo hi a) d d') :
    Caps m0 d'.dmem a ∧ (0 < cN m0 → Slots m0 d'.dmem lo hi a (psJ d' a) 0) := by
  have hn : DispatchKit.nOf d = bk m0 := by
    unfold DispatchKit.nOf
    rw [hA.rdi, n64, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := bk_le m0; omega)
  have each : ∀ b, b < bk m0 → ∃ r, SRun m0 d d' a r b := fun b hb =>
    hj.each (Res := fun b => ∃ r, SRun m0 d d' a r b)
      (fun t r hs he h i h1 h2 => ⟨r, slotRun hpre hA h hs (hn ▸ he) h1 h2⟩) b (hn ▸ hb)
  refine ⟨fun b hb => (each b hb).choose_spec.cap, fun hc0 => ?_⟩
  have hpos : 0 < 16 * cN m0 := by omega
  have hpos2 : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
  have fr : ∀ b, b < bk m0 → Fresh d.dmem d'.dmem (psJ d' a b) (16 * cN m0) := fun b hb => by
    obtain ⟨r, S⟩ := each b hb
    exact ⟨(S.blk hc0).fresh.1, S.none, (S.blk hc0).fresh.2.2.1, (S.blk hc0).fresh.2.2.2⟩
  refine ⟨fun b hb => (each b hb).choose_spec.cap, fun b hb => rfl, fun b hb => (each b hb).choose_spec.len,
    fun b _ hb => (each b hb).choose_spec.blk hc0, fun b _ hb => (each b hb).choose_spec.val,
    fun b1 b2 _ h12 hb2 => ?_, fun b _ hb => AllocZeroed.fresh_apart (fr b hb) hpos hA.tabs.lB.fresh.2.2.1
      (hpos2 _) hA.tabs.lB.fresh.1, fun b _ hb => AllocZeroed.fresh_apart (fr b hb) hpos hA.tabs.hB.fresh.2.2.1
      (hpos2 _) hA.tabs.hB.fresh.1, fun b _ hb => AllocZeroed.fresh_apart (fr b hb) hpos hA.ab.blk.fresh.2.2.1
      (by have := bk_pos m0; omega) hA.ab.blk.fresh.1⟩
  obtain ⟨t, r, t', r', h1, h2, he, h, h1', h2', he', h', hor⟩ :=
    hj.pair (i := b1) (j := b2) (by rw [hn]; omega) (by rw [hn]; exact hb2)
  rw [hn] at he he'
  have S1 := slotRun hpre hA h (by omega) he h1 h2
  have S2 := slotRun hpre hA h' (by omega) he' h1' h2'
  rcases hor with ⟨rfl, rfl⟩ | hd
  · have hti := h.entry
    have hq : NC39Model.Post r.1 r.2 := h.ret.1
    have hS := same39 hpre hA hti (by omega) he
    have hnA : NC39Model.nA r.1 = cN m0 := by unfold NC39Model.nA; rw [hS.qnW]; rfl
    have := hq.1.ap b1 b2 (by rw [hS.qsOf]; exact h1) h12 (by rw [hS.qeOf]; exact h2') (by
      rw [hnA]; omega)
    rw [hnA, ← S1.ptr, ← S2.ptr] at this
    exact this
  · exact apart_of_newIn hd hpos hpos S1.new S2.new

end

end

end X86.Pilot.EqSums
