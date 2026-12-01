module

public import X86.Pilot.LayoutOfTurnKit3
public import X86.Pilot.LayoutOfTurnDefs3

/-!
# `cpu::layout::layout_of`: the flush loop's state through a store

A change whose bytes are the entry's data bytes, the registry, bytes not data memory before it, or one spare slot of
a `Vec<Vec<Coord>>` (`XOkS`): the slot's bytes lie in the buffer (`slot_in`), the rest misses every byte new since
the turn's base off that buffer (`XOkS.miss`). With a `Vec<Coord>` stored in the push side's slot and its length one
more, the loop's state has one more push (`FS.pushS`); in the pulled side's, one more pulled (`FS.pullS`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- Flush `i`'s pulled side's coordinates. -/
noncomputable def pullC [XHostV] (m : MachineData) (t i : Nat) : List Coord :=
  C.coordL (baseT t) ((flOf m t i).pulled.take (flOf m t i).len)

theorem pushCs_succ [XHostV] (m : MachineData) (t i : Nat) : pushCs m t (i + 1) = pushCs m t i ++ [pushC m t i] := by
  simp [pushCs, pushC, List.range_succ]

theorem pullCs_succ [XHostV] (m : MachineData) (t i : Nat) : pullCs m t (i + 1) = pullCs m t i ++ [pullC m t i] := by
  simp [pullCs, pullC, List.range_succ]

theorem pushCs_len [XHostV] (m : MachineData) (t i : Nat) : (pushCs m t i).length = i := by simp [pushCs]
theorem pullCs_len [XHostV] (m : MachineData) (t i : Nat) : (pullCs m t i).length = i := by simp [pullCs]

section
variable [AllocModel]

/-- A change whose bytes are the entry's data bytes, the registry, not data memory at `d`, or `S`'s. -/
def XOkS (m : MachineData) (d : DataMem) (S X : BitVec 64 → Prop) : Prop :=
  ∀ a, X a → (m.dmem.get? a).isSome ∨ InRange base size a ∨ d.get? a = none ∨ S a

/-- A byte new since `d0`, off the registry, data memory at `d` and off `S` misses such a change. -/
theorem XOkS.miss {m : MachineData} {d0 d : DataMem} {S X : BitVec 64 → Prop} (hX : XOkS m d S X)
    (hk0 : Kept m.dmem d0) {a : BitVec 64} (h0 : d0.get? a = none) (hg : ¬InRange base size a)
    (hs : (d.get? a).isSome) (hS : ¬S a) : ¬X a := by
  intro hx
  rcases hX a hx with h | h | h | h
  · have := hk0 a h; rw [h0] at this; exact absurd this (by decide)
  · exact hg h
  · rw [h] at hs; exact absurd hs (by decide)
  · exact hS h

omit [AllocModel] in
/-- Slot `i` of a buffer of `c > i` elements of 24 bytes lies in it. -/
theorem slot_in {p : BitVec 64} {c i : Nat} (hnw : NoWrap p (c * 24)) (hi : i < c) {a : BitVec 64}
    (ha : InRange (p + BitVec.ofNat 64 (24 * i)) 24 a) : InRange p (c * 24) a := by
  obtain ⟨j, hj, rfl⟩ := in_off' ha
  rw [off2]
  exact inRange_add hnw (by omega)

omit [AllocModel] in
/-- A buffer's byte before slot `i` is not in it. -/
theorem slot_miss {p : BitVec 64} {c i : Nat} (hnw : NoWrap p (c * 24)) (hi : i < c) {j : Nat} (hj : j < 24 * i) :
    ¬InRange (p + BitVec.ofNat 64 (24 * i)) 24 (p + BitVec.ofNat 64 j) := by
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

variable [XHostV]

omit [AllocModel] [XHostV] in
/-- The two headers kept with their frame words. -/
theorem hs0_keep {m : MachineData} {d d' : DataMem}
    (wk : ∀ o, o = 32 ∨ o = 40 ∨ o = 104 ∨ o = 112 →
      word d' (F m + BitVec.ofNat 64 o) = word d (F m + BitVec.ofNat 64 o)) :
    ∀ v ∈ hs0 m, capAt d' v = capAt d v ∧ ptrAt d' v = ptrAt d v := by
  intro v hv
  simp only [hs0, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · refine ⟨by unfold capAt; rw [wk 104 (by omega)], ?_⟩
    unfold PushKit.ptrAt; rw [off2]; exact wk 112 (by omega)
  · refine ⟨by unfold capAt; rw [wk 32 (by omega)], ?_⟩
    unfold PushKit.ptrAt; rw [off2]; exact wk 40 (by omega)

/-- **One more push**: the `Vec<Coord>` at `e` stored in the push side's slot `ip`, its length word `ip + 1`. -/
theorem FS.pushS {m : MachineData} {t : Nat} {d0 : DataMem} {ip iq : Nat} {st st' : MachineState}
    (h : FS m t d0 ip iq st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : XOkS m st.data.dmem (InRange (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * ip)) 24) X)
    (hw : ∀ o ∈ fsW, o ≠ 120 → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (h120 : word st'.data.dmem (F m + 120#64) = BitVec.ofNat 64 (ip + 1))
    (hroom : ip < capAt st.data.dmem (F m + 104#64)) {e : BitVec 64}
    (he : VCAt m d0 st.data.dmem (hs0 m) e (pushC m t ip))
    (hw0 : word st'.data.dmem (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * ip)) = word st.data.dmem e)
    (hw8 : word st'.data.dmem (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * ip) + 8#64) =
      word st.data.dmem (e + 8#64))
    (hw16 : word st'.data.dmem (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * ip) + 16#64) =
      word st.data.dmem (e + 16#64))
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hk : Kept st.data.dmem st'.data.dmem) (hfx : TFix m t d0 st') (hsp : rspOf st'.data = F m)
    (h13 : reg st'.data .r13 = F m + 160#64) : FS m t d0 (ip + 1) iq st' := by
  have hk0 := h.fx.k0
  have wk : ∀ o ∈ fsW, o ≠ 120 → word st'.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho hne => hf.word (hw o ho hne)
  have hc0 : capAt st.data.dmem (F m + 104#64) ≠ 0 := by omega
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.push.own hc0
  have hpl := h.push.len
  rw [pushCs_len] at hpl
  have hmiss : ∀ a, d0.get? a = none → ¬InRange base size a → (st.data.dmem.get? a).isSome →
      ¬InRange (ptrAt st.data.dmem (F m + 104#64)) (capAt st.data.dmem (F m + 104#64) * 24) a → ¬X a :=
    fun a h0 hg hs hb => hX.miss hk0 h0 hg hs fun hS => hb (slot_in p4 hroom hS)
  have hYX : ∀ a, Yn m d0 st.data.dmem (hs0 m) a → ¬X a := fun a ha =>
    hmiss a ha.1 ha.2.2.1 ha.2.1 (ha.2.2.2.2 _ (by simp [hs0]) hc0)
  have hh := hs0_keep (m := m) (d := st.data.dmem) (d' := st'.data.dmem) fun o ho => wk o (by
    simp only [fsW, List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega)
  have hp : rowP m st'.data.dmem = rowP m st.data.dmem := by unfold rowP; exact wk 352 (by simp [fsW]) (by omega)
  have hc : rowC m st'.data.dmem = rowC m st.data.dmem := by
    unfold rowC; rw [wk 344 (by simp [fsW]) (by omega)]
  have hY : ∀ a, Yn m d0 st.data.dmem (hs0 m) a → Yn m d0 st'.data.dmem (hs0 m) a := fun a ha =>
    ha.keepH hf hp hc hh (hYX a ha)
  have hrow := h.row
  have hrp := h.rp _ (by simp [hs0]) hc0
  have hrow' : RowAt m t d0 st'.data.dmem := by
    refine hrow.keepG hf (fun j hj => ?_) (fun i hi => hmiss _ (hrow.f0 i hi)
      (not_inRange_of_apart hrow.rg hrow.nw AllocModel.base_nw hi) (hrow.map i hi)
      (not_inRange_of_apart hrp.symm hrow.nw p4 hi)) (hlv _ ?_)
    · have e : F m + 344#64 + BitVec.ofNat 64 j =
          F m + BitVec.ofNat 64 (344 + 8 * (j / 8)) + BitVec.ofNat 64 (j % 8) := by
        rw [show (344#64 : BitVec 64) = BitVec.ofNat 64 344 from rfl, off2, off2]; congr 2; omega
      rw [e]
      refine hw _ ?_ ?_ _ (by omega)
      · rcases (show j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 by omega) with h' | h' | h' <;> rw [h'] <;> simp [fsW]
      · omega
    · have := hrow.map 0 (by have := hrow.cap; have := widths_pos h.t6; omega)
      rwa [BitVec.add_zero] at this
  have hpush : VVAt m d0 st'.data.dmem (hs0 m) (F m + 104#64) (pushCs m t (ip + 1)) := by
    rw [pushCs_succ]
    refine h.push.pushG hf hYX hY hk (hh _ (by simp [hs0])).1 (hh _ (by simp [hs0])).2 ?_ (by rw [pushCs_len]; omega)
      (fun j hj => ?_) (by rw [pushCs_len]; exact hw0) (by rw [pushCs_len]; exact hw8)
      (by rw [pushCs_len]; exact hw16) (hlv _ ?_) he
    · rw [pushCs_len]; unfold lenAt; rw [show F m + 104#64 + BitVec.ofNat 64 16 = F m + 120#64 by rw [off2], h120]
      rw [BitVec.toNat_ofNat]; have := h.push.c63; omega
    · rw [pushCs_len] at hj
      intro hx
      rcases hX _ hx with h1 | h1 | h1 | h1
      · have := hk0 _ h1; rw [p6 j (by omega)] at this; exact absurd this (by decide)
      · exact not_inRange_of_apart p5 p4 AllocModel.base_nw (by omega) h1
      · have := p3 j (by omega); rw [h1] at this; exact absurd this (by decide)
      · exact slot_miss p4 hroom hj h1
    · have := p3 0 (by omega); rwa [BitVec.add_zero] at this
  have hpull : VVAt m d0 st'.data.dmem (hs0 m) (F m + 32#64) (pullCs m t iq) := by
    refine h.pull.keepG hf hYX hY hk (hh _ (by simp [hs0])).1 (hh _ (by simp [hs0])).2
      (by unfold lenAt; rw [off2]; exact congrArg BitVec.toNat (wk 48 (by simp [fsW]) (by omega)))
      (fun j hj => ?_) (fun hq0 => hlv _ ?_)
    · have hq0 : capAt st.data.dmem (F m + 32#64) ≠ 0 := fun z => by
        have := h.pull.le; have := h.pull.len; omega
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h.pull.own hq0
      have := h.pull.le
      have := h.pull.len
      have hj' : j < capAt st.data.dmem (F m + 32#64) * 24 := by omega
      refine hmiss _ (q6 j hj') (not_inRange_of_apart q5 q4 AllocModel.base_nw hj') (q3 j hj') ?_
      exact not_inRange_of_apart (h.ap hc0 hq0).symm q4 p4 hj'
    · obtain ⟨-, -, q3, -⟩ := h.pull.own hq0
      have := q3 0 (by omega); rwa [BitVec.add_zero] at this
  refine ⟨h.t6, hsp, hfx, hrow', h13, h.tw.keep hf fun p hp' j hj => ?_, hpush, hpull, ?_, ?_⟩
  · simp only [twS, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> exact hw _ (by simp [fsW]) (by omega) j hj
  · rw [(hh _ (by simp [hs0])).1, (hh _ (by simp [hs0])).2, (hh (F m + 32#64) (by simp [hs0])).1,
      (hh (F m + 32#64) (by simp [hs0])).2]
    exact h.ap
  · intro v hv
    rw [(hh v hv).1, (hh v hv).2, hp, hc]
    exact h.rp v hv

end

end

end X86.Pilot.LayoutOf
