module

public import X86.Pilot.ADGrind6

/-!
# `aggregate_deferred_claims`: callees that allocate

What every cut keeps, through a callee writing below the saves, the registry and bytes that were not data memory
(`body_alloc`); a vector through a callee that keeps its header and its block's registry entry (`vec_keep`); `Heap`
through a walk that writes a vector's length and its block (`heap_len`).
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel

@[expose] public section

/-- A data byte is not in a fresh block. -/
theorem not_fresh {d : DataMem} {p x : BitVec 64} {n : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hx : (d.get? x).isSome) : ¬InRange p n x := fun h => by
  have e : x = p + BitVec.ofNat 64 (x - p).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm p, BitVec.sub_add_cancel]
  rw [e, hf _ h] at hx
  exact absurd hx (by decide)

/-- A byte of a mapped range is data memory. -/
theorem mapped_at {d : DataMem} {a q : BitVec 64} {n : Nat} (hM : Mapped d a n) (hnw : NoWrap a n)
    (h1 : a.toNat ≤ q.toNat) (h2 : q.toNat < a.toNat + n) : (d.get? q).isSome := by
  unfold NoWrap at hnw
  have e : q = a + BitVec.ofNat 64 (q.toNat - a.toNat) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  rw [e]
  exact hM _ (by omega)

theorem saved_of_out {m m' : MachineData} {R : BitVec 64 → Prop} (h : SavedOut m m' R) (hR : ∀ q, ¬R q) :
    Saved m m' := ⟨h.1, fun q hq => h.2.1 q (hR q) hq, h.2.2⟩

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A byte of the window is not the registry's. -/
theorem win_not_base (hpre : Pre K Kc m) {q : BitVec 64} (h1 : (W K m).toNat ≤ q.toNat)
    (h2 : q.toNat < (rspOf m).toNat + 8) : ¬InRange base size q := by
  obtain ⟨-, -, h3, hw, -⟩ := geo hpre
  have g := hpre.stk.wG
  have bn := AllocModel.base_nw
  unfold Apart at g
  unfold NoWrap at bn
  rw [inRange_iff bn]
  omega

/-- **What every cut keeps, through a callee** writing below the saves, the registry and bytes not data memory (now
or at the entry), the registry kept at data memory. -/
theorem body_alloc (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem Y)
    (hY : ∀ q, Y q → Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none)
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live d'.dmem q = live st.data.dmem q) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, -, hs, -, h8⟩ := geo hpre
  have hwm := win_map hpre hB.ko
  have hwn := hpre.stk.wNw
  unfold NoWrap at hwn
  -- A byte from the saves to the return address's end is not written.
  have hsv : ∀ q, (SA m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → ¬Y q := fun q a b hy => by
    rcases hY q hy with h | h | h | h
    · have := h.2; omega
    · exact win_not_base hpre (by omega) b h
    · have := mapped_at hwm hpre.stk.wNw (q := q) (by omega) (by omega); rw [h] at this; exact absurd this (by decide)
    · have := mapped_at hpre.stk.wMap hpre.stk.wNw (q := q) (by omega) (by omega); rw [h] at this
      exact absurd this (by decide)
  have ham := kept_map hpre hB.ko hpre.aMap hpre.aNw fun h0 => (wsep hpre h0).2.1
  have han := hpre.aNw
  unfold NoWrap at han
  have hag : ∀ i < 16, ¬Y (rspOf m + 8#64 + BitVec.ofNat 64 i) := fun i hi hy => by
    have e : (rspOf m + 8#64 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + 8 + i := by
      rw [toNat_add_ofNat (rspOf m + 8#64) i (by omega), h8]
    rcases hY _ hy with h | h | h | h
    · have := h.2; omega
    · have h0 : size ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
      have hab : Apart (rspOf m + 8#64) 16 base size :=
        Sep.ap hpre.wSep (i := 2) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
      have bn := AllocModel.base_nw
      unfold Apart at hab
      unfold NoWrap at bn
      rw [inRange_iff bn, e] at h
      omega
    · have := ham i hi; rw [h] at this; exact absurd this (by decide)
    · have := hpre.aMap i hi; rw [h] at this; exact absurd this (by decide)
  refine ⟨hsp, hB.saves.keep hf fun p hp i hi hx => ?_, ⟨?_, ?_⟩, hdf.trans hB.df, ?_, hB.ko.trans hk, ?_⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine hsv _ ?_ ?_ hx <;>
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] <;>
      omega
  · rw [hf.word fun i hi hx => hag i (by omega) hx]
    exact hB.args.1
  · have e : ∀ i < 8, rspOf m + 16#64 + BitVec.ofNat 64 i = rspOf m + 8#64 + BitVec.ofNat 64 (8 + i) :=
      fun i hi => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hf.word fun i hi hx => hag (8 + i) (by omega) (by rw [← e i hi]; exact hx)]
    exact hB.args.2
  · refine (hB.fr.trans hf).mono fun q h => h.elim id fun hy => ?_
    rcases hY q hy with h | h | h | h
    · exact .inl ⟨(W K m, stack + K + 8), by simp [wrL], lo_win hpre h⟩
    · exact .inl ⟨(base, size), by simp [wrL], h⟩
    · cases hm : m.dmem.get? q with
      | none => exact .inr rfl
      | some b =>
        refine .inl ⟨sBlk m, by simp [wrL], Classical.byContradiction fun hn => ?_⟩
        have := hB.ko q hn (by rw [hm]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    · exact .inr h
  · intro q hq hn
    rw [hlv q (hB.ko q hn hq)]
    exact hB.lv q hq hn

/-- A byte of `sums`' header or block is data memory at the entry, in neither the window nor the registry. -/
theorem sums_byte (hpre : Pre K Kc m) {q : BitVec 64} (hq : InRange (sv m) 24 q ∨ InRange (sBlk m).1 (sBlk m).2 q) :
    (m.dmem.get? q).isSome ∧ ¬Lo K m q ∧ ¬InRange base size q := by
  obtain ⟨h1, -, h3, hw, -, hs, -, -⟩ := geo hpre
  have hsn := wr_nw hpre (sBlk m) (by simp [wrL])
  have hvn := hpre.sNw
  have bn := AllocModel.base_nw
  have hA : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  unfold NoWrap at hsn hvn bn
  unfold Apart at hA
  rcases hq with hq | hq
  · refine ⟨?_, fun ⟨a, b⟩ => by rw [inRange_iff hvn] at hq; omega, fun hb => ?_⟩
    · have e : q = sv m + BitVec.ofNat 64 (q - sv m).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (sv m), BitVec.sub_add_cancel]
      rw [e]; exact hpre.sMap _ hq
    · have h0 : size ≠ 0 := fun e => by unfold InRange at hb; rw [e] at hb; omega
      have g : Apart (sv m) 24 base size :=
        Sep.ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
      unfold Apart at g
      rw [inRange_iff hvn] at hq
      rw [inRange_iff bn] at hb
      omega
  · have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold InRange at hq; rw [e] at hq; omega
    have a1 := (wsep hpre h0).1
    unfold Apart at a1
    refine ⟨?_, fun ⟨a, b⟩ => by rw [inRange_iff hsn] at hq; omega, fun hb => ?_⟩
    · have hc : capAt m.dmem (sv m) ≠ 0 := fun e => h0 (by
        show blkAt m.dmem (sv m) 16 = 0; unfold blkAt; rw [ite_eq_left e])
      have eb : (sBlk m).2 = capAt m.dmem (sv m) * 16 := by
        show blkAt m.dmem (sv m) 16 = _; unfold blkAt; rw [ite_eq_right hc]
      have hM := (hpre.sVec.own hc).2.2.1
      have e : q = (sBlk m).1 + BitVec.ofNat 64 (q - (sBlk m).1).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (sBlk m).1, BitVec.sub_add_cancel]
      rw [e]
      exact hM _ (by unfold InRange at hq; rw [eb] at hq; exact hq)
    · have hs0 : size ≠ 0 := fun e => by unfold InRange at hb; rw [e] at hb; omega
      have g : Apart (sBlk m).1 (sBlk m).2 base size :=
        Sep.ap hpre.wSep (i := 4) (j := 5) (by decide) (by simp [wrL]) h0 hs0
      unfold Apart at g
      rw [inRange_iff hsn] at hq
      rw [inRange_iff bn] at hb
      omega

/-- **`sums`' header and block, through a callee** writing below the saves, the registry and bytes not data
memory. -/
theorem sums_alloc (hpre : Pre K Kc m) {d d' : DataMem} (h : SumsAt m d) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → Lo K m q ∨ InRange base size q ∨ d.get? q = none ∨ m.dmem.get? q = none) : SumsAt m d' :=
  fun q hq => by
  refine (hf q fun hy => ?_).trans (h q hq)
  obtain ⟨hmq, hnl, hnb⟩ := sums_byte hpre hq
  rcases hY q hy with h1 | h1 | h1 | h1
  · exact hnl h1
  · exact hnb h1
  · rw [h q hq] at h1; rw [h1] at hmq; exact absurd hmq (by decide)
  · rw [h1] at hmq; exact absurd hmq (by decide)

omit [XHostV] in
/-- **A vector through a callee** that keeps its header and its block's registry entry. -/
theorem vec_keep {d d' : DataMem} {v : BitVec 64} (h : VecAt d v 16)
    (hw : ∀ o, o ≤ 16 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o))
    (hl : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) (hk : Kept d d') :
    VecAt d' v 16 ∧ blkR d' v 16 = blkR d v 16 := by
  have h0 : word d' v = word d v := by have := hw 0 (by decide); rwa [BitVec.add_zero] at this
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [h0]
  have hp : ptrAt d' v = ptrAt d v := hw 8 (by decide)
  have hn : lenAt d' v = lenAt d v := by unfold lenAt; rw [hw 16 (by decide)]
  refine ⟨⟨by rw [hn, hc]; exact h.le, by rw [hc]; exact h.capOk, fun hc0 => ?_⟩, ?_⟩
  · rw [hc] at hc0 ⊢
    obtain ⟨a, b, c, e, f, g⟩ := h.own hc0
    rw [hp, hl hc0]
    exact ⟨a, b, c.of_kept hk, e, f, g⟩
  · unfold blkR blkAt
    rw [hc, hp]

end

end

end X86.Pilot.ADGrind
