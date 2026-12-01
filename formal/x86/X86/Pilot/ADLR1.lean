module

public import X86.Pilot.ADLR0

/-!
# `aggregate_deferred_claims`'s low rounds: `Body` through `round`, which also writes `sums`' header
-/

namespace X86.Pilot.ADLR

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **What every cut keeps, through a callee that may free bytes** that were `sums`' entry block or not data memory
at the entry, and may write `sums`' header (`body_rd` with the header). -/
theorem body_rd2 (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem Y)
    (hY : ∀ q, Y q → Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none ∨
      InRange (sBlk m).1 (sBlk m).2 q ∨ InRange (sv m) 24 q)
    {R : BitVec 64 → Prop} (hk : KeptOut st.data.dmem d'.dmem R)
    (hR : ∀ q, R q → InRange (sBlk m).1 (sBlk m).2 q ∨ m.dmem.get? q = none)
    (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m)
    (hlv : ∀ q, (m.dmem.get? q).isSome → ¬InRange (sBlk m).1 (sBlk m).2 q → live d'.dmem q = live st.data.dmem q) :
    Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, -, hs, -, h8⟩ := geo hpre
  have hwm := win_map hpre hB.ko
  have hwn := hpre.stk.wNw
  unfold NoWrap at hwn
  have hsn := wr_nw hpre (sBlk m) (by simp [wrL])
  unfold NoWrap at hsn
  have hsv : ∀ q, (SA m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → ¬Y q := fun q a b hy => by
    rcases hY q hy with h | h | h | h | h | h
    · have := h.2; omega
    · exact win_not_base hpre (by omega) b h
    · have := mapped_at hwm hpre.stk.wNw (q := q) (by omega) (by omega); rw [h] at this; exact absurd this (by decide)
    · have := mapped_at hpre.stk.wMap hpre.stk.wNw (q := q) (by omega) (by omega); rw [h] at this
      exact absurd this (by decide)
    · have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
      have a1 := (wsep hpre h0).1
      unfold Apart at a1
      rw [inRange_iff hsn] at h
      omega
    · have a1 : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3)
        (by decide) (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega)
        (by simp [wrL])
      have hvn := hpre.sNw
      unfold Apart at a1
      unfold NoWrap at hvn
      rw [inRange_iff hvn] at h
      omega
  have ham := kept_map hpre hB.ko hpre.aMap hpre.aNw fun h0 => (wsep hpre h0).2.1
  have han := hpre.aNw
  unfold NoWrap at han
  have hag : ∀ i < 16, ¬Y (rspOf m + 8#64 + BitVec.ofNat 64 i) := fun i hi hy => by
    have e : (rspOf m + 8#64 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + 8 + i := by
      rw [toNat_add_ofNat (rspOf m + 8#64) i (by omega), h8]
    rcases hY _ hy with h | h | h | h | h | h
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
    · have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
      have a1 := (wsep hpre h0).2.1
      unfold Apart at a1
      rw [inRange_iff hsn, e] at h
      omega
    · have a1 : Apart (rspOf m + 8#64) 16 (sv m) 24 := Sep.ap hpre.wSep (i := 2) (j := 3)
        (by decide) (by simp [wrL]) (by simp [wrL]) (by simp [wrL])
      have hvn := hpre.sNw
      unfold Apart at a1
      unfold NoWrap at hvn
      rw [inRange_iff hvn, e] at h
      omega
  refine ⟨hsp, hB.saves.keep hf fun p hp i hi hx => ?_, ⟨?_, ?_⟩, hdf.trans hB.df, ?_,
    fun q hn hq => hk q (fun hr => by
      rcases hR q hr with h | h
      · exact hn h
      · rw [h] at hq; cases hq) (hB.ko q hn hq), ?_⟩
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
    rcases hY q hy with h | h | h | h | h | h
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
    · exact .inl ⟨sBlk m, by simp [wrL], h⟩
    · exact .inl ⟨(sv m, 24), by simp [wrL], h⟩
  · intro q hq hn
    rw [hlv q hq hn]
    exact hB.lv q hq hn


end

end

end X86.Pilot.ADLR
