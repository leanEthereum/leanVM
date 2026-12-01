module

public import X86.Pilot.ADHigh2

/-!
# `aggregate_deferred_claims`'s rounds: `Body` and `Heap` through `round`

`round` frees the old blocks of its four vectors and may give each a block whose bytes were in an old block or not
data memory (`NewB`). `body_rd`: what every cut keeps, through a callee whose freed bytes were `sums`' entry block or
not data memory at the entry. `heap_rd`: the high rounds' vectors after `round`.
-/

namespace X86.Pilot.ADHigh

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow

@[expose] public section

theorem off_eq (q a : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel]

theorem perm7 {α : Type} (a x1 x2 b x3 c x4 : α) (F : List α) :
    List.Perm (a :: x1 :: x2 :: b :: x3 :: c :: x4 :: F) (x1 :: x2 :: x3 :: x4 :: a :: b :: c :: F) :=
  (List.perm_middle (l₁ := [a]) (a := x1) (l₂ := x2 :: b :: x3 :: c :: x4 :: F)).trans
    (.cons x1 ((List.perm_middle (l₁ := [a]) (a := x2) (l₂ := b :: x3 :: c :: x4 :: F)).trans
      (.cons x2 ((List.perm_middle (l₁ := [a, b]) (a := x3) (l₂ := c :: x4 :: F)).trans
        (.cons x3 (List.perm_middle (l₁ := [a, b, c]) (a := x4) (l₂ := F)))))))

/-- **A range whose bytes are in ranges apart from `o` or not data memory is apart from `o`**, a data memory range. -/
theorem apart_newb {d : DataMem} {Bs : List (BitVec 64 × Nat)} {n o : BitVec 64 × Nat}
    (hn : ∀ i < n.2, InAny Bs (n.1 + BitVec.ofNat 64 i) ∨ d.get? (n.1 + BitVec.ofNat 64 i) = none)
    (hnw : NoWrap n.1 n.2) (hon : NoWrap o.1 o.2) (hom : Mapped d o.1 o.2)
    (hB : ∀ b ∈ Bs, b.2 ≠ 0 → o.2 ≠ 0 → Apart b.1 b.2 o.1 o.2) (hBn : ∀ b ∈ Bs, NoWrap b.1 b.2) :
    n.2 ≠ 0 → o.2 ≠ 0 → Apart n.1 n.2 o.1 o.2 := fun hn0 ho0 =>
  apart_of_out hnw (by omega) (by omega) fun i hi hin => by
    have e := off_eq (o.1 + BitVec.ofNat 64 i) n.1
    rcases hn _ hin with ⟨b, hb, hq⟩ | h
    · rw [e] at hq
      have hb0 : b.2 ≠ 0 := fun h0 => by unfold InRange at hq; omega
      exact not_inRange_of_apart (hB b hb hb0 ho0).symm hon (hBn b hb) hi hq
    · rw [e] at h
      have := hom i hi
      rw [h] at this
      exact absurd this (by decide)

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **What every cut keeps, through a callee that may free bytes** that were `sums`' entry block or not data memory
at the entry. -/
theorem body_rd (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem Y)
    (hY : ∀ q, Y q → Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none ∨
      InRange (sBlk m).1 (sBlk m).2 q)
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
    rcases hY q hy with h | h | h | h | h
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
  have ham := kept_map hpre hB.ko hpre.aMap hpre.aNw fun h0 => (wsep hpre h0).2.1
  have han := hpre.aNw
  unfold NoWrap at han
  have hag : ∀ i < 16, ¬Y (rspOf m + 8#64 + BitVec.ofNat 64 i) := fun i hi hy => by
    have e : (rspOf m + 8#64 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + 8 + i := by
      rw [toNat_add_ofNat (rspOf m + 8#64) i (by omega), h8]
    rcases hY _ hy with h | h | h | h | h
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
    rcases hY q hy with h | h | h | h | h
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
  · intro q hq hn
    rw [hlv q hq hn]
    exact hB.lv q hq hn


end

end

end X86.Pilot.ADHigh
