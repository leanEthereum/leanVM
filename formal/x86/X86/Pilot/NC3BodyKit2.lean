module

public import X86.Pilot.NC3BodyKit

/-!
# `product::polynomial`'s pool task (`New_call_3`): what the rows' steps keep

`kt_of`, `kr_of`: `Kt` and `Kr` from `Bk` and their frame words kept; `add1`: a counter's increment.
-/

namespace X86.Pilot.NC3BodyKit2

open X86.Sym X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts

@[expose] public section

theorem add1 (r : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (r + 1) := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofNat_add]

/-- **The bits**, through writes missing their block. -/
theorem bitsT_keep {m : MachineData} {j : Nat} {d d' : DataMem} {bp : BitVec 64} {t q : Nat}
    (h : BitsT m j d bp t q) (htq : t < 200 ∨ (t = 200 ∧ q = 0)) (hnw : NoWrap bp 307200) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ p, X p → ¬InRange bp 307200 p) : BitsT m j d' bp t q := by
  intro t' w h1 h2 h3
  have ht' : t' < 200 := by omega
  have hc := chunkOf_lt t' ht'
  rw [hf.word fun b hb hx => hX _ hx (X86.Pilot.NC3Entry.in_word hnw (by omega) hb)]
  exact h t' w h1 h2 h3

variable [AllocModel]

/-- `Kt` in a later state with `Bk` and `Kt`'s words. -/
theorem kt_of {c : Cf} {m : MachineData} {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {st st' : MachineState}
    (hK : Kt c m i j d0 sp bp st) (hbk : Bk c m i j d0 sp bp st')
    (hw : ∀ o, (o = 152 ∨ o = 160 ∨ o = 168 ∨ o = 176 ∨ o = 184 ∨ o = 216) →
      fw m st'.data.dmem o = fw m st.data.dmem o) : Kt c m i j d0 sp bp st' :=
  ⟨hbk, (hw 152 (by simp)).trans hK.w152, (hw 160 (by simp)).trans hK.w160, (hw 168 (by simp)).trans hK.w168,
    (hw 176 (by simp)).trans hK.w176, (hw 184 (by simp)).trans hK.w184, (hw 216 (by simp)).trans hK.w216⟩

/-- `Kr` in a later state with `Bk`, `Kr`'s words and the sums. -/
theorem kr_of {c : Cf} {m : MachineData} {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {st st' : MachineState}
    (hK : Kr c m i j d0 sp bp st) (hbk : Bk c m i j d0 sp bp st')
    (hw : ∀ o, (o = 152 ∨ o = 160 ∨ o = 168 ∨ o = 176 ∨ o = 184 ∨ o = 216 ∨ o = 224) →
      fw m st'.data.dmem o = fw m st.data.dmem o)
    (hacc : Acc c m i (j - loN m i) st'.data.dmem sp) : Kr c m i j d0 sp bp st' :=
  ⟨kt_of hK.kt hbk fun o ho => hw o (by omega), hacc, (hw 224 (by simp)).trans hK.w224⟩

end

end X86.Pilot.NC3BodyKit2
