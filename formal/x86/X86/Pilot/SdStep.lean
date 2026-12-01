module

public import X86.Pilot.SdTo77

/-!
# `statement_digest`: the loop

`turn`: the head after `p` turns to the head after `p + 1` (`to77`, `call77`, `back84`), the pair read the header's
words (the frame's, `wsL`) or the cells' (the block `Fx` gives, kept since the head). `loop`: the head after the last
turn, `8 + (nC m + 1)` (the header's eight pairs, the cells').
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4
open X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit

@[expose] public section

theorem hdrW_length (d : DataMem) (g ls : BitVec 64) (dw : Nat → BitVec 64) : (hdrW d g ls dw).length = 16 := by
  simp [hdrW, dgW]

theorem allW_hdr (m : MachineData) (dw : Nat → BitVec 64) {t : Nat} (ht : t < 16) :
    (allW m dw).getD t 0 = (hdrW m.dmem (gOf m) (lsOf m) dw).getD t 0 := by
  unfold allW
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hdrW_length]; exact ht),
    ← List.getD_eq_getElem?_getD]

section
variable [AllocModel] [XHostV]

omit [XHostV] in
theorem allW_cell {m : MachineData} {dw : Nat → BitVec 64} {d0 : DataMem} {c cw : BitVec 64}
    (fx : Fx m dw d0 c cw) {j i : Nat} (hj : j < nC m + 1) (hi : i < 2) :
    (allW m dw).getD (16 + 2 * j + i) 0 = word d0 (c + BitVec.ofNat 64 (8 * (2 * j + i))) := by
  unfold allW
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hdrW_length]; omega), hdrW_length,
    ← List.getD_eq_getElem?_getD, ← fx.cells, flat2, show 16 + 2 * j + i - 16 = 2 * j + i by omega,
    getD_mapRange (by omega)]

/-- **A turn.** -/
theorem turn {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_0f894c1a.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) {dw : Nat → BitVec 64} {d0 : DataMem} {c cw : BitVec 64} {p : Nat} (fx : Fx m dw d0 c cw)
    (st : MachineState) (hH : Hd k m dw d0 c cw p st) (hlt : p < 8 + (nC m + 1)) :
    Eventually stepX (Hd k m dw d0 c cw (p + 1)) st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hk : Kept d0 st.data.dmem := hH.mid.cf.kept
  have src : Mapped st.data.dmem (srcP m c p) 16 ∧ NoWrap (srcP m c p) 16 ∧ Apart (srcP m c p) 16 (Z m) 104 ∧
      word st.data.dmem (srcP m c p) = (allW m dw).getD (2 * p) 0 ∧
      word st.data.dmem (srcP m c p + BitVec.ofNat 64 8) = (allW m dw).getD (2 * p + 1) 0 := by
    by_cases h8 : p < 8
    · simp only [srcP, h8, ↓reduceIte]
      have z := zN g (a := 104 + 16 * p) (by omega)
      obtain ⟨sM, sN⟩ := kPart g hpre.kMap (fx.k0.trans hk) (b := Z m + BitVec.ofNat 64 (104 + 16 * p)) (n := 16)
        (by omega_only [z, hZ, hK, h0]) (by omega_only [z, hZ, hK, h0, k0, h8])
      have hw : ∀ t < 16, word st.data.dmem (Z m + BitVec.ofNat 64 (104 + 8 * t)) =
          (allW m dw).getD t 0 := fun t ht => by
        rw [allW_hdr m dw ht]
        exact hH.mid.cf.words (104 + 8 * t, (hdrW m.dmem (gOf m) (lsOf m) dw).getD t 0)
          (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))
      refine ⟨sM, sN, by unfold Apart; rw [z]; omega, ?_, ?_⟩
      · rw [show 104 + 16 * p = 104 + 8 * (2 * p) by omega]
        exact hw _ (by omega)
      · rw [← add_ofNat_add, show 104 + 16 * p + 8 = 104 + 8 * (2 * p + 1) by omega]
        exact hw _ (by omega)
    · simp only [srcP, h8, ↓reduceIte]
      have cL := fx.cL
      have cN := fx.cN
      unfold NoWrap at cN
      obtain ⟨zM, -⟩ := kPart g hpre.kMap (Kept.refl _) (b := Z m) (n := 104) (by omega_only [hZ, hK, h0])
        (by omega_only [hZ, hK, h0, k0])
      have cpos : 0 < cw.toNat * 16 := by omega
      have aZ := fresh_apart fx.cnone fx.cN zM cpos (by decide)
      have aK := fresh_apart fx.cnone fx.cN hpre.kMap cpos (by omega)
      have cG := fx.cG
      have b0 := base_nw (self := ‹AllocModel›)
      unfold Apart at aZ aK cG
      unfold NoWrap at b0
      have hw := wcN g d0
      -- the block's bytes, as at the head
      have hcw : ∀ o, o + 8 ≤ cw.toNat * 16 → word st.data.dmem (c + BitVec.ofNat 64 o) =
          word d0 (c + BitVec.ofNat 64 o) := fun o ho => hH.mid.fr.word fun j hj hx => by
        rw [← add_ofNat_add] at hx
        have e : (c + BitVec.ofNat 64 (o + j)).toNat = c.toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
        rcases hx with hx | hx | hx
        · have : InRange (Wc Gv (mH m d0)) (stack + 264 + 256) (c + BitVec.ofNat 64 (o + j)) := hx
          rw [inRange_iff (by rw [hw]; omega_only [hZ, h0, e0]), hw, e] at this
          omega_only [this, aK, hZ, hK, h0, ho, hj]
        · rw [inRange_iff b0, e] at hx
          omega
        · have := fx.cM (o + j) (by omega)
          rw [show (mH m d0).dmem = d0 from rfl] at hx
          rw [hx] at this
          exact absurd this (by decide)
      refine ⟨(fx.cM.shift (o := 16 * (p - 8)) (n' := 16) (by omega)).of_kept hk,
        fx.cN.shift (by omega) (by decide), ?_, ?_, ?_⟩
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hcw _ (by omega), show 2 * p = 16 + 2 * (p - 8) + 0 by omega, allW_cell fx (by omega) (by decide),
          show 8 * (2 * (p - 8) + 0) = 16 * (p - 8) by omega]
      · rw [← add_ofNat_add, hcw _ (by omega), show 2 * p + 1 = 16 + 2 * (p - 8) + 1 by omega,
          allW_cell fx (by omega) (by decide), show 8 * (2 * (p - 8) + 1) = 16 * (p - 8) + 8 by omega]
  obtain ⟨sM, sN, sA, s0, s1⟩ := src
  refine Eventually.bind (to77 hp hpre fx st hH hlt) fun st1 ⟨hT, heq⟩ => ?_
  have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) := fun q _ => heq q
  refine Eventually.bind (call77 hp hse hpre fx st1 hT (fun i hi => by rw [heq]; exact sM i hi) sN sA
    (by rw [hf.word fun _ _ h => h]; exact s0) (by rw [hf.word fun _ _ h => h]; exact s1)) fun st2 hA => ?_
  exact back84 hp hpre fx st2 hA

/-- **The loop**: the head after the last turn. -/
theorem loop {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_0f894c1a.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) {dw : Nat → BitVec 64} {d0 : DataMem} {c cw : BitVec 64} (fx : Fx m dw d0 c cw) :
    ∀ n p st, Hd k m dw d0 c cw p st → p + n = 8 + (nC m + 1) →
      Eventually stepX (Hd k m dw d0 c cw (8 + (nC m + 1))) st
  | 0, p, st, hH, hn => by rw [← hn]; exact .done _ hH
  | n + 1, p, st, hH, hn => Eventually.bind (turn hp hse hpre fx st hH (by omega)) fun st' h' =>
    loop hp hse hpre fx n (p + 1) st' h' (by omega)

end

end

end X86.Pilot.Sd
