module

public import X86.Pilot.DigHDigit
public import X86.Pilot.GrowNNOne
public import X86.Code.F.Grow_one_24935e26

/-!
# `hints::digit_hints`: the capacity's test

From `P32`: the store's point (`St`) when the vector has room, else `grow_one` on the frame's header (`growPre`,
`growMem`) and the pointer reloaded (`wR`).
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.DigHWalks X86.Code.F.Hints_digit_hints_05ea7afd

@[expose] public section

def growL : Label := X86.Code.F.Grow_one_24935e26.sym

theorem ncap16 (c : Nat) : ncap 16 c * 16 ≤ 32 * c + 64 := by
  have h4 : GrowAmortized.minNZ 16 = 4 := by decide
  have : ncap 16 c ≤ 2 * c + 4 := by
    unfold ncap
    rw [h4]
    exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  omega

variable [AllocModel] [XHostV]

/-- **At the store**: the element in RBP, the vector with room. -/
structure St (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 38)
  pt : DPt m g st
  rbp : reg st.data .rbp = gpE m.dmem (BitVec.ofNat 64 (idx m g))
  r14 : reg st.data .r14 = BitVec.ofNat 64 (gl m g)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (gl m g) + gs m g
  room : g < capAt st.data.dmem (hv m)

theorem hv_nat {m : MachineData} (hpre : Pre m) : (hv m).toNat = (rspOf m).toNat - 88 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold hv
  rw [toNat_add_ofNat _ _ (by omega), hB]
  omega

theorem gw' {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) :
    (GrowOne.W d1).toNat = (rspOf m).toNat - (stack + 312) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold GrowOne.W
  rw [hsp, toNat_below (by omega), hB]
  omega

/-- A byte of data memory at the entry outside the header, the registry and `grow_one`'s window misses the growth's
frame. -/
theorem out_grow {m : MachineData} {g : Nat} {d1 d2 : DataMem} (h : DigM m g d1) {p2 Wg : BitVec 64} {n2 nW : Nat}
    (hMv : GrowKit.Moved d1 d2 (ptrAt d1 (hv m)) (capAt d1 (hv m) * 16) p2 n2 8) {q : BitVec 64}
    (hs : (m.dmem.get? q).isSome) (h1 : ¬InRange (hv m) 16 q) (h4 : ¬InRange base size q)
    (h5 : ¬InRange Wg nW q) :
    ¬(InRange (hv m) 16 q ∨ InRange (ptrAt d1 (hv m)) (capAt d1 (hv m) * 16) q ∨ InRange p2 n2 q ∨
      InRange base size q ∨ InRange Wg nW q) := by
  have h2 := cur_not h hs
  rintro (h' | h' | h' | h' | h')
  · exact h1 h'
  · exact h2 h'
  · exact hMv.not_new (h.kept q hs) h2 h'
  · exact h4 h'
  · exact h5 h'

/-- **`grow_one` on the frame's header**: its precondition, and back from it the memory with the vector grown, the
caller's words kept. -/
theorem growStep {m d1 : MachineData} (hpre : Pre m) {g : Nat} (hM : DigM m g d1.dmem)
    (hw : WordsAt d1.dmem (B m) (ws m)) (hdi : reg d1 .rdi = hv m) (hsp : rspOf d1 = B m) (hdf : d1.df = false)
    (hg : g < nG m) (hfull : capAt d1.dmem (hv m) = g) :
    GrowOne.PreNN 8 16 d1 ∧ ∀ d2, GrowOne.Post 8 16 d1 d2 → DigM m g d2.dmem ∧ WordsAt d2.dmem (B m) (ws m) ∧
      g < capAt d2.dmem (hv m) ∧ SavedOut d1 d2 (InRange (ptrAt d1.dmem (hv m)) (capAt d1.dmem (hv m) * 16)) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hgw := gw' hpre hsp
  have hvn := hv_nat hpre
  have hk := hM.kept
  have hlen := hM.len
  obtain ⟨hvM, hvN⟩ := part_ok (wMap hpre) (wNw hpre) hk (b := hv m) (n := 24) (by omega) (by omega)
  obtain ⟨gM, gN⟩ := part_ok (wMap hpre) (wNw hpre) hk (b := GrowOne.W d1) (n := stack + 224) (by omega) (by omega)
  have wG' := wG hpre
  unfold Apart at wG'
  have hvG : Apart (hv m) 24 base size := by unfold Apart; omega
  have hvW : Apart (hv m) 24 (GrowOne.W d1) (stack + 224) := by unfold Apart; omega
  have hgG : Apart (GrowOne.W d1) (stack + 224) base size := by unfold Apart; omega
  have hfit : ncap 16 (capAt d1.dmem (hv m)) * 16 ≤ 2 ^ 63 - 8 := by
    have := ncap16 (capAt d1.dmem (hv m)); have := hpre.fit; omega
  have hwf : ∀ q, InRange (W m) (stack + 320) q → (m.dmem.get? q).isSome := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := in_split hq
    exact wMap hpre i hi
  have hbW : capAt d1.dmem (hv m) ≠ 0 →
      Apart (ptrAt d1.dmem (hv m)) (capAt d1.dmem (hv m) * 16) (GrowOne.W d1) (stack + 224) := fun hc => by
    obtain ⟨-, -, -, o4, -, -⟩ := hM.vr.vec.own hc
    exact apart_of_out o4 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) (by omega) fun i hi hin =>
      cur_not hM (hwf _ (by rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega)) hin
  refine ⟨growPre hdi hM.vr.vec hfit (by rw [hsp, hB]; omega) (by have := hpre.al; rw [hsp, hB]; omega) gM gN hgG hvM
    hvN hvG hvW hbW hdf, fun d2 hq => ?_⟩
  obtain ⟨hV2, hcap2, hlen2, hel2, hMv, hF, hS⟩ := growPost (w := 2) hdi hM.vr.vec (by rw [hlen, hfull]) hfit
    (by decide) rfl (by decide) hvM hvN hvG hvW gN hq
  have hlt : capAt d1.dmem (hv m) < capAt d2.dmem (hv m) := by rw [hcap2]; unfold ncap; omega
  rw [blkAt_eq, ← hcap2] at hMv hF
  rw [blkAt_eq] at hS
  have hout := fun {q : BitVec 64} => out_grow hM hMv (q := q) (Wg := GrowOne.W d1) (nW := stack + 216)
  have hfr := frame_grow (Y := fun q => InRange base size q ∨ InRange (W m) (stack + 312) q)
    (Z := fun q => InRange (hv m) 16 q ∨ InRange base size q ∨ InRange (GrowOne.W d1) (stack + 216) q) hM.vr
    (hM.fr.mono fun q h => by
      rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)) hMv (hF.mono fun q h => by
      rcases h with h | h | h | h | h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr h))) fun q h => by
      rcases h with h | h | h
      · refine .inr ?_
        rw [inRange_iff (by omega_only [hvn, hW, h0, w0])] at h
        rw [inRange_iff (by omega_only [w0])]
        omega_only [h, hvn, hW, h0]
      · exact .inl h
      · refine .inr ?_
        rw [inRange_iff (by omega_only [hgw, hW, h0, w0])] at h
        rw [inRange_iff (by omega_only [w0])]
        omega_only [h, hgw, hW, h0]
  refine ⟨⟨hM.vr.grow (by decide) hV2 hlt hMv hS.2.1, by rw [hlen2, hel2]; exact hM.els, hfr.mono fun q h => ?_⟩,
    hw.keep hF fun p hp i hi => ?_, by rw [← hfull]; exact hlt, hS⟩
  · rcases h with (h | h) | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd h not_in0
    · exact .inr (.inr h)
  · have hle : 32 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 96 + (p.1 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB]
    refine hout (hwf _ (by rw [inRange_iff (by omega), e]; omega)) (by rw [inRange_iff (by omega), e]; omega)
      (by rw [inRange_iff base_nw, e]; omega) (by rw [inRange_iff (by omega), e]; omega)

end

end X86.Pilot.DigH
