module

public import X86.Pilot.WitPHFree2

/-!
# `Witness::prove`'s head: a call that writes its slot, its stack and fresh bytes, word by word

For walks that write scattered frame words (so `CS`'s range covers words they keep): a frame word above the return
address and outside the slot through the call alone (`hcWord1`), and a frame vector whose header words are given
(`hcOwn2`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' vecE)
open X86.Pilot.WitPChal (G geo stackPart stack_in bd_stk mapped_get none_of_kept)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **A frame word** above the return address and outside the slot, through the call alone. -/
theorem hcWord1 {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) {x : Nat} (h1 : 24 ≤ x)
    (h2 : x + 8 ≤ 87936) (h3 : x + 8 ≤ o ∨ o + n ≤ x) :
    word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st1.data.dmem (G m + BitVec.ofNat 64 x) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have ho := hx.on
  have hw := hx.w24
  have eW := cx_w hK hpre hw
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  obtain ⟨gM, -, gA⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  refine hf.word fun j hj hc => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hc
  have ex : (G m + BitVec.ofNat 64 (x + j)).toNat = (G m).toNat + (x + j) := toNat_add_ofNat _ _ (by omega)
  rcases hc with h' | h' | h' | h'
  · rw [inRange_iff (by rw [eo]; omega), eo, ex] at h'
    omega
  · have := (gM.of_kept h.k1) (x + j) (by omega)
    rw [h'] at this
    exact absurd this (by decide)
  · rw [inRange_iff base_nw, ex] at h'
    unfold Apart at gA
    omega
  · rw [inRange_iff (by omega), eW, ex] at h'
    omega

/-- **A frame vector whose block the call allocated**, its header words given, through the walk and the call. -/
theorem hcOwn2 {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} {L : Nat} (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    {v : Nat} {xs : List V} (hO : OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs)
    (hw : ∀ x, x = 0 ∨ x = 8 ∨ x = 16 →
      word st2.data.dmem (G m + BitVec.ofNat 64 (v + x)) = word st.data.dmem (G m + BitVec.ofNat 64 (v + x))) :
    OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs := by
  obtain ⟨hV, hE, hF⟩ := hO
  have hk02 : Kept st.data.dmem st2.data.dmem := h.k1.trans hk
  have hc : word st2.data.dmem (G m + BitVec.ofNat 64 v) = word st.data.dmem (G m + BitVec.ofNat 64 v) := by
    have := hw 0 (by simp)
    rwa [Nat.add_zero] at this
  have hcap : capAt st2.data.dmem (G m + BitVec.ofNat 64 v) = capAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold capAt; rw [hc]
  have hp : ptrAt st2.data.dmem (G m + BitVec.ofNat 64 v) = ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold ptrAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hw 8 (by simp)
  have hl : lenAt st2.data.dmem (G m + BitVec.ofNat 64 v) = lenAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold lenAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hw 16 (by simp)]
  have hb : ∀ i < capAt st.data.dmem (G m + BitVec.ofNat 64 v) * 16,
      st2.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) =
        st.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) := fun i hi => by
    have hc0 : capAt st.data.dmem (G m + BitVec.ofNat 64 v) ≠ 0 := fun h0 => by rw [h0] at hi; omega
    obtain ⟨-, -, oM, -, oG, -⟩ := hV.own hc0
    exact hcFresh hK hpre h hx hf (h.k1 _ (oM i hi)) (hF hc0 i hi)
      (not_inRange_of_apart oG (hV.own hc0).2.2.2.1 base_nw hi)
  refine ⟨StackOpenHead.vecAt_keep hV hc hp hl (fun hc0 => ?_) hk02, ?_, fun hc0 i hi => ?_⟩
  · obtain ⟨-, -, oM, -, -, -⟩ := hV.own hc0
    have hs := oM 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))
    rw [BitVec.add_zero] at hs
    rw [hlv _ (h.k1 _ hs), hcWalkLive hK hpre h]
  · rw [← hE]
    unfold vecE
    rw [hp, hl]
    refine StackOpenHead.esAt_congr fun x hx' => word_congr fun j hj => ?_
    have hle := hV.le
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb (x + j) (by omega)
  · rw [hcap] at hc0 hi
    rw [hp]
    exact hF hc0 i hi

end

end

end X86.Pilot.WitPHead
