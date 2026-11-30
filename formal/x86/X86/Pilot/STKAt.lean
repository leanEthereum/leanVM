module

public import X86.Pilot.STPushSpec

/-!
# Callers of `Hints::push` with a one-element entry on their stack

`Hints::push_packed` and `Hints::push_count` (`crates/aggregation/src/hints.rs`): a frame of `fr` bytes below the
return address (`R fr m`), `malloc(16)`, the block filled with two words, the entry's header `{1, p, 1}` written in
the frame, `Hints::push` called with RSP at the frame's base and RCX at the header. `KAt`: the machines `Hints::push`
may be called in; `HFar`: the hints' header and blocks apart from the stack; `miss`: `Hints::push`'s frame misses the
caller's frame, so its words survive the call (`after`).
-/

namespace X86.Pilot.STKAt

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- **The machines `Hints::push` is called in** from a frame of `fr` bytes (header at `R fr m + eo`): RSP at the
frame's base, RCX at the header `{1, p, 1}`, the hints and the name the entry's, `p` a fresh 16-byte aligned block in
the registry holding `w0, w1`; every byte outside it, the registry and the stack as at the entry. -/
structure KAt (fr eo : Nat) (m m1 : MachineData) (p w0 w1 : BitVec 64) : Prop where
  rsp : rspOf m1 = R fr m
  rcx : reg m1 .rcx = R fr m + BitVec.ofNat 64 eo
  rdi : reg m1 .rdi = reg m .rdi
  rsi : reg m1 .rsi = reg m .rsi
  rdx : reg m1 .rdx = reg m .rdx
  df : m1.df = false
  ent : STPush.ewords m1 = [BitVec.ofNat 64 1, p, BitVec.ofNat 64 1]
  p0 : p ≠ 0
  al : p.toNat % 16 = 0
  fresh : Fresh m.dmem m1.dmem p 16
  adds : Adds m.dmem m1.dmem p 16
  w0 : word m1.dmem p = w0
  w1 : word m1.dmem (p + BitVec.ofNat 64 8) = w1
  fr : SameOutside m.dmem m1.dmem (fun q => InRange p 16 q ∨ InRange base size q ∨
    InRange (W (fr + 328) m) (stack + (fr + 328)) q)
  kept : Kept m.dmem m1.dmem

/-- **The hints at RDI far from the stack** (window `W K m`): the header data memory, not wrapping, apart from the
window and the registry; a vector of 48-byte entries whose block is apart from the window; each stream a vector whose
block is apart from the window. -/
structure HFar (K : Nat) (m : MachineData) : Prop where
  hM : Mapped m.dmem (reg m .rdi) 24
  hN : NoWrap (reg m .rdi) 24
  hW : Apart (reg m .rdi) 24 (W K m) (stack + K + 8)
  hG : Apart (reg m .rdi) 24 base size
  vec : VecAt m.dmem (reg m .rdi) 48
  bW : capAt m.dmem (reg m .rdi) ≠ 0 →
    Apart (ptrAt m.dmem (reg m .rdi)) (capAt m.dmem (reg m .rdi) * 48) (W K m) (stack + K + 8)
  sv : ∀ i < lenAt m.dmem (reg m .rdi), VecAt m.dmem (STPush.svA m.dmem (reg m .rdi) i) 24 ∧
    (capAt m.dmem (STPush.svA m.dmem (reg m .rdi) i) ≠ 0 →
      Apart (ptrAt m.dmem (STPush.svA m.dmem (reg m .rdi) i)) (capAt m.dmem (STPush.svA m.dmem (reg m .rdi) i) * 24)
        (W K m) (stack + K + 8))

/-- A smaller frame's stack. -/
theorem Stk.mono {fr fr' : Nat} {m : MachineData} (h : Stk fr m) (hle : fr' ≤ fr) : Stk fr' m := by
  obtain ⟨hW, -⟩ := h.nat
  have hs := h.sp
  have w0 := h.wNw
  have g := h.wG
  unfold NoWrap at w0
  unfold Apart at g
  have hW' : (W fr' m).toNat = (rspOf m).toNat - (stack + fr') := toNat_below (by omega)
  obtain ⟨hM, hN⟩ := part_ok h.wMap h.wNw (Kept.refl _) (b := W fr' m) (n := stack + fr' + 8) (by omega)
    (by omega)
  exact ⟨by omega, hM, hN, by unfold Apart; omega, h.df⟩

omit [AllocModel] in
theorem mapped_in {d : DataMem} {b a : BitVec 64} {n : Nat} (hM : Mapped d b n) (h : InRange b n a) :
    (d.get? a).isSome := by
  obtain ⟨i, hi, rfl⟩ := PushSiteKit.of_inRange h
  exact hM i hi

omit [AllocModel] in
theorem not_both {x y a : BitVec 64} {n k : Nat} (hx : NoWrap x n) (hy : NoWrap y k) (hA : Apart x n y k)
    (h1 : InRange x n a) (h2 : InRange y k a) : False := by
  rw [inRange_iff hx] at h1
  rw [inRange_iff hy] at h2
  unfold Apart at hA
  omega

/-- The frame's bytes lie in the window. -/
theorem inW {fr : Nat} {m : MachineData} (hs : Stk (fr + 328) m) {a : BitVec 64} (ha : InRange (R fr m) (fr + 8) a) :
    InRange (W (fr + 328) m) (stack + (fr + 328) + 8) a := by
  obtain ⟨hW, -⟩ := hs.nat
  have h0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  have hR : (R fr m).toNat = (rspOf m).toNat - fr := toNat_below (by omega)
  rw [inRange_iff (by omega)] at ha
  rw [inRange_iff w0]
  omega

omit [AllocModel] in
theorem inR {fr : Nat} {m : MachineData} {o : Nat} (h : o < fr + 8) :
    InRange (R fr m) (fr + 8) (R fr m + BitVec.ofNat 64 o) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- A word of a range that is data memory, apart from the registry and the window, is as at the entry. -/
theorem KAt.word {fr eo : Nat} {m m1 : MachineData} {p w0 w1 : BitVec 64} (hk : KAt fr eo m m1 p w0 w1)
    (hs : Stk (fr + 328) m) {r : BitVec 64} {n o : Nat} (hM : Mapped m.dmem r n) (hN : NoWrap r n)
    (hG : Apart r n base size) (hW : Apart r n (W (fr + 328) m) (stack + (fr + 328) + 8)) (ho : o + 8 ≤ n) :
    word m1.dmem (r + BitVec.ofNat 64 o) = word m.dmem (r + BitVec.ofNat 64 o) := by
  refine hk.fr.word fun i hi hx => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  rcases hx with hx | hx | hx
  · exact RustAlloc.not_fresh hk.fresh (hM _ (by omega)) hx
  · exact not_inRange_of_apart hG hN base_nw (by omega) hx
  · exact not_inRange_of_apart (hW.mono (Nat.le_refl _) (by omega)) hN (hs.wNw.mono (by omega)) (by omega) hx

/-- **`Hints::push`'s frame misses the caller's frame.** -/
theorem miss {fr eo : Nat} {m m1 : MachineData} {p w0 w1 : BitVec 64} (hk : KAt fr eo m m1 p w0 w1)
    (hs : Stk (fr + 328) m) (hh : HFar (fr + 328) m) {a : BitVec 64} (ha : InRange (R fr m) (fr + 8) a) :
    ¬STPush.PFr m1 a := by
  have ain := inW hs ha
  have wN := hs.wNw
  intro h
  rcases h with h | h | h | h | ⟨i, hi, h⟩ | h
  · obtain ⟨hW, -⟩ := hs.nat
    have h0 := hs.sp
    have w0 := hs.wNw
    unfold NoWrap at w0
    have hR : (R fr m).toNat = (rspOf m).toNat - fr := toNat_below (by omega)
    have hW1 : (STPush.W m1).toNat = (rspOf m).toNat - fr - (stack + 328) := by
      show (rspOf m1 - BitVec.ofNat 64 (stack + 328)).toNat = _
      rw [hk.rsp, toNat_below (by omega_only [hR, h0]), hR]
    have hRn : (R fr m).toNat + (fr + 8) ≤ 2 ^ 64 := by omega_only [hR, w0, hW, h0]
    rw [inRange_iff hRn] at ha
    have hWn : (STPush.W m1).toNat + (stack + 328) ≤ 2 ^ 64 := by omega_only [hW1, hR, h0, w0, hW]
    rw [inRange_iff hWn] at h
    omega_only [ha, h, hW1, hR, h0]
  · have := hk.kept _ (mapped_in hs.wMap ain)
    rw [h] at this
    exact absurd this (by decide)
  · rw [hk.rdi] at h
    exact not_both hh.hN wN hh.hW h ain
  · rw [hk.rdi] at h
    have e0 : word m1.dmem (reg m .rdi) = word m.dmem (reg m .rdi) := by
      have := hk.word hs hh.hM hh.hN hh.hG hh.hW (o := 0) (by decide)
      rwa [BitVec.add_zero] at this
    have e8 : ptrAt m1.dmem (reg m .rdi) = ptrAt m.dmem (reg m .rdi) :=
      hk.word hs hh.hM hh.hN hh.hG hh.hW (o := 8) (by decide)
    have ec : capAt m1.dmem (reg m .rdi) = capAt m.dmem (reg m .rdi) := by unfold capAt; rw [e0]
    unfold blkAt at h
    rw [ec, e8] at h
    by_cases hc : capAt m.dmem (reg m .rdi) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      unfold InRange at h
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
      exact not_both (hh.vec.own hc).2.2.2.1 wN (hh.bW hc) h ain
  · rw [hk.rdi] at hi h
    have e0 : word m1.dmem (reg m .rdi) = word m.dmem (reg m .rdi) := by
      have := hk.word hs hh.hM hh.hN hh.hG hh.hW (o := 0) (by decide)
      rwa [BitVec.add_zero] at this
    have e8 : ptrAt m1.dmem (reg m .rdi) = ptrAt m.dmem (reg m .rdi) :=
      hk.word hs hh.hM hh.hN hh.hG hh.hW (o := 8) (by decide)
    have e16 : lenAt m1.dmem (reg m .rdi) = lenAt m.dmem (reg m .rdi) := by
      unfold lenAt
      rw [hk.word hs hh.hM hh.hN hh.hG hh.hW (o := 16) (by decide)]
    rw [e16] at hi
    have hle := hh.vec.le
    have hc : capAt m.dmem (reg m .rdi) ≠ 0 := by omega
    obtain ⟨-, -, bM, bN, bG, -⟩ := hh.vec.own hc
    have bW := hh.bW hc
    have es : STPush.svA m1.dmem (reg m .rdi) i = STPush.svA m.dmem (reg m .rdi) i := by
      unfold STPush.svA
      rw [e8]
    rw [es] at h
    have f0 : word m1.dmem (STPush.svA m.dmem (reg m .rdi) i) = word m.dmem (STPush.svA m.dmem (reg m .rdi) i) :=
      hk.word hs bM bN bG bW (o := 48 * i + 24) (by omega)
    have f8 : ptrAt m1.dmem (STPush.svA m.dmem (reg m .rdi) i) = ptrAt m.dmem (STPush.svA m.dmem (reg m .rdi) i) := by
      unfold ptrAt STPush.svA
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk.word hs bM bN bG bW (o := 48 * i + 24 + 8) (by omega)
    have fc : capAt m1.dmem (STPush.svA m.dmem (reg m .rdi) i) = capAt m.dmem (STPush.svA m.dmem (reg m .rdi) i) := by
      unfold capAt; rw [f0]
    unfold blkAt at h
    rw [fc, f8] at h
    obtain ⟨sv, sW⟩ := hh.sv i hi
    by_cases hc' : capAt m.dmem (STPush.svA m.dmem (reg m .rdi) i) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc')] at h
      unfold InRange at h
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc')] at h
      exact not_both (sv.own hc').2.2.2.1 wN (sW hc') h ain
  · exact not_both base_nw wN hs.wG.symm h ain

/-- **After `Hints::push`**: the caller's frame data memory and as at the call. -/
theorem after {fr eo : Nat} {m m1 mP : MachineData} {p w0 w1 : BitVec 64} (hk : KAt fr eo m m1 p w0 w1)
    (hs : Stk (fr + 328) m) (hh : HFar (fr + 328) m) (hf : SameOutside m1.dmem mP.dmem (STPush.PFr m1)) :
    Mapped mP.dmem (R fr m) (fr + 8) ∧
      ∀ ws : List (Nat × BitVec 64), (∀ q ∈ ws, q.1 ≤ fr) → WordsAt m1.dmem (R fr m) ws →
        WordsAt mP.dmem (R fr m) ws := by
  refine ⟨fun i hi => ?_, fun ws hws hw => hw.keep hf fun q hq j hj => ?_⟩
  · rw [hf _ (miss hk hs hh (inR hi))]
    exact hk.kept _ (mapped_in hs.wMap (inW hs (inR hi)))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have := hws q hq
    exact miss hk hs hh (inR (by omega))

end

end X86.Pilot.STKAt
