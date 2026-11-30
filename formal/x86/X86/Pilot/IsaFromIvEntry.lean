module

public import X86.Pilot.IsaFromStoreLast

/-!
# `Program::from`: `fiat_shamir_iv`'s vector

From the call `malloc(9)` (`AtM`): the block holding `TAG`, the vector `Vec { cap: 9, ptr, len: 9 }` at 280, the IV's
place `out + 128` at 64, the IV loop's head at word 0 (`AtV`), `ByteVecKit.Mid` over `vm m d`, `d` the memory at the
call. `ivBytes`, `ivVec`, `ivWords`, `ivFr`: the vector, the caller's words and the frame after the walk.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Code.F.From

@[expose] public section

theorem G_c : G.c = 440 := rfl

section
variable [AllocModel] [XHost]

theorem wcN {m d : MachineData} (hpre : Pre m) : (Wc G (vm m d)).toNat = (rspOf m).toNat - (stack + 696) := by
  have h0 := hpre.sp
  exact toNat_below (by show stack + 440 + 256 ≤ (rspOf m).toNat; omega_only [h0])

/-- `ByteVecKit`'s window over `vm m d`, inside the stack. -/
theorem winV {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d) :
    Win G (vm m d) := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have h0 := g.h0
  have e0 := g.e0
  have kg := hpre.kG
  unfold Apart at kg
  have hW := wcN (d := d) hpre
  obtain ⟨wm, wn⟩ := part_ok hpre.kMap hpre.kNw hM.cf.kept (b := Wc G (vm m d)) (n := stack + 440 + 264)
    (by omega_only [hW, hK, h0]) (by omega_only [hW, hK, h0, e0])
  exact ⟨by decide, by decide, by show stack + 440 + 256 ≤ (rspOf m).toNat; omega_only [h0], hpre.al, wm, wn,
    by unfold Apart; omega_only [hW, hK, h0, kg, G_c], hM.cf.df.trans hpre.df⟩

omit [AllocModel] in
/-- The tag's bytes after the walk to the IV loop's head. -/
theorem ivBytes {E : Env} {d : MachineData} {p : BitVec 64} (hm : Match E w203.S1 d) (hwf : E.WF)
    (hr : E.regions[1]? = some (p, 9)) : bytesOf d.dmem p 9 = tagB := by
  ok_split w203_ok with q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 qw qr
  have h := hm.bytesOf hwf (r := 1) (o := 0) (n := 9) hr (by decide)
  rw [BitVec.add_zero] at h
  rw [h]
  have e8 : ∀ t < 8, memByteD E w203.S1.mem 1 p (0 + t) = byteOf (BitVec.ofNat 64 8515582825852921196) t :=
    fun t ht => by
      rw [← hm.byteOf_loadSym hwf (r := 1) (o := 0) (n := 8) hr (by decide) (by decide) ht, q12]
      rfl
  have e9 : memByteD E w203.S1.mem 1 p (8 + 0) = byteOf (BitVec.ofNat 64 49) 0 := by
    rw [← hm.byteOf_loadSym hwf (r := 1) (o := 8) (n := 1) hr (by decide) (by decide) (by decide), q13]
    rfl
  rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [e8 0 (by decide), e8 1 (by decide), e8 2 (by decide), e8 3 (by decide), e8 4 (by decide), e8 5 (by decide),
    e8 6 (by decide), e8 7 (by decide), show 0 + 8 = 8 + 0 from rfl, e9]
  decide

/-- **The vector** `Vec { cap: 9, ptr: p, len: 9 }` holding the tag, `p` a block that was not data memory at `d`. -/
theorem ivVec {m d d' : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d)
    (hk' : Kept d.dmem d'.dmem) {p : BitVec 64} (hp0 : p ≠ 0)
    (pfr : ∀ i < 9, d.dmem.get? (p + BitVec.ofNat 64 i) = none) (pnw : NoWrap p 9) (pmap : Mapped d'.dmem p 9)
    (pg : Apart p 9 base size) (plv : live d'.dmem p = some 9)
    (w280 : _root_.X86.word d'.dmem (B G m + BitVec.ofNat 64 280) = BitVec.ofNat 64 9)
    (w288 : _root_.X86.word d'.dmem (B G m + BitVec.ofNat 64 288) = p)
    (w296 : _root_.X86.word d'.dmem (B G m + BitVec.ofNat 64 296) = BitVec.ofNat 64 9)
    (hb : bytesOf d'.dmem p 9 = tagB) : VecOk G (vm m d) d'.dmem tagB := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have e0 := g.e0
  have kn := hpre.kNw
  unfold NoWrap at kn
  have hW := wcN (d := d) hpre
  have hV : V G (vm m d) = B G m + BitVec.ofNat 64 280 := rfl
  obtain ⟨fM, fN, fG⟩ := Pre.fr0 hpre (hM.cf.kept.trans hk')
  obtain ⟨fM0, -, -⟩ := Pre.fr0 hpre hM.cf.kept
  have fG' := fG
  unfold Apart at fG'
  have hcap : capW d'.dmem (V G (vm m d)) = 9 := by
    unfold capW
    rw [hV, w280]
    rfl
  have hptr : ptrW d'.dmem (V G (vm m d)) = p := by
    unfold ptrW
    rw [hV, ← add_ofNat_add]
    exact w288
  have hlen : lenW d'.dmem (V G (vm m d)) = 9 := by
    unfold lenW
    rw [hV, ← add_ofNat_add, w296]
    rfl
  have hWm : Mapped d.dmem (Wc G (vm m d)) (stack + 256) :=
    (mapped_sub hpre.kMap hpre.kNw (by omega_only [hW, hK, h0]) (by omega_only [hW, hK, h0, kn])).of_kept
      hM.cf.kept
  have hWn : NoWrap (Wc G (vm m d)) (stack + 256) := by unfold NoWrap; omega_only [hW, h0, e0]
  refine ⟨⟨by rw [hV]; exact fM.shift (by decide), by rw [hV]; exact fN.shift (by decide) (by decide), ?_, ?_,
    by rw [hcap, hlen]; exact Nat.le_refl 9, by rw [hcap]; decide, fun _ => ?_⟩, by rw [hlen]; rfl,
    by rw [hptr]; exact hb,
    fun i hi => ?_⟩
  · unfold Apart
    rw [hV, bo hpre (by decide)]
    omega_only [fG']
  · unfold Apart
    rw [hV, bo hpre (by decide), hW]
    omega_only [hB, h0]
  · rw [hptr, hcap, Nat.mul_one]
    refine ⟨hp0, plv, pmap, pnw, pg, fresh_apart pfr pnw hWm (by decide) (by omega_only []), ?_⟩
    rw [hV]
    exact fresh_apart pfr pnw (fM0.shift (o := 280) (by decide)) (by decide) (by decide)
  · rw [hptr]
    exact pfr i (by rw [hcap] at hi; exact hi)

omit [XHost] in
/-- **The IV phase's words**, from the first phase's above the callees' window and off the vector's header. -/
theorem ivWords {m d d' : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hM : M1 m P cur d)
    (hkw : ∀ o, 72 ≤ o → o + 8 ≤ 464 → (o + 8 ≤ 280 ∨ 304 ≤ o) →
      _root_.X86.word d'.dmem (B G m + BitVec.ofNat 64 o) = _root_.X86.word d.dmem (B G m + BitVec.ofNat 64 o))
    (w64 : _root_.X86.word d'.dmem (B G m + BitVec.ofNat 64 64) = outOf m + BitVec.ofNat 64 128) :
    WordsAt d'.dmem (B G m) (ws2 m P) := by
  intro w hw
  simp only [ws2, pushW, hdrW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ((hw | hw | hw | hw | hw | hw | hw) | hw | hw | hw) | hw | hw | hw <;> subst hw
  · have hw := hM.cf.words (408, reg m .rbx)
      (List.mem_append_left _ (List.mem_append_left _ (.head _)))
    exact (hkw 408 (by decide) (by decide) (by decide)).trans hw
  · have hw := hM.cf.words (416, reg m .r12)
      (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))))
    exact (hkw 416 (by decide) (by decide) (by decide)).trans hw
  · have hw := hM.cf.words (424, reg m .r13)
      (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.head _)))))
    exact (hkw 424 (by decide) (by decide) (by decide)).trans hw
  · have hw := hM.cf.words (432, reg m .r14)
      (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))))
    exact (hkw 432 (by decide) (by decide) (by decide)).trans hw
  · have hw := hM.cf.words (440, reg m .r15)
      (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    exact (hkw 440 (by decide) (by decide) (by decide)).trans hw
  · have hw := hM.cf.words (448, reg m .rbp)
      (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    exact (hkw 448 (by decide) (by decide) (by decide)).trans hw
  · have hw := hM.cf.words (456, word m.dmem (rspOf m))
      (List.mem_append_left _ (List.mem_append_left _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    exact (hkw 456 (by decide) (by decide) (by decide)).trans hw
  · exact w64
  · have hw := hM.cf.words (72, outOf m)
      (List.mem_append_left _ (List.mem_append_right _ (.head _)))
    exact (hkw 72 (by decide) (by decide) (by decide)).trans hw
  · have hw := hM.cf.words (120, compOf m)
      (List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _))))
    exact (hkw 120 (by decide) (by decide) (by decide)).trans hw
  · have hw := hM.cf.words (256, BitVec.ofNat 64 (16 * nOf m))
      (List.mem_append_right _ (.head _))
    exact (hkw 256 (by decide) (by decide) (by decide)).trans hw
  · have hw := hM.cf.words (264, P)
      (List.mem_append_right _ (.tail _ (.head _)))
    exact (hkw 264 (by decide) (by decide) (by decide)).trans hw
  · have hw := hM.cf.words (272, BitVec.ofNat 64 (16 * nOf m))
      (List.mem_append_right _ (.tail _ (.tail _ (.head _))))
    exact (hkw 272 (by decide) (by decide) (by decide)).trans hw

/-- **The IV phase's frame**: the block, the registry and the stack from `stack` below the call to 304 above the
frame's base are inside `Xf`. -/
theorem ivFr {m d d' : MachineData} (hpre : Pre m) {p : BitVec 64}
    (pfr : ∀ i < 9, d.dmem.get? (p + BitVec.ofNat 64 i) = none)
    (hf : SameOutside d.dmem d'.dmem (fun q => InRange p 9 q ∨ InRange base size q ∨
      ((B G m).toNat + 8 ≤ q.toNat + stack ∧ q.toNat < (B G m).toNat + 304))) :
    SameOutside d.dmem d'.dmem (Xf G (vm m d)) := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hB := g.hB
  have h0 := g.h0
  have e0 := g.e0
  have hW := wcN (d := d) hpre
  refine hf.mono fun q hq => ?_
  rcases hq with hq | hq | hq
  · exact .inr (.inr (none_of_in pfr hq))
  · exact .inr (.inl hq)
  · refine .inl ?_
    rw [inRange_iff (by omega_only [hW, h0, e0, G_c])]
    omega_only [hq, hW, hB, h0, G_c]

omit [AllocModel] [XHost] in
/-- `16 n << 3`. -/
theorem shl3 (n : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 (16 * n)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (128 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  show 16 * n % 2 ^ 64 * 2 ^ 3 % 2 ^ 64 = 128 * n % 2 ^ 64
  omega_only []

end

end

end X86.Pilot.IsaFrom
