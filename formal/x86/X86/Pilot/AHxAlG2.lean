module

public import X86.Pilot.AHxAlG

/-!
# `cpu::execute::alloc`: `GS` through a `GPow` call

`gstep`: from `GS` at `e0`, a `GPow` call from `alloc`'s frame (`CallAt`) whose window lies below the frame's return
slot, returning a `GPowOk` with `GlN` and its three blocks made of freed and fresh bytes (`NewInN`): `GS` at its
return, the `Mem`'s blocks, the slot's bytes and the frame above the return slot as they were.
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

variable [AllocModel]

theorem gstep {m : MachineData} (hp : Pre m) {e0 : DataMem} (hs : GS m e0) {d : MachineData} (hd : CallAt m e0 d)
    {Wc : BitVec 64} {nWc : Nat} (hW1 : (W N m).toNat ≤ Wc.toNat) (hW2 : Wc.toNat + nWc ≤ (R 112 m).toNat + 8)
    {e : DataMem} (hgl : GPowN.GlN d.dmem (gOf m) Wc nWc e) (gp : GPowX.GPowOk e (gOf m))
    (n1 : GPowN.NewInN d.dmem (gOf m) (ptrW e (gOf m)) (capW e (gOf m) * 8))
    (n2 : GPowN.NewInN d.dmem (gOf m) (GPowX.mP e (gOf m + BitVec.ofNat 64 56))
      (24 * GPowX.mN e (gOf m + BitVec.ofNat 64 56)))
    (n3 : GPowN.NewInN d.dmem (gOf m) (GPowX.mP e (gOf m + BitVec.ofNat 64 24))
      (24 * GPowX.mN e (gOf m + BitVec.ofNat 64 24))) :
    GS m e ∧ (∀ i < 4, e.get? (pOf m + BitVec.ofNat 64 i) = e0.get? (pOf m + BitVec.ofNat 64 i)) ∧
      ∀ t, 8 ≤ t → t < 120 →
        e.get? (R 112 m + BitVec.ofNat 64 t) = d.dmem.get? (R 112 m + BitVec.ofNat 64 t) := by
  have hA := hs.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hp.mem
  have hNc : N = 4296 := rfl
  have hwn := hA.stk.wNw
  -- the `GPow` at the call
  obtain ⟨gpd, e8, ec, -, -, hiIs, hiP, hcIs, hcP⟩ := frameX hs.gp (fun q h => winX hA hs.gp hs.aw h) hd.so hd.kp
  have frD : ∀ q, GPowN.FrN d.dmem (gOf m) q → GPowN.FrN e0 (gOf m) q := fun q h =>
    GPowN.frN_congr e8 ec hiP hiIs.1 hcP hcIs.1 h
  have wMd : ∀ q, WinN N m q → (d.dmem.get? q).isSome := fun q hq => by
    obtain ⟨i1, i2⟩ := inRange_eq hq
    rw [← i2]
    exact (hA.stk.wMap.of_kept hd.kp) _ i1
  -- the bytes the call may free or did not find
  have oldOut : ∀ q, GPowN.FrN d.dmem (gOf m) q ∨ d.dmem.get? q = none →
      ¬WinN N m q ∧ ¬InRange (MOf m) 144 q ∧ ¬InMem e0 (MOf m) q ∧ ¬InRange (pOf m) 4 q := fun q h => by
    rcases h with h | h
    · have h' := frD q h
      refine ⟨frN_out hs.gp hs.aw hwn h', (hs.sep q (.inr h')).1, (hs.sep q (.inr h')).2, fun hq => ?_⟩
      obtain ⟨i1, i2⟩ := inRange_eq hq
      rw [← i2] at h'
      exact (hs.pX _ i1).2 h'
    · have h0 : e0.get? q = none := by
        rcases h' : e0.get? q with _ | x
        · rfl
        · have := hd.kp q (by rw [h']; rfl)
          rw [h] at this
          exact absurd this (by decide)
      refine ⟨fun hq => by have := wMd q hq; rw [h] at this; exact absurd this (by decide), fun hq => ?_,
        AHxBd.notMem_reg hA.inv (.inr h0), fun hq => ?_⟩
      · obtain ⟨i1, i2⟩ := inRange_eq hq
        have : (e0.get? (MOf m + BitVec.ofNat 64 (q - MOf m).toNat)).isSome := hA.hMap _ i1
        rw [i2, h0] at this
        exact absurd this (by decide)
      · obtain ⟨i1, i2⟩ := inRange_eq hq
        have := hs.pM _ i1
        rw [i2, h0] at this
        exact absurd this (by decide)
  -- the callee's window lies in `alloc`'s
  have wcW : ∀ q, InRange Wc nWc q → WinN N m q := fun q h => by
    unfold WinN
    have hn : Wc.toNat + nWc ≤ 2 ^ 64 := by omega_only [hW2, g2, g3, g4, g1, hNc]
    rw [X86.Sym.inRange_iff hn] at h
    rw [X86.Sym.inRange_iff g4, g1]
    omega_only [h, hW1, hW2, g1, g2, g3, hNc]
  have chgOut : ∀ q, GPowN.ChgN d.dmem (gOf m) Wc nWc q →
      InRange (gOf m) 88 q ∨ InRange base size q ∨ WinN N m q ∨ GPowN.FrN d.dmem (gOf m) q ∨
        d.dmem.get? q = none := fun q h => by
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (wcW q h)))
    · exact .inr (.inr (.inr (.inr h)))
  -- the `Mem`
  have hY : ∀ q, (WinN N m q ∨ GPowN.ChgN d.dmem (gOf m) Wc nWc q) →
      ¬InRange (MOf m) 144 q ∧ ¬InMem e0 (MOf m) q := fun q h => by
    have wY : WinN N m q → ¬InRange (MOf m) 144 q ∧ ¬InMem e0 (MOf m) q := fun hq => by
      refine ⟨fun hM => ?_, hA.notMemQ hq⟩
      obtain ⟨i1, i2⟩ := inRange_eq hM
      rw [← i2] at hq
      exact not_inRange_of_apart hA.hW hA.hNw hwn i1 hq
    rcases h with h | h
    · exact wY h
    · rcases chgOut q h with h | h | h | h | h
      · exact hs.sep q (.inl h)
      · refine ⟨fun hM => ?_, AHxBd.notMem_reg hA.inv (.inl h)⟩
        obtain ⟨i1, i2⟩ := inRange_eq hM
        rw [← i2] at h
        exact not_inRange_of_apart hA.hG hA.hNw base_nw i1 h
      · exact wY h
      · exact hs.sep q (.inr (frD q h))
      · exact ⟨(oldOut q (.inr h)).2.1, (oldOut q (.inr h)).2.2.1⟩
  have blkF : ∀ b ∈ memBlocks e0 (MOf m), b.2 ≠ 0 → ∀ i < b.2,
      ¬GPowN.FrN d.dmem (gOf m) (b.1 + BitVec.ofNat 64 i) ∧ (d.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome :=
    fun b hb h0 i hi => ⟨fun hF => (oldOut _ (.inl hF)).2.2.1 ⟨b, hb, AHxBh.inRn b.1 hi⟩,
      ((hA.inv.own b hb h0).1.of_kept hd.kp) i hi⟩
  have hlvd : ∀ q, live d.dmem q = live e0 q := live_eq hd.so (AHxBd.base_notWinN (a := withMem m e0) hA rfl)
  obtain ⟨hM1, hmo, eB⟩ := memFor hA (hd.so.trans hgl.so) hY
    (fun b hb h0 => by
      obtain ⟨f0, m0⟩ := blkF b hb h0 0 (Nat.pos_of_ne_zero h0)
      rw [BitVec.add_zero] at f0 m0
      rw [hgl.lv _ f0 m0, hlvd])
    (fun b hb h0 i hi => hgl.mp _ (blkF b hb h0 i hi).1 (blkF b hb h0 i hi).2)
    (fun i hi => hgl.mp _ (fun hF => (oldOut _ (.inl hF)).1 (AHxBh.inRn _ hi)) (wMd _ (AHxBh.inRn _ hi)))
    (fun i hi => hgl.mp _ (fun hF => (oldOut _ (.inl hF)).2.1 (AHxBh.inRn _ hi))
      ((hA.hMap.of_kept hd.kp) i hi))
  have inM : ∀ q, InMem e (MOf m) q ↔ InMem e0 (MOf m) q := fun q => by unfold InMem; rw [eB]
  -- the new blocks
  have frNew : ∀ q, GPowN.FrN e (gOf m) q → GPowN.FrN d.dmem (gOf m) q ∨ d.dmem.get? q = none := fun q h => by
    rcases h with (h | h) | h
    · obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]
      exact n1 _ i1
    · obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]
      exact n2 _ i1
    · obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]
      exact n3 _ i1
  have newW : ∀ {b : BitVec 64} {k : Nat}, NoWrap b k → 0 < k → (∀ i < k, GPowN.FrN e (gOf m)
      (b + BitVec.ofNat 64 i)) → Apart b k (W N m) (stack + N + 8) := fun hb hk hF =>
    apart_symm (PushKit.apart_of_out hwn (by omega) hk fun i hi h => (oldOut _ (frNew _ (hF i hi))).1 h)
  have hc0 : 0 < capW e (gOf m) * 8 := by have := gp.len1; have := gp.lenle; omega
  have aw : GPowX.Away e (gOf m) (W N m) (stack + N + 8) :=
    ⟨hs.aw.hs, newW gp.pNw hc0 fun i hi => .inl (.inl (inRange_add gp.pNw hi)),
      fun hn => newW (gp.idx.tbl hn).2.1 (by omega) fun i hi => .inr (inRange_add (gp.idx.tbl hn).2.1 hi),
      fun hn => newW (gp.crs.tbl hn).2.1 (by omega) fun i hi => .inl (.inr (inRange_add (gp.crs.tbl hn).2.1 hi))⟩
  -- the slot and the frame
  have slotK : ∀ i < 4, e.get? (pOf m + BitVec.ofNat 64 i) = e0.get? (pOf m + BitVec.ofNat 64 i) := fun i hi => by
    have hq := inRange_add hp.pN hi
    obtain ⟨a1, a2, a3, -⟩ := slotX hp hq
    rw [hgl.so _ fun h => ?_, hd.so _ a3]
    rcases chgOut _ h with h | h | h | h | h
    · exact a1 h
    · exact a2 h
    · exact a3 h
    · exact (oldOut _ (.inl h)).2.2.2 hq
    · exact (oldOut _ (.inr h)).2.2.2 hq
  refine ⟨⟨hM1, hmo.trans hs.mo, gp, aw, fun q h => ?_, fun i hi => by
      have := hs.pM i hi
      rwa [← slotK i hi] at this, fun i hi => ⟨fun h => (hs.pX i hi).1 ((inM _).1 h), fun h => ?_⟩⟩,
    slotK, fun t h1 h2 => hgl.so _ fun h => ?_⟩
  · rw [inM]
    rcases h with h | h
    · exact hs.sep q (.inl h)
    · rcases frNew q h with h | h
      · exact hs.sep q (.inr (frD q h))
      · exact ⟨(oldOut q (.inr h)).2.1, (oldOut q (.inr h)).2.2.1⟩
  · rcases frNew _ h with h | h
    · exact (hs.pX i hi).2 (frD _ h)
    · have := hs.pM.of_kept hd.kp i hi
      rw [h] at this
      exact absurd this (by decide)
  · have hw := fr_win hp.mem h2
    obtain ⟨a1, a2, a3⟩ := winX hA hs.gp hs.aw hw
    rcases h with h | h | h | h | h
    · exact a1 h
    · exact a2 (frD _ h)
    · exact a3 h
    · have e1 : (R 112 m + BitVec.ofNat 64 t).toNat = (R 112 m).toNat + t := by
        rw [toNat_add_ofNat _ _ (by omega_only [g2, g3, g4, g1, h2, hNc])]
      have hn : Wc.toNat + nWc ≤ 2 ^ 64 := by omega_only [hW2, g2, g3, g4, g1, hNc]
      rw [X86.Sym.inRange_iff hn, e1] at h
      omega
    · have := wMd _ hw
      rw [h] at this
      exact absurd this (by decide)

end

end X86.Pilot.AHxAl
