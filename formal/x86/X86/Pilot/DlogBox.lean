module

public import X86.Pilot.DlogInv

/-!
# `GPow::dlog`: the box

`MapOk.copy`: a map's header copied elsewhere, its table kept, is the same map. `mStep`: from `At36`, `w36` to
`malloc(40)`, its block (`NonNull`), `w39` (the header and the giant step copied into it, the box stored at `self + 88`)
to `At46`.
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

/-- **A map's header copied** from `h` to `h'`, its table's bytes and registry entry kept: the same map. -/
theorem MapOk.copy {d d' : DataMem} {h h' : BitVec 64} (hk : MapOk d h)
    (w0 : word d' h' = word d h) (w8 : word d' (h' + BitVec.ofNat 64 8) = word d (h + BitVec.ofNat 64 8))
    (w16 : word d' (h' + BitVec.ofNat 64 16) = word d (h + BitVec.ofNat 64 16))
    (w24 : word d' (h' + BitVec.ofNat 64 24) = word d (h + BitVec.ofNat 64 24))
    (hT : ∀ i < 24 * mN d h, d'.get? (mP d h + BitVec.ofNat 64 i) = d.get? (mP d h + BitVec.ofNat 64 i))
    (hlv : mN d h ≠ 0 → live d' (mP d h) = live d (mP d h)) (hM : Mapped d' h' 32) (hN : NoWrap h' 32)
    (hG : Apart h' 32 base size) (hA : mN d h ≠ 0 → Apart (mP d h) (24 * mN d h) h' 32) :
    MapOk d' h' ∧ MapIs d' h' (stOf d h) ∧ mP d' h' = mP d h ∧ mN d' h' = mN d h := by
  have hP : mP d' h' = mP d h := w8
  have hN' : mN d' h' = mN d h := by unfold mN; rw [w16]
  have hL : mL d' h' = mL d h := by unfold mL; rw [w24]
  have hf : SameOutside d d' (fun q => ¬InRange (mP d h) (24 * mN d h) q) := fun q hq => by
    by_cases hn : mN d h = 0
    · exact absurd (by rw [hn]; unfold InRange; omega) hq
    · obtain ⟨e, hlt⟩ := inRange_at (Classical.not_not.mp hq)
      rw [e]
      exact hT _ hlt
  have hX : ∀ j < mN d h, ∀ b < 24, ¬¬InRange (mP d h) (24 * mN d h) (mP d h + BitVec.ofNat 64 (24 * j + b)) :=
    fun j hj b hb hx => hx (inRange_add (hk.tbl (by omega)).2.1 (by omega))
  have hv : ∀ j < mN d h, view d' (mP d h) j = view d (mP d h) j := fun j hj => view_congr hf (hX j hj)
  have ht : ∀ j < mN d h, tagAt d' (mP d h) j = tagAt d (mP d h) j := fun j hj => tag_congr hf (hX j hj)
  refine ⟨⟨hM, hN, hG, by rw [w0, w16]; exact hk.cap, fun hn => by rw [hN'] at hn ⊢; exact hk.pow hn,
    by rw [hN']; exact hk.big, by rw [hL]; exact hk.lenB, by rw [hN', hL, hP, cntT_congr hv]; exact hk.cnt,
    fun hn => ?_⟩, ⟨hN', hL, fun j hj => by rw [hP]; exact hv j hj⟩, hP, hN'⟩
  rw [hN'] at hn
  rw [hN', hP]
  obtain ⟨t1, t2, t3, -, t5, t6, t7⟩ := hk.tbl hn
  exact ⟨fun i hi => by rw [hT i hi]; exact t1 i hi, t2, t3, hA hn, (hlv hn).trans t5,
    fun j hj => by rw [ht j hj]; exact t6 j hj, t7⟩

section
variable [XHostV]

/-- **The baby steps' memory through an allocation**: the block was not data memory, the allocator's window below
the frame. -/
theorem Mem22.alloc {m : MachineData} (hpre : Pre m) {j : Nat} {d d' : DataMem} (hM : Mem22 m j d) {B W : BitVec 64}
    {n : Nat} (hf : SameOutside d d' (fun q => InRange B n q ∨ InRange base size q ∨ InRange W stack q))
    (hB : ∀ q, InRange B n q → d.get? q = none) (hW1 : (WD m).toNat ≤ W.toNat) (hW2 : W.toNat + stack ≤ (F m).toNat)
    (hk : Kept d d') (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) :
    Mem22 m j d' ∧ mP d' (H m) = mP d (H m) ∧ mN d' (H m) = mN d (H m) := by
  have g := hpre.geo
  have gf := g.f
  have gh := g.h
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have wn := hpre.wNw
  have wG := hpre.wG
  have w288 : NoWrap (WD m) (stack + 288) := hpre.wNw.mono (by omega)
  have hbn := base_nw (self := inferInstance)
  have hNh := hM.ok.hNw
  have hGh := hM.ok.hG
  unfold NoWrap at wn hbn hNh
  unfold Apart at wG hGh
  have hWn : NoWrap W stack := nwOf (by omega)
  have hkm := hM.gl.kp
  have hX : ∀ q, (InRange B n q ∨ InRange base size q ∨ InRange W stack q) → ¬InRange (H m) 32 q ∧
      (mN d (H m) ≠ 0 → ¬InRange (mP d (H m)) (24 * mN d (H m)) q) := by
    intro q hq
    refine ⟨fun hx => ?_, fun hn hx => ?_⟩
    · rcases hq with hq | hq | hq
      · obtain ⟨e, hlt⟩ := inRange_at hx
        have := hM.ok.hMap _ hlt
        rw [← e, hB q hq] at this
        exact absurd this (by simp)
      · rw [inRange_iff base_nw] at hq
        rw [inRange_iff hM.ok.hNw] at hx
        omega
      · rw [inRange_iff hWn] at hq
        rw [inRange_iff hM.ok.hNw] at hx
        omega
    · obtain ⟨t1, t2, t3, -⟩ := hM.ok.tbl hn
      rcases hq with hq | hq | hq
      · obtain ⟨e, hlt⟩ := inRange_at hx
        have := t1 _ hlt
        rw [← e, hB q hq] at this
        exact absurd this (by simp)
      · rw [inRange_iff base_nw] at hq
        rw [inRange_iff t2] at hx
        unfold Apart at t3
        omega
      · refine new_out hpre.wMap (hM.tN hn) ?_ hx
        rw [inRange_iff hWn] at hq
        rw [inRange_iff hpre.wNw]
        omega
  obtain ⟨hok, his, hP⟩ := hM.ok.keep hf hX fun hn => hlv _ (by
    have := (hM.ok.tbl hn).1 0 (by omega)
    rwa [BitVec.add_zero] at this)
  have hN : mN d' (H m) = mN d (H m) := his.1
  refine ⟨⟨⟨(hM.gl.so.trans hf).mono fun q hq => ?_, hkm.trans hk,
    fun q hq => (hlv q (hkm q hq)).trans (hM.gl.lv q hq)⟩, hok, his.of_st hM.is,
    fun hn => by rw [hP, hN]; rw [hN] at hn; exact hM.tN hn, hM.box0⟩, hP, hN⟩
  rcases hq with hq | hq | hq | hq
  · exact hq
  · exact .inr (.inr (.inr (.inr (none_back hkm (hB q hq)))))
  · exact .inr (.inr (.inr (.inl hq)))
  · refine .inr (.inr (.inl ?_))
    rw [inRange_iff hWn] at hq
    rw [inRange_iff w288]
    omega

end

end

end

end X86.Pilot.Dlog
