module

public import X86.Pilot.ExecGrowPush
public meta import X86.Code.F.Grow_f4b3744c
public meta import X86.Sym

/-!
# `cpu::execute::Mem::grow`: `grow_one` on the full array

The array full at the call (`d1`): `grow_one`'s precondition (`callPre`) and, back from it, the store's point
(`afterGrow`): the array moved to a block with room, its first `L` elements copied, the page untouched.
-/

namespace X86.Pilot.ExecGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit
  X86.Pilot.ExecPages X86.Pilot.ExecGrowWalks X86.Code.F.Grow_f4b3744c

@[expose] public section

variable [AllocModel]

/-- A range apart from the array (when it has a block) misses it. -/
theorem notArr {h : DataMem} {M a : BitVec 64} {n : Nat} (hh : PagesAt h M) (ha : NoWrap a n)
    (hap : capAt h M ≠ 0 → Apart (ptrAt h M) (capAt h M * 24) a n) :
    ∀ i < n, ¬InArr h M (a + BitVec.ofNat 64 i) := fun i hi hx => by
  by_cases hc : capAt h M = 0
  · unfold InArr blkAt at hx; simp only [hc, ↓reduceIte] at hx; unfold InRange at hx; omega
  · unfold InArr at hx
    rw [blk_eq hc] at hx
    obtain ⟨-, -, -, o4, -, -⟩ := hh.vec.own hc
    exact not_inRange_of_apart (hap hc).symm ha o4 hi hx

omit [AllocModel] in
theorem ncap_le {c : Nat} (hc : c ≤ 65536) : ncap 24 c ≤ 2 ^ 20 ∧ c + 1 ≤ ncap 24 c := by
  have e : GrowAmortized.minNZ 24 = 4 := by decide
  unfold ncap
  rw [e]
  omega

/-- `grow_one`'s window is the frame's. -/
theorem gw {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = F m + BitVec.ofNat 64 8) :
    GrowOne.W d = W 296 m := by
  obtain ⟨hF0, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  have e : (rspOf d).toNat = (F m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by exec_omega)]
  unfold GrowOne.W
  rw [toNat_below (by omega), e]
  omega

/-- The memory at the call: the head's but for the page, the frame and the stack below. -/
structure AtCall (m : MachineData) (h : DataMem) (p : BitVec 64) (d1 : MachineData) : Prop where
  rbx : reg d1 .rbx = BitVec.ofNat 64 (idxOf m / 65536)
  r14 : reg d1 .r14 = MOf m
  rbp : reg d1 .rbp = reg m .rbp
  r12 : reg d1 .r12 = reg m .r12
  r13 : reg d1 .r13 = reg m .r13
  r15 : reg d1 .r15 = BitVec.ofNat 64 (lenAt h (MOf m))
  words : WordsAt d1.dmem (F m) (ws m)
  loc : WordsAt d1.dmem (F m) [(16, BitVec.ofNat 64 65536), (24, p), (32, BitVec.ofNat 64 65536)]
  df : d1.df = m.df
  lt : lenAt h (MOf m) ≤ idxOf m / 65536
  hh : HdM m h
  p0 : p ≠ 0
  nw : NoWrap p 1572864
  fresh : ∀ i < 1572864, h.get? (p + BitVec.ofNat 64 i) = none
  pG : Apart p 1572864 base size
  zero : ∀ i < 1572864, d1.dmem.get? (p + BitVec.ofNat 64 i) = some 0
  lp : live d1.dmem p = some 1572864
  ext : Ext h d1.dmem fun q => InRange base size q ∨ InRange (W 296 m) (stack + 296) q
  kept : Kept h d1.dmem
  hdr : ∀ o, o + 8 ≤ 24 → word d1.dmem (MOf m + BitVec.ofNat 64 o) = word h (MOf m + BitVec.ofNat 64 o)
  lv : ∀ q, q ≠ p → live d1.dmem q = live h q

/-- **`grow_one`'s precondition** at the call. -/
theorem callPre {m : MachineData} (hpre : Pre m) {h : DataMem} {p : BitVec 64} {d1 : MachineData}
    (hA : AtCall m h p d1) (hdi : reg d1 .rdi = MOf m) (hsp : rspOf d1 = F m + BitVec.ofNat 64 8)
    (hdf : d1.df = false) (hfull : lenAt h (MOf m) = capAt h (MOf m)) : GrowOne.PreNN 8 24 d1 := by
  obtain ⟨hF0, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  have hh := hA.hh
  obtain ⟨pN, aW, am, aG, hle, hcap⟩ := hdN hh
  have h0' : word d1.dmem (MOf m) = word h (MOf m) := by simpa only [BitVec.add_zero] using hA.hdr 0 (by decide)
  have hpd : ptrAt d1.dmem (MOf m) = ptrAt h (MOf m) := hA.hdr 8 (by decide)
  have hld : lenAt d1.dmem (MOf m) = lenAt h (MOf m) := by unfold lenAt; rw [hA.hdr 16 (by decide)]
  have hcd : capAt d1.dmem (MOf m) = capAt h (MOf m) := by unfold capAt; rw [h0']
  have hV : VecAt d1.dmem (MOf m) 24 := vec_keep hh.pg.vec h0' hpd hld (fun hc => hA.lv _
    (ne_fresh (n := capAt h (MOf m) * 24) (by omega) (hh.pg.vec.own hc).2.2.1 hA.fresh)) hA.kept
  have hg := gw hpre hsp
  have hwM : Mapped d1.dmem (W 296 m) (stack + 304) := hh.wM.of_kept hA.kept
  have e : (rspOf d1).toNat = (F m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by exec_omega)]
  have hlt := hA.lt
  have hidx := hpre.idx
  have hcap' := (ncap_le (c := capAt h (MOf m)) (by omega)).1
  refine growPre hdi hV (by rw [hcd]; omega) (by omega) (by omega) (by rw [hg]; exact hwM.mono (by omega))
    (by rw [hg]; unfold NoWrap; exec_omega) (by rw [hg]; unfold Apart; exec_omega) (hh.mM.of_kept hA.kept |>.mono
    (by decide)) (by unfold NoWrap; omega) (by unfold Apart; omega) (by rw [hg]; unfold Apart; exec_omega)
    (fun hc => ?_) hdf
  rw [hg, hpd]
  rw [hcd] at hc ⊢
  have := aW hc
  unfold Apart
  exec_omega

theorem fW {m : MachineData} (g : Geo m) {o : Nat} (ho : o < 96) :
    F m + BitVec.ofNat 64 o = W 296 m + BitVec.ofNat 64 (stack + 208 + o) := by
  obtain ⟨hF0, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := g
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by exec_omega), toNat_add_ofNat _ _ (by exec_omega)]
  omega

/-- **Back from `grow_one`**: the store's point, the array moved to a block with room. -/
theorem afterGrow {m : MachineData} (hpre : Pre m) {h : DataMem} {p : BitVec 64} {d1 d2 : MachineData}
    (hA : AtCall m h p d1) (hdi : reg d1 .rdi = MOf m) (hsp : rspOf d1 = F m + BitVec.ofNat 64 8)
    (hfull : lenAt h (MOf m) = capAt h (MOf m)) (hsp2 : rspOf d2 = rspOf d1 + 8#64)
    (hq : GrowOne.Post 8 24 d1 d2) : St36 m h p d2 := by
  have g := geo hpre
  obtain ⟨hF0, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  have hh := hA.hh
  obtain ⟨pN, aW, am, aG, hle, hcap⟩ := hdN hh
  have h0' : word d1.dmem (MOf m) = word h (MOf m) := by simpa only [BitVec.add_zero] using hA.hdr 0 (by decide)
  have hpd : ptrAt d1.dmem (MOf m) = ptrAt h (MOf m) := hA.hdr 8 (by decide)
  have hld : lenAt d1.dmem (MOf m) = lenAt h (MOf m) := by unfold lenAt; rw [hA.hdr 16 (by decide)]
  have hcd : capAt d1.dmem (MOf m) = capAt h (MOf m) := by unfold capAt; rw [h0']
  have hbd : blkAt d1.dmem (MOf m) 24 = blkAt h (MOf m) 24 := by unfold blkAt; rw [hcd]
  have hV : VecAt d1.dmem (MOf m) 24 := vec_keep hh.pg.vec h0' hpd hld (fun hc => hA.lv _
    (ne_fresh (n := capAt h (MOf m) * 24) (by omega) (hh.pg.vec.own hc).2.2.1 hA.fresh)) hA.kept
  have hg := gw hpre hsp
  have hlt := hA.lt
  have hidx := hpre.idx
  obtain ⟨hcap', hn1⟩ := ncap_le (c := capAt h (MOf m)) (by omega)
  have hMM1 : Mapped d1.dmem (MOf m) 144 := hh.mM.of_kept hA.kept
  have hwM1 : Mapped d1.dmem (W 296 m) (stack + 304) := hh.wM.of_kept hA.kept
  have hwN : NoWrap (W 296 m) (stack + 304) := by unfold NoWrap; exec_omega
  obtain ⟨hV2, hcap2, hlen2, hel2, hM, hF2, hS⟩ := growPost (w := 3) hdi hV (by rw [hld, hcd]; exact hfull)
    (by rw [hcd]; omega) (by decide) rfl (by decide) (hMM1.mono (by decide)) (by unfold NoWrap; omega)
    (by unfold Apart; omega) (by rw [hg]; unfold Apart; exec_omega) (by rw [hg]; exact hwN.mono (by omega)) hq
  rw [hcd] at hcap2
  rw [hpd, hbd, hcd] at hM
  rw [hpd, hbd] at hS
  rw [hpd, hbd, hcd, hg] at hF2
  have hpos : 0 < ncap 24 (capAt h (MOf m)) * 24 := by omega
  have hwOut : ∀ i < stack + 304, ¬InArr h (MOf m) (W 296 m + BitVec.ofNat 64 i) := notArr hh.pg hwN hh.aW
  have hMOut : ∀ i < 144, ¬InArr h (MOf m) (MOf m + BitVec.ofNat 64 i) := notArr hh.pg hpre.mN hh.pg.am
  have pM : Apart p 1572864 (MOf m) 144 := apart_fresh hA.nw (by decide) (by decide) hA.fresh hh.mM
  have pW : Apart p 1572864 (W 296 m) (stack + 304) := apart_fresh hA.nw (by decide) (by omega) hA.fresh hh.wM
  have hpOut : ∀ i < 1572864, ¬InArr h (MOf m) (p + BitVec.ofNat 64 i) := notArr hh.pg hA.nw fun hc =>
    (apart_fresh hA.nw (by decide) (by omega) hA.fresh (hh.pg.vec.own hc).2.2.1).symm
  have hpM1 : Mapped d1.dmem p 1572864 := fun i hi => by rw [hA.zero i hi]; rfl
  have pnw := hA.nw
  have pG := hA.pG
  unfold Apart at pM pW pG
  unfold NoWrap at pnw
  -- the frame from offset 16 misses `grow_one`'s frame
  have hfr : ∀ o, 16 ≤ o → o < 96 → ¬(InRange (MOf m) 16 (F m + BitVec.ofNat 64 o) ∨
      InArr h (MOf m) (F m + BitVec.ofNat 64 o) ∨
      InRange (ptrAt d2.dmem (MOf m)) (ncap 24 (capAt h (MOf m)) * 24) (F m + BitVec.ofNat 64 o) ∨
      InRange base size (F m + BitVec.ofNat 64 o) ∨ InRange (W 296 m) (stack + 216) (F m + BitVec.ofNat 64 o)) := by
    intro o h1 h2
    rw [fW g h2]
    have hout := hwOut (stack + 208 + o) (by omega)
    rintro (hx | hx | hx | hx | hx)
    · revert hx; exec_range
    · exact hout hx
    · exact hM.not_new (hwM1 _ (by omega)) hout hx
    · revert hx; exec_range
    · revert hx; exec_range
  have hframe : ∀ (ws' : List (Nat × BitVec 64)), (∀ q ∈ ws', 16 ≤ q.1 ∧ q.1 + 8 ≤ 96) →
      WordsAt d1.dmem (F m) ws' → WordsAt d2.dmem (F m) ws' := fun ws' hb hw => hw.keep hF2 fun q hq i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by have := hb q hq; omega) (by have := hb q hq; omega)
  have hcs : ∀ q, calleeSaved q = true → reg d2 q = reg d1 q := hS.1
  have hkd : ∀ q, ¬InArr h (MOf m) q → (d1.dmem.get? q).isSome → (d2.dmem.get? q).isSome := hS.2.1
  have hpz : ∀ i < 1572864, d2.dmem.get? (p + BitVec.ofNat 64 i) = some 0 := fun i hi => by
    rw [hF2 _ fun hx => ?_]
    · exact hA.zero i hi
    rcases hx with hx | hx | hx | hx | hx
    · revert hx; exec_range
    · exact hpOut i hi hx
    · exact hM.not_new (hpM1 i hi) (hpOut i hi) hx
    · revert hx; exec_range
    · revert hx; exec_range
  have hP1 : blkAt h (MOf m) 24 ≠ 0 → p ≠ ptrAt h (MOf m) := fun hb => by
    have hc : capAt h (MOf m) ≠ 0 := by intro hc; unfold blkAt at hb; simp [hc] at hb
    exact (ne_fresh (n := capAt h (MOf m) * 24) (by omega) (hh.pg.vec.own hc).2.2.1 hA.fresh).symm
  have hP2 : ∀ q, (d1.dmem.get? q).isSome → ¬InArr h (MOf m) q → q ≠ ptrAt d2.dmem (MOf m) := fun q hs ho he => by
    have := hM.not_new hs ho
    rw [he] at this
    exact this (by unfold InRange; rw [BitVec.sub_self]; simpa using hpos)
  have hpe : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p
  refine ⟨⟨by rw [hcs _ rfl]; exact hA.rbx, by rw [hcs _ rfl]; exact hA.r14, by rw [hcs _ rfl]; exact hA.rbp,
    by rw [hcs _ rfl]; exact hA.r12, by rw [hcs _ rfl]; exact hA.r13, ?_, hframe _ ?_ hA.words,
    hS.2.2.trans hA.df⟩, by rw [hcs _ rfl]; exact hA.r15, hlt, hh, hframe _ ?_ hA.loc, hV2, by rw [hlen2, hld],
    by rw [hcap2]; omega, by rw [hcap2]; exact hcap', fun i hi => ?_, fun i hi hn => ?_, ?_, ?_, hA.p0, hA.nw,
    hA.fresh, hA.pG, hpz, ?_, ?_, fun q n hn hq hm hout => ?_, fun q hq hs => hkd q hq (hA.kept q hs), ?_,
    fun i hi => hkd _ (hwOut i hi) (hwM1 i hi), fun i hi => hkd _ (hMOut i hi) (hMM1 i hi)⟩
  · rw [hsp2, hsp, BitVec.add_assoc]; rfl
  · intro q hq
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  · -- the first `L` elements copied
    have hc : capAt h (MOf m) ≠ 0 := by omega
    rw [hM.2.2.2.2.2.1 i (by rw [blk_eq hc]; omega)]
    obtain ⟨-, -, o3, o4, o5, -⟩ := hh.pg.vec.own hc
    have a := hh.aW hc
    unfold NoWrap at o4
    unfold Apart at o5 a
    refine hA.ext _ (fun hx => ?_) (o3 i (by omega))
    rcases hx with hx | hx
    · revert hx; exec_range
    · revert hx; exec_range
  · rw [hcap2] at hi
    rcases hs : h.get? (ptrAt d2.dmem (MOf m) + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hA.kept _ (by rw [hs]; rfl)
      rw [hM.2.2.2.2.2.2.1 i hi hn] at this
      exact absurd this (by decide)
  · rw [hcap2]; exact moved_apart hM hwM1 hpos (by omega) hwOut
  · rw [hcap2]; exact moved_apart hM hMM1 hpos (by decide) hMOut
  · rw [hM.2.2.2.2.2.2.2.2.2.2 p (hP1) (hP2 p (by rw [← hpe]; exact hpM1 0 (by decide))
      (by rw [← hpe]; exact hpOut 0 (by decide)))]
    exact hA.lp
  · rw [hcap2]; exact (moved_apart hM hpM1 hpos (by decide) hpOut).symm
  · have hq0 : ¬InArr h (MOf m) q := by have := hout 0 hn; rwa [BitVec.add_zero] at this
    have hs1 : (d1.dmem.get? q).isSome := by have := hA.kept _ (hm 0 hn); rwa [BitVec.add_zero] at this
    rw [hM.2.2.2.2.2.2.2.2.2.2 q (fun hb he => hq0 (by
        rw [he]; unfold InArr InRange; rw [BitVec.sub_self]; simp only [BitVec.toNat_zero]; omega))
      (hP2 q hs1 hq0), hA.lv q (ne_fresh hn hm hA.fresh)]
    exact hq
  · refine (hA.ext.trans (Ext.of_same hF2)).mono fun q hx hs => ?_
    rcases hx with (hx | hx) | hx | hx | hx | hx | hx
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr hx))
    · exact .inl (hx.mono (by decide))
    · exact .inr (.inl hx)
    · by_cases ho : InArr h (MOf m) q
      · exact .inr (.inl ho)
      · exact absurd hx (hM.not_new (hA.kept q hs) ho)
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr (hx.mono (by omega))))

end

end X86.Pilot.ExecGrow
