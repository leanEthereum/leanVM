module

public import X86.Pilot.GPowExtDefs

/-!
# `GPow::extend`: the loop's memory invariant

`Inv m Kp Kc d`: memory at the loop: `Gl`, the powers' header (`len = upto + 1`) and buffer, the powers below `Kp` the
model's, the coarse map the model's after the turns below `Kc`. `post_of_inv`: the postcondition's memory part from
it at `upto + 1`.
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit

@[expose] public section

/-- The old length, the old powers, the maps' headers, the coarse map at the entry. -/
def a0 (m : MachineData) : Nat := lenW m.dmem (selfOf m)
def p0 (m : MachineData) : Nat → BitVec 64 := pw m.dmem (selfOf m)
def c0 (m : MachineData) : St := stOf m.dmem (selfOf m + BitVec.ofNat 64 56)

section
variable [AllocModel]

/-- **The loop's memory**: `Gl`; `len = upto + 1 ≤ cap`; the powers' buffer nonnull, live, data memory, not wrapping,
apart from the registry, made of freed and fresh bytes; the powers below `Kp` the model's; the coarse map `MapOk`, the
model's after the turns below `Kc`, its table made of freed and fresh bytes and apart from the powers' buffer, its
length grown by at most the turns. -/
structure Inv (m : MachineData) (Kp Kc : Nat) (d : DataMem) : Prop where
  gl : Gl m.dmem (selfOf m) (WE m) (stack + 280) d
  len : lenW d (selfOf m) = upOf m + 1
  cap : upOf m + 1 ≤ capW d (selfOf m)
  capOk : capW d (selfOf m) * 8 < 2 ^ 63
  pNz : ptrW d (selfOf m) ≠ 0
  pLive : live d (ptrW d (selfOf m)) = some (capW d (selfOf m) * 8)
  pMap : Mapped d (ptrW d (selfOf m)) (capW d (selfOf m) * 8)
  pNw : NoWrap (ptrW d (selfOf m)) (capW d (selfOf m) * 8)
  pG : Apart (ptrW d (selfOf m)) (capW d (selfOf m) * 8) base size
  pNew : NewIn m.dmem (selfOf m) (ptrW d (selfOf m)) (capW d (selfOf m) * 8)
  pv : ∀ j < Kp, pw d (selfOf m) j = powM (p0 m) (a0 m) j
  crs : MapOk d (selfOf m + BitVec.ofNat 64 56)
  cIs : MapIs d (selfOf m + BitVec.ofNat 64 56) (crsM (c0 m) (p0 m) (a0 m) (Kc - a0 m))
  cNew : NewIn m.dmem (selfOf m) (mP d (selfOf m + BitVec.ofNat 64 56)) (24 * mN d (selfOf m + BitVec.ofNat 64 56))
  cLen : mL d (selfOf m + BitVec.ofNat 64 56) ≤ mL m.dmem (selfOf m + BitVec.ofNat 64 56) + (Kc - a0 m)
  cP : mN d (selfOf m + BitVec.ofNat 64 56) ≠ 0 →
    Apart (mP d (selfOf m + BitVec.ofNat 64 56)) (24 * mN d (selfOf m + BitVec.ofNat 64 56)) (ptrW d (selfOf m))
      (capW d (selfOf m) * 8)

end

/-! ## Ranges -/

theorem Mapped.append {d : DataMem} {a : BitVec 64} {n k : Nat} (h1 : Mapped d a n)
    (h2 : Mapped d (a + BitVec.ofNat 64 n) k) : Mapped d a (n + k) := by
  intro i hi
  by_cases hn : i < n
  · exact h1 i hn
  · have e := h2 (i - n) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at e

/-- A part of a range apart from another is apart from it. -/
theorem apart_part {a b : BitVec 64} {n n' o k : Nat} (h : Apart a n b n') (ha : NoWrap a n) (hk : o + k ≤ n)
    (hk0 : 0 < k) :
    Apart (a + BitVec.ofNat 64 o) k b n' := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- Bytes of a range apart from the freed blocks are not freed. -/
theorem notFr {d : DataMem} {s b : BitVec 64} {k : Nat} (hb : NoWrap b k) (hPn : NoWrap (ptrW d s) (capW d s * 8))
    (hP : Apart b k (ptrW d s) (capW d s * 8))
    (hC : mN d (s + BitVec.ofNat 64 56) ≠ 0 → NoWrap (mP d (s + BitVec.ofNat 64 56))
      (24 * mN d (s + BitVec.ofNat 64 56)) ∧
      Apart b k (mP d (s + BitVec.ofNat 64 56)) (24 * mN d (s + BitVec.ofNat 64 56))) :
    ∀ i < k, ¬Fr d s (b + BitVec.ofNat 64 i) := by
  intro i hi hx
  rcases hx with hx | hx
  · exact not_inRange_of_apart hP hb hPn hi hx
  · by_cases hn : mN d (s + BitVec.ofNat 64 56) = 0
    · rw [hn] at hx
      unfold InRange at hx
      omega
    · obtain ⟨h1, h2⟩ := hC hn
      exact not_inRange_of_apart h2 hb h1 hi hx

section
variable [AllocModel]

/-- A range of data memory apart from what may change does not change. -/
theorem notChg {d : DataMem} {s W b : BitVec 64} {nW k : Nat} (hb : NoWrap b k) (hm : Mapped d b k)
    (hs : NoWrap s 88) (h1 : Apart b k s 24) (h2 : Apart b k (s + BitVec.ofNat 64 56) 32)
    (hF : ∀ i < k, ¬Fr d s (b + BitVec.ofNat 64 i)) (hG : Apart b k base size) (hWn : NoWrap W nW)
    (hW : Apart b k W nW) : ∀ q, InRange b k q → ¬Chg d s W nW q := by
  intro q hq hc
  obtain ⟨e, hlt⟩ := inRange_at hq
  rw [e] at hc
  rcases hc with hc | hc | hc | hc | hc | hc
  · exact not_inRange_of_apart h1 hb (hs.mono (by omega)) hlt hc
  · exact not_inRange_of_apart h2 hb (hs.shift (by omega) (by omega)) hlt hc
  · exact hF _ hlt hc
  · exact not_inRange_of_apart hG hb base_nw hlt hc
  · exact not_inRange_of_apart hW hb hWn hlt hc
  · have h := hm _ hlt
    rw [hc] at h
    exact absurd h (by simp)

/-- The entry's ranges outside the freed blocks. -/
theorem notFrG {m : MachineData} (hpre : Pre m) {b : BitVec 64} {k : Nat} (hb : NoWrap b k)
    (hP : Apart b k (ptrW m.dmem (selfOf m)) (capW m.dmem (selfOf m) * 8))
    (hC : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 →
      Apart b k (mP m.dmem (selfOf m + BitVec.ofNat 64 56)) (24 * mN m.dmem (selfOf m + BitVec.ofNat 64 56))) :
    ∀ i < k, ¬Fr m.dmem (selfOf m) (b + BitVec.ofNat 64 i) :=
  notFr hb hpre.gp.pNw hP fun hn => ⟨(hpre.gp.crs.tbl hn).2.1, hC hn⟩

theorem m88 {m : MachineData} (hpre : Pre m) : Mapped m.dmem (selfOf m) 88 := by
  have h1 := hpre.gp.sMap
  have h2 := hpre.gp.idx.hMap
  have h3 := hpre.gp.crs.hMap
  have e : selfOf m + BitVec.ofNat 64 56 = selfOf m + BitVec.ofNat 64 (24 + 32) := rfl
  exact Mapped.append (Mapped.append h1 h2) (by rw [← e]; exact h3)

theorem f88 {m : MachineData} (hpre : Pre m) : ∀ i < 88, ¬Fr m.dmem (selfOf m) (selfOf m + BitVec.ofNat 64 i) :=
  notFrG hpre hpre.gp.sNw hpre.gp.pS.symm fun hn => (hpre.gp.cS hn).symm

/-- The window outside the freed blocks. -/
theorem fWE {m : MachineData} (hpre : Pre m) :
    ∀ i < stack + 288, ¬Fr m.dmem (selfOf m) (WE m + BitVec.ofNat 64 i) :=
  notFrG hpre hpre.wNw hpre.aw.hp.symm fun hn => (hpre.aw.hc hn).symm

/-- **The postcondition's memory** from the loop's invariant past `upto`, with the index map as it was. -/
theorem post_of_inv {m : MachineData} (hpre : Pre m) {d : DataMem} (hI : Inv m (upOf m + 1) (upOf m + 1) d) :
    GPowOk d (selfOf m) ∧ lenW d (selfOf m) = upOf m + 1 ∧
      (∀ j ≤ upOf m, pw d (selfOf m) j = powM (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) j) ∧
      MapIs d (selfOf m + BitVec.ofNat 64 56) (crsM (stOf m.dmem (selfOf m + BitVec.ofNat 64 56))
        (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) (upOf m + 1 - lenW m.dmem (selfOf m))) ∧
      NewIn m.dmem (selfOf m) (ptrW d (selfOf m)) (capW d (selfOf m) * 8) ∧
      NewIn m.dmem (selfOf m) (mP d (selfOf m + BitVec.ofNat 64 56)) (24 * mN d (selfOf m + BitVec.ofNat 64 56)) ∧
      Gl m.dmem (selfOf m) (WE m) (stack + 280) d ∧
      MapIs d (selfOf m + BitVec.ofNat 64 24) (stOf m.dmem (selfOf m + BitVec.ofNat 64 24)) := by
  have gp := hpre.gp
  have aw := hpre.aw
  have sn := gp.sNw
  have hm88 := m88 hpre
  have hf88 := f88 hpre
  have hc0 : 0 < capW d (selfOf m) * 8 := by have := hI.cap; omega
  have wn : NoWrap (WE m) (stack + 280) := hpre.wNw.mono (by omega)
  -- The index map.
  have i1 : Apart (selfOf m + BitVec.ofNat 64 24) 32 (selfOf m) 24 := by
    unfold Apart; unfold NoWrap at sn; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have i2 : Apart (selfOf m + BitVec.ofNat 64 24) 32 (selfOf m + BitVec.ofNat 64 56) 32 := by
    unfold Apart; unfold NoWrap at sn; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  have iH : ∀ q, InRange (selfOf m + BitVec.ofNat 64 24) 32 q → ¬Chg m.dmem (selfOf m) (WE m) (stack + 280) q :=
    notChg (sn.shift (by omega) (by omega)) gp.idx.hMap sn i1 i2
      (fun i hi => by
        have h := hf88 (24 + i) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h)
      (apart_part gp.sG sn (by omega) (by omega)) wn
      (apart_part (aw.hs.mono (Nat.le_refl _) (by omega)) sn (by omega) (by omega))
  have iT : mN m.dmem (selfOf m + BitVec.ofNat 64 24) ≠ 0 → ∀ q,
      InRange (mP m.dmem (selfOf m + BitVec.ofNat 64 24)) (24 * mN m.dmem (selfOf m + BitVec.ofNat 64 24)) q →
      ¬Chg m.dmem (selfOf m) (WE m) (stack + 280) q := fun hn => by
    obtain ⟨t1, t2, t3, -⟩ := gp.idx.tbl hn
    have hS := gp.iS hn
    exact notChg t2 t1 sn (hS.mono (Nat.le_refl _) (by omega)) (apart_part hS.symm sn (by omega) (by omega)).symm
      (notFrG hpre t2 (gp.pI hn).symm (gp.iC hn)) t3 wn ((aw.hi hn).mono (Nat.le_refl _) (by omega))
  obtain ⟨hidx, hiIs, hiP⟩ := gp.idx.keep hI.gl.so (fun q hq => ⟨fun h => iH q h hq, fun hn h => iT hn q h hq⟩)
    fun hn => by
      obtain ⟨t1, t2, -⟩ := gp.idx.tbl hn
      have h0 := t1 0 (by omega)
      rw [BitVec.add_zero] at h0
      refine hI.gl.lv _ ?_ h0
      have h := notFrG hpre t2 (gp.pI hn).symm (gp.iC hn) 0 (by omega)
      rwa [BitVec.add_zero] at h
  have hiN : mN d (selfOf m + BitVec.ofNat 64 24) = mN m.dmem (selfOf m + BitVec.ofNat 64 24) := hiIs.1
  -- Freed and fresh blocks against the entry's ranges.
  have hP88 := hI.pNew.apart hc0 hm88 sn (by decide) hf88
  have hIdxT : mN d (selfOf m + BitVec.ofNat 64 24) ≠ 0 →
      Mapped m.dmem (mP m.dmem (selfOf m + BitVec.ofNat 64 24)) (24 * mN m.dmem (selfOf m + BitVec.ofNat 64 24)) ∧
      NoWrap (mP m.dmem (selfOf m + BitVec.ofNat 64 24)) (24 * mN m.dmem (selfOf m + BitVec.ofNat 64 24)) ∧
      0 < 24 * mN m.dmem (selfOf m + BitVec.ofNat 64 24) ∧
      ∀ i < 24 * mN m.dmem (selfOf m + BitVec.ofNat 64 24),
        ¬Fr m.dmem (selfOf m) (mP m.dmem (selfOf m + BitVec.ofNat 64 24) + BitVec.ofNat 64 i) := fun hn => by
    rw [hiN] at hn
    obtain ⟨t1, t2, -⟩ := gp.idx.tbl hn
    exact ⟨t1, t2, by omega, notFrG hpre t2 (gp.pI hn).symm (gp.iC hn)⟩
  refine ⟨⟨fun i hi => hI.gl.mp _ (hf88 i (by omega)) (hm88 i (by omega)), sn, gp.sG, by rw [hI.len]; omega,
    by rw [hI.len]; exact hI.cap, hI.capOk, hI.pNz, hI.pLive, hI.pMap, hI.pNw, hI.pG, hP88, hidx, hI.crs,
    fun hn => by rw [hiP, hiN]; exact gp.iS (by rw [← hiN]; exact hn),
    fun hn => hI.cNew.apart (by omega) hm88 sn (by decide) hf88,
    fun hn => by
      obtain ⟨t1, t2, t3, t4⟩ := hIdxT hn
      rw [hiP, hiN]
      exact hI.pNew.apart hc0 t1 t2 t3 t4,
    fun hn => (hI.cP hn).symm,
    fun hn hn' => by
      obtain ⟨t1, t2, t3, t4⟩ := hIdxT hn
      rw [hiP, hiN]
      exact (hI.cNew.apart (by omega) t1 t2 t3 t4).symm⟩,
    hI.len, fun j hj => hI.pv j (by omega), hI.cIs, hI.pNew, hI.cNew, hI.gl, hiIs⟩

end

end

end X86.Pilot.GPowX
