module

public import X86.Pilot.WhirCommitPDMTDefs
public import X86.Pilot.GrowKit
public import X86.Pilot.DispatchView

/-!
# `commit_words`: the levels' `Vec` grown

`Par.grow`: `grow_one` on the levels' header at `G + 16` (capacity `n`) moves their block to a fresh one of `nc > n`
headers, the `n` headers copied; every level's block, the codeword's, the parents' and the frame past `G + 32` lie
off what it writes, so `Par`, the parents' nodes and room for the push hold after it.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel
open X86.Pilot.DispatchKit (apart_of_notIn)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- A word from equal bytes at another address. -/
theorem word_move {d d' : DataMem} {a a' : BitVec 64} (hm : Mapped d a 8)
    (h : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : word d' a' = word d a := by
  have hm' : Mapped d' a' 8 := fun i hi => by rw [h i hi]; exact hm i hi
  rw [word_eq hm, word_eq hm']
  congr 2
  exact List.map_congr_left fun t ht => by rw [h t (List.mem_range.mp ht)]

omit [XHostV] in
/-- **A level moved with its header**: the header's bytes and the block's the same, its registry entry kept. -/
theorem LevelAt.of_eq {a : Args} {d0 d d' : DataMem} {lp lp' : BitVec 64} {k : Nat} (h : LevelAt a d0 d lp k)
    (hhm : Mapped d (lp + BitVec.ofNat 64 (24 * k)) 24)
    (hh : ∀ o < 24, d'.get? (lp' + BitVec.ofNat 64 (24 * k + o)) = d.get? (lp + BitVec.ofNat 64 (24 * k + o)))
    (hb : ∀ i < 32 * 2 ^ (a.ld - k), d'.get? (word d (lp + BitVec.ofNat 64 (24 * k + 8)) + BitVec.ofNat 64 i) =
      d.get? (word d (lp + BitVec.ofNat 64 (24 * k + 8)) + BitVec.ofNat 64 i))
    (hlv : live d' (word d (lp + BitVec.ofNat 64 (24 * k + 8))) = live d (word d (lp + BitVec.ofNat 64 (24 * k + 8)))) :
    LevelAt a d0 d' lp' k := by
  have hw : ∀ o, o + 8 ≤ 24 →
      word d' (lp' + BitVec.ofNat 64 (24 * k + o)) = word d (lp + BitVec.ofNat 64 (24 * k + o)) := fun o ho =>
    word_move (by have := hhm.shift (o := o) (n' := 8) (by omega); rwa [← add_ofNat_add] at this) fun j hj => by
      rw [← add_ofNat_add, ← add_ofNat_add, Nat.add_assoc]; exact hh _ (by omega)
  have hp := hw 8 (by omega)
  have hbk := h.blk
  have hbm : Mapped d' (word d (lp + BitVec.ofNat 64 (24 * k + 8))) (32 * 2 ^ (a.ld - k)) := fun i hi => by
    rw [hb i hi]; exact hbk.map i hi
  refine ⟨?_, ?_, ?_, fun t ht j hj => ?_⟩
  · rw [show 24 * k = 24 * k + 0 from rfl, hw 0 (by omega)]; exact h.cap
  · rw [hw 16 (by omega)]; exact h.len
  · rw [hp]; exact ⟨hbk.ne, hbk.nw, hbm, hbk.rg, hbk.fresh, hlv.trans hbk.lv⟩
  · rw [hp, ← h.nodes t ht j hj]
    refine word_congr fun i hi => ?_
    rw [← add_ofNat_add]
    exact hb _ (by have : 32 * t + 32 ≤ 32 * 2 ^ (a.ld - k) := by omega
                   omega)

/-- **`Par` through `grow_one`** on the levels' header, full at `n`. -/
theorem Par.grow {SX n : Nat} {m d1 d2 : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : Par SX m n d1)
    (hnd : Nodes m n d1.dmem) (hc : (fw m d1.dmem 16).toNat = n) {Wg : BitVec 64} {nW : Nat}
    (hWg : ∀ q, InRange Wg nW q → (W SX m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat) {nc : Nat} (hnc : n < nc)
    (hnc2 : 24 * nc < 2 ^ 63) (h16 : fw m d2.dmem 16 = BitVec.ofNat 64 nc)
    (hMv : GrowKit.Moved d1.dmem d2.dmem (fw m d1.dmem 24) (n * 24) (fw m d2.dmem 24) (nc * 24) 8)
    (hf : SameOutside d1.dmem d2.dmem (fun q => InRange (G m + BitVec.ofNat 64 16) 16 q ∨
      InRange (fw m d1.dmem 24) (n * 24) q ∨ InRange (fw m d2.dmem 24) (nc * 24) q ∨ InRange base size q ∨
      InRange Wg nW q))
    (hmp : ∀ q, ¬InRange (fw m d1.dmem 24) (n * 24) q → (d1.dmem.get? q).isSome → (d2.dmem.get? q).isSome)
    (hdf : d2.df = d1.df) (hrg : RegInv d1.dmem → RegInv d2.dmem) :
    Par SX m n d2 ∧ Nodes m n d2.dmem ∧ n < (fw m d2.dmem 16).toNat := by
  have g := geo hpre hSX
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hSX h.lv.fx.cf.kept
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hG := g.hG
  have hL := h.lv
  have hfx := hL.fx
  have hlb := hL.lb
  rw [hc, show 24 * n = n * 24 from Nat.mul_comm _ _] at hlb
  have lnw := hlb.nw
  unfold NoWrap at lnw
  have hn1 := hL.n1
  have hlo := blk_out hpre hlb (by omega)
  have mv := hMv
  obtain ⟨mv1, mv2, mv3, mv4, -, mv6, mv7, -, mv9, -, mv11⟩ := mv
  have nnw := mv2
  unfold NoWrap at nnw
  -- the old block is fresh against the entry
  have oldF : ∀ q, InRange (fw m d1.dmem 24) (n * 24) q → m.dmem.get? q = none := fun q hq => by
    rw [inRange_iff lnw] at hq
    have := hlb.fresh (q.toNat - (fw m d1.dmem 24).toNat) (by omega)
    rwa [show fw m d1.dmem 24 + BitVec.ofNat 64 (q.toNat - (fw m d1.dmem 24).toNat) = q by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  have mapOld : ∀ q, (m.dmem.get? q).isSome → ¬InRange (fw m d1.dmem 24) (n * 24) q := fun q hq hx => by
    rw [oldF q hx] at hq; exact absurd hq (by decide)
  have hk2 : Kept m.dmem d2.dmem := fun q hq => hmp q (mapOld q hq) (hfx.cf.kept q hq)
  -- a mapped range off the old block, the header, the registry and `grow_one`'s window
  have keepR : ∀ (a : BitVec 64) (N : Nat), Mapped d1.dmem a N → NoWrap a N →
      Apart a N (fw m d1.dmem 24) (n * 24) → Apart a N base size →
      (∀ i < N, ¬InRange (G m + BitVec.ofNat 64 16) 16 (a + BitVec.ofNat 64 i)) →
      (∀ i < N, ¬InRange Wg nW (a + BitVec.ofNat 64 i)) →
      (∀ i < N, d2.dmem.get? (a + BitVec.ofNat 64 i) = d1.dmem.get? (a + BitVec.ofNat 64 i)) ∧
        (0 < N → Apart a N (fw m d2.dmem 24) (nc * 24)) := by
    intro a N hm hn hO hB hS hW
    have hnw := hn
    unfold NoWrap at hnw
    have notO : ∀ i < N, ¬InRange (fw m d1.dmem 24) (n * 24) (a + BitVec.ofNat 64 i) := fun i hi hx => by
      unfold Apart at hO
      rw [inRange_iff lnw, toNat_add_ofNat _ _ (by omega)] at hx
      omega
    have notN : ∀ i < N, ¬InRange (fw m d2.dmem 24) (nc * 24) (a + BitVec.ofNat 64 i) := fun i hi =>
      hMv.not_new (hm i hi) (notO i hi)
    refine ⟨fun i hi => hf _ fun hx => ?_, fun hN => apart_of_notIn hN (by omega) fun q hq hx => ?_⟩
    · rcases hx with hx | hx | hx | hx | hx
      · exact hS i hi hx
      · exact notO i hi hx
      · exact notN i hi hx
      · unfold Apart at hB
        rw [inRange_iff g.b0, toNat_add_ofNat _ _ (by omega)] at hx
        omega
      · exact hW i hi hx
    · rw [inRange_iff hnw] at hq
      have := notN (q.toNat - a.toNat) (by omega)
      rw [show a + BitVec.ofNat 64 (q.toNat - a.toNat) = q by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
      exact this hx
  -- a block of this run off the old block
  have keepB : ∀ (a : BitVec 64) (N : Nat), Blk m.dmem d1.dmem a N → 0 < N → Apart a N (fw m d1.dmem 24) (n * 24) →
      (∀ i < N, d2.dmem.get? (a + BitVec.ofNat 64 i) = d1.dmem.get? (a + BitVec.ofNat 64 i)) ∧
        Apart a N (fw m d2.dmem 24) (nc * 24) ∧ live d2.dmem a = live d1.dmem a ∧ Blk m.dmem d2.dmem a N := by
    intro a N hb hN hO
    have ho := blk_out hpre hb hN
    have hnw := hb.nw
    unfold NoWrap at hnw
    obtain ⟨k1, k2⟩ := keepR a N hb.map hb.nw hO hb.rg (fun i hi hx => by
        rw [inRange_iff (by rw [G_off, frame_nat hBn (by omega)]; omega), G_off, frame_nat hBn (by omega),
          toNat_add_ofNat _ _ (by omega)] at hx
        omega_only [hx, ho, hi, g.hB, g.hW, g.sp, hSX])
      fun i hi hx => by
        have := hWg _ hx
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega_only [this, ho, hi, hG, g.hW, g.sp, hSX]
    have a0 : (d1.dmem.get? a).isSome := by
      have := hb.map 0 hN; rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have hlva : live d2.dmem a = live d1.dmem a := mv11 a (fun _ hx => by
        have := hO; unfold Apart at this
        subst hx; omega) fun hx => by
      have := k2 hN
      unfold Apart at this
      subst hx
      have := mv1
      omega
    exact ⟨k1, k2 hN, hlva, ⟨hb.ne, hb.nw, fun i hi => by rw [k1 i hi]; exact hb.map i hi, hb.rg, hb.fresh,
      hlva.trans hb.lv⟩⟩
  -- the frame past `G + 32`
  have frK : ∀ o, 32 ≤ o → o + 8 ≤ 1152 → fw m d2.dmem o = fw m d1.dmem o := fun o h1 h2 => by
    have e := fun j (hj : j < 8) => frame_word_nat hBn (o := o) h2 hj
    refine word_congr fun j hj => hf _ fun hx => ?_
    have hj' := e j hj
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by rw [G_off, frame_nat hBn (by omega)]; omega), G_off, frame_nat hBn (by omega), hj'] at hx
      omega
    · rw [inRange_iff lnw, hj'] at hx
      omega_only [hx, hlo, h2, hj, g.hB, g.hW, g.sp, hSX]
    · refine hMv.not_new ?_ ?_ hx
      · have := hBm (16 + o + j) (by omega)
        rwa [G_off, ← add_ofNat_add, show o + 16 + j = 16 + o + j by omega]
      · intro hx'
        rw [inRange_iff lnw, hj'] at hx'
        omega_only [hx', hlo, h2, hj, g.hB, g.hW, g.sp, hSX]
    · rw [inRange_iff g.b0, hj'] at hx
      omega_only [hx, h2, hj, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]
    · have := hWg _ hx
      rw [hj'] at this
      omega_only [this, h2, hj, hG, g.hB, g.sp]
  have hn16 : (fw m d2.dmem 16).toNat = nc := by rw [h16]; exact tnl (by omega)
  have hmn : ∀ q, (m.dmem.get? q).isSome → ¬InRange (fw m d2.dmem 24) (nc * 24) q := fun q hq =>
    hMv.not_new (hfx.cf.kept q hq) (mapOld q hq)
  have hpos0 : 0 < n * 24 := by omega
  have hL0 : (fw m d1.dmem 24 + BitVec.ofNat 64 0) = fw m d1.dmem 24 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have inOld0 : InRange (fw m d1.dmem 24) (n * 24) (fw m d1.dmem 24) := by
    have := inRange_add hlb.nw hpos0; rwa [hL0] at this
  have inNew0 : InRange (fw m d2.dmem 24) (nc * 24) (fw m d2.dmem 24) := by
    have := inRange_add mv2 (show 0 < nc * 24 by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  -- the headers copied
  have hdr : ∀ t < n, ∀ o < 24, d2.dmem.get? (fw m d2.dmem 24 + BitVec.ofNat 64 (24 * t + o)) =
      d1.dmem.get? (fw m d1.dmem 24 + BitVec.ofNat 64 (24 * t + o)) := fun t ht o ho =>
    mv6 _ (by rw [Nat.min_def]; split <;> omega)
  have hlvP : ∀ t < n, lvP d2.dmem (fw m d2.dmem 24) t = lvP d1.dmem (fw m d1.dmem 24) t := fun t ht =>
    word_move (hlb.map.shift (by omega)) fun j hj => by
      rw [← add_ofNat_add, ← add_ofNat_add, Nat.add_assoc]; exact hdr t ht _ (by omega)
  have aO : ∀ {a : BitVec 64} {N : Nat}, Apart (fw m d1.dmem 24) (24 * (fw m d1.dmem 16).toNat) a N →
      Apart a N (fw m d1.dmem 24) (n * 24) := fun h' => by rw [hc, Nat.mul_comm] at h'; exact h'.symm
  have kb := fun t (ht : t < n) => keepB _ _ (hL.lv t ht).blk
    (by have := Nat.two_pow_pos ((argsOf m).ld - t); omega) (aO (hL.apL t ht))
  have kc := keepB _ _ hL.cB (by have := (cwN hpre).c0; unfold Args.cwCap; omega)
    (by have := hL.apC; rw [hc, Nat.mul_comm 24 n] at this; exact this)
  have kp := keepB _ _ h.pb (by have := Nat.two_pow_pos ((argsOf m).ld - n); omega) (aO h.pL)
  have f40 := frK 40 (by omega) (by omega)
  have f120 := frK 120 (by omega) (by omega)
  have hkm1 := hfx.cf.kept
  have hlv2 : ∀ q, (m.dmem.get? q).isSome → live d2.dmem q = live m.dmem q := fun q hq =>
    (mv11 q (fun _ e => mapOld q hq (e ▸ inOld0)) fun e => hmn q hq (e ▸ inNew0)).trans (hfx.lv q hq)
  have hfr : SameOutside m.dmem d2.dmem (Xf SX m) := (hfx.fr.trans hf).mono fun q hq => by
    rcases hq with hq | hq | hq | hq | hq | hq
    · exact hq
    · refine .inl ((inW hpre (by omega)).mpr ?_)
      rw [inRange_iff (by rw [G_off, frame_nat hBn (by omega)]; omega), G_off, frame_nat hBn (by omega)] at hq
      omega_only [hq, g.hB, g.hW, g.sp, hSX]
    · exact .inr (.inr (oldF q hq))
    · right; right
      cases e : m.dmem.get? q with
      | none => rfl
      | some v => exact absurd hq (hmn q (by rw [e]; rfl))
    · exact .inr (.inl hq)
    · have := hWg q hq
      exact .inl ((inW hpre (by omega)).mpr ⟨this.1, by omega_only [this, hG, g.hW, g.sp]⟩)
  have hcf2 : CallFrame m (G m) (ws m) d2 := ⟨fun p hp => by
      have ho : 1080 ≤ p.1 ∧ p.1 + 8 ≤ 1152 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact (frK p.1 (by omega) ho.2).trans (hfx.cf.words p hp), hdf.trans hfx.cf.df, hk2⟩
  have hlb2 : Blk m.dmem d2.dmem (fw m d2.dmem 24) (24 * (fw m d2.dmem 16).toNat) := by
    rw [hn16, Nat.mul_comm]
    refine ⟨mv1, mv2, mv3, mv4, fun i hi => ?_, mv9⟩
    by_cases hx : InRange (fw m d1.dmem 24) (n * 24) (fw m d2.dmem 24 + BitVec.ofNat 64 i)
    · exact oldF _ hx
    · cases e : m.dmem.get? (fw m d2.dmem 24 + BitVec.ofNat 64 i) with
      | none => rfl
      | some v =>
        have := hkm1 _ (by rw [e]; rfl)
        rw [mv7 i hi hx] at this
        exact absurd this (by decide)
  have hLv2 : LvAt SX m n d2 := by
    refine ⟨⟨hcf2, hfr, hlv2, ?_, ?_, fun r => hrg (hfx.rg r)⟩, hn1, hL.nle, by rw [hn16]; omega,
      by rw [hn16]; exact hnc2, hlb2, ?_,
      fun t ht => ?_, fun t ht => ?_, fun t u htu hu => ?_, fun t ht => ?_, ?_, ?_, ?_, fun i hi => ?_, ?_,
      fun t ht => ?_, ?_⟩
    · rw [frK 192 (by omega) (by omega)]; exact hfx.w192
    · rw [frK 280 (by omega) (by omega)]; exact hfx.w280
    · rw [frK 32 (by omega) (by omega)]; exact hL.len
    · exact (hL.lv t ht).of_eq (hlb.map.shift (by omega)) (hdr t ht) (kb t ht).1 (kb t ht).2.2.1
    · rw [hlvP t ht, hn16, Nat.mul_comm]; exact (kb t ht).2.1.symm
    · rw [hlvP t (by omega), hlvP u hu]; exact hL.apP t u htu hu
    · rw [hlvP t ht]; exact hL.lt t ht
    · rw [frK 96 (by omega) (by omega)]; exact hL.ci
    · rw [frK 88 (by omega) (by omega)]; exact hL.cl
    · rw [f40]; exact kc.2.2.2
    · rw [f40, ← hL.cw i hi]
      exact word_congr fun j hj => by
        rw [← add_ofNat_add]
        exact kc.1 _ (by have := (cwN hpre).it; unfold Args.cwCap; unfold Args.items at *; omega)
    · rw [f40, hn16, Nat.mul_comm 24 nc]; exact kc.2.1
    · rw [f40, hlvP t ht]; exact hL.apCL t ht
    · rw [frK 272 (by omega) (by omega)]; exact hL.lw
  refine ⟨⟨hLv2, h.nld, ?_, ?_, ?_, ?_, fun t ht => ?_, ?_, ?_⟩, fun u hu j hj => ?_, by rw [hn16]; exact hnc⟩
  · rw [frK 112 (by omega) (by omega)]; exact h.w112
  · rw [frK 128 (by omega) (by omega)]; exact h.w128
  · rw [f120]; exact kp.2.2.2
  · rw [f120, hn16, Nat.mul_comm]; exact kp.2.1.symm
  · rw [f120, hlvP t ht]; exact h.pP t ht
  · rw [f40, f120]; exact h.pC
  · rw [f120]; exact h.plt
  · rw [f120, ← hnd u hu j hj]
    exact word_congr fun i hi => by rw [← add_ofNat_add]; exact kp.1 _ (by omega)

end

end

end X86.Pilot.WhirCommit
