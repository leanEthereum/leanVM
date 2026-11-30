module

public import X86.Pilot.GetOrInsertRLoop

/-!
# `cpu::hints::WordMap::get_or_insert`'s rehash, the end

From `RC n` at 93 to `AtFin` at the final `slot` call: the old block freed when `cap ≠ 0` (`free`), then the frame's
words back in registers (`w99`, `wF`). `atFin_of` gives `AtFin` from what the end keeps.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- What the end writes: the old table, the registry, the stack below the return address. -/
def XE (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (ptrW m) (24 * nOf m) q ∨ InRange base size q ∨ InRange (WR 160 m) (stack + 192) q

omit [AllocModel] in
theorem nn_gr {m : MachineData} (hg : grOf m) : nnOf m = szOf m := by
  unfold nnOf n1 szOf
  simp only [show grows (nOf m) (lenOf m) from hg, ↓reduceIte]

omit [AllocModel] in
theorem tbl1_gr {m : MachineData} (hg : grOf m) :
    tbl1 (tOf m) (nOf m) (lenOf m) = rehashT (tOf m) (szOf m) (nOf m) := by
  unfold tbl1 szOf
  simp only [show grows (nOf m) (lenOf m) from hg, ↓reduceIte]

/-- **`AtFin` from the end**: `RC n` at `d0`, memory changed only in the old table, the registry and the stack, the
registry as `Blk` says, the frame's words, the registers loaded. -/
theorem atFin_of {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 d : MachineData} (hR : RC m Q (nOf m) d0)
    (hf : SameOutside d0.dmem d.dmem (XE m))
    (hk : ∀ q, ¬InRange (ptrW m) (24 * nOf m) q → (d0.dmem.get? q).isSome → (d.dmem.get? q).isSome)
    (hdf : d.df = m.df) (hw : WordsAt d.dmem (G m) (ws m))
    (hlive : live d.dmem Q = some (24 * szOf m) ∧
      (nOf m ≠ 0 → live d.dmem (ptrW m) = none ∧ ∀ i < 24 * nOf m, d.dmem.get? (ptrW m + BitVec.ofNat 64 i) = none) ∧
      ∀ q, q ≠ Q → (nOf m = 0 ∨ q ≠ ptrW m) → live d.dmem q = live m.dmem q)
    (hdi : reg d .rdi = Q) (hsi : reg d .rsi = BitVec.ofNat 64 (szOf m)) (hdx : reg d .rdx = keyOf m)
    (hbp : reg d .rbp = keyOf m) (h12 : reg d .r12 = Q) (h13 : reg d .r13 = BitVec.ofNat 64 (szOf m))
    (hbx : reg d .rbx = valOf m) (h14 : reg d .r14 = selfOf m) (h15 : reg d .r15 = lenW m)
    (hsp : rspOf d = G m + BitVec.ofNat 64 8) : AtFin m Q d := by
  have N := nq_of hpre hR.fresh
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have qnw := N.qnw
  have qW := N.qW
  have qh := N.qh
  have qG := N.qG
  have hnw := N.hnw
  have hW := N.hW
  have hG := N.hG
  have bnw := N.bnw
  have hg := hR.gr
  have hnn := nn_gr hg
  -- the old table apart from the new block and the header
  have hPQ : ∀ q, InRange (ptrW m) (24 * nOf m) q → ¬InRange Q (24 * szOf m) q ∧ ¬InRange (selfOf m) 32 q :=
    fun q hq => by
      have hn : nOf m ≠ 0 := by intro h; rw [h] at hq; unfold InRange at hq; omega
      have O := no_of hpre hR.fresh hn
      have pnw := O.pnw
      have pQ := O.pQ
      have ph := O.ph
      rw [inRange_iff (by omega)] at hq
      exact ⟨fun hx => by rw [inRange_iff (by omega)] at hx; omega,
        fun hx => by rw [inRange_iff (by omega)] at hx; omega⟩
  have hQX : ∀ j < 24 * szOf m, ¬XE m (Q + BitVec.ofNat 64 j) := fun j hj hx => by
    have hin : InRange Q (24 * szOf m) (Q + BitVec.ofNat 64 j) :=
      (inRange_iff (by omega)).mpr ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega,
        by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    rcases hx with hx | hx | hx
    · exact (hPQ _ hx).1 hin
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hHX : ∀ o, o + 8 ≤ 32 → ∀ j < 8, ¬XE m (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o ho j hj hx => by
      have ha : (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (selfOf m).toNat + o + j := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      have hin : InRange (selfOf m) 32 (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
        (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩
      rcases hx with hx | hx | hx
      · exact (hPQ _ hx).2 hin
      · rw [inRange_iff (by omega), ha] at hx; omega
      · rw [inRange_iff (by omega), ha] at hx; omega
  have hH : ∀ o, o + 8 ≤ 32 → word d.dmem (selfOf m + BitVec.ofNat 64 o) =
      word d0.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho => hf.word (hHX o ho)
  have hQk : ∀ j < 24 * szOf m, d.dmem.get? (Q + BitVec.ofNat 64 j) = d0.dmem.get? (Q + BitVec.ofNat 64 j) :=
    fun j hj => hf _ (hQX j hj)
  have hslot : ∀ j < szOf m, ∀ b < 24, ¬XE m (Q + BitVec.ofNat 64 (24 * j + b)) := fun j hj b hb =>
    hQX _ (by omega)
  have hmap : Mapped d.dmem Q (24 * szOf m) := fun j hj => by
    rw [hQk j hj]
    exact hR.fresh.2.2.1 j hj
  have hblk : Blk m d.dmem Q := by
    refine ⟨fun _ => ?_, fun h => absurd hg h⟩
    rw [hnn]
    exact ⟨⟨hR.fresh.1, hR.fresh.2.1, hmap, hR.fresh.2.2.2⟩, hlive.1, hlive.2.1, hlive.2.2⟩
  rw [← hnn] at hmap hQk hslot
  refine ⟨hdi, hnn ▸ hsi, hdx, hbp, h12, hnn ▸ h13, hbx, h14, h15, hsp, hw, hdf,
    fun q hq hs => hk q hq (hR.cf.kept q hs), ?_, (hH 8 (by decide)).trans hR.h8, ?_,
    (hH 24 (by decide)).trans hR.h24, fun j hj => ?_, fun j hj => ?_, hmap, by rw [hnn]; unfold NoWrap; omega,
    by rw [hnn]; unfold Apart; omega, by rw [hnn]; unfold Apart; omega, by rw [hnn]; unfold Apart; omega,
    hblk,
    (hR.frame.trans hf).mono fun q hq => ?_⟩
  · have e := hH 0 (by decide)
    rw [add_ofNat_zero] at e
    rw [e, hR.h0, hnn]
  · rw [hH 16 (by decide), hR.h16, hnn]
  · rw [tag_congr hf (hslot j hj)]
    exact hR.tags j (hnn ▸ hj)
  · rw [view_congr hf (hslot j hj), hR.tbl j (hnn ▸ hj), tbl1_gr hg]
  · rcases hq with (hq | hq | hq | hq) | (hq | hq | hq)
    · exact .inl hq
    · exact .inr (.inr (.inl (by rw [hnn]; exact hq)))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))

end

end

end X86.Pilot.GetOrInsert
