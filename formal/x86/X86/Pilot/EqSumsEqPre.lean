module

public import X86.Pilot.EqSumsKit

/-!
# `multilinear::eq_sums`: `eq_table`'s precondition at its calls

`eqPre`: at a call (RSP at `B + 8`, the output slot at `B + o` in the frame, the point's coordinates `off..off + n'`
in RSI and RDX), memory changed only in `Fx` since the entry, `EqTab.Pre D` holds: its window and the slot are parts
of ours, the three tables `Tb`'s.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- A word of a range kept by a change confined to `Fx`. -/
theorem fx_word {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} (hf : SameOutside m.dmem d (Fx D m))
    {a : BitVec 64} {n o : Nat} (hm : Mapped m.dmem a n) (hn : NoWrap a n)
    (hw : Apart a n (W (fr D) m) (stack + fr D + 8)) (hg : Apart a n base size) (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_keep hf (fun _ hi => (fx_keep hs hm hn hw hg hi).1) ho

omit [XHostV] in
/-- The numbers of a call of `eq_table` over `n' ≤ 48` coordinates. -/
theorem eq_nums {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {n' : Nat} (h48 : n' ≤ 48) :
    EqTab.Z D n' ≤ (B m).toNat + 8 ∧ (W (fr D) m).toNat ≤ (B m).toNat + 8 - EqTab.Z D n' ∧
      (B m).toNat + 336 = (rspOf m).toNat + 8 ∧ (B m).toNat % 16 = ((rspOf m).toNat + 8) % 16 := by
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hz : EqTab.Z D n' = 112 * (n' / 10) + stack + D + 176 := rfl
  have e := fr_eq D
  have : n' / 10 ≤ 4 := by omega
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **`eq_table`'s precondition at a call.** -/
theorem eqPre {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (Fx D m)) (hsp : rspOf d = B m + n64 8) {o off n' : Nat} (ho1 : 104 ≤ o)
    (ho2 : o + 24 ≤ 152) (hdi : reg d .rdi = B m + n64 o) (hsi : reg d .rsi = pP m + n64 (16 * off))
    (hdx : reg d .rdx = n64 n') (hn : off + n' ≤ nOf m) (h48 : n' ≤ 48) (hdf : d.df = false) : EqTab.Pre D d := by
  have hs := hpre.stk
  obtain ⟨hz, hzW, h336, hal⟩ := eq_nums hs h48
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have hnd : EqTableSerial.nOf d = n' := by
    unfold EqTableSerial.nOf
    rw [hdx, n64, BitVec.toNat_ofNat]
    omega
  have hB8 : (B m + n64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hK : (EqTab.K D d).toNat = (B m).toNat + 8 - EqTab.Z D n' := by
    unfold EqTab.K
    rw [hnd, hsp, toNat_below (by rw [hB8]; exact hz), hB8]
  have hO : (EqTableSerial.outOf d).toNat = (B m).toNat + o := by
    show (reg d .rdi).toNat = _
    rw [hdi, n64, toNat_add_ofNat _ _ (by omega)]
  have hR : EqTableSerial.rP d = pP m + n64 (16 * off) := hsi
  have pN := hpre.pN
  unfold NoWrap at pN
  have hRn : (pP m + n64 (16 * off)).toNat = (pP m).toNat + 16 * off ∨
      ((pP m + n64 (16 * off)).toNat = 0 ∧ (pP m).toNat + 16 * off = 2 ^ 64 ∧ n' = 0) := by
    have := hpre.n58
    rcases Nat.lt_or_ge ((pP m).toNat + 16 * off) (2 ^ 64) with h | h
    · exact .inl (toNat_add_ofNat _ _ h)
    · refine .inr ⟨?_, by omega, by omega⟩
      rw [BitVec.toNat_add, n64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
        show (pP m).toNat + 16 * off = 2 ^ 64 by omega, Nat.mod_self]
  have pW := hpre.pW
  have gw := hs.wG
  unfold Apart at pW gw
  obtain ⟨kM, kN⟩ := win_part hs hk (b := EqTab.K D d) (n := EqTab.Z D (EqTableSerial.nOf d) + 8)
    (by rw [hK]; exact hzW) (by rw [hK, hnd]; omega_only [hz, hB, h336])
  obtain ⟨oM, oN⟩ := win_part hs hk (b := EqTableSerial.outOf d) (n := 24) (by rw [hO]; omega_only [hzW, hz, ho1])
    (by rw [hO]; omega_only [h336, ho2])
  have tbl : ∀ {t : BitVec 64}, Tb D m t → EqTab.Tbl D d t := fun {t} ht => by
    have hw := ht.win
    unfold Apart at hw
    refine ⟨ht.map.of_kept hk, ht.nw, ht.al, ?_, ?_, ?_, ht.g, ?_⟩
    · have := fx_word hs hf ht.map ht.nw ht.win ht.g (o := 0) (by decide)
      rw [BitVec.add_zero] at this
      exact this.trans ht.w0
    · exact (fx_word hs hf ht.map ht.nw ht.win ht.g (o := 8) (by decide)).trans ht.w1
    · unfold Apart; rw [hK, hnd]; omega_only [hw, hzW, hz, hB, hW, hsp0, h336, fr_eq D]
    · unfold Apart; rw [hO]; omega_only [hw, hB, hW, h336, hsp0, ho1, ho2, fr_eq D]
  refine ⟨?_, ?_, kM, kN, ?_, ?_, oM, oN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tbl hpre.t1, tbl hpre.t2, tbl hpre.t3, hdf,
    hpre.z32⟩
  · rw [hnd, hsp, hB8]; exact hz
  · rw [hsp, hB8]; have := hpre.al; omega
  · unfold Apart; rw [hK, hnd]; omega_only [gw, hzW, hz, hW, hsp0, hB, h336]
  · rw [hnd]; omega
  · unfold Apart; rw [hK, hO, hnd]; omega_only [hz, ho1]
  · unfold Apart; rw [hO]; omega_only [gw, hzW, hz, hW, h336, hsp0, hB, ho1, ho2, fr_eq D]
  · rw [hR, hnd]
    rcases hRn with hRn | ⟨-, -, h0⟩
    · exact mapped_sub (hpre.pM.of_kept hk) hpre.pN (by rw [hRn]; omega) (by rw [hRn]; omega)
    · intro i hi; omega
  · rw [hR, hnd]; unfold NoWrap; rcases hRn with hRn | ⟨hRn, -⟩ <;> rw [hRn] <;> omega
  · unfold Apart; rw [hR, hK, hnd]; omega_only [hRn, pW, hzW, hz, hW, hsp0, hB, hn, h336]
  · have pG := hpre.pG
    have bg := base_nw (self := ‹AllocModel›)
    unfold Apart at pG ⊢
    unfold NoWrap at bg
    rw [hR, hnd]
    omega_only [hRn, pG, bg, hn]
  · unfold Apart; rw [hR, hO, hnd]; omega_only [hRn, pW, hzW, hz, hW, h336, hsp0, hB, hn, ho1, ho2, fr_eq D]

end

end

end X86.Pilot.EqSums
