module

public import X86.Pilot.OSWLoopInv

/-!
# `slot_weights`: the tail jump to `free(segments)`

`tailFree`: from `FreeAt` (every segment written, the caller's registers restored, RSP at the return address),
`free`'s contract returns to the caller with `Post`: `segments`' bytes, which were not data memory at the entry,
leave data memory; the output's block and `Vec`, the registry's other entries and every other byte stay.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- At the tail jump, `free`'s window lies in ours below the return address. -/
theorem win_in {D : Nat} {m d : MachineData} (hs : Stk (fr D) m) (hsp : rspOf d = rspOf m) {q : BitVec 64}
    (h : InRange (win d) stack q) : InRange (W (fr D) m) (stack + fr D) q := by
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have hw : (win d).toNat = (rspOf m).toNat - stack := by unfold win; rw [hsp]; exact toNat_below (by omega)
  rw [inRange_iff (by omega), hw] at h
  rw [inRange_iff (by omega)]
  omega

omit [XHostV] [AllocModel] in
theorem in_blk {p : BitVec 64} {n i : Nat} (hn : NoWrap p n) (hi : i < n) : InRange p n (p + BitVec.ofNat 64 i) := by
  unfold NoWrap at hn
  show ((p + BitVec.ofNat 64 i) - p).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- **The postcondition** from `FreeAt` and `free`'s effect: bytes of `R` (none of them data memory at the entry nor
the output's) may leave data memory, the registry's other entries stay. -/
theorem post_of {D : Nat} {m d d' : MachineData} {blk p : BitVec 64} (hpre : Pre D m) (hF : FreeAt D m blk p d)
    {R : BitVec 64 → Prop} (hR : ∀ q, R q → m.dmem.get? q = none) (hRp : ∀ q, R q → ¬InRange p (16 * L m) q)
    (hso : SameOutside d.dmem d'.dmem (fun q => R q ∨ InRange base size q ∨ InRange (win d) stack q))
    (hsv : SavedOut d d' R) (hlv : ∀ q, q ≠ blk → live d'.dmem q = live d.dmem q) : Post D m d' := by
  have hs := hpre.stk
  have hM := hF.mem
  have hb := base_nw (self := ‹AllocModel›)
  have hoN := hpre.oN
  have hpN := hM.pF.1
  unfold NoWrap at hoN hpN
  have hko : ∀ o, o + 8 ≤ 24 →
      word d'.dmem (outOf m + BitVec.ofNat 64 o) = word d.dmem (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun t ht => by
      have ha : (outOf m + BitVec.ofNat 64 o).toNat = (outOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
      have hin : InRange (outOf m) 24 (outOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 t) := by
        rw [inRange_iff hpre.oN, toNat_add_ofNat _ _ (by omega), ha]
        omega
      refine hso _ fun h => ?_
      rcases h with h | h | h
      · have := mapped_in hpre.oM hin
        rw [hR _ h] at this
        exact absurd this (by decide)
      · exact apart_no hpre.oG hpre.oN hb hin h
      · exact apart_no hpre.oW hpre.oN hs.wNw hin (Nat.lt_of_lt_of_le (win_in hs hF.rsp h) (by omega))
  have hkp : ∀ q, InRange p (16 * L m) q → d'.dmem.get? q = d.dmem.get? q := fun q hq => hso q fun h => by
    rcases h with h | h | h
    · exact hRp q h hq
    · exact apart_no hM.pF.2.2.2 hM.pF.1 hb hq h
    · exact RustAlloc.not_fresh hM.pF (win_some hs (win_in hs hF.rsp h)) hq
  have hL0 : 0 < 16 * L m := by unfold L; have := Nat.one_le_two_pow (n := slotLog m); omega
  have hE0 : 0 < 16 * 2 ^ nE m := by have := Nat.one_le_two_pow (n := nE m); omega
  have hpne : p ≠ blk := fun h => by
    have := hM.pb
    unfold Apart at this
    rw [h] at this
    omega
  have hqb : ∀ q, (m.dmem.get? q).isSome → q ≠ blk := fun q h hq => by
    have h0 := hM.bF.2.1 0 hE0
    rw [BitVec.add_zero, ← hq] at h0
    rw [h0] at h
    exact absurd h (by decide)
  have h0 := hko 0 (by omega)
  rw [BitVec.add_zero] at h0
  have hp8 : word d'.dmem (outOf m + BitVec.ofNat 64 8) = p := (hko 8 (by omega)).trans hF.out.2.1
  unfold Post
  rw [hp8]
  refine ⟨h0.trans hF.out.1, (hko 16 (by omega)).trans hF.out.2.2, hM.pNz, hM.pAl,
    ⟨hM.pF.1, hM.pF.2.1, fun i hi => hsv.2.1 _ (hRp _ · (in_blk hM.pF.1 hi)) (hM.pF.2.2.1 i hi), hM.pF.2.2.2⟩,
    (hlv p hpne).trans hM.pL, fun q hq hs' => (hlv q (hqb q hs')).trans (hM.lvo q (hqb q hs') hq hs'),
    fun j hj => ?_, (hM.fr.trans hso).mono fun q hq => ?_,
    fun r hr => (hsv.1 r hr).trans (hF.cs r hr),
    fun q h => hsv.2.1 q (fun hr => by rw [hR q hr] at h; exact absurd h (by decide)) (hM.cf.kept q h),
    hsv.2.2.trans hM.cf.df⟩
  · have ht := hM.pT j hj
    rw [show c16 m (cOf m) = 1600 * (fOf m + cOf m) from rfl, valB_end] at ht
    have ha : (p + BitVec.ofNat 64 (16 * j)).toNat = p.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
    have hb8 : (p + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8).toNat = p.toNat + 16 * j + 8 := by
      rw [toNat_add_ofNat _ _ (by omega), ha]
    rw [word_congr fun t ht' => hkp _ (by rw [inRange_iff hM.pF.1, toNat_add_ofNat _ _ (by omega), ha]; omega),
      word_congr fun t ht' => hkp _ (by rw [inRange_iff hM.pF.1, toNat_add_ofNat _ _ (by omega), hb8]; omega)]
    exact ht
  · rcases hq with (h | h | h | h) | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inr (hR q h)))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl (win_in hs hF.rsp h))

/-- **The tail jump to `free(segments)`**: back to the caller with `Post`. -/
theorem tailFree (hfree : Spec (Labels.label "free") FreePre FreePost) {D : Nat} {m d : MachineData}
    {blk p : BitVec 64} (hpre : Pre D m) (hF : FreeAt D m blk p d) :
    Eventually stepX (Ret D m) ⟨d, Labels.label "free"⟩ := by
  have hs := hpre.stk
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have hM := hF.mem
  have hk := hM.cf.kept
  have hw : (win d).toNat = (rspOf m).toNat - stack := by unfold win; rw [hF.rsp]; exact toNat_below (by omega)
  obtain ⟨hwM, hwN⟩ := win_part hs (Kept.refl _) (b := win d) (n := stack + 8) (by omega) (by omega)
  have hwG : Apart (win d) (stack + 8) base size := by
    have := hs.wG
    unfold Apart at this ⊢
    omega
  have hE0 : 0 < 16 * 2 ^ nE m := by have := Nat.one_le_two_pow (n := nE m); omega
  have hbW : Apart blk (16 * 2 ^ nE m) (win d) (stack + 8) := AllocZeroed.fresh_apart hM.bF hE0 hwM (by omega) hwN
  have hP : FreePre d := ⟨⟨by rw [hF.rsp]; omega, hwM.of_kept hk, hwN, hwG, hM.cf.df.trans hs.df⟩,
    .inr ⟨16 * 2 ^ nE m, by rw [hF.rdi]; exact ⟨hM.bL, hM.bF.2.2.1, hM.bF.1, hM.bF.2.2.2, hbW⟩⟩⟩
  have hret : retOf d = retOf m := by
    have h144 := hM.cf.words (144, word m.dmem (rspOf m)) (List.mem_append.mpr (.inl (by simp [ws])))
    rw [r_add] at h144
    show Int64.ofBitVec (word d.dmem (rspOf d)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hF.rsp, h144]
  refine Eventually.bind (hfree d hP) fun st ⟨hpc, hsp, hq⟩ => .done _ ⟨hpc.trans hret, by rw [hsp, hF.rsp], ?_⟩
  obtain ⟨hq0, hq1⟩ := hq
  by_cases h0 : blk = 0
  · obtain ⟨hsame, haf, hsvo⟩ := hq0 (hF.rdi.trans h0)
    exact post_of hpre hF (R := fun _ => False) (fun _ h => h.elim) (fun _ h => h.elim) haf hsvo fun q _ => hsame q
  · have h1 := hq1 (16 * 2 ^ nE m) (by rw [hF.rdi]; exact hM.bL) (by rw [hF.rdi]; exact h0)
    rw [hF.rdi] at h1
    obtain ⟨-, -, hlv, haf, hsvo⟩ := h1
    exact post_of hpre hF (R := InRange blk (16 * 2 ^ nE m)) (fun q h => inRange_none hM.bF.2.1 h)
      (fun q h hp => apart_no hM.pb hM.pF.1 hM.bF.1 hp h) haf hsvo hlv

end

end

end X86.Pilot.OSW
