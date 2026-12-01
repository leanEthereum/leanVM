module

public import X86.Pilot.WhirCommitPCKit

/-!
# `stable_pcs::whir::commit_words`: a write in the frame keeps the outer loop's data

`frameKeep`: a change only in ranges of region 0 (offsets from `B0`) below the hasher's state and off `NFix`'s frame
words (`limOk`, decided) keeps `NFix`, the rows written and the registry; the blocks lie outside the window
(`blk_out`), fresh against the entry's data memory.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- Region-0 ranges below the hasher's state, off `NFix`'s frame words. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => decide (p.2.2 ≤ 880) && ([176, 184, 64, 272, 288, 16, 24, 32] : List Nat).all
    fun o => decide (p.2.2 ≤ o + 16) || decide (o + 24 ≤ p.2.1)

section
variable [XHostV] [AllocModel]

/-- A block fresh against the entry lies outside the window. -/
theorem blk_out {SX : Nat} {m : MachineData} (hpre : Pre SX m) {d : DataMem} {p : BitVec 64} {n : Nat}
    (hb : Blk m.dmem d p n) (hn : 0 < n) :
    p.toNat + n ≤ (W SX m).toNat ∨ (W SX m).toNat + (SX + 1152) ≤ p.toNat :=
  fresh_apart hpre.wMap hpre.wNw hb.fresh (by omega) hn

/-- **A change in the frame** keeps `NFix`, the rows written and the registry. -/
theorem frameKeep {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d d' : DataMem}
    (hn : NFix m d) {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d'
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2))
    (hk : Kept d d') (hl : limOk lim = true) :
    NFix m d' ∧ (∀ i, i < (argsOf m).ld → RowsAt (argsOf m).ld d (fw m d 24) i →
      RowsAt (argsOf m).ld d' (fw m d' 24) i) ∧ ∀ q, live d' q = live d q := by
  have g := geo hpre h16
  obtain ⟨-, hBn⟩ := frame_ok hpre h16 (Kept.refl m.dmem)
  have inL : ∀ q : BitVec 64, (∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) →
      (W SX m).toNat ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 880 := fun q ⟨p, hp, h1, h2⟩ => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega_only [h1, h2, this.1, g.hB, g.hW, g.sp, h16]
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    have := inL _ hx
    rw [e] at this
    omega_only [this, hi, g.w0, g.wG, g.hB, g.hW, g.sp, h16]
  have blkX : ∀ (p : BitVec 64) (n : Nat), Blk m.dmem d p n → 0 < n → ∀ i < n,
      ¬(∃ q ∈ lim, (B0 m).toNat + q.2.1 ≤ (p + BitVec.ofNat 64 i).toNat ∧
        (p + BitVec.ofNat 64 i).toNat < (B0 m).toNat + q.2.2) := fun p n hb hn0 i hi hx => by
    have ho := blk_out hpre hb hn0
    have hnw := hb.nw
    unfold NoWrap at hnw
    have := inL _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega_only [this, ho, hi, g.hB, g.hW, g.sp, h16]
  have hw : ∀ o, nfO o → ∀ j < 8, ¬(∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ (G m + BitVec.ofNat 64 o +
      BitVec.ofNat 64 j).toNat ∧ (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat < (B0 m).toNat + p.2.2) :=
    fun o ho j hj ⟨p, hp, h1, h2⟩ => by
      have hol : o + 8 ≤ 1152 := by unfold nfO at ho; omega
      rw [frame_word_nat hBn hol hj] at h1 h2
      have := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.or_eq_true,
        Bool.and_true] at this
      unfold nfO at ho
      omega
  have h24 : fw m d' 24 = fw m d 24 := fw_keep hf (hw 24 (by unfold nfO; omega))
  refine ⟨hn.keep hf hk hlv hw fun i hi => blkX _ _ hn.lb (by have := Nat.two_pow_pos (argsOf m).ld; omega) i hi,
    fun i hi hr => ?_, hlv⟩
  rw [h24]
  refine hr.keep hf (fun o ho j hj hx => ?_) hi
  have h0 : nRows (argsOf m).ld ≠ 0 := by omega
  obtain ⟨hR, hle, -⟩ := hn.rows h0
  exact blkX _ _ hR (by omega) (o + j) (by omega) (by simpa only [add_ofNat_add] using hx)

end

end

end X86.Pilot.WhirCommit
