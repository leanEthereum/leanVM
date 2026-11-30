module

public import X86.Pilot.ExecScalarsReadCells

/-!
# `cpu::execute::execute_scalars`: `Mem::read`'s effect, the decoded `Mem`

`dec`: the `Mem` decoded after the call is the model's `MemW.read`'s. The cells by `cell_m'`, `used` from `at`'s, the
counts, the links, `chains` and `edges` as at the entry (`Post`'s frame), the unwritten reads as at the entry for a
cell already `Written` (`RdEq`), else with the cell pushed (`Pushed`).
-/

namespace X86.Pilot.ExecScalarsRead

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCongr

@[expose] public section

theorem memW_eq {a b : MemW} (h1 : a.cell = b.cell) (h2 : a.used = b.used) (h3 : a.counts = b.counts)
    (h4 : a.links = b.links) (h5 : a.chains = b.chains) (h6 : a.nch = b.nch) (h7 : a.edges = b.edges)
    (h8 : a.ned = b.ned) (h9 : a.unread = b.unread) : a = b := by
  cases a
  cases b
  simp only [MemW.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem upd_st {f : Nat → CellW} {c : Nat} (h : (f c).st = 2) : upd f c { f c with st := 2 } = f := by
  funext j
  unfold upd
  by_cases e : j = c
  · subst e
    simp only [↓reduceIte]
    rcases hf : f j with ⟨w, k, s⟩
    rw [hf] at h
    simp only at h
    subst h
    rfl
  · simp only [e, ↓reduceIte]

variable [AllocModel] {m m' : MachineData} {d d0 : DataMem}

namespace Cx

variable (hc : Cx m m' d d0)
include hc

/-- **A block of the links, `chains` or `edges`** as at the entry. -/
theorem blk_agree {k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {b : BitVec 64 × Nat}
    (hb : (memBlocks m.dmem (reg m .rdi))[lenAt m.dmem (reg m .rdi) + k]? = some b) : Agree m.dmem m'.dmem b.1 b.2 :=
  fun i hi => hc.blk_m hk1 hk3 hb (inRange_add (hc.inv.own b (List.mem_of_getElem? hb) (by omega)).2 hi)

theorem hdr_agree {o n : Nat} (h24 : 24 ≤ o) (hn : o + n ≤ 104 ∨ (136 ≤ o ∧ o + n ≤ 144)) :
    Agree m.dmem m'.dmem (at' (reg m .rdi) o) n := fun i hi => by
  unfold at'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hc.hdr_m (by omega) (by omega) (by omega)

/-- A vector's block among the links, `chains` and `edges`: its first `len` elements as at the entry. -/
theorem vec_agree {o e k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hv : VecAt m.dmem (at' (reg m .rdi) o) e)
    (hb : (memBlocks m.dmem (reg m .rdi))[lenAt m.dmem (reg m .rdi) + k]? = some (vblk m.dmem (at' (reg m .rdi) o) e)) :
    Agree m.dmem m'.dmem (ptrAt m.dmem (at' (reg m .rdi) o)) (e * lenAt m.dmem (at' (reg m .rdi) o)) := fun i hi => by
  have hle := hv.le
  have hc0 : capAt m.dmem (at' (reg m .rdi) o) ≠ 0 := fun h0 => by
    rw [h0] at hle
    have : lenAt m.dmem (at' (reg m .rdi) o) = 0 := by omega
    rw [this] at hi
    omega
  have hm : e * lenAt m.dmem (at' (reg m .rdi) o) ≤ capAt m.dmem (at' (reg m .rdi) o) * e := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hle
  refine hc.blk_agree hk1 hk3 hb i ?_
  show i < blkAt _ _ _
  unfold blkAt
  simp only [hc0, ↓reduceIte]
  omega

theorem ptr_o {o : Nat} (h24 : 24 ≤ o) (ho : o + 24 ≤ 104) :
    ptrAt m'.dmem (at' (reg m .rdi) o) = ptrAt m.dmem (at' (reg m .rdi) o) :=
  Agree.atR (hc.hdr_agree h24 (.inl ho)) (o := 8) (by omega)

theorem len_o {o : Nat} (h24 : 24 ≤ o) (ho : o + 24 ≤ 104) :
    lenAt m'.dmem (at' (reg m .rdi) o) = lenAt m.dmem (at' (reg m .rdi) o) := by
  unfold lenAt
  rw [Agree.atR (hc.hdr_agree h24 (.inl ho)) (o := 16) (by omega)]

/-- The unwritten reads, the cell already `Written`. -/
theorem unread_w (hw : wordN d (ReadOwn.cellOf m d + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2) :
    (memOf m'.dmem (reg m .rdi)).unread = (memOf m.dmem (reg m .rdi)).unread := by
  rw [hc.x.wr hw]
  show u32s d (ptrAt d (at' (reg m .rdi) 104)) (lenAt d (at' (reg m .rdi) 104)) =
    u32s m.dmem (ptrAt m.dmem (at' (reg m .rdi) 104)) (lenAt m.dmem (at' (reg m .rdi) 104))
  have hA : Agree m.dmem d (at' (reg m .rdi) 104) 24 := fun i hi => hc.x.rd.hd i hi
  have hp : ptrAt d (at' (reg m .rdi) 104) = ptrAt m.dmem (at' (reg m .rdi) 104) := Agree.atR hA (o := 8) (by decide)
  have hl : lenAt d (at' (reg m .rdi) 104) = lenAt m.dmem (at' (reg m .rdi) 104) := by
    unfold lenAt
    rw [Agree.atR hA (o := 16) (by decide)]
  rw [hp, hl]
  refine u32s_congr fun i hi => ?_
  have hle := hc.inv.unread.le
  have hc0 : capAt m.dmem (at' (reg m .rdi) 104) ≠ 0 := by omega
  refine hc.x.rd.el i ?_
  show i < blkAt m.dmem (at' (reg m .rdi) 104) 4
  unfold blkAt
  simp only [hc0, ↓reduceIte]
  omega

/-- The unwritten reads, the cell not `Written`: the cell pushed. -/
theorem unread_nw (hw : ¬wordN d (ReadOwn.cellOf m d + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2) :
    (memOf m'.dmem (reg m .rdi)).unread = (memOf m.dmem (reg m .rdi)).unread ++ [(reg m .rsi).toNat] := by
  obtain ⟨-, hl, he, hlast⟩ := hc.x.nw hw
  show u32s m'.dmem (ptrAt m'.dmem (at' (reg m .rdi) 104)) (lenAt m'.dmem (at' (reg m .rdi) 104)) =
    u32s m.dmem (ptrAt m.dmem (at' (reg m .rdi) 104)) (lenAt m.dmem (at' (reg m .rdi) 104)) ++ [(reg m .rsi).toNat]
  have hl' : lenAt m'.dmem (at' (reg m .rdi) 104) = lenAt m.dmem (at' (reg m .rdi) 104) + 1 := hl
  rw [hl']
  unfold u32s
  rw [List.range_succ, List.map_append]
  congr 1
  · exact List.map_congr_left fun i hi => congrArg BitVec.toNat (he i (List.mem_range.mp hi))
  · show [(ReadOwn.u32At m'.dmem (ptrAt m'.dmem (ReadOwn.RV m)) (lenAt m.dmem (ReadOwn.RV m))).toNat] = _
    rw [hlast, hc.c_eq, BitVec.toNat_ofNat]
    have := hc.pre.2.1
    rw [Nat.mod_eq_of_lt (by omega)]

/-- The cell's state in the model is its state byte in `d`. -/
theorem st_iff : ((memOf m.dmem (reg m .rdi)).cell (reg m .rsi).toNat).st = 2 ↔
    wordN d (ReadOwn.cellOf m d + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2 := by
  rw [← hc.cell_dm]
  simp only [hc.lt, ↓reduceIte]
  unfold ReadOwn.cellOf ReadOwn.MOf
  rw [hc.c_eq]
  show (wordN d (cellAddr d (reg m .rdi) (reg m .rsi).toNat + BitVec.ofNat 64 20) 1).toNat = 2 ↔ _
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [h]
    rfl
  · intro h
    rw [h]
    rfl

/-- **The decoded `Mem` after** is the model's read's. -/
theorem dec : memOf m'.dmem (reg m .rdi) = ((memOf m.dmem (reg m .rdi)).read (reg m .rsi).toNat).2 := by
  have hu : (memOf m'.dmem (reg m .rdi)).used =
      max (memOf m.dmem (reg m .rdi)).used ((reg m .rsi).toNat + 1) := by
    show usedAt m'.dmem (reg m .rdi) = max (usedAt m.dmem (reg m .rdi)) ((reg m .rsi).toNat + 1)
    rw [hc.used_m', ← hc.c_eq]
    exact hc.x.af.used
  have hcn : (memOf m'.dmem (reg m .rdi)).counts = (memOf m.dmem (reg m .rdi)).counts := by
    show u32 m'.dmem (at' (reg m .rdi) 136) = u32 m.dmem (at' (reg m .rdi) 136)
    unfold u32
    rw [Agree.wdN (hc.hdr_agree (o := 136) (n := 4) (by decide) (.inr (by decide))) (Nat.le_refl 4)]
  have hlk : (memOf m'.dmem (reg m .rdi)).links = (memOf m.dmem (reg m .rdi)).links :=
    mapOf_congr (hc.hdr_agree (by decide) (.inl (by decide))) (hc.blk_agree (by decide) (by decide) (mb_lk _ _))
  have hch : (memOf m'.dmem (reg m .rdi)).chains = (memOf m.dmem (reg m .rdi)).chains := by
    show pairAt _ (ptrAt _ _) (lenAt _ _) = pairAt _ (ptrAt _ _) (lenAt _ _)
    rw [hc.ptr_o (o := 56) (by decide) (by decide), hc.len_o (o := 56) (by decide) (by decide)]
    funext i
    exact pairAt_congr (hc.vec_agree (by decide) (by decide) hc.inv.chains (mb_ch _ _)) i
  have hnc : (memOf m'.dmem (reg m .rdi)).nch = (memOf m.dmem (reg m .rdi)).nch :=
    hc.len_o (o := 56) (by decide) (by decide)
  have hed : (memOf m'.dmem (reg m .rdi)).edges = (memOf m.dmem (reg m .rdi)).edges := by
    show pairAt _ (ptrAt _ _) (lenAt _ _) = pairAt _ (ptrAt _ _) (lenAt _ _)
    rw [hc.ptr_o (o := 80) (by decide) (by decide), hc.len_o (o := 80) (by decide) (by decide)]
    funext i
    exact pairAt_congr (hc.vec_agree (by decide) (by decide) hc.inv.edges (mb_ed _ _)) i
  have hne : (memOf m'.dmem (reg m .rdi)).ned = (memOf m.dmem (reg m .rdi)).ned :=
    hc.len_o (o := 80) (by decide) (by decide)
  by_cases hw : wordN d (ReadOwn.cellOf m d + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2
  · have hs := (hc.st_iff).mpr hw
    have e : (memOf m.dmem (reg m .rdi)).read (reg m .rsi).toNat =
        (((memOf m.dmem (reg m .rdi)).cell (reg m .rsi).toNat).w,
          (memOf m.dmem (reg m .rdi)).ensure (reg m .rsi).toNat) := by
      unfold MemW.read MemW.ensure
      simp only [hs, ↓reduceIte]
    rw [e]
    refine memW_eq ?_ hu hcn hlk hch hnc hed hne (hc.unread_w hw)
    funext c'
    rw [hc.cell_m', upd_st hs]
    rfl
  · have hs : ¬((memOf m.dmem (reg m .rdi)).cell (reg m .rsi).toNat).st = 2 := fun h => hw ((hc.st_iff).mp h)
    unfold MemW.read MemW.ensure MemW.setCell
    simp only [hs, ↓reduceIte]
    refine memW_eq ?_ hu hcn hlk hch hnc hed hne (hc.unread_nw hw)
    funext c'
    exact hc.cell_m' c'

end Cx

end

end X86.Pilot.ExecScalarsRead
