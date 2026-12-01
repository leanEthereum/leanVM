module

public import X86.Pilot.AHxBdMem
public import X86.Pilot.ExecScalarsCellCall
public import X86.Pilot.AHxLimbDefs

/-!
# `Mem::cell` called from `apply_hint`'s frame

`cellAt`: a call of `Mem::cell(out = R 208 + 72, pages, len, c)` at RSP `R 208 m`, the pages' pointer and length the
`Mem`'s header words at a reference memory `e` where the `Mem`'s facts hold (`MemAt N`), memory since changed in the
arm's window only: `MemCell.Pre` holds, and after the call the output is the decoded `Mem`'s cell `c` at `e` (in its
page, or the unwritten cell, the zero bytes at `MemCell.lab`). The `MemAt` counterpart of
`ExecScalarsCellCall.cell_call`.
-/

namespace X86.Pilot.AHxLc

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.AHxInv X86.Pilot.ExecScalarsCellCall
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`Mem::cell` from the arm's frame**: see the module doc. -/
theorem cellAt {m : MachineData} {e : DataMem} (hA : MemAt N (withMem m e) (MOf m))
    (hlab : BytesAt e MemCell.lab (List.replicate 24 0)) (hl32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32)
    (hlW : Apart MemCell.lab 24 (W N m) (stack + N + 8)) {d1 : MachineData}
    (hf : SameOutside e d1.dmem (WinN N m)) (hk : Kept e d1.dmem) (hrsp : rspOf d1 = R 208 m)
    (hdi : reg d1 .rdi = R 208 m + BitVec.ofNat 64 72) (hsi : reg d1 .rsi = word e (MOf m + BitVec.ofNat 64 8))
    (hdx : reg d1 .rdx = word e (MOf m + BitVec.ofNat 64 16)) {c : Nat} (hc : c < 2 ^ 32)
    (hcx : reg d1 .rcx = BitVec.ofNat 64 c) :
    MemCell.Pre d1 ∧ ∀ d2, MemCell.Post d1 d2 →
      cellOf d2.dmem (R 208 m + BitVec.ofNat 64 72) = (memOf e (MOf m)).cell c := by
  have geo : (W N m).toNat = (rspOf m).toNat - (stack + N) ∧ (R 208 m).toNat = (rspOf m).toNat - 208 ∧
      stack + N ≤ (rspOf m).toNat ∧ (W N m).toNat + (stack + N + 8) ≤ 2 ^ 64 := AHxLimb.geo (m := withMem m e) hA
  obtain ⟨g1, g2, g3, g4⟩ := geo
  have hNc : N = 4296 := rfl
  have hwn : NoWrap (W N m) (stack + N + 8) := hA.stk.wNw
  have P : PagesAt e (MOf m) := hA.inv.pages
  have hwin : ∀ b ∈ memBlocks e (MOf m), b.2 ≠ 0 → Apart b.1 b.2 (W N m) (stack + N + 8) := hA.win
  have e72 : (R 208 m + BitVec.ofNat 64 72).toNat = (rspOf m).toNat - 208 + 72 :=
    by rw [X86.Sym.toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hNc]), g2]
  -- a block apart from the window: its bytes kept, apart from the output and the return slot
  have out : ∀ {b : BitVec 64} {n : Nat}, Apart b n (W N m) (stack + N + 8) → NoWrap b n → ∀ i < n,
      d1.dmem.get? (b + BitVec.ofNat 64 i) = e.get? (b + BitVec.ofNat 64 i) := fun ha hn i hi =>
    hf _ fun hq => not_inRange_of_apart ha hn hwn hi hq
  have apO : ∀ {b : BitVec 64} {n : Nat}, Apart b n (W N m) (stack + N + 8) →
      Apart b n (R 208 m + BitVec.ofNat 64 72) 24 := fun ha => by
    unfold Apart at *
    rw [e72]
    omega_only [ha, g1, g3, hNc]
  have apK : ∀ {b : BitVec 64} {n : Nat}, Apart b n (W N m) (stack + N + 8) → Apart b n (R 208 m) 8 := fun ha => by
    unfold Apart at *
    rw [g2]
    omega_only [ha, g1, g3, hNc]
  have hFr : Mapped d1.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 :=
    AHxLimb.fr_map (m := withMem m e) hA (fun q _ h => hk q h)
  have hkM : Mapped d1.dmem (rspOf d1) 8 := by rw [hrsp]; exact fun i hi => hFr.1 i (by omega)
  have hkN : NoWrap (rspOf d1) 8 := by rw [hrsp]; unfold NoWrap; rw [g2]; omega_only [g3, g4, g1, hNc]
  have hoM : Mapped d1.dmem (R 208 m + BitVec.ofNat 64 72) 24 := hFr.1.shift (by decide)
  have hoN : NoWrap (R 208 m + BitVec.ofNat 64 72) 24 := by unfold NoWrap; rw [e72]; omega_only [g3, g4, g1, hNc]
  have hok : Apart (R 208 m + BitVec.ofNat 64 72) 24 (rspOf d1) 8 := by
    unfold Apart; rw [hrsp, e72, g2]; omega_only [g3, hNc]
  have hseg : MemCell.segOf d1 = c / 65536 := by
    unfold MemCell.segOf
    rw [show d1.regs.get64 .rcx = BitVec.ofNat 64 c from hcx, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt hc]
  have hoff : MemCell.offOf d1 = c % 65536 := by
    unfold MemCell.offOf
    rw [show d1.regs.get64 .rcx = BitVec.ofNat 64 c from hcx, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
  have hlen : (d1.regs.get64 .rdx).toNat = lenAt e (MOf m) := by
    rw [show d1.regs.get64 .rdx = _ from hdx]; rfl
  have hpage : MemCell.pageOf d1 = ptrAt e (MOf m) + BitVec.ofNat 64 (24 * (c / 65536)) := by
    unfold MemCell.pageOf
    rw [show d1.regs.get64 .rsi = _ from hsi, hseg]
    rfl
  by_cases hl : c / 65536 < lenAt e (MOf m)
  · -- in a page
    have hle := P.vec.le
    have hcap : capAt e (MOf m) ≠ 0 := by omega
    obtain ⟨-, -, aM, aN, -, -⟩ := P.vec.own hcap
    have aW : Apart (ptrAt e (MOf m)) (capAt e (MOf m) * 24) (W N m) (stack + N + 8) := by
      have h := hwin (vblk e (MOf m) 24) (by unfold memBlocks; simp)
        (by unfold vblk blkAt; simp only [hcap, ↓reduceIte]; omega)
      unfold vblk blkAt at h
      simpa only [hcap, ↓reduceIte] using h
    obtain ⟨-, -, gM, gN, -, -, -⟩ := P.own _ hl
    have gW : Apart (pptr e (MOf m) (c / 65536)) 1572864 (W N m) (stack + N + 8) :=
      hwin _ (List.mem_append_left _ (List.mem_map.mpr ⟨c / 65536, List.mem_range.mpr hl, rfl⟩)) (by simp)
    have hdesc := P.desc _ hl
    have hcl : c / 65536 + 1 ≤ capAt e (MOf m) := by omega
    have dw : ∀ o, o + 8 ≤ 24 → word d1.dmem (MemCell.pageOf d1 + BitVec.ofNat 64 o) =
        word e (ptrAt e (MOf m) + BitVec.ofNat 64 (24 * (c / 65536) + o)) := by
      intro o ho
      rw [hpage, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact word_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact out aW aN _ (by omega)
    have hsrc : MemCell.srcOf d1 = cellAddr e (MOf m) c := by
      unfold MemCell.srcOf
      rw [hseg, hlen]
      simp only [hl, ↓reduceIte]
      rw [dw 8 (by decide), hoff]
      rfl
    have sM : Mapped e (cellAddr e (MOf m) c) 24 := gM.shift (o := 24 * (c % 65536)) (by omega)
    have sN : NoWrap (cellAddr e (MOf m) c) 24 := gN.shift (by omega) (by decide)
    have sW : Apart (cellAddr e (MOf m) c) 24 (W N m) (stack + N + 8) := by
      unfold NoWrap at gN
      unfold Apart at gW ⊢
      unfold cellAddr
      rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    have pM : Mapped e (MemCell.pageOf d1) 24 := by
      rw [hpage]
      exact aM.shift (by omega)
    have pN : NoWrap (MemCell.pageOf d1) 24 := by rw [hpage]; exact aN.shift (by omega) (by decide)
    have pW : Apart (MemCell.pageOf d1) 24 (W N m) (stack + N + 8) := by
      rw [hpage]
      unfold NoWrap at aN
      unfold Apart at aW ⊢
      rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    refine ⟨⟨hkM, hkN, by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hoM,
      by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hoN, hl32, fun _ => ⟨pM.of_kept hk, pN,
      by rw [hrsp]; exact apK pW, ?_⟩, by rw [hsrc]; exact sM.of_kept hk, by rw [hsrc]; exact sN,
      by rw [hsrc, show d1.regs.get64 .rdi = _ from hdi]; exact apO sW, by rw [hsrc, hrsp]; exact apK sW,
      by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hok⟩, fun d2 hq => ?_⟩
    · rw [hoff, dw 16 (by decide), hdesc.2]
      show c % 65536 < (BitVec.ofNat 64 65536).toNat
      rw [BitVec.toNat_ofNat]
      omega
    obtain ⟨hw, -, -, hk2, -⟩ := hq
    rw [show d1.regs.get64 .rdi = _ from hdi, hsrc] at hw
    generalize hO : R 208 m + BitVec.ofNat 64 72 = O at hw hoM ⊢
    have hm2 : Mapped d2.dmem O 24 := hoM.of_kept hk2
    have h24 : ∀ i < 24, d2.dmem.get? (O + BitVec.ofNat 64 i) =
        d1.dmem.get? (cellAddr e (MOf m) c + BitVec.ofNat 64 i) := fun i hi => by
      have ht := hw (i / 8) (by omega)
      have hb := bytes_eq ((sM.of_kept hk).shift (o := 8 * (i / 8)) (n' := 8) (by omega))
        (hm2.shift (o := 8 * (i / 8)) (n' := 8) (by omega)) ht (i := i % 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * (i / 8) + i % 8 = i by omega] at hb
    rw [cellOf_shift (sM.of_kept hk) h24, cellOf_shift sM fun i hi => out sW sN i hi]
    show _ = if c / 65536 < lenAt e (MOf m) then _ else _
    simp only [hl, ↓reduceIte]
  · -- past the pages: the unwritten cell
    have lM := X86.Pilot.F64Inv.mapped_of_bytes hlab
    simp only [List.length_replicate] at lM
    have lN : NoWrap MemCell.lab 24 := by unfold NoWrap; omega
    have hsrc : MemCell.srcOf d1 = MemCell.lab := by
      unfold MemCell.srcOf
      rw [hseg, hlen]
      simp only [hl, ↓reduceIte]
    refine ⟨⟨hkM, hkN, by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hoM,
      by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hoN, hl32, fun h => absurd (by rwa [hseg, hlen] at h) hl,
      by rw [hsrc]; exact lM.of_kept hk, by rw [hsrc]; exact lN,
      by rw [hsrc, show d1.regs.get64 .rdi = _ from hdi]; exact apO hlW, by rw [hsrc, hrsp]; exact apK hlW,
      by rw [show d1.regs.get64 .rdi = _ from hdi]; exact hok⟩, fun d2 hq => ?_⟩
    obtain ⟨hw, -, -, hk2, -⟩ := hq
    rw [show d1.regs.get64 .rdi = _ from hdi, hsrc] at hw
    generalize hO : R 208 m + BitVec.ofNat 64 72 = O at hw hoM ⊢
    have hm2 : Mapped d2.dmem O 24 := hoM.of_kept hk2
    have h24 : ∀ i < 24, d2.dmem.get? (O + BitVec.ofNat 64 i) =
        d1.dmem.get? (MemCell.lab + BitVec.ofNat 64 i) := fun i hi => by
      have ht := hw (i / 8) (by omega)
      have hb := bytes_eq ((lM.of_kept hk).shift (o := 8 * (i / 8)) (n' := 8) (by omega))
        (hm2.shift (o := 8 * (i / 8)) (n' := 8) (by omega)) ht (i := i % 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * (i / 8) + i % 8 = i by omega] at hb
    have hz : ∀ i < 24, d1.dmem.get? (MemCell.lab + BitVec.ofNat 64 i) = some 0 := fun i hi => by
      rw [out hlW lN i hi, hlab i (by simp [hi]), List.getElem_replicate]
    rw [cellOf_shift (lM.of_kept hk) h24, ExecScalarsRead.cellOf_zero hz]
    show _ = if c / 65536 < lenAt e (MOf m) then _ else _
    simp only [hl, ↓reduceIte]

end

end X86.Pilot.AHxLc
