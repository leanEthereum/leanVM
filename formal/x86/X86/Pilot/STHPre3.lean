module

public import X86.Pilot.STHPre2

/-!
# `Hints::push` in `ADCallees.HPush`'s terms: `STPush.Pre` from `HPush.Pre`

`stream_pre`: `Hints::stream`'s precondition at every machine its call may see; `pre_of`: `Hints::push`'s. Both for a
window of `K ≥ 328` bytes and a nonempty registry (`0 < size`: a separation with an empty range says nothing).
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.STKAt

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- A block of the hints with a nonzero capacity, as a range. -/
theorem blk_eq {d : DataMem} {v : BitVec 64} {e : Nat} (hc : capAt d v ≠ 0) :
    blkR d v e = (ptrAt d v, capAt d v * e) := by
  simp only [blkR, blkAt, hc, ↓reduceIte]

theorem stream_pre (hsz : 0 < size) {K : Nat} (hK : 328 ≤ K) {hs : List Strm} {m m1 : MachineData}
    (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1) : STStream.Pre m1 := by
  have F := far_of hsz h
  have hs' := h.stk
  obtain ⟨hWK, -⟩ := hs'.nat
  have h0 := hs'.sp
  have w0 := hs'.wNw
  unfold NoWrap at w0
  have hB : (STPush.B m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  have hW1 : (STStream.W m1).toNat = (rspOf m).toNat - (stack + 328) := by
    show (rspOf m1 - BitVec.ofNat 64 (stack + 280)).toNat = _
    rw [hA.rsp, toNat_below (by omega_only [hB, h0, hK]), hB]
    omega_only [h0, hK]
  have sub : ∀ {x : BitVec 64} {n : Nat}, Apart x n (W K m) (stack + K + 8) →
      Apart x n (STStream.W m1) (stack + 288) := fun hx => by
    unfold Apart at hx ⊢
    omega_only [hx, hW1, hWK, h0, hK]
  obtain ⟨e0, e8, e16⟩ := hdr hK h F hA
  have hlv := at_live hK hs' hA
  obtain ⟨hvec, hlen, hent⟩ := h.hints
  have ec : capAt m1.dmem (HPush.hOf m) = capAt m.dmem (HPush.hOf m) := by unfold capAt; rw [e0]
  have hrdi : reg m1 .rdi = HPush.hOf m := hA.rdi
  have hrsi : reg m1 .rsi = HPush.nmOf m := hA.rsi
  have hrdx : reg m1 .rdx = reg m .rdx := hA.rdx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨wM, wN⟩ := part_ok hs'.wMap hs'.wNw hA.kept (b := STStream.W m1) (n := stack + 280 + 8)
      (by omega_only [hW1, hWK, h0, hK]) (by omega_only [hW1, hWK, h0, hK, w0])
    refine ⟨by rw [hA.rsp]; omega_only [hB, h0, hK], wM, wN, ?_, hA.df.trans hs'.df⟩
    have g := hs'.wG
    have hW1' : (W 280 m1).toNat = (rspOf m).toNat - (stack + 328) := hW1
    unfold Apart at g ⊢
    omega_only [g, hW1', hWK, h0, hK]
  · rw [hA.rsp, hB]
    have := h.al
    omega_only [this, h0, hK]
  · show Mapped m1.dmem (reg m1 .rdi) 24
    rw [hrdi]
    exact h.hMap.1.of_kept hA.kept
  · show NoWrap (reg m1 .rdi) 24
    rw [hrdi]
    exact h.hMap.2
  · show Apart (reg m1 .rdi) 24 base size
    rw [hrdi]
    exact F.hG
  · show Apart (reg m1 .rdi) 24 (STStream.W m1) (stack + 288)
    rw [hrdi]
    exact sub F.hW
  · show VecAt m1.dmem (reg m1 .rdi) 48
    rw [hrdi]
    exact hvec.keep e0 e8 e16 hlv hA.kept
  · show capAt m1.dmem (reg m1 .rdi) ≠ 0 → Apart (ptrAt m1.dmem (reg m1 .rdi)) (capAt m1.dmem (reg m1 .rdi) * 48)
      (STStream.W m1) (stack + 288)
    rw [hrdi, ec, e8]
    intro hc
    have := F.bW _ mem_blk0 (by rw [blk_eq hc]; exact Nat.mul_ne_zero hc (by decide))
    rw [blk_eq hc] at this
    exact sub this
  · show lenAt m1.dmem (reg m1 .rdi) = capAt m1.dmem (reg m1 .rdi) →
      ncap 48 (capAt m1.dmem (reg m1 .rdi)) * 48 ≤ 2 ^ 63 - 8
    rw [hrdi, ec, e16]
    intro he
    exact ncap_fit (by decide) (by rw [← he, hlen]; exact h.fit.2.1)
  · show (reg m1 .rdx).toNat < 2 ^ 63
    rw [hrdx]
    have := h.fit.1
    unfold HPush.nlOf at this
    omega
  · show Mapped m1.dmem (reg m1 .rsi) (reg m1 .rdx).toNat
    rw [hrsi, hrdx]
    exact h.nMap.1.of_kept hA.kept
  · show NoWrap (reg m1 .rsi) (reg m1 .rdx).toNat
    rw [hrsi, hrdx]
    exact h.nMap.2
  · show (reg m1 .rdx).toNat ≠ 0 → Apart (reg m1 .rsi) (reg m1 .rdx).toNat (STStream.W m1) (stack + 288)
    rw [hrsi, hrdx]
    exact fun hn => sub (F.nW hn)
  · show (reg m1 .rdx).toNat ≠ 0 → Apart (reg m1 .rsi) (reg m1 .rdx).toNat base size
    rw [hrsi, hrdx]
    exact F.nG
  · show ∀ i < lenAt m1.dmem (reg m1 .rdi),
      STStream.sLen m1.dmem (ptrAt m1.dmem (reg m1 .rdi)) i = (reg m1 .rdx).toNat → (reg m1 .rdx).toNat ≠ 0 →
      Mapped m1.dmem (STStream.sPtr m1.dmem (ptrAt m1.dmem (reg m1 .rdi)) i) (reg m1 .rdx).toNat ∧
      NoWrap (STStream.sPtr m1.dmem (ptrAt m1.dmem (reg m1 .rdi)) i) (reg m1 .rdx).toNat ∧
      Apart (STStream.sPtr m1.dmem (ptrAt m1.dmem (reg m1 .rdi)) i) (reg m1 .rdx).toNat (STStream.W m1)
        (stack + 288) ∧
      Apart (STStream.sPtr m1.dmem (ptrAt m1.dmem (reg m1 .rdi)) i) (reg m1 .rdx).toNat (reg m1 .rsi)
        (reg m1 .rdx).toNat
    rw [hrdi, hrsi, hrdx, e16]
    intro i hi hl hn
    rw [hlen] at hi
    obtain ⟨sp, sl⟩ := str hK h F hA hi
    rw [sp]
    rw [sl] at hl
    obtain ⟨v1, -⟩ := hent i hi
    have hc : capAt m.dmem (hEnt m.dmem (HPush.hOf m) i) ≠ 0 := by have := v1.le; omega
    obtain ⟨-, -, sM, sN, -, -⟩ := v1.own hc
    have hle : (reg m .rdx).toNat ≤ capAt m.dmem (hEnt m.dmem (HPush.hOf m) i) * 1 := by have := v1.le; omega
    have nz : (blkR m.dmem (hEnt m.dmem (HPush.hOf m) i) 1).2 ≠ 0 := by
      rw [blk_eq hc]
      exact Nat.mul_ne_zero hc (by decide)
    have bW := F.bW _ (mem_blkN hi) nz
    have bN := F.bN _ (mem_blkN hi) nz hn
    rw [blk_eq hc] at bW bN
    exact ⟨(sM.mono hle).of_kept hA.kept, sN.mono hle, sub (bW.mono hle (Nat.le_refl _)),
      (bN.mono (Nat.le_refl _) hle).symm⟩

/-- **`Hints::push`'s precondition from `HPush.Pre`.** -/
theorem pre_of (hsz : 0 < size) {K : Nat} (hK : 328 ≤ K) {hs : List Strm} {m : MachineData}
    (h : HPush.Pre K hs m) : STPush.Pre m := by
  have F := far_of hsz h
  have hs' := h.stk
  obtain ⟨hWK, -⟩ := hs'.nat
  have h0 := hs'.sp
  have hW3 : (STPush.W m).toNat = (rspOf m).toNat - (stack + 328) := toNat_below (by omega)
  have sub : ∀ {x : BitVec 64} {n : Nat}, Apart x n (W K m) (stack + K + 8) →
      Apart x n (STPush.W m) (stack + 336) := fun hx => by
    unfold Apart at hx ⊢
    omega_only [hx, hW3, hWK, h0, hK]
  obtain ⟨hvec, hlen, hent⟩ := h.hints
  refine ⟨Stk.mono hs' hK, h.al, h.eMap.1, h.eMap.2, sub F.eW, fun m1 hA => stream_pre hsz hK h hA, sub F.hW,
    fun hc => ?_, fun i hi => ?_⟩
  · have := F.bW _ mem_blk0 (by rw [blk_eq (v := HPush.hOf m) hc]; exact Nat.mul_ne_zero hc (by decide))
    rw [blk_eq (v := HPush.hOf m) hc] at this
    exact sub this
  · have hi' : i < hs.length := by
      have := hlen
      unfold HPush.hOf at this
      omega
    have es : STPush.svA m.dmem (reg m .rdi) i = hEnt m.dmem (HPush.hOf m) i + BitVec.ofNat 64 24 := by
      unfold STPush.svA hEnt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [es]
    obtain ⟨-, -, sv, sl, -⟩ := hent i hi'
    refine ⟨sv, fun hc => ?_, fun he => ncap_fit (by decide) ?_⟩
    · have := F.bW _ (mem_blkS hi') (by rw [blk_eq hc]; exact Nat.mul_ne_zero hc (by decide))
      rw [blk_eq hc] at this
      exact sub this
    · rw [he] at sl
      rw [sl]
      exact h.fit.2.2 _ (List.getElem_mem hi')

end

end X86.Pilot.STHPush
