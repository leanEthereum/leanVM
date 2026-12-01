module

public import X86.Pilot.TfBKit

/-!
# `transform_block`: the callees' preconditions on path A

`transform_in_cache`'s (`ticPre`), called 144 below the entry's RSP, and `done`'s (`donePre`), entered by the tail
jump at the entry's RSP, from any memory that agrees with the entry's outside `Fr`.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LeafHash X86.Pilot.HashManyCall

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- `hash_many`'s tables kept by a memory that agrees with the entry's outside `Fr`. -/
theorem Pre.tabsKeep {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) : Tabs d := by
  have ht := hpre.tabs
  have hw : wsz m ≤ wN m := by unfold wN; omega
  have nB := hpre.tB.notIn ht hpre.bNw
  have nO := hpre.tO.notIn ht hpre.oNw
  have nW := (hpre.tW.mono (Nat.le_refl _) (by omega : (W m).toNat + wsz m ≤ (W m).toNat + wN m)).notIn ht
    (hpre.wNw.mono hw)
  have nG := hpre.tG.notIn ht base_nw
  have nN : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m.dmem a bs → ∀ i < bs.length,
      m.dmem.get? (a + BitVec.ofNat 64 i) ≠ none := fun h i hi => by rw [h i hi]; exact Option.some_ne_none _
  refine ht.keep hf (fun i hi h => ?_) (fun i hi h => ?_) (fun i hi h => ?_) (fun i hi h => ?_)
  · rcases h with h | h | h | h | h
    · exact nB.1 i hi h
    · exact nO.1 i hi h
    · exact nW.1 i hi h
    · exact nG.1 i hi h
    · exact nN ht.rcAt i (by rw [rc_len]; exact hi) h
  · rcases h with h | h | h | h | h
    · exact nB.2.1 i hi h
    · exact nO.2.1 i hi h
    · exact nW.2.1 i hi h
    · exact nG.2.1 i hi h
    · exact nN ht.m0At i (by rw [m0_len]; exact hi) h
  · rcases h with h | h | h | h | h
    · exact nB.2.2.1 i hi h
    · exact nO.2.2.1 i hi h
    · exact nW.2.2.1 i hi h
    · exact nG.2.2.1 i hi h
    · exact nN ht.m1At i (by rw [m1_len]; exact hi) h
  · rcases h with h | h | h | h | h
    · exact nB.2.2.2 i hi h
    · exact nO.2.2.2 i hi h
    · exact nW.2.2.2 i hi h
    · exact nG.2.2.2 i hi h
    · exact nN ht.eAt i (by rw [e_len]; exact hi) h

theorem Ap.word0 {m : MachineData} (hp : Pre m) {a : BitVec 64} {n : Nat} (h : Ap m a n) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m)) (hn : 8 ≤ n) : X86.word d a = X86.word m.dmem a := by
  have := h.word hp hf (o := 0) hn
  rwa [BitVec.add_zero] at this

/-- `self`'s words, and so the twiddle rows, kept. -/
theorem self_words {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) (L : Nat) :
    TransformCache.startAt d (selfOf m) L = TransformCache.startAt m.dmem (selfOf m) L ∧
      TransformCache.rowAt d (selfOf m) L = TransformCache.rowAt m.dmem (selfOf m) L ∧
      X86.word d (selfOf m + BitVec.ofNat 64 16) = X86.word m.dmem (selfOf m + BitVec.ofNat 64 16) := by
  have h24 := hpre.self.word hpre hf (o := 24) (by omega)
  have h8 := hpre.self.word hpre hf (o := 8) (by omega)
  have hs : TransformCache.startAt d (selfOf m) L = TransformCache.startAt m.dmem (selfOf m) L := by
    unfold TransformCache.startAt; rw [h24]
  refine ⟨hs, ?_, hpre.self.word hpre hf (o := 16) (by omega)⟩
  unfold TransformCache.rowAt; rw [h8, hs]

/-- **`transform_in_cache`'s precondition**, called 144 below the entry's RSP on the whole block. -/
theorem ticPre {m d : MachineData} (hpre : Pre m) (hf : SameOutside m.dmem d.dmem (Fr m)) (hk : Kept m.dmem d.dmem)
    (hdi : d.regs.get64 .rdi = selfOf m) (hsi : d.regs.get64 .rsi = blkOf m)
    (hdx : d.regs.get64 .rdx = m.regs.get64 .rdx) (hcx : d.regs.get64 .rcx = m.regs.get64 .r9)
    (h8 : d.regs.get64 .r8 = X86.word m.dmem (rspOf m + 8#64)) (hsp : rspOf d = rspOf m - 144#64) :
    TransformCache.Pre d := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  have hlen : TransformCache.lenOf d = lenOf m := by unfold TransformCache.lenOf lenOf; rw [hdx]
  have hnn : TransformCache.nnOf d = nnOf m := by unfold TransformCache.nnOf nnOf; rw [hcx]
  have hr : TransformCache.rOf d = rOf m := by unfold TransformCache.rOf rOf; rw [hlen, hnn]
  have hb : TransformCache.blkOf d = blkOf m := hsi
  have hs : TransformCache.selfOf d = selfOf m := hdi
  have hly : TransformCache.layOf d = layOf m := by unfold TransformCache.layOf layOf; rw [h8]
  have hsp' : (rspOf d).toNat = (rspOf m).toNat - 144 := by
    rw [hsp]; exact toNat_below (c := 144) (by omega)
  have hF : (TransformCache.F d).toNat = (rspOf m).toNat - 144 - (80 * rOf m + 88) := by
    unfold TransformCache.F; rw [hr, toNat_below (by omega), hsp']
  obtain ⟨kM, kN, -, kB, -⟩ := hpre.win (b := TransformCache.F d) (k := 80 * rOf m + 96) (by omega)
    (by unfold wN; omega)
  have hW : ∀ {a : BitVec 64} {n : Nat}, Apart a n (W m) (wN m) →
      Apart a n (TransformCache.F d) (80 * rOf m + 96) := fun h =>
    (SpecExtend.apart_in h.symm (by omega) (by unfold wN; omega)).symm
  have hst := self_words hpre hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnn]; exact hpre.nn1
  · rw [hlen, hnn, hr]; exact hpre.shape
  · rw [hlen]; exact hpre.lenLt
  · rw [hb, hlen]; exact hpre.bMap.of_kept hk
  · rw [hb, hlen]; exact hpre.bNw
  · rw [hr, hsp']; omega
  · rw [hr]; exact kM.of_kept hk
  · rw [hr]; exact kN
  · rw [hb, hlen, hr]; exact kB.symm
  · rw [hs]; exact hpre.self.map.of_kept hk
  · rw [hs]; exact hpre.self.nw
  · rw [hs, hb, hlen]; exact hpre.self.b
  · rw [hs, hr]; exact hW hpre.self.w
  · intro j hj
    rw [hr] at hj
    obtain ⟨e1, e2, e3⟩ := hst (layOf m + j)
    have hR := hpre.rows j hj
    rw [hs, hly, hb, hlen, hr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, e3]; exact hpre.rowSt j hj
    · rw [e1, e3]; exact hpre.rowLy j hj
    · rw [e2]; exact hR.map.of_kept hk
    · rw [e2]; exact hR.nw
    · rw [e2]; exact hR.b
    · rw [e2]; exact hW hR.w
  · exact hpre.tb.map.of_kept hk
  · exact hpre.tb.nw
  · rw [hpre.tb.word0 hpre hf (by omega)]; exact hpre.g0
  · rw [hpre.tb.word hpre hf (o := 8) (by omega)]; exact hpre.g1
  · rw [hb, hlen]; exact hpre.tb.b
  · rw [hr]; exact hW hpre.tb.w

/-- **`done`'s precondition** at the tail jump: the closure, the block, `out`, the entry's RSP. -/
theorem donePre {m d : MachineData} (hpre : Pre m) (hf : SameOutside m.dmem d.dmem (Fr m)) (hk : Kept m.dmem d.dmem)
    (hdf : d.df = m.df) (hdi : d.regs.get64 .rdi = cloOf m) (hsi : d.regs.get64 .rsi = blkOf m)
    (hdx : d.regs.get64 .rdx = m.regs.get64 .rdx) (hcx : d.regs.get64 .rcx = outOf m)
    (h8 : d.regs.get64 .r8 = m.regs.get64 .r8) (hsp : rspOf d = rspOf m) : LeafHashShim.Pre d := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  have hcl : X86.word d.dmem (cloOf m) = hsOf m := hpre.clo.word0 hpre hf (by omega)
  have hn : (m.regs.get64 .r8).toNat = 2 ^ rOf m := hpre.ol
  have hoN : 32 * (m.regs.get64 .r8).toNat = oN m := by rw [hn]; rfl
  have hK : (KOf (rspOf m)).toNat = (rspOf m).toNat - (stack + 3152) := by
    unfold KOf; exact toNat_below (by omega)
  obtain ⟨kM, kN, kG, kB, kO⟩ := hpre.win (b := KOf (rspOf m)) (k := stack + 3160) (by omega) (by unfold wN; omega)
  have hW : ∀ {a : BitVec 64} {n : Nat}, Apart a n (W m) (wN m) → Apart a n (KOf (rspOf m)) (stack + 3160) :=
    fun h => (SpecExtend.apart_in h.symm (by omega) (by unfold wN; omega)).symm
  have hrb : rbOf d.dmem (hsOf m) = 8 * nnOf m := by
    unfold rbOf; rw [hpre.hs.word hpre hf (o := 200) (by omega)]; exact hpre.rb
  have him : imOf d.dmem (hsOf m) = imOf m.dmem (hsOf m) := by
    unfold imOf; rw [hpre.hs.word hpre hf (o := 208) (by omega)]
  have hl := hpre.l63
  have hrbI := hpre.rbI
  have hrb0 := hpre.rb
  have hsh := hpre.shape
  have hnn := hpre.nn1
  refine ⟨?_, ?_, ?_⟩
  · rw [hdi]; exact hpre.clo.map.of_kept hk
  · rw [hdi]; exact hpre.clo.nw
  rw [hdi, hcl]
  unfold rwOf nwOf otOf nOf
  rw [hsi, hdx, hcx, h8, hsp, hdf]
  have hl8 : 8 * (m.regs.get64 .rdx).toNat = 8 * lenOf m := rfl
  refine ⟨by omega, hpre.al, kM.of_kept hk, kN, kG, hpre.df, hpre.top, hpre.hs.map.of_kept hk, hpre.hs.nw,
    hW hpre.hs.w, hpre.hs.g, ?_, ?_, ?_, ?_, hoN ▸ hpre.oMap.of_kept hk, hoN ▸ hpre.oNw, hoN ▸ kO.symm,
    hoN ▸ hpre.oG, hoN ▸ hpre.hs.o.mono (by omega) (Nat.le_refl _), ?_, ?_, ?_, ?_, hoN ▸ hpre.o63,
    hpre.tabsKeep hf, hpre.tW.mono (by omega) (by unfold wN; omega), hoN ▸ hpre.tO, hpre.tG⟩
  · rw [hl8]; exact hpre.bMap.of_kept hk
  · rw [hl8]; exact hpre.bNw
  · rw [hl8]; exact kB.symm
  · rw [hl8]; exact hpre.bG
  · rw [hl8, hrb, hn, hsh]
    rw [Nat.mul_assoc]
  · rw [hrb]; omega
  · rw [hrb, him]; omega
  · rw [him, hn]; exact hl

end

end

end X86.Pilot.TfB
