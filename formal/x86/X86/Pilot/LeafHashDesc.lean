module

public import X86.Pilot.LeafHashImg

/-!
# `LeafHasher::hash`: `hash_many`'s precondition at the call

`desc`: the call's description (`HashManyCall.Desc`) from the entry's precondition, the images' block and the memory
the function wrote (the stack, the registry, the block), the stack being `KOf` of the entry's RSP.
-/

namespace X86.Pilot.LeafHash

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.HashManyCall X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The tables miss what the function writes. -/
theorem tabs_keep {m : MachineData} (hpre : Pre m) {p : BitVec 64} {d : DataMem} (hb : Blk m p d)
    (hf : SameOutside m.dmem d (Fr m p)) : Tabs d := by
  have ht := hpre.tabs
  have k1 := hpre.kNw
  obtain ⟨a1, a2, a3, a4⟩ := (hpre.tK.mono (b := KOf (rspOf m)) (n' := stack + 3152) (Nat.le_refl _)
    (by omega)).notIn ht (k1.mono (by omega))
  obtain ⟨b1, b2, b3, b4⟩ := hpre.tG.notIn ht base_nw
  have hF : ∀ {q : BitVec 64}, (m.dmem.get? q).isSome → ¬InRange p (lenL m) q := fun {q} hq h => by
    rcases Nat.eq_zero_or_pos (lenL m) with h0 | h0
    · unfold InRange at h; omega
    · exact RustAlloc.not_fresh (hb.nz (by omega)).2.1 hq h
  have ms : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m.dmem a bs → ∀ i < bs.length,
      (m.dmem.get? (a + BitVec.ofNat 64 i)).isSome := fun {a bs} h i hi => by rw [h i hi]; rfl
  refine ht.keep hf (fun i hi h => ?_) (fun i hi h => ?_) (fun i hi h => ?_) (fun i hi h => ?_)
  · rcases h with h | h | h
    · exact a1 i hi h
    · exact b1 i hi h
    · exact hF (ms ht.rcAt i (rc_len ▸ hi)) h
  · rcases h with h | h | h
    · exact a2 i hi h
    · exact b2 i hi h
    · exact hF (ms ht.m0At i (m0_len ▸ hi)) h
  · rcases h with h | h | h
    · exact a3 i hi h
    · exact b3 i hi h
    · exact hF (ms ht.m1At i (m1_len ▸ hi)) h
  · rcases h with h | h | h
    · exact a4 i hi h
    · exact b4 i hi h
    · exact hF (ms ht.eAt i (e_len ▸ hi)) h

/-- **`hash_many`'s description at the call**: the images' block as data, `image` as the length, `self` the state,
`out` and its `32 n` bytes. -/
theorem desc {m d : MachineData} (hpre : Pre m) {p : BitVec 64} (hdi : d.regs.get64 .rdi = p)
    (hsi : (d.regs.get64 .rsi).toNat = lenL m) (hdx : (d.regs.get64 .rdx).toNat = imOf m.dmem (sfOf m))
    (hcx : d.regs.get64 .rcx = sfOf m) (h8 : d.regs.get64 .r8 = otOf m)
    (h9 : (d.regs.get64 .r9).toNat = 32 * (nOf m).toNat) (hsp : rspOf d = B m) (hdf : d.df = false)
    (hk : Kept m.dmem d.dmem) (hb : Blk m p d.dmem) (hf : SameOutside m.dmem d.dmem (Fr m p)) :
    Desc d (KOf (rspOf m)) (stack + 3160) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have k1 := hpre.kNw
  have s1 := hpre.sNw
  have o1 := hpre.oNw
  have eq := hpre.eq
  have o63 := hpre.o63
  unfold NoWrap at k1 s1 o1
  have hsp' : (rspOf d).toNat = (rspOf m).toNat - 128 := by rw [hsp, g1]
  have e32 : 32 * (nOf m).toNat / 32 = (nOf m).toNat := by omega
  have hL : lenL m = (nOf m).toNat * imOf m.dmem (sfOf m) := by unfold lenL; exact Nat.mul_comm _ _
  -- The block's facts, by its length.
  have bMap' : Mapped d.dmem p (lenL m) := by
    rcases Nat.eq_zero_or_pos (lenL m) with h0 | h0
    · intro i hi; omega
    · exact (hb.nz (by omega)).2.1.2.2.1
  have bNw' : NoWrap p (lenL m) := by
    rcases Nat.eq_zero_or_pos (lenL m) with h0 | h0
    · unfold NoWrap; rw [h0]; have := p.isLt; omega
    · exact (hb.nz (by omega)).2.1.1
  have bLt' : p.toNat + lenL m < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos (lenL m) with h0 | h0
    · rw [h0]; have := p.isLt; omega
    · exact end_lt hpre.top (hb.nz (by omega)).2.1.2.2.2
  have hn0 : lenL m = 0 → (nOf m).toNat = 0 := fun h0 => by
    have := hpre.rb0
    have := hpre.rbI
    unfold lenL at h0
    rcases Nat.mul_eq_zero.mp h0 with h | h
    · omega
    · exact h
  have hm0 : 0 < 32 * (nOf m).toNat → lenL m ≠ 0 := fun h h0 => by have := hn0 h0; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp -failIfUnchanged only [HashMany.datOf, HashMany.dlenOf, HashMany.lenOf, HashMany.stOf, HashMany.outOf,
      HashMany.olenOf, HashMany.nOf, hdi, hsi, hdx, hcx, h8, h9, hsp']
  · omega
  · exact o63
  · rw [e32]; exact hL
  · exact bMap'
  · exact bNw'
  · exact bLt'
  · exact (hpre.sMap.of_kept hk).mono (by omega)
  · exact hpre.sNw.mono (by omega)
  · exact hpre.oMap.of_kept hk
  · exact hpre.oNw
  · omega_only [g0, g2, hsp']
  · omega_only [g0, g2, g3, hsp']
  · exact hpre.kMap.of_kept hk
  · exact hpre.kNw
  · exact hdf
  · rcases Nat.eq_zero_or_pos (lenL m) with h0 | h0
    · rw [(hb.z h0).1, h0]; unfold Apart; rw [lt64 (by decide)]; omega
    · exact AllocZeroed.fresh_apart (hb.nz (by omega)).2.1 h0 hpre.kMap (by omega) hpre.kNw
  · have := hpre.sK; unfold Apart at this ⊢; omega
  · exact hpre.oK
  · rcases Nat.eq_zero_or_pos (32 * (nOf m).toNat) with h0 | h0
    · have hl0 : lenL m = 0 := by
        unfold lenL
        rw [show (nOf m).toNat = 0 by omega, Nat.mul_zero]
      rw [h0, hl0]; unfold Apart; omega
    · exact AllocZeroed.fresh_apart (hb.nz (hm0 h0)).2.1 (Nat.pos_of_ne_zero (hm0 h0)) hpre.oMap h0 hpre.oNw
  · exact hpre.sO
  · exact tabs_keep hpre hb hf
  · exact hpre.tK
  · exact hpre.tO

end

end

end X86.Pilot.LeafHash
