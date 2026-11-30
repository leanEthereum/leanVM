module

public import X86.Pilot.NC15Steps10

/-!
# `combine_rows`' fold block task: the store of `out[b]`

The block's vector moved to output slot `b`; the next block's head, or the return (`ostep`).
-/

namespace X86.Pilot.NC15Steps11

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Pilot.NC15Steps7 X86.Pilot.NC15Steps8
open X86.Alloc X86.AllocModel

@[expose] public section

/-- `out[b]`'s address, as the binary computes it. -/
theorem oA_val (x i : BitVec 64) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BinOp.apply .add .W64 i (BinOp.apply .mul .W64 i
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = x + BitVec.ofNat 64 (24 * i.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

variable [AllocModel]

/-- **What every point keeps, past the store of slot `b`**: the frame's writes and the slot's, its words the block's
vector. -/
theorem bs_store {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d d' : MachineData} (hBk : Bk m b p d)
    (hv : Vals m b p d.dmem fun _ => hiT m b - loT m b)
    (hf : SameOutside d.dmem d'.dmem (fun q => FrL m [(128, 152)] q ∨ InRange (outE m b) 24 q))
    (h0 : word d'.dmem (outE m b) = wAW m) (h8 : word d'.dmem (outE m b + BitVec.ofNat 64 8) = p)
    (h16 : word d'.dmem (outE m b + BitVec.ofNat 64 16) = wAW m) (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) :
    Bs m (b + 1) d' := by
  obtain ⟨_, g2, _, g4⟩ := gp hpre
  have hs := hBk.ge
  have hb := hBk.lt
  have hkm := hBk.bs.cf.kept
  have oK := hpre.oK
  have oG := hpre.oG
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have kG := hpre.kG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at oK oG kG
  unfold NoWrap at o0 k0 b0
  simp only [← Nat.add_assoc] at oK k0 kG
  have hO := out_nat hpre hs hb (o := 0) (by decide)
  rw [BitVec.add_zero] at hO
  have hie : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  have hX : ∀ q, (FrL m [(128, 152)] q ∨ InRange (outE m b) 24 q) → WOk m d.dmem b q := fun q hq =>
    hq.elim (fun h => .inl (frL_T hpre (by decide) h)) fun h => .inr (.inr (.inr (.inl h)))
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := MallocKit.live_eq hf fun i hi hq => by
    rcases hq with hq | hq
    · have h1 := frL_T hpre (by decide) hq
      rw [inRange_iff (show (T m).toNat + (stack + 304) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega),
        toNat_add_ofNat _ _ (by omega)] at h1
      omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), hO] at hq
      omega
  have hD := done_keep hpre hs hb hkm hBk.bs.done hf hX hk fun _ _ _ _ => hlv _
  have hP : ∀ b', sOf m ≤ b' → b' < b → slotP m d'.dmem b' = slotP m d.dmem b' := fun b' h1 h2 =>
    out_keep hpre hkm h1 h2 hb hf hX (o := 8) (by decide)
  have hSP : slotP m d'.dmem b = p := h8
  have hS : Slot m d'.dmem b := by
    refine ⟨h0, h16, fun hw => hSP ▸ hBk.acc.z hw, fun hw => hSP ▸ Blk.keep (hBk.acc.blk hw) hk (hlv p),
      fun t ht j hj => ?_⟩
    have hB := hBk.acc.blk (by omega)
    have hn := hB.nw
    unfold NoWrap at hn
    rw [hSP, hf.word fun i hi hx => ?_]
    · exact hv t ht j hj
    rw [add_off] at hx
    have hin : InRange p (32 * wA m) (p + BitVec.ofNat 64 (32 * t + 8 * j + i)) := by
      rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
      omega
    rcases hx with hx | hx
    · exact T_notBlk hpre hB (frL_T hpre (by decide) hx) hin
    · rw [inRange_iff (by omega), hO] at hx
      exact blk_notM hB (some_of_mapped hpre.oMap hpre.oNw (by omega) (by omega)) hin
  refine ⟨hBk.bs.cf.keep hf (fun q hq j hj hx => ?_) hdf hk, ⟨fun b' h1 h2 => ?_, fun b1 b2 h1 h2 h3 hw => ?_⟩,
    (hBk.bs.frame.trans hf).mono (fun q hq => ?_), fun q hq => (hlv q).trans (hBk.bs.lv q hq)⟩
  · have hq8 := ws_le q hq
    have hqo : q.1 ∈ wsO := by rw [← ws_fst]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
    have hav' : avoidL [q.1] [(128, 152)] = true := by
      have := List.all_eq_true.mp (show avoidL wsO [(128, 152)] = true by decide) q.1 hqo
      simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true] at this ⊢
      exact this
    refine hx.elim (notFrL g4 hav' hq8 hj) fun h => ?_
    rw [add_off, inRange_iff (by omega), hO, gk hpre (by omega)] at h
    omega
  · rcases Nat.lt_or_ge b' b with h | h
    · exact hD.slot b' h1 h
    · obtain rfl : b' = b := by omega
      exact hS
  · rcases Nat.lt_or_ge b2 b with h | h
    · exact hD.ap b1 b2 h1 h2 h hw
    · obtain rfl : b2 = b := by omega
      rw [hP b1 h1 h2, hSP]
      exact hBk.acc.ap b1 h1 h2 hw
  · rcases hq with (hq | hq) | (hq | hq)
    · refine .inl ?_
      rw [inRange_iff (by omega)] at hq ⊢
      omega
    · exact .inr hq
    · exact .inr (.inr (.inl (frL_T hpre (by decide) hq)))
    · refine .inl ?_
      rw [inRange_iff (by omega)] at hq ⊢
      rw [hO] at hq
      omega

end

end X86.Pilot.NC15Steps11
