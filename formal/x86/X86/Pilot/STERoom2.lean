module

public import X86.Pilot.STERoom
public import X86.Pilot.STEApp5

/-!
# `Hints::extend`: room by `grow_amortized`

`room_grow`: `grow_amortized(y, len, k, 8, 24)`'s postcondition (`Ok`) from a machine whose memory is `d`'s but `X`
gives room for `k` entries.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt X86.Pilot.GrowKit

@[expose] public section

variable [AllocModel]

section
variable {y z : BitVec 64} {k : Nat} {d : DataMem} {X : BitVec 64 → Prop}

/-- **Room by `grow_amortized`.** -/
theorem room_grow (g : AG y z k d X) {mg mG : MachineData} (hd : SameOutside d mg.dmem X) (hk : Kept d mg.dmem)
    (hs : GrowAmortized.selfOf mg = y) (hl : GrowAmortized.lenOf mg = lenAt d y) (ha : GrowAmortized.addOf mg = k)
    (he : GrowAmortized.elemOf mg = 24) (hW : ∀ q, InRange (GrowAmortized.W mg) (stack + 200) q → X q)
    (hfit : GrowAmortized.newCap mg * 24 < 2 ^ 63) (hq : GrowAmortized.PostNN mg mG) : Room y k d mG.dmem X := by
  obtain ⟨⟨hok, -, hsv⟩, hrax⟩ := hq
  obtain ⟨hreq, hcw, hmv, hso⟩ := hok hrax
  obtain ⟨mp0, mpN, mpM, mpG, -, mcp, mnb, -, mlv, -, mlo⟩ := hmv
  have kh : KB d mg.dmem y 24 := fun u hu => hd _ (g.yX u hu)
  obtain ⟨cw, pw, lw⟩ := hdr_at (x := y) (x' := y) kh (Nat.le_refl _)
  have hcap : GrowAmortized.capOf mg = capAt d y := by unfold GrowAmortized.capOf capAt; rw [hs, cw]
  have hptr : GrowAmortized.ptrOf mg = ptrAt d y := by unfold GrowAmortized.ptrOf; rw [hs]; exact pw
  have hosz : GrowAmortized.osz mg = blkAt d y 24 := by unfold GrowAmortized.osz blkAt; rw [hcap, he]
  have hnew : word mG.dmem (y + BitVec.ofNat 64 8) = ptrAt mG.dmem y := rfl
  simp only [hs, hptr, hosz, he, hnew] at mcp mnb mlo mpN mpM mpG mp0 mlv hso
  rw [hs] at hcw
  have h8 := GrowAmortized.minNZ_le (GrowAmortized.elemOf mg)
  have nc1 : lenAt d y + k ≤ GrowAmortized.newCap mg := by
    unfold GrowAmortized.newCap
    rw [← hl, ← ha]
    omega
  have nc0 : GrowAmortized.newCap mg ≠ 0 := by unfold GrowAmortized.newCap; omega
  have hc' : capAt mG.dmem y = GrowAmortized.newCap mg := by
    unfold capAt
    rw [hcw, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hlv := g.live_eq hd
  have yle := g.yv.le
  have oN := g.blkN
  -- the old block's bytes as at `d`
  have ob : ∀ u < blkAt d y 24, mg.dmem.get? (ptrAt d y + BitVec.ofNat 64 u) =
      d.get? (ptrAt d y + BitVec.ofNat 64 u) := fun u hu => hd _ (g.YX u hu)
  -- a byte data memory at `d` outside the old block misses the new one
  have outN : ∀ q, (d.get? q).isSome → ¬InRange (ptrAt d y) (blkAt d y 24) q →
      ¬InRange (ptrAt mG.dmem y) (GrowAmortized.newCap mg * 24) q := fun q hq ho hin => by
    obtain ⟨u, hu, rfl⟩ := PushSiteKit.of_inRange hin
    have h2 := hk _ hq
    rw [mnb u hu ho] at h2
    exact absurd h2 (by decide)
  -- the header's bytes miss the old block
  have yO : ∀ u < 24, ¬InRange (ptrAt d y) (blkAt d y 24) (y + BitVec.ofNat 64 u) := fun u hu hin => by
    have h0 : blkAt d y 24 ≠ 0 := by unfold InRange at hin; omega
    have hc : capAt d y ≠ 0 := fun h => h0 (by simp [blkAt, h])
    obtain ⟨-, -, -, o4, -, o6⟩ := g.yv.own hc
    simp only [blkAt, hc, ↓reduceIte] at hin
    exact not_both g.yN o4 o6.symm (inRange_self hu) hin
  have kl : ∀ u < 8, mG.dmem.get? (y + BitVec.ofNat 64 16 + BitVec.ofNat 64 u) =
      d.get? (y + BitVec.ofNat 64 16 + BitVec.ofNat 64 u) := fun u hu => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hso _ fun h => ?_, kh _ (by omega)]
    rcases h with h | h | h | h | h
    · have yN' := g.yN
      unfold NoWrap at yN'
      rw [inRange_iff (g.yN.mono (by omega)), toNat_add_ofNat _ _ (by omega)] at h
      omega
    · exact yO _ (by omega) h
    · exact outN _ (g.yM _ (by omega)) (yO _ (by omega)) h
    · exact not_inRange_of_apart g.yG g.yN base_nw (by omega) h
    · exact g.yX _ (by omega) (hW _ h)
  have lw' : lenAt mG.dmem y = lenAt d y := by unfold lenAt; rw [word_congr kl]
  refine ⟨⟨by rw [lw', hc']; omega, by rw [hc']; exact hfit, fun h0 => ?_⟩, lw', by rw [hc']; exact nc1,
    fun u hu => ?_, fun i hi hn => ?_, fun a ha hb => ?_, fun q hq => ?_, fun q hq h => hsv.2.1 q ?_ (hk q h)⟩
  · rw [hc']
    refine ⟨mp0, mlv, mpM, mpN, mpG, ?_⟩
    refine (apart_new (O := (ptrAt d y, blkAt d y 24)) (d := mg.dmem) (fun u hu => by rw [kh u hu]; exact g.yM u hu)
      g.yN (by decide) (by omega) (fun t ht => ?_)
      yO).symm
    by_cases ho : InRange (ptrAt d y) (blkAt d y 24) (ptrAt mG.dmem y + BitVec.ofNat 64 t)
    · exact .inl ho
    · exact .inr (mnb t ht ho)
  · have h0 : capAt d y ≠ 0 := by omega
    have hu' : u < blkAt d y 24 := by simp only [blkAt, h0, ↓reduceIte]; omega
    rw [mcp u (Nat.lt_min.mpr ⟨hu', by omega⟩), ob u hu']
  · rw [hc'] at hi
    have := mnb i hi hn
    rcases e : d.get? (ptrAt mG.dmem y + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk _ (by rw [e]; rfl)
      rw [mnb i hi hn] at this
      exact absurd this (by decide)
  · rw [mlo a ha (hb (by rw [hc']; exact nc0)), hlv]
  · rw [hso q fun h => hq ?_, hd q fun h => hq (.inr (.inr (.inr (.inr h))))]
    rcases h with h | h | h | h | h
    · exact .inl (inR_sub g.yN (g.yN.mono (by omega)) (Nat.le_refl _) (by omega) h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (by rw [hc']; exact h)))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (hW _ h))))
  · rw [hs, hptr, hosz] at *
    exact hq

end

end

end X86.Pilot.STE
