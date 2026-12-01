module

public import X86.Pilot.HashFromState
public import X86.Cfg.SpecWNC18Kit
public import X86.Cfg.SpecWPermute

/-!
# `keccak256::hash_from_state`, every step's writes confined: the window and the walks' writes

`Wt m` is what `Post` frames: the digest and the 832 bytes below the return address. The walks write the frame below
the return address (`covFr`) or the digest (`covOut`); `keccak_f`'s window (its lanes in the frame, its stack) by
`kWin`, `memcpy`'s (the tail bytes into the frame, its red zone) by `mWin`. Each walk's writes by a fresh decision.
-/

namespace X86.Pilot.HashFromState

open X86.Sym X86.Model.Keccak X86.Code.F.Keccak256_hash_from_state_5df1209d

@[expose] public section

theorem wA_w : allWithin (run code jumps [36, 61] 0 SA) [(1, 0, 544)] = true := by decide +kernel
theorem wL_w : allWithin (run code jumps [36, 61] 36 SL) [(1, 0, 544)] = true := by decide +kernel
theorem wL2_w : allWithin (run code jumps [36, 61] 59 SL2) [] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [] 61 ST) [(0, 0, 544)] = true := by decide +kernel
theorem wE_w : allWithin (run code jumps [] 85 SE) [(0, 0, 32)] = true := by decide +kernel

/-- What every step may write: the digest, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (outOf m) 32 p ∨ InRange (F m) 832 p

variable [XHostV]

/-- The frame below the return address. -/
theorem covFr {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (Fr m).toNat + 0 ≤ q.toNat → q.toNat < (Fr m).toNat + 544 → Wt m q := by
  obtain ⟨hF, hFr, -⟩ := nat' hpre
  have f0 := hpre.fNw
  unfold NoWrap at f0
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- The digest. -/
theorem covOut {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (outOf m).toNat + 0 ≤ q.toNat → q.toNat < (outOf m).toNat + 32 → Wt m q := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  exact fun q h1 h2 => .inl (inRange_of_nat o0 (by omega) h2)

/-- `keccak_f`'s window: the lanes at frame byte 152, the stack below the frame. -/
theorem kWin {m : MachineData} (hpre : Pre m) :
    ∀ p, InRange (Fr m + BitVec.ofNat 64 152) 200 p ∨ InRange (F m) 288 p → Wt m p := by
  obtain ⟨hF, hFr, -⟩ := nat' hpre
  have f0 := hpre.fNw
  unfold NoWrap at f0
  intro p h
  rcases h with h | h
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    exact covFr hpre p (by omega) (by omega)
  · exact .inr (h.mono (by omega))

/-- `memcpy`'s window: `n` tail bytes at frame byte 8, its red zone 40 bytes below the frame. -/
theorem mWin {m : MachineData} (hpre : Pre m) {n : Nat} (hn : n < 136) :
    ∀ p, InRange (Fr m + BitVec.ofNat 64 8) n p ∨ InRange (F m + BitVec.ofNat 64 248) 40 p → Wt m p := by
  obtain ⟨hF, hFr, -⟩ := nat' hpre
  have f0 := hpre.fNw
  unfold NoWrap at f0
  intro p h
  rcases h with h | h
  · rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact absurd h (Nat.not_lt_zero _)
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    exact covFr hpre p (by omega) (by omega)
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    exact .inr (inRange_of_nat (by omega) (by omega) (by omega))

end

end X86.Pilot.HashFromState
