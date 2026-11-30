module

public import X86.Pilot.KeccakOutputs
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWPermuteAvx2
public import X86.Cfg.SpecWPermute

/-!
# `keccak_outputs`' pool task, every step's writes confined: the window and the covers

`Wt m`, what `Post` frames: the states and the stack below the return address. The loops' steps are stated over a
window `W` holding the bytes they may write (the groups or the states, and the frame `F`): each walk's writes by a
fresh decision (`*_w`), read back by `covPair` (the group or state, the frame) or `covFr` (the frame). The task's
`W` is `Wt m` (`fWin`).
-/

namespace X86.Pilot.KeccakOutputs

open X86.Sym X86.Code.F.New_call_9

@[expose] public section

theorem gA_w : allWithin (run code jumps cutsG 53 SG) [(0, 0, 800), (1, 0, 2080)] = true := by decide +kernel
theorem gB_w : allWithin (run code jumps cutsG 59 SG) [(0, 0, 800), (1, 0, 2080)] = true := by decide +kernel
theorem gC_w : allWithin (run code jumps cutsG 83 SG) [(0, 0, 800), (1, 0, 2080)] = true := by decide +kernel
theorem rA_w : allWithin (run code jumps cutsR 123 SR) [(0, 0, 200), (1, 0, 2080)] = true := by decide +kernel
theorem rB_w : allWithin (run code jumps cutsR 127 SR2) [(0, 0, 200), (1, 0, 2080)] = true := by decide +kernel
theorem cA_w : allWithin (run code jumps cutsC 30 SC) [(0, 0, 2080)] = true := by decide +kernel
theorem cR_w : allWithin (run code jumps [123, 130] 114 SC) [(0, 0, 2080)] = true := by decide +kernel
theorem cZ_w : allWithin (run code jumps [30, 140] 130 SC) [(0, 0, 2080)] = true := by decide +kernel
theorem pA_w : allWithin (run code jumps [10] 0 SP1) [(0, 0, 48)] = true := by decide +kernel
theorem pB_w : allWithin (run code jumps [30, 140] 10 SP2) [(0, 0, 2080)] = true := by decide +kernel
theorem pC_w : allWithin (run code jumps [] 140 SP3) [] = true := by decide +kernel

/-- What every step may write: the states, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (baseOf m) (200 * lenOf m) p ∨ InRange (TOf m) 2160 p

/-- A walk's writes in regions 0 and 1, `n0` and `n1` bytes from their bases, in `W`. -/
theorem covPair {W : BitVec 64 → Prop} {b0 b1 : BitVec 64} {n0 n1 : Nat} (h0 : NoWrap b0 n0) (h1 : NoWrap b1 n1)
    (hW : ∀ p, InRange b0 n0 p ∨ InRange b1 n1 p → W p) {env : Env} {s0 s1 : Nat}
    (e0 : env.regions[0]? = some (b0, s0)) (e1 : env.regions[1]? = some (b1, s1)) :
    ∀ p ∈ [((0 : Nat), (0 : Nat), n0), (1, 0, n1)], ∀ b sz, env.regions[p.1]? = some (b, sz) →
      ∀ a : BitVec 64, b.toNat + p.2.1 ≤ a.toNat → a.toNat < b.toNat + p.2.2 → W a := by
  intro p hp b sz hb a ha1 ha2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [e0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact hW a (.inl (inRange_of_nat h0 (by omega) (by omega)))
  · rw [e1] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact hW a (.inr (inRange_of_nat h1 (by omega) (by omega)))

/-- The frame's bytes, in `W`. -/
theorem covFr {W : BitVec 64 → Prop} {F : BitVec 64} (hF : NoWrap F 2080) (hW : ∀ p, InRange F 2080 p → W p) :
    ∀ a : BitVec 64, F.toNat + 0 ≤ a.toNat → a.toNat < F.toNat + 2080 → W a :=
  fun a h1 h2 => hW a (inRange_of_nat hF (by omega) (by omega))

section
variable [XHost]

/-- The states and the task's frame, in the window. -/
theorem fWin {m : MachineData} (hpre : Pre m) :
    ∀ p, InRange (baseOf m) (200 * lenOf m) p ∨ InRange (FOf m) 2080 p → Wt m p := by
  obtain ⟨hT, hS, hTF, hFS, -, -, -⟩ := hpre.addr
  have t0 := hpre.tNw
  unfold NoWrap at t0
  rintro p (h | h)
  · exact .inl h
  · exact .inr (by revert h; range_omega)

/-- The pushes, in the window. -/
theorem saCov {m : MachineData} (hpre : Pre m) :
    ∀ a : BitVec 64, (SA m).toNat + 0 ≤ a.toNat → a.toNat < (SA m).toNat + 48 → Wt m a := by
  obtain ⟨hT, hS, -, -, -, -, -⟩ := hpre.addr
  have t0 := hpre.tNw
  have hsp := hpre.sp
  unfold NoWrap at t0
  exact fun a h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

end

end

end X86.Pilot.KeccakOutputs
