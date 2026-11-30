module

public import X86.Pilot.MapSums
public import X86.Cfg.SpecWSimAt
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWTransposeBytes
public import X86.Cfg.SpecWNC15Kit

/-!
# `kernels::map_sums`, every step's writes confined: the window and the covers

`Wt m`, what `Post` frames (`XM m _`): the frame below the return address and the output. Every walk writes the frame
(`covF`), the last one the output too (`covO`), each by a fresh decision (`*_w`); the `DIV`'s state by its leaf
(`wM_s1`, through `leafState`, since the walk's states do not unfold here).
-/

namespace X86.Pilot.MapSums

open X86.Sym X86.Cfg X86.Code.F.Kernels_map_sums_ea3dd269 X86.Pilot.MapSumsWalks

@[expose] public section

theorem wE_w : allWithin (run code jumps [22, 46] 0 cE.S) [(0, 0, 6472)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [22, 46] 18 cM.S) [(0, 0, 6472)] = true := by decide +kernel
theorem w23_w : allWithin (run code jumps [22, 46] 23 c23.S) [(0, 0, 6472)] = true := by decide +kernel
theorem wI_w : ∀ o < 4, allWithin (run code jumps [22, 46] 46 (cI o).S) [(0, 0, 6472)] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [22, 46] 96 (cT.S.withAlign 0 4)) [(0, 0, 6472), (1, 0, 1024)] = true := by
  decide +kernel
theorem wM_l1 : writesWithin (leafState (run code jumps [22, 46] 18 cM.S) 1 cM.S) [(0, 0, 6472)] = true := by
  decide +kernel
theorem wM_s1 : writesWithin wM.S1 [(0, 0, 6472)] = true := by
  have h := wM_l1
  rw [wM] at h
  exact h

/-- What every step may write: the frame below the return address, the output. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun a => InRange (Fb m) 6472 a ∨ InRange (outA m) 1024 a

/-- The frame. -/
theorem covF {m : MachineData} (hn : Nums m) :
    ∀ a : BitVec 64, (Fb m).toNat + 0 ≤ a.toNat → a.toNat < (Fb m).toNat + 6472 → Wt m a :=
  fun a h1 h2 => .inl (inRange_of_nat (by have := hn.F; omega) (by omega) (by omega))

/-- The output. -/
theorem covO {m : MachineData} (hn : Nums m) :
    ∀ a : BitVec 64, (outA m).toNat + 0 ≤ a.toNat → a.toNat < (outA m).toNat + 1024 → Wt m a :=
  fun a h1 h2 => .inr (inRange_of_nat hn.O (by omega) (by omega))

end

end X86.Pilot.MapSums
