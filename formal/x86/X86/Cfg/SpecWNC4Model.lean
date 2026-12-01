module

public import X86.Pilot.NC4Steps3
public import X86.Cfg.SpecWTac
public import X86.Cfg.SpecWKit

/-!
# `skip::sums`' pool task (`New_call_4`), every step's writes confined: the window and the task loop's walks

`Wt m`, what `Post` frames: the range's slots and the stack below the return address (`Wr m (eOf m)`). The prologue
writes the saves' area (`covSA`), every other walk of the task loop the frame (`covF`); a callee's window below the
frame's top is in it (`loW`).
-/

namespace X86.Pilot.NC4Walks

open X86.Sym X86.Code.F.New_call_abe710e4

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [32, 516] 10 SP) [(0, 0, 92032)] = true := by decide +kernel
theorem wI_w : allWithin (run code jumps [] 32 SI) [(0, 0, 92032)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [] 37 SM) [(0, 0, 92032)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [48, 495] 41 SB) [(0, 0, 92032)] = true := by decide +kernel
theorem wC_w : allWithin (run code jumps [] 495 SC) [(0, 0, 92032)] = true := by decide +kernel
theorem wD_w : allWithin (run code jumps [] 507 SD) [(0, 0, 92032)] = true := by decide +kernel
theorem wN_w : allWithin (run code jumps [32, 516] 513 SN) [(0, 0, 92032)] = true := by decide +kernel
theorem wX_nil : allWithin (run code jumps [] 516 SX) [] = true := by decide +kernel

end

end X86.Pilot.NC4Walks

namespace X86.Pilot.NC4Model

open X86.Sym X86.Pilot.NC4Steps1

@[expose] public section

/-- What every step may write: the range's slots, the stack below the return address (`Wr m (eOf m)`). -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (outS m) (5184 * (eOf m - sOf m)) p ∨ InRange (T0 m) 93888 p

theorem loW {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : Lo m p) : Wt m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  unfold Lo at h
  exact .inr (inRange_of_nat (by omega) (by omega) (by omega))

theorem covF {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (F m).toNat + 0 ≤ q.toNat → q.toNat < (F m).toNat + 92032 → Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

section
variable [XHostV]

/-- `BodyOk` with every step confined. -/
def BodyOkW (k : Nat) (c : Cf) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j st, T48 k c m i j st →
    Eventually (wstep (Wt m)) (fun st' => T48 k c m i (j + 1) st' ∨ A495 k c m i st') st

end

end

end X86.Pilot.NC4Model
