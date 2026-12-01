module

public import X86.Pilot.DRdTurn
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round_58de4d22
public meta import X86.Sym

/-!
# `round`'s loop: the turn

`turn`: from the head with pairs `0..i` summed, the head with `0..i+1`, or after the last pair `absorb(g1)` returned
(`A124`).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round_58de4d22
open X86.Pilot.LayerMulAdd (tV tVal tV_val)

@[expose] public section

theorem alias_eq (p : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 (12 + 16 * i)) (BitVec.ofNat 64 2)) =
      p + BitVec.ofNat 64 (32 * i) + BitVec.ofInt 64 24 := by
  have e : BitVec.ofInt 64 24 = BitVec.ofNat 64 24 := rfl
  simp only [BinOp.apply, low_W64, ext_W64, e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- The turn's environment. -/
abbrev ET (k : Nat) (m : MachineData) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 160), (ptrAt m.dmem (uOf m) + BitVec.ofNat 64 (32 * i), 32),
    (ptrAt m.dmem (mOf m) + BitVec.ofNat 64 (32 * i), 32)] (fun _ => 0) (Host.addrOf (k + 124)).toBitVec

omit [XHostV] [AllocModel] in
/-- The vectors' lengths. -/
theorem vecV_length (d : DataMem) (v : BitVec 64) : (vecV d v).length = lenAt d v := by
  simp [vecV, elV]

end

end

end X86.Pilot.DRd
