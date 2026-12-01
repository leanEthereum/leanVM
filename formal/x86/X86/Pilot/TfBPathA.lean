module

public import X86.Pilot.TfBPre

/-!
# `transform_block`: path A

From the call to `transform_in_cache` (walk `w22`'s leaf 2, in the entry's environment `E0`): its contract, the walk
to the tail jump (`w33`, the vtable a region whose `call` entry is the closure's label), `done`'s contract, and the
postcondition assembled (`pathA`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LeafHash X86.Code.F.Transform_block_d4d1c2fa

@[expose] public section

/-- After `transform_in_cache`: the stack and the vtable. -/
def E2 (m d : MachineData) : Env := Env.ofMachine d [(Bm m, 216), (vtOf m, 48)]

theorem bm_add (m : MachineData) (o c : Nat) (h : c = 176 + o) :
    Bm m + BitVec.ofNat 64 c = rspOf m + BitVec.ofNat 64 o := by
  unfold Bm; rw [h, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem bm_sub (m : MachineData) (o : Nat) (ho : o ≤ 176) (h : 176 ≤ (rspOf m).toNat) :
    Bm m + BitVec.ofNat 64 o = rspOf m - BitVec.ofNat 64 (176 - o) := by
  have := (rspOf m).isLt
  apply BitVec.eq_of_toNat_eq
  unfold Bm
  rw [toNat_add_ofNat _ _ (by rw [toNat_below (c := 176) h]; omega), toNat_below (c := 176) h, toNat_below (by omega)]
  omega

theorem inR_sub {a b p : BitVec 64} {n N : Nat} (ha : NoWrap a N) (hb : NoWrap b n) (h1 : a.toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ a.toNat + N) (h : InRange b n p) : InRange a N p := by
  rw [inRange_iff hb] at h
  rw [inRange_iff ha]
  omega

section
variable [AllocModel] [XHostV]

/-- The stack from 32 below region 0's base to the return address is in `Fr`. -/
theorem fr32 {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : InRange (Bm m + BitVec.ofNat 64 32) 144 q) :
    Fr m q := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  have hb : (Bm m + BitVec.ofNat 64 32).toNat = (rspOf m).toNat - 144 := by
    rw [bm_sub m 32 (by omega) (by omega), toNat_below (by omega)]
  exact .inr (.inr (.inl (inR_sub (hpre.wNw.mono (by unfold wN; omega)) (by unfold NoWrap; omega) (by omega)
    (by omega) hq)))

end

end

end X86.Pilot.TfB
