module

public import X86.Pilot.IsaFromKit

/-!
# `Program::from`: a `g_pow` turn

From the `g_pow` loop's head at exponent `i` (`AtG`): `g_pow` of the exponent's `u32` in the frame, its result stored
in the tuple, then the head at `i + 1`, or after the last exponent the words stored after the powers, the tuple copied
and the store loop's head at column 2 (`AtS`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code.F.From_3aa22174

@[expose] public section

theorem cnt_ok (op : Op) : cntOk (parts op).2.1 = true := by
  cases op <;> rfl

/-- A frame write's footprint as numbers keeps the words outside it. -/
theorem keepN {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {b : BitVec 64} {o w : Nat}
    (hn : b.toNat + o + w ≤ 2 ^ 64) (hX : ∀ q, X q → q.toNat < b.toNat + o ∨ b.toNat + o + w ≤ q.toNat) :
    wordN d' (b + BitVec.ofNat 64 o) w = wordN d (b + BitVec.ofNat 64 o) w :=
  hf.wordN fun j hj hx => by
    have h := hX _ hx
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
    omega

theorem keepW {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {b : BitVec 64} {o : Nat}
    (hn : b.toNat + o + 8 ≤ 2 ^ 64) (hX : ∀ q, X q → q.toNat < b.toNat + o ∨ b.toNat + o + 8 ≤ q.toNat) :
    _root_.X86.word d' (b + BitVec.ofNat 64 o) = _root_.X86.word d (b + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => by
    have h := hX _ hx
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
    omega

theorem wOff_rng (k : Nat) : 24 ≤ wOff k ∧ wOff k ≤ 56 := by
  unfold wOff
  by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [h0, h1, h2]

section
variable [AllocModel] [XHostV]

theorem mt_at {m : MachineData} (hpre : Pre m) : BytesAt m.dmem GPow.mT GPow.mBytes := by
  have h := X86.Loaded.bytesAt hpre.img (l := GPow.mL) (bs := GPow.mBytes ++ []) (by decide +kernel)
  rwa [List.append_nil] at h

/-- `g_pow`'s result from a machine whose tables are the entry's. -/
theorem gpowM_eq {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d)
    {e : Nat} (he : GPow.eOf d = e) : GPow.gpowM d = gpD m.dmem e := by
  have hlt : e < 2 ^ 32 := by rw [← he]; unfold GPow.eOf; omega
  unfold GPow.gpowM GPow.aOf GPow.bOf GPow.gLo GPow.gHi gpD
  rw [he]
  split
  · rename_i h0
    exact hM.word hpre hpre.lo (by omega)
  · rw [hM.word hpre hpre.lo (by omega), hM.word hpre hpre.hi (by omega)]

/-- The numbers of the frame. -/
theorem bo {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 464) :
    (B G m + BitVec.ofNat 64 o).toNat = (B G m).toNat + o := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have := g.hB
  have := g.e0
  have := g.h0
  exact toNat_add_ofNat _ _ (by omega)

end

end

end X86.Pilot.IsaFrom
