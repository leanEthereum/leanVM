module

public import X86.Sym

/-!
# Words of memory

`word d a`: the 8 bytes at `a`, little-endian, as Kraken loads them. `load_eq`: an environment's load of 8 bytes of a
mapped region is the machine's word there.
-/

namespace X86

open X86.Sym

@[expose] public section

/-- The 8 bytes at `a`. -/
def word (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofInt 64 ((Mem.loadInt d a 8).getD 0)

/-- The 16 bytes at `a`, the low 8 first. -/
def word128 (d : DataMem) (a : BitVec 64) : BitVec 128 := word d (a + BitVec.ofNat 64 8) ++ word d a

/-- The environment's 8 bytes of a mapped region, as the machine's. -/
theorem load_eq {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat}
    {b : BitVec 64} {n off : Nat} (hr : R[r]? = some (b, n)) (hmap : Mapped m.dmem b n) (hoff : off + 8 ≤ n) :
    (Env.ofMachine m R vars ret).load r off 8 = word m.dmem (b + BitVec.ofNat 64 off) := by
  have hb : (Env.ofMachine m R vars ret).base r = b := Env.base_eq hr
  have hget : ∀ i < 8, m.dmem.get? (b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some ((m.dmem.get? (b + BitVec.ofNat 64 (off + i))).getD 0) := fun i hi => by
    rw [← add_ofNat_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap (off + i) (by omega))
    rw [hy]
    rfl
  unfold word Env.load
  rw [loadInt_of_get? _ _ 8 _ hget, hb]
  rfl

/-- The `n` bytes at `a`, little-endian (a narrow load). -/
def wordN (d : DataMem) (a : BitVec 64) (n : Nat) : BitVec 64 := BitVec.ofInt 64 ((Mem.loadInt d a n).getD 0)

/-- The environment's `w` bytes of a mapped region, as the machine's. -/
theorem load_eqN {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat}
    {b : BitVec 64} {n off w : Nat} (hr : R[r]? = some (b, n)) (hmap : Mapped m.dmem b n) (hoff : off + w ≤ n) :
    (Env.ofMachine m R vars ret).load r off w = wordN m.dmem (b + BitVec.ofNat 64 off) w := by
  have hb : (Env.ofMachine m R vars ret).base r = b := Env.base_eq hr
  have hget : ∀ i < w, m.dmem.get? (b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some ((m.dmem.get? (b + BitVec.ofNat 64 (off + i))).getD 0) := fun i hi => by
    rw [← add_ofNat_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap (off + i) (by omega))
    rw [hy]
    rfl
  unfold wordN Env.load
  rw [loadInt_of_get? _ _ w _ hget, hb]
  rfl

/-- **A word of a region after a block**: the symbolic value the block leaves there. -/
theorem Sym.Match.word [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + 8 ≤ sz) : X86.word m.dmem (b + BitVec.ofNat 64 o) = (X86.Sym.loadSym S.mem r o 8).eval env := by
  have h := hm.read hwf hr hle (Nat.le_refl 8)
  rw [Env.base_eq hb] at h
  unfold X86.word
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end X86
