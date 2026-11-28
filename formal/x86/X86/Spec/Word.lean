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

/-- The environment's 8 bytes of a mapped region, as the machine's. -/
theorem load_eq {m : MachineData} {R : List (BitVec 64 × Nat)} {r : Nat} {b : BitVec 64} {n off : Nat}
    (hr : R[r]? = some (b, n)) (hmap : Mapped m.dmem b n) (hoff : off + 8 ≤ n) :
    (Env.ofMachine m R).load r off 8 = word m.dmem (b + BitVec.ofNat 64 off) := by
  have hb : (Env.ofMachine m R).base r = b := Env.base_eq hr
  have hget : ∀ i < 8, m.dmem.get? (b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some ((m.dmem.get? (b + BitVec.ofNat 64 (off + i))).getD 0) := fun i hi => by
    rw [← add_ofNat_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap (off + i) (by omega))
    rw [hy]
    rfl
  unfold word Env.load
  rw [loadInt_of_get? _ _ 8 _ hget, hb]
  rfl

end

end X86
