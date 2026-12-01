module

public import X86.Auto.FRecKey3

/-!
# `fors_recover`: the key's `th`, its inputs as the model's

The address bytes the tail's leaf wrote (`fors_adrs(idx, FORS_ROOTS)`), the 24 roots as the message.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (be32_congr be32_shl24')
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

/-- A run of `n` digests read as their bytes. -/
theorem bytes_flat (d : DataMem) (x : BitVec 64) (f : Nat → Dg) :
    ∀ n, Mapped d x (16 * n) → (∀ j < n, dgAt d (x + BitVec.ofNat 64 (16 * j)) = f j) →
      bytesOf d x (16 * n) = (List.range n).flatMap fun j => dgB (f j)
  | 0, _, _ => rfl
  | n + 1, hmap, h => by
    rw [show 16 * (n + 1) = 16 * n + 16 by omega, X86.Auto.Pfx.bytesOf_add, List.range_succ, List.flatMap_append,
      bytes_flat d x f n (hmap.mono (by omega)) fun j hj => h j (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [X86.Auto.Pfx.bytes_dg (hmap.shift (o := 16 * n) (n' := 16) (by omega)) (x := f n) (h n (by omega))]

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **The key's address at the call**: `fors_adrs(idx, FORS_ROOTS)`. -/
theorem keyAdr {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cP (IP hs m) g st)
    (hm : Match (cP.envAt k g st.data) vP.S1 st1.data) :
    bytesOf st1.data.dmem (g 17 + BitVec.ofNat 64 32) 32 =
      X86.Pilot.NewCall0SModel.adrs 0 (idxF m / 256) 4 (idxF m % 256) 0 0 := by
  have h3 : g 3 = m.regs.get64 .rdx := Fixed.rdx (m0 := E0 hs m) hA.fixed
  leaf_bytes hA hm [f1 := (0, 32, 8), f2 := (0, 40, 8), f3 := (0, 48, 4, .lit 67108864), f4 := (0, 52, 4),
    f5 := (0, 56, 8)]
  rw [show (32 : Nat) = 8 + (8 + (4 + (4 + 8))) from rfl, X86.Auto.Pfx.bytesOf_add, X86.Auto.Pfx.bytesOf_add,
    X86.Auto.Pfx.bytesOf_add, X86.Auto.Pfx.bytesOf_add]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, f1, f2, f3, f4, f5]
  have e : ∀ n v, leBytesOf n v = (List.range n).map (byteOf v) := fun _ _ => rfl
  simp only [Sym.eval, e, vars_envAt]
  have p1 : (List.range 8).map (byteOf 0#64) = NewCall0SModel.be32 0 ++ [0, 0, 0, 0] := by decide
  have p2 := NewCall0SKit14.be64_bswap_shl (g 3)
  unfold NewCall0XModel.lo8 at p2
  have p3 : (List.range 4).map (byteOf 67108864#64) = NewCall0SModel.be32 4 := by decide
  have p4 := be32_shl24' (g 3)
  have p5 : NewCall0SModel.be32 0 = [0, 0, 0, 0] := by decide
  have h3' : (g 3).toNat = idxF m := by rw [h3]; rfl
  rw [p1, p2, p3, p4]
  unfold NewCall0SModel.adrs
  simp only [List.append_assoc, h3', p5]

end

end

end X86.Auto.FRec
