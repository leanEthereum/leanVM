module

public import X86.Pilot.HashManyEnd
public import X86.Pilot.HasherModel

/-!
# `hash_from_state` over a byte list

`digestL S T`: Keccak-256 continued from the state `S` over the bytes `T`, as its permuted state (`HasherModel`'s
`absorbL` and `finM`). `finalAt_list`: `HashMany.finalAt` over memory holding `T` is `digestL` of it, so a contract can
state digests of bytes that no longer sit in memory.
-/

namespace X86.Pilot.HashBytesModel

open X86.Sym X86.Model.Keccak X86.Pilot.HasherModel
open X86.Pilot.KeccakF (lanesAt)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

/-- Keccak-256 from the state `S` over the bytes `T`: every whole block absorbed, then the padded tail. -/
def digestL (S : KeccakState) (T : List UInt8) : KeccakState :=
  finM (absorbL S T (T.length / 136)) (T.drop (136 * (T.length / 136)))

theorem get_of {d : DataMem} {a : BitVec 64} {T : List UInt8} {len : Nat}
    (hT : ∀ i < len, d.get? (a + BitVec.ofNat 64 i) = some (T.getD i 0)) {i : Nat} (hi : i < len) :
    (d.get? (a + BitVec.ofNat 64 i)).getD 0 = T.getD i 0 := by
  rw [hT i hi]
  rfl

theorem blk_eq {d : DataMem} {a : BitVec 64} {T : List UInt8} {len : Nat}
    (hT : ∀ i < len, d.get? (a + BitVec.ofNat 64 i) = some (T.getD i 0)) {q j : Nat} (hq : 136 * (q + 1) ≤ len)
    (hj : j < 17) : HashMany.blkAt d a q j = laneL T q j := by
  have hm : Mapped d (a + BitVec.ofNat 64 (136 * q + 8 * j)) 8 := fun t ht => by
    rw [← add_ofNat_add, hT _ (by omega)]
    rfl
  unfold HashMany.blkAt laneL
  rw [word_eq hm]
  congr 2
  refine List.map_congr_left fun t ht => ?_
  have ht' : t < 8 := List.mem_range.mp ht
  rw [← add_ofNat_add]
  exact get_of hT (by omega)

theorem absorb_eq {d : DataMem} {s a : BitVec 64} {T : List UInt8} {len : Nat}
    (hT : ∀ i < len, d.get? (a + BitVec.ofNat 64 i) = some (T.getD i 0)) :
    ∀ q, 136 * q ≤ len → HashMany.absorbAt d s a q = absorbL (lanesAt d s) T q
  | 0, _ => rfl
  | q + 1, hq => by
    rw [HashMany.absorbAt, absorbL, absorb_eq hT q (by omega),
      HashMany.xorBlock_congr _ fun j hj => blk_eq hT (by omega) hj]

theorem tail_eq {d : DataMem} {a : BitVec 64} {T : List UInt8} {len : Nat} (hl : T.length = len)
    (hT : ∀ i < len, d.get? (a + BitVec.ofNat 64 i) = some (T.getD i 0)) :
    HashMany.tailAt d a len = padLane (T.drop (136 * (len / 136))) := by
  have hp : ∀ i, HashMany.padAt d a len i = padL (T.drop (136 * (len / 136))) i := by
    intro i
    have e : (T.drop (136 * (len / 136))).length = len % 136 := by rw [List.length_drop, hl]; omega
    unfold HashMany.padAt padL
    rw [e]
    by_cases hi : i < len % 136
    · simp only [hi, ↓reduceIte, HashMany.msgAt, get_of hT (show 136 * (len / 136) + i < len by omega),
        List.getD_eq_getElem?_getD, List.getElem?_drop]
    · simp only [hi, ↓reduceIte]
  funext j
  simp only [HashMany.tailAt, padLane, hp]

/-- **`finalAt` over memory holding `T`** is `digestL` of `T`. -/
theorem finalAt_list {d : DataMem} {s a : BitVec 64} {T : List UInt8} {len : Nat} (hl : T.length = len)
    (hT : ∀ i < len, d.get? (a + BitVec.ofNat 64 i) = some (T.getD i 0)) :
    HashMany.finalAt d s a len = digestL (lanesAt d s) T := by
  unfold HashMany.finalAt digestL finM
  rw [absorb_eq hT _ (by omega), tail_eq hl hT, hl]

end

end X86.Pilot.HashBytesModel
