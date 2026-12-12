/-
  LeanVM.Guest.B1.Sig.RowHonest

  Commands at honest words, either scheme's: a load from memory, a range check, a `KECCAK` command
  from its words.
-/

module

public import LeanVM.Guest.Ref.Lang
public import LeanVM.Guest.B1.Sig.ThRow
public import Statement.LeanVmGuestProver
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.ProverGuest
public import LeanVM.Protocol.Verifier
import LeanVM.Protocol.Verifier.Load
import Mathlib.Data.List.GetD

/-!
# Commands, honestly

A load holds of the word memory holds there (`memWord`, `loadHolds_memWord`); a range check of
`g^a` under `g^n` holds with its witnesses read from memory (`range_honest`); a `KECCAK` command
holds when its words do (`keccak_sat`). A value's two cells as a hint gives them (`valueCells`)
are a canonical slot holding it (`valueCells_slot`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

variable {X : Type} {rd : Reader} {ρ : X → E}

/-- The word memory holds at `g^i`, `0` where it holds none. -/
def memWord (rd : Reader) (i : ℕ) : E := (rd (addressOfIndex i)).getD 0

theorem loadHolds_memWord {i : ℕ} (h : (rd (addressOfIndex i)).isSome = true) :
    LoadHolds rd (ofK (addressOfIndex i)) 0 (memWord rd i) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  simp only [limb_ofK, memWord, hw, Option.getD_some]
  simpa [addressOfIndex] using hw

/-- **A range check of `g^a` under `g^n`**, `a ≤ n`, its witnesses read from a memory defined at
`g^a` and `g^(n - a)`. -/
theorem range_honest {x y t1 t2 k : Tm X} {a n : ℕ} (ha : a ≤ n)
    (h1 : (rd (addressOfIndex a)).isSome = true) (h2 : (rd (addressOfIndex (n - a))).isSome = true)
    (hx : x.eval ρ = ofK (addressOfIndex a)) (hy : y.eval ρ = ofK (addressOfIndex (n - a)))
    (ht1 : t1.eval ρ = memWord rd a) (ht2 : t2.eval ρ = memWord rd (n - a))
    (hk : k.eval ρ = ofK (addressOfIndex n)) : Cmd.Sat rd ρ (.range x y t1 t2 k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, ht1]; exact loadHolds_memWord h1
  · rw [hk, hx, hy, ← LeanVM.Guest.Value.gen_pow_eq_ofK, ← LeanVM.Guest.Value.gen_pow_eq_ofK,
    ← LeanVM.Guest.Value.gen_pow_eq_ofK, ← pow_add, Nat.add_sub_cancel' ha]
  · rw [hy, ht2]; exact loadHolds_memWord h2

/-- **A load of table entry `v`**: a table at `p` holding `d` at offset `v`, read at `p · g^v`. -/
theorem loadHolds_mul_gen {p d : E} {v : ℕ} (h : LoadHolds rd p v d) :
    LoadHolds rd (p * ofK (addressOfIndex v)) 0 d := by
  obtain ⟨hp, hr⟩ := h
  obtain ⟨a, rfl⟩ := (isInK_iff _).mp hp
  refine ⟨(isInK_iff _).mpr ⟨a * addressOfIndex v, (ofK_mul _ _).symm⟩, ?_⟩
  rw [← ofK_mul]
  simpa using hr

/-- **A `KECCAK` command holds** when its seventeen words do, with its output run's length. -/
theorem keccak_sat {ins outs : List (Tm X)} {f : KeccakFlags} (hi : ins.length = 17)
    (ho : outs.length = keccakOutCount f) (h : KeccakHolds f (ins.map (Tm.eval ρ)) (outs.map (Tm.eval ρ))) :
    Cmd.Sat rd ρ (.keccak ins outs f) :=
  ⟨by simpa using hi, by simpa using ho, h⟩

/-! ## A value's cells -/

open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

/-- The two cells of 32 bytes. -/
theorem cellsOfBytes_two {B : List UInt8} (hB : B.length = 32) :
    (Prover.cellsOfBytes B).getD 0 0 = E.ofLimbs (kOfBytes B) (kOfBytes (B.drop 8)) 0 ∧
      (Prover.cellsOfBytes B).getD 1 0 = E.ofLimbs (kOfBytes (B.drop 16)) (kOfBytes (B.drop 24)) 0 := by
  constructor <;>
  · rw [Prover.cellsOfBytes, List.getD_eq_getElem _ _ (by simp [hB]), List.getElem_map, List.getElem_range,
      ProverGuest.cellOfBytes_eq (by simp [hB])]
    simp

/-- A mapped list's words have zero top limbs when the map's values do. -/
theorem map_getD_limb2 {α : Type} {f : α → E} (hf : ∀ a, (f a).limb 2 = 0) (l : List α) (j : ℕ) :
    ((l.map f).getD j 0).limb 2 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases l[j]? with _ | a
  · exact limb_zero 2
  · exact hf a

/-- A cell read from bytes has a zero top limb. -/
theorem cellsOfBytes_limb2 (B : List UInt8) (j : ℕ) : ((Prover.cellsOfBytes B).getD j 0).limb 2 = 0 :=
  map_getD_limb2 (fun _ ↦ rfl) _ j

theorem bytesCells_limb2 (v : List UInt8) (j : ℕ) : ((Prover.bytesCells v).getD j 0).limb 2 = 0 :=
  cellsOfBytes_limb2 _ j

/-- A `K` word read from bytes holds them back. -/
theorem toBytes_kOfBytes {x : List UInt8} (h : 8 ≤ x.length) : K.toBytes (kOfBytes x) = x.take 8 :=
  wordBytes_laneOfBytes h

/-- **An 18-byte value's two cells**, its bytes then zeros, are a canonical slot holding it. -/
theorem cellsOfBytes_slot {b : List UInt8} (hb : b.length = 18) :
    slotValue ((Prover.cellsOfBytes (b ++ List.replicate 14 0)).getD 0 0)
        ((Prover.cellsOfBytes (b ++ List.replicate 14 0)).getD 1 0) = b ∧
      SlotTail ((Prover.cellsOfBytes (b ++ List.replicate 14 0)).getD 1 0) := by
  have hB : (b ++ List.replicate 14 (0 : UInt8)).length = 32 := by simp [hb]
  obtain ⟨e0, e1⟩ := cellsOfBytes_two hB
  rw [e0, e1, slotValue_eq]
  simp only [ofLimbs_limb0, ofLimbs_limb1]
  rw [toBytes_kOfBytes (by simp [hb]), toBytes_kOfBytes (by simp [hb]), toBytes_kOfBytes (by simp [hb])]
  match b, hb with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17], _ =>
    refine ⟨rfl, ?_, ?_⟩
    · apply UInt64.toNat_inj.mp
      have h16 := x16.toNat_lt
      have h17 := x17.toNat_lt
      simp [kOfBytes, laneOfBytes, List.range_succ, UInt64.toNat_shiftRight]
      omega
    · have hz : List.drop 24 ([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] ++
          List.replicate 14 (0 : UInt8)) = wordBytes 0 ++ [] := by
        rw [List.append_nil, show wordBytes 0 = List.replicate 8 0 by decide]
        rfl
      refine (ofLimbs_limb1 _ _ _).trans ?_
      rw [hz, kOfBytes, laneOfBytes_wordBytes_append]
      exact K.ofBits_zero

/-- An 18-byte value's two cells as the hints give them (`Prover.bytesCells`). -/
def valueCells (v : HashSig.Digest) : Prover.Entry := Prover.bytesCells (HashSig.littleEndianBytes 18 v)

theorem valueCells_eq (v : HashSig.Digest) :
    valueCells v = Prover.cellsOfBytes (HashSig.littleEndianBytes 18 v ++ List.replicate 14 0) := by
  have h : (HashSig.littleEndianBytes 18 v).length = 18 := by simp [HashSig.littleEndianBytes]
  rw [valueCells, Prover.bytesCells, List.take_of_length_le h.le, h]

/-- **A value's two cells** as the hints give them are a canonical slot holding it. -/
theorem valueCells_slot (v : HashSig.Digest) :
    slotValue ((valueCells v).getD 0 0) ((valueCells v).getD 1 0) = HashSig.littleEndianBytes 18 v ∧
      SlotTail ((valueCells v).getD 1 0) := by
  rw [valueCells_eq]
  exact cellsOfBytes_slot (by simp [HashSig.littleEndianBytes])

end
end LeanVM.Guest.B1.Sig
