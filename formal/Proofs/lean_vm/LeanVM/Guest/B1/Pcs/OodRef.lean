/-
  LeanVM.Guest.B1.Pcs.OodRef

  `pcs_ood_coordinate`: its reference function and what it means.
-/

module

public import LeanVM.Guest.B1.Pcs.TaggedHash
public import LeanVM.Guest.B1.Pcs.ByteNat
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.Bits
import LeanVM.Protocol.Pcs.OpenPruned
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# A coordinate of the out-of-domain point, from its source

`pcs_ood_coordinate(tabs, c0, c1, c2, root_end, b)` (`guests/lean_ethereum.py`) hashes the `54`
bytes of the out-of-domain input in one `KECCAK`: three cells `c0, c1, c2`, the root's last bytes
`root_end` with the byte `log b` read from the window table (`tabs[b]`) at its byte `5`, the
padding's `0x01` at its byte `6` and `0x80` at the block's last byte. It splits the digest's two
cells into four lanes (`split_limbs`), reverses the bytes of the last three (`pcs_reverse`), and
returns them as an element of `E`, the last lane first.

* `ocRef`: the function read line by line, `pcs_reverse`'s relation a parameter.
* `oodInput n root`, `oodCoordinate n root b`: the input's first `53` bytes, and the coordinate,
  the element of the last `24` bytes of the hash of the input and the byte `b`
  (`oodPoint_getElem?`: coordinate `b` of the Spec's out-of-domain point).
* **`ocRef_sem`**: on the window table, cells that hold the input and `b = g^i`, `i < 32`, with
  `pcs_reverse`'s meaning, the function's relation is "it returns `oodCoordinate n root i`".
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.B1.Digest LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)
open LeanPcs (Digest320 elementOfBytes)

@[expose] public section

variable {rd : Reader}

/-! ## The coordinate -/

/-- **The out-of-domain input** of the root of a commitment to `2^n` words, before the
coordinate's byte: the tag, the version, `n` and the root's bytes. -/
def oodInput (n : ℕ) (root : Digest320) : Bytes :=
  "leanPCS-ood".toUTF8.toList ++ [LeanPcs.version.toUInt8, n.toUInt8] ++ LeanPcs.digestBytes root

theorem length_oodInput (n : ℕ) (root : Digest320) : (oodInput n root).length = 53 := by
  rw [oodInput, List.length_append, List.length_append, LeanPcs.digestBytes_length,
    show "leanPCS-ood".toUTF8.toList.length = 11 by decide +kernel]
  rfl

/-- **Coordinate `b` of the out-of-domain point**: the element of the last `24` bytes of the
Keccak-256 hash of the input and the byte `b`. -/
def oodCoordinate (n : ℕ) (root : Digest320) (b : ℕ) : E :=
  elementOfBytes ((KeccakHash.digestBytes
    (keccak256 (oodInput n root ++ [b.toUInt8]))).drop (32 - 24))

/-- **`oodCoordinate` is the Spec's**: coordinate `b < n` of the out-of-domain point of `root`. -/
theorem oodPoint_getElem? {n b : ℕ} (hb : b < n) (root : Digest320) :
    (Id.run (LeanPcs.oodPointWith (M := Id) keccakF1600 ⟨n, 1⟩ root))[b]? =
      some (oodCoordinate n root b) := by
  rw [LeanPcs.oodPointWith_keccakF1600]
  show ((List.range n).map _)[b]? = _
  rw [List.getElem?_map, List.getElem?_range hb]
  rfl

/-- **The element of a digest's last `24` bytes**, from the cells of its state: the reversed high
limb of cell `1`, the reversed low limb of cell `1`, the reversed high limb of cell `0`. -/
theorem elementOfBytes_state (T : KeccakState) :
    elementOfBytes ((KeccakHash.digestBytes (digestOf T)).drop (32 - 24)) =
      E.ofLimbs (reverseK ((cellN T false 1).limb 1)) (reverseK ((cellN T false 1).limb 0))
        (reverseK ((cellN T false 0).limb 1)) := by
  rw [← elementOfBytes_reverse]
  rfl

/-! ## The reference function -/

/-- The names of `pcs_ood_coordinate`. -/
inductive OcName where
  | tabs | c0 | c1 | c2 | rend | b | tb | d0 | d1 | lo0 | lo1 | r3 | r2 | r1
  deriving DecidableEq

instance : Coded OcName where
  code
    | .tabs => 0
    | .c0 => 1
    | .c1 => 2
    | .c2 => 3
    | .rend => 4
    | .b => 5
    | .tb => 6
    | .d0 => 7
    | .d1 => 8
    | .lo0 => 9
    | .lo1 => 10
    | .r3 => 11
    | .r2 => 12
    | .r1 => 13

/-- The input's fourth cell: the root's last bytes, the coordinate's byte at byte `5` and the
padding's `0x01` at byte `6`. -/
def ocLast : Tm OcName :=
  .add (.add (.v .rend) (.mul (.v .tb) (.const (word (2 ^ 40) 0)))) (.const (word (2 ^ 48) 0))

/-- The high limb `split_limbs` derives of a cell `d` from its hinted low limb `lo`. -/
def ocHi (d lo : OcName) : Tm OcName := .mul (.add (.v d) (.v lo)) (.const (word 1 0 1))

/-- A fresh one-block `KECCAK`'s flags: the digest's two cells. -/
def ocFlags : KeccakFlags := { two := true }

/-- **`pcs_ood_coordinate(tabs, c0, c1, c2, root_end, b)`**, `pcs_reverse` (`rev`) of relation
`R`. -/
def ocRef (rev : FnId) (R : Reader → List E → List E → Prop) : Func OcName where
  params := [.tabs, .c0, .c1, .c2, .rend, .b]
  body := [.load (.v .tb) (.mul (.v .tabs) (.v .b)) 0,
    .keccak [.v .c0, .v .c1, .v .c2, ocLast, .const 0, .const 0, .const 0, .const 0,
        .const (word (2 ^ 63) 0), .const 0, .const 0, .const 0, .const 0, .const 0, .const 0,
        .const 0, .const 0] [.v .d0, .v .d1] ocFlags,
    .inK (.v .lo0) (ocHi .d0 .lo0),
    .inK (.v .lo1) (ocHi .d1 .lo1),
    .call rev R [.v .tabs, ocHi .d1 .lo1] [.v .r3],
    .call rev R [.v .tabs, .v .lo1] [.v .r2],
    .call rev R [.v .tabs, ocHi .d0 .lo0] [.v .r1]]
  rets := [.add (.add (.v .r3) (.mul (.const (word 0 1)) (.v .r2)))
    (.mul (.const (word 0 0 1)) (.v .r1))]

/-! ## Its meaning -/

/-- The padded cells of the `54`-byte input. -/
theorem padCells_ood (c0 c1 c2 c3 : E) :
    padCells [c0, c1, c2, c3] 54 =
      [c0, c1, c2, c3 + word (2 ^ 48) 0, 0, 0, 0, 0, word (2 ^ 63) 0] := by
  simp [padCells, xorByte, padRead, rate, byteCell, List.modify, word]

/-- The window table's entry of `i < 32`, moved to a cell's byte `5`. -/
theorem tabByte :
    ∀ i < 32, LeanVM.Protocol.Verifier.eOfNat i * word (2 ^ 40) 0 = byteCell 53 i := by
  decide +kernel

/-- The low limb of a word of `K`. -/
theorem limb0_ofK (a : K) : (ofK a).limb 0 = a := by
  rw [ofK_eq_ofLimbs]
  rfl

/-- The zero state's cells are zero. -/
theorem cellN_zero (odd : Bool) (c : ℕ) : cellN zeroState odd c = 0 := by
  unfold cellN
  split
  · exact cellsOfState_zero odd _
  · rfl

/-- **The `KECCAK` of the input's four cells**, the coordinate's byte in the fourth: the cells have
zero top limbs, and the output cells are the first two of the state of Keccak-256 of the input and
the byte. -/
theorem ood_keccak_iff {c0 c1 c2 rend d0 d1 : E} {n i : ℕ} {root : Digest320} (hi : i < 32)
    (hbytes : cellsBytes [c0, c1, c2, rend] = oodInput n root ++ List.replicate 11 0) :
    KeccakWords [c0, c1, c2, rend + byteCell 53 i + word (2 ^ 48) 0, 0, 0, 0, 0, word (2 ^ 63) 0,
        0, 0, 0, 0, 0, 0, 0, 0] [d0, d1] ocFlags ↔
      (c0.limb 2 = 0 ∧ c1.limb 2 = 0 ∧ c2.limb 2 = 0 ∧ rend.limb 2 = 0) ∧
        d0 = cellN (spongeState 0x01 (oodInput n root ++ [i.toUInt8])) false 0 ∧
        d1 = cellN (spongeState 0x01 (oodInput n root ++ [i.toUInt8])) false 1 := by
  have hx : cellsBytes (xorByte [c0, c1, c2, rend] (oodInput n root).length i) =
      (oodInput n root ++ [i.toUInt8]) ++ List.replicate
        (16 * [c0, c1, c2, rend].length - (oodInput n root ++ [i.toUInt8]).length) 0 :=
    cellsBytes_xorByte hi (by rw [hbytes, length_oodInput]; rfl) (by rw [length_oodInput]; simp)
  rw [length_oodInput] at hx
  have hcells : xorByte [c0, c1, c2, rend] 53 i = [c0, c1, c2, rend + byteCell 53 i] := rfl
  rw [hcells] at hx
  have hlen : (oodInput n root ++ [i.toUInt8]).length = 54 := by
    rw [List.length_append, length_oodInput]; rfl
  have htake : (cellsBytes [c0, c1, c2, rend + byteCell 53 i]).take 54 =
      oodInput n root ++ [i.toUInt8] := by rw [hx, ← hlen, List.take_left]
  have hz : ∀ j, 54 ≤ j → (cellsBytes [c0, c1, c2, rend + byteCell 53 i]).getD j 0 = 0 :=
    fun j hj => by
      rw [hx, getD_append_right' (by rw [hlen]; exact hj), List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      split <;> rfl
  have hO := (one_block (cells := [c0, c1, c2, rend + byteCell 53 i]) (len := 54) (by simp)
    (by decide) hz rfl).1
  rw [htake] at hO
  have hstate : absorbBlock zeroState (blockBytes false
      (padCells [c0, c1, c2, rend + byteCell 53 i] 54)) =
        spongeState 0x01 (oodInput n root ++ [i.toUInt8]) := by
    rw [hO, spongeState, hlen]
    rfl
  have hins : [c0, c1, c2, rend + byteCell 53 i + word (2 ^ 48) 0, 0, 0, 0, 0, word (2 ^ 63) 0,
      0, 0, 0, 0, 0, 0, 0, 0] = blockWords
        (fun c => (padCells [c0, c1, c2, rend + byteCell 53 i] 54).getD c 0) fun _ => 0 := by
    rw [padCells_ood]
    rfl
  rw [hins, keccakWords_block (flags := ocFlags) rfl (S := zeroState)
    (blk := padCells [c0, c1, c2, rend + byteCell 53 i] 54)
    (fun c _ => by rw [cellN_zero, zero_add]) (fun k _ => (cellN_zero _ _).symm),
    show ocFlags.odd = false from rfl, hstate, keccakWrites_two rfl rfl, padCells_ood]
  have hb5 : (byteCell 53 i).limb 2 = 0 := limb2_byteCell _ _
  constructor
  · rintro ⟨-, ht, h0, h1⟩
    have t3 := ht 3 (by decide)
    simp only [List.getD_cons_succ, List.getD_cons_zero, limb_add, hb5, add_zero] at t3
    have t3' : rend.limb 2 = 0 := by
      have : (word (2 ^ 48) 0).limb 2 = 0 := rfl
      rwa [this, add_zero] at t3
    exact ⟨⟨ht 0 (by decide), ht 1 (by decide), ht 2 (by decide), t3'⟩,
      h0.trans (cellN_fin _ false 0).symm, h1.trans (cellN_fin _ false 1).symm⟩
  · rintro ⟨⟨t0, t1, t2, t3⟩, h0, h1⟩
    refine ⟨rfl, fun c hc => ?_, h0.trans (cellN_fin _ false 0), h1.trans (cellN_fin _ false 1)⟩
    interval_cases c
    · exact t0
    · exact t1
    · exact t2
    · show (rend + byteCell 53 i + word (2 ^ 48) 0).limb 2 = 0
      rw [limb_add, limb_add, t3, hb5]
      rfl
    all_goals rfl

/-- `ocRef`'s commands at a valuation. -/
private theorem ocRef_body_iff (rev : FnId) (R : Reader → List E → List E → Prop)
    (ρ : OcName → E) :
    Cmd.SatList rd ρ (ocRef rev R).body ↔
      LoadHolds rd (ρ .tabs * ρ .b) 0 (ρ .tb) ∧
        KeccakWords [ρ .c0, ρ .c1, ρ .c2, ρ .rend + ρ .tb * word (2 ^ 40) 0 + word (2 ^ 48) 0,
          0, 0, 0, 0, word (2 ^ 63) 0, 0, 0, 0, 0, 0, 0, 0, 0] [ρ .d0, ρ .d1] ocFlags ∧
        (IsInK (ρ .lo0) ∧ IsInK ((ρ .d0 + ρ .lo0) * word 1 0 1)) ∧
        (IsInK (ρ .lo1) ∧ IsInK ((ρ .d1 + ρ .lo1) * word 1 0 1)) ∧
        R rd [ρ .tabs, (ρ .d1 + ρ .lo1) * word 1 0 1] [ρ .r3] ∧
        R rd [ρ .tabs, ρ .lo1] [ρ .r2] ∧ R rd [ρ .tabs, (ρ .d0 + ρ .lo0) * word 1 0 1] [ρ .r1] := by
  simp only [ocRef, ocLast, ocHi, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    List.map_cons, List.map_nil, Tm.eval]

/-- The honest valuation of the names. -/
def ocVal (tabs c0 c1 c2 rend b tb d0 d1 r3 r2 r1 : E) : OcName → E
  | .tabs => tabs
  | .c0 => c0
  | .c1 => c1
  | .c2 => c2
  | .rend => rend
  | .b => b
  | .tb => tb
  | .d0 => d0
  | .d1 => d1
  | .lo0 => ofK (d0.limb 0)
  | .lo1 => ofK (d1.limb 0)
  | .r3 => r3
  | .r2 => r2
  | .r1 => r1

/-- **The coordinate from the digest's two cells**: three limbs reversed. -/
theorem elementOfBytes_state' (T : KeccakState) :
    ofK (reverseK ((cellN T false 1).limb 1)) + word 0 1 *
        ofK (reverseK ((cellN T false 1).limb 0)) +
      word 0 0 1 * ofK (reverseK ((cellN T false 0).limb 1)) =
        elementOfBytes ((KeccakHash.digestBytes (digestOf T)).drop (32 - 24)) := by
  rw [elementOfBytes_state, word_y, word_y_sq, ofK_add_y_mul_ofK, add_y_mul_y_mul_ofK]
  simp

/-- The state of Keccak-256 of the out-of-domain input and the byte `i`. -/
noncomputable abbrev oodState (n : ℕ) (root : Digest320) (i : ℕ) : KeccakState :=
  spongeState 0x01 (oodInput n root ++ [i.toUInt8])

/-- **The honest valuation satisfies `ocRef`'s commands and returns the coordinate**: on the window
table, four cells with zero top limbs that hold the input, and `b = g^i` with `i < 32`, where `R`
holds of the three limbs reversed. -/
theorem ocRef_sat (rev : FnId) (R : Reader → List E → List E → Prop) {tabs c0 c1 c2 rend : E}
    {n i : ℕ} {root : Digest320} (ht : WinTabs rd tabs) (hi : i < 32)
    (hbytes : cellsBytes [c0, c1, c2, rend] = oodInput n root ++ List.replicate 11 0)
    (htop : c0.limb 2 = 0 ∧ c1.limb 2 = 0 ∧ c2.limb 2 = 0 ∧ rend.limb 2 = 0)
    (h3 : R rd [tabs, ofK ((cellN (oodState n root i) false 1).limb 1)]
      [ofK (reverseK ((cellN (oodState n root i) false 1).limb 1))])
    (h2 : R rd [tabs, ofK ((cellN (oodState n root i) false 1).limb 0)]
      [ofK (reverseK ((cellN (oodState n root i) false 1).limb 0))])
    (h1 : R rd [tabs, ofK ((cellN (oodState n root i) false 0).limb 1)]
      [ofK (reverseK ((cellN (oodState n root i) false 0).limb 1))]) :
    Cmd.SatList rd (ocVal tabs c0 c1 c2 rend (gen ^ i) (Verifier.eOfNat i)
        (cellN (oodState n root i) false 0) (cellN (oodState n root i) false 1)
        (ofK (reverseK ((cellN (oodState n root i) false 1).limb 1)))
        (ofK (reverseK ((cellN (oodState n root i) false 1).limb 0)))
        (ofK (reverseK ((cellN (oodState n root i) false 0).limb 1)))) (ocRef rev R).body ∧
      (ocRef rev R).rets.map (Tm.eval (ocVal tabs c0 c1 c2 rend (gen ^ i) (Verifier.eOfNat i)
        (cellN (oodState n root i) false 0) (cellN (oodState n root i) false 1)
        (ofK (reverseK ((cellN (oodState n root i) false 1).limb 1)))
        (ofK (reverseK ((cellN (oodState n root i) false 1).limb 0)))
        (ofK (reverseK ((cellN (oodState n root i) false 0).limb 1))))) =
        [oodCoordinate n root i] := by
  generalize hT : oodState n root i = T at h1 h2 h3 ⊢
  have hsplit : ∀ d : E, d.limb 2 = 0 → ∀ lo : E,
      (IsInK lo ∧ IsInK ((d + lo) * word 1 0 1)) ↔ lo = ofK (d.limb 0) := fun d hd lo => by
    rw [word_y_inv, split_iff]
    exact and_iff_right hd
  have hhi : ∀ d : E, d.limb 2 = 0 → (d + ofK (d.limb 0)) * word 1 0 1 = ofK (d.limb 1) :=
    fun d hd => by rw [word_y_inv, split_hi hd]
  have hd2 : ∀ c : ℕ, (cellN T false c).limb 2 = 0 := fun c => limb2_cellN T false c
  refine ⟨(ocRef_body_iff rev R _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show LoadHolds rd (tabs * gen ^ i) 0 (Verifier.eOfNat i)
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    exact ht i (by simp only [winTabBits]; omega)
  · show KeccakWords [c0, c1, c2, rend + Verifier.eOfNat i * word (2 ^ 40) 0 + word (2 ^ 48) 0,
      0, 0, 0, 0, word (2 ^ 63) 0, 0, 0, 0, 0, 0, 0, 0, 0] [cellN T false 0, cellN T false 1]
      ocFlags
    rw [tabByte i hi, ood_keccak_iff hi hbytes, ← hT]
    exact ⟨htop, rfl, rfl⟩
  · exact (hsplit _ (hd2 _) _).mpr rfl
  · exact (hsplit _ (hd2 _) _).mpr rfl
  · show R rd [tabs, (cellN T false 1 + ofK ((cellN T false 1).limb 0)) * word 1 0 1] _
    rw [hhi _ (hd2 _)]
    exact h3
  · exact h2
  · show R rd [tabs, (cellN T false 0 + ofK ((cellN T false 0).limb 0)) * word 1 0 1] _
    rw [hhi _ (hd2 _)]
    exact h1
  · simp only [ocRef, List.map_cons, List.map_nil, Tm.eval, ocVal]
    rw [elementOfBytes_state', oodCoordinate, keccak256_eq_spongeState, ← hT]

/-- **`ocRef`'s relation**: on the window table, four cells with zero top limbs that hold the
input, and `b = g^i` with `i < 32`, where `R` is `pcs_reverse`'s meaning, the function returns
coordinate `i` of the out-of-domain point. -/
theorem ocRef_sem {rev : FnId} {R : Reader → List E → List E → Prop} {tabs c0 c1 c2 rend : E}
    {n i : ℕ} {root : Digest320} (ht : WinTabs rd tabs) (hi : i < 32)
    (hR : ∀ x rets, R rd [tabs, x] rets ↔ IsInK x ∧ rets = [ofK (reverseK (x.limb 0))])
    (hbytes : cellsBytes [c0, c1, c2, rend] = oodInput n root ++ List.replicate 11 0)
    (htop : c0.limb 2 = 0 ∧ c1.limb 2 = 0 ∧ c2.limb 2 = 0 ∧ rend.limb 2 = 0) (rets : List E) :
    (ocRef rev R).Sem rd [tabs, c0, c1, c2, rend, gen ^ i] rets ↔
      rets = [oodCoordinate n root i] := by
  have htb : ∀ w, LoadHolds rd (tabs * gen ^ i) 0 w ↔ w = Verifier.eOfNat i := fun w => by
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    exact ⟨fun h => loadHolds_unique h (ht i (by simp only [winTabBits]; omega)),
      fun h => h ▸ ht i (by simp only [winTabBits]; omega)⟩
  have hco := elementOfBytes_state'
  have hsplit : ∀ d : E, d.limb 2 = 0 → ∀ lo : E,
      (IsInK lo ∧ IsInK ((d + lo) * word 1 0 1)) ↔ lo = ofK (d.limb 0) := fun d hd lo => by
    rw [word_y_inv, split_iff]
    exact and_iff_right hd
  have hhi : ∀ d : E, d.limb 2 = 0 → (d + ofK (d.limb 0)) * word 1 0 1 = ofK (d.limb 1) :=
    fun d hd => by rw [word_y_inv, split_hi hd]
  have hd2 : ∀ (T : KeccakState) (c : ℕ), (cellN T false c).limb 2 = 0 := fun T c =>
    limb2_cellN T false c
  constructor
  · rintro ⟨ρ, hp, hb, rfl⟩
    simp only [ocRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, hbi⟩ := hp
    obtain ⟨hl, hk, hs0, hs1, h3, h2, h1⟩ := (ocRef_body_iff rev R ρ).mp hb
    rw [hbi, htb] at hl
    rw [hl, tabByte i hi, ood_keccak_iff hi hbytes] at hk
    obtain ⟨-, hd0, hd1⟩ := hk
    rw [hd0] at hs0 h1
    rw [hd1] at hs1 h3
    rw [hsplit _ (hd2 _ _)] at hs0 hs1
    rw [hs0, hhi _ (hd2 _ _), hR] at h1
    rw [hs1, hhi _ (hd2 _ _), hR] at h3
    rw [hs1, hR] at h2
    simp only [limb0_ofK] at h1 h2 h3
    simp only [ocRef, List.map_cons, List.map_nil, Tm.eval, List.cons.injEq, and_true]
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    obtain ⟨-, h3⟩ := h3
    simp only [List.cons.injEq, and_true] at h1 h2 h3
    rw [h1, h2, h3, hco, oodCoordinate, keccak256_eq_spongeState]
  · rintro rfl
    obtain ⟨hsat, hret⟩ := ocRef_sat rev R ht hi hbytes htop
      (by rw [hR, limb0_ofK]; exact ⟨ofK_isInK _, rfl⟩)
      (by rw [hR, limb0_ofK]; exact ⟨ofK_isInK _, rfl⟩)
      (by rw [hR, limb0_ofK]; exact ⟨ofK_isInK _, rfl⟩)
    exact ⟨_, rfl, hsat, hret⟩

end
end LeanVM.Guest.B1.Pcs
