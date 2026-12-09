/-
  LeanVM.Guest.B1.Sig.SpShared

  leanSPHINCS's `KECCAK` commands on 18-byte values: a window's cells as a value's, place mode,
  a one-block hash and a windowed sponge, as the reference functions read them.
-/

module

public import LeanVM.Guest.B1.Sig.SpSponge

/-!
# Windows of values

An 18-byte value `v` (a number below `2^144`) at the window at byte `2k` is two cells,
`wcell k v 0` and `wcell k v 1`: the number `v · 2^(16k)` split at bit `128` (`windowCells`).

* `windowCells_eq_wcell`: a `KECCAK`'s window is the window of its state's first 18 bytes;
* `keccakWordsM_place`: place mode writes the window of the value its first two read cells hold;
* `keccakWordsM_one`: a one-block hash in window mode writes the window of `hashV cs len`, the
  truncated Keccak-256 of the first `len` bytes of the message cells `cs`, its read cells the
  padded message (`padCells`) and the zero capacity;
* `satList_spongeW_hash`: a windowed sponge writes the window of `hashV`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- Cell `j < 2` of the window at byte `2k` of the 18-byte value `v`. -/
def wcell (k v j : ℕ) : E := eOfNat128 (v * 2 ^ (16 * k) / 2 ^ (128 * j))

/-- **The truncated hash of a message**: the first 18 bytes of the Keccak-256 of the first `len`
bytes of the cells `cs`, as a number. -/
def hashV (cs : List E) (len : ℕ) : ℕ :=
  (HashSig.truncateHash (Node.keccakBits ((cellsBytes cs).take len))).toNat

theorem hashV_lt (cs : List E) (len : ℕ) : hashV cs len < 2 ^ 144 :=
  (HashSig.truncateHash (Node.keccakBits ((cellsBytes cs).take len))).isLt

/-- **A `KECCAK`'s window is the window of its state's first 18 bytes.** -/
theorem windowCells_eq_wcell (k : Fin 8) (S : KeccakState) :
    windowCells k S 0 = wcell k.val (windowValue S) 0 ∧
      windowCells k S 1 = wcell k.val (windowValue S) 1 := by
  refine ⟨?_, ?_⟩
  · rw [windowCells_zero]; simp [wcell]
  · rw [windowCells_one]; simp [wcell]

/-- Two written cells are a window: the first two of `windowCells k S`. -/
theorem outs_window {outs : List E} (ho : outs.length = 2) {k : Fin 8} {S : KeccakState} :
    (∀ c : Fin 13, c.val < 2 → cells13 outs c = windowCells k S c) ↔
      outs = [wcell k.val (windowValue S) 0, wcell k.val (windowValue S) 1] := by
  obtain ⟨h0, h1⟩ := windowCells_eq_wcell k S
  match outs, ho with
  | [a, b], _ =>
    constructor
    · intro h
      have e0 := h 0 (by decide)
      have e1 := h 1 (by decide)
      have e0' : a = windowCells k S 0 := e0
      have e1' : b = windowCells k S 1 := e1
      rw [e0', e1', h0, h1]
    · intro h c hc
      simp only [List.cons.injEq, and_true] at h
      match c, hc with
      | ⟨0, _⟩, _ => simp [cells13, h.1, h0]
      | ⟨1, _⟩, _ => simp [cells13, h.2, h1]

/-- **Place mode**: the two cells written are the window of the value the first two read cells
hold. -/
theorem keccakWordsM_place {ins outs : List E} (hi : ins.length = 13) (k : Fin 8) :
    KeccakWordsM ins outs (.place k) ↔ outs = [wcell k.val (valueOf (cells13 ins 0) (cells13 ins 1)).toNat 0,
      wcell k.val (valueOf (cells13 ins 0) (cells13 ins 1)).toNat 1] := by
  unfold KeccakWordsM KeccakCellsRelation
  constructor
  · rintro ⟨-, ho, h⟩
    rw [← windowValue_stateOfCells]
    exact (outs_window ho).mp fun c hc => h c hc
  · intro h
    have ho : outs.length = 2 := by rw [h]; rfl
    refine ⟨hi, ho, fun c hc => ?_⟩
    rw [← windowValue_stateOfCells] at h
    exact (outs_window ho).mpr h c hc

/-- **A one-block hash in window mode**: from read cells holding the padded first `len < 136`
bytes of the cells `cs` and the zero capacity, the two cells written are the window of
`hashV cs len`. -/
theorem keccakWordsM_one {ins outs cs : List E} {len : ℕ} (k : Fin 8) (hi : ins.length = 13)
    (hlen : len ≤ 16 * cs.length) (hlt : len < rate)
    (hz : ∀ j, len ≤ j → (cellsBytes cs).getD j 0 = 0)
    (hrate : ∀ c : Fin 13, c.val < 9 → cells13 ins c = (padCells cs len).getD c 0)
    (hcap : ∀ c : Fin 13, 9 ≤ c.val → cells13 ins c = 0) :
    KeccakWordsM ins outs (.window false k) ↔
      outs = [wcell k.val (hashV cs len) 0, wcell k.val (hashV cs len) 1] := by
  have hw := windowValue_one hlen hlt hz hrate hcap
  unfold KeccakWordsM KeccakCellsRelation
  constructor
  · rintro ⟨-, ho, h⟩
    rw [hashV, ← hw]
    exact (outs_window ho).mp fun c hc => h c hc
  · intro h
    have ho : outs.length = 2 := by rw [h]; rfl
    refine ⟨hi, ho, fun c hc => ?_⟩
    rw [hashV, ← hw] at h
    exact (outs_window ho).mpr h c hc

/-- The bytes of `cs ++ [x]` past `x`'s first `m` are zero when `x`'s number is below `256^m`. -/
theorem getD_cellsBytes_last (cs : List E) {x : E} {m : ℕ} (hx : cellNat x < 256 ^ m) (j : ℕ)
    (hj : 16 * cs.length + m ≤ j) : (cellsBytes (cs ++ [x])).getD j 0 = 0 := by
  rw [cellsBytes, List.flatMap_append, List.flatMap_singleton, ← cellsBytes,
    getD_append_right' (by rw [length_cellsBytes]; omega), length_cellsBytes, cellBytes_eq_leBytes]
  by_cases h16 : j - 16 * cs.length < 16
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h16), Option.getD_some,
      getElem_leBytes,
      Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rfl
  · exact getD_of_length_le (by simp; omega)

private theorem modify_append_lt {α : Type} (r : List α) (f : α → α) :
    ∀ (l : List α) {i : ℕ}, i < l.length → (l ++ r).modify i f = l.modify i f ++ r
  | [], _, h => by simp at h
  | a :: l, 0, _ => by simp [List.modify_zero_cons]
  | a :: l, i + 1, h => by
    simp [List.modify_succ_cons, modify_append_lt r f l (i := i) (by simpa using h)]

private theorem modify_append_ge {α : Type} (r : List α) (f : α → α) :
    ∀ (l : List α) {i : ℕ}, l.length ≤ i → (l ++ r).modify i f = l ++ r.modify (i - l.length) f
  | [], i, _ => by simp
  | a :: l, i + 1, h => by
    simp [List.modify_succ_cons, modify_append_ge r f l (i := i) (by simpa using h)]

/-- **The padded block of a short message**: `n < 8` cells `cs`, then a last cell `x` of `m < 16`
bytes, `len = 16 n + m` bytes in all: the padding's `0x01` in `x`, zeros, the `0x80` in cell `8`. -/
theorem padCells_short (cs : List E) (x : E) (m : ℕ) (hn : cs.length < 8) (hm : m < 16) :
    padCells (cs ++ [x]) (16 * cs.length + m) =
      cs ++ [x + byteCell (16 * cs.length + m) 1] ++ List.replicate (7 - cs.length) 0 ++
        [0 + byteCell 135 0x80] := by
  have hl : (16 * cs.length + m) / rate = 0 := Nat.div_eq_of_lt (by simp only [rate]; omega)
  have hr : padRead (16 * cs.length + m) = 9 := by rw [padRead, hl]
  have hq : (16 * cs.length + m) / 16 = cs.length := by omega
  have hp : (rate * ((16 * cs.length + m) / rate + 1) - 1) / 16 = 8 := by rw [hl]; rfl
  have hp' : rate * ((16 * cs.length + m) / rate + 1) - 1 = 135 := by rw [hl]; rfl
  have hrep : List.replicate (9 - (cs ++ [x]).length) (0 : E) = List.replicate (7 - cs.length) 0 ++ [0] := by
    rw [List.length_append, List.length_singleton, show 9 - (cs.length + 1) = 7 - cs.length + 1 by omega,
      List.replicate_succ']
  rw [padCells, xorByte, xorByte, hr, hq, hp, hp', hrep,
    modify_append_lt _ _ _ (by simp), modify_append_ge _ _ _ (le_refl _), Nat.sub_self,
    List.modify_zero_cons, ← List.append_assoc,
    modify_append_ge _ _ _ (by simp; omega)]
  have h8 : 8 - (cs ++ [x + byteCell (16 * cs.length + m) 1] ++ List.replicate (7 - cs.length) 0).length = 0 := by
    simp; omega
  rw [h8, List.modify_zero_cons]

/-- **A one-block hash of a short message in window mode**: the `KECCAK` reading `n < 8` cells
`cs`, the last cell `x` (`m < 16` bytes, its number below `256^m`) with the padding's `0x01`,
zeros, the padding's `0x80` and the zero capacity, writes the window of
`hashV (cs ++ [x]) (16 n + m)`. -/
theorem keccakWordsM_short {outs : List E} (cs : List E) (x : E) (m : ℕ) (k : Fin 8)
    (hn : cs.length < 8) (hm : m < 16) (hx : cellNat x < 256 ^ m) :
    KeccakWordsM (cs ++ [x + byteCell (16 * cs.length + m) 1] ++ List.replicate (7 - cs.length) 0 ++
        [byteCell 135 0x80, 0, 0, 0, 0]) outs (.window false k) ↔
      outs = [wcell k.val (hashV (cs ++ [x]) (16 * cs.length + m)) 0,
        wcell k.val (hashV (cs ++ [x]) (16 * cs.length + m)) 1] := by
  have hP := padCells_short cs x m hn hm
  have hL : (padCells (cs ++ [x]) (16 * cs.length + m)).length = 9 := by rw [hP]; simp; omega
  have e : cs ++ [x + byteCell (16 * cs.length + m) 1] ++ List.replicate (7 - cs.length) 0 ++
      [byteCell 135 0x80, 0, 0, 0, 0] =
      padCells (cs ++ [x]) (16 * cs.length + m) ++ List.replicate 4 0 := by
    rw [hP, zero_add]; simp
  rw [e]
  refine keccakWordsM_one k (by simp [hL]) (by simp; omega) (by simp only [rate]; omega)
    (getD_cellsBytes_last cs hx) (fun c hc => ?_) (fun c hc => ?_)
  · rw [cells13, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  · rw [cells13, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    rw [hL]
    have : c.val - 9 < 4 := by omega
    match h : c.val - 9, this with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- **A windowed sponge**: its commands hold exactly when its states are the absorbed blocks' and
`out` is the window of `hashV` of the message, the bytes past `len` zero. -/
theorem satList_spongeW_hash {X : Type} {rd : Reader} {ρ : X → E} (st : ℕ → ℕ → Tm X)
    (msg : List (Tm X)) (len : ℕ) (k : Fin 8) (out : List (Tm X)) (ho : out.length = 2)
    (hlen : len ≤ 16 * msg.length)
    (hz : ∀ j, len ≤ j → (cellsBytes (msg.map (Tm.eval ρ))).getD j 0 = 0) :
    Cmd.SatList rd ρ (spongeW st msg len k out) ↔
      (∀ b, 0 < b → b < len / rate + 1 → ∀ c : Fin 13, (st b c).eval ρ =
          spongeSt (padCells (msg.map (Tm.eval ρ)) len) (len / rate + 1) b c) ∧
        out.map (Tm.eval ρ) = [wcell k.val (hashV (msg.map (Tm.eval ρ)) len) 0,
          wcell k.val (hashV (msg.map (Tm.eval ρ)) len) 1] := by
  rw [satList_spongeW st msg len k out ho]
  have hw := windowValue_spongeLast (cells := msg.map (Tm.eval ρ)) (len := len)
    (by rw [List.length_map]; exact hlen) hz
  obtain ⟨h0, h1⟩ := windowCells_eq_wcell k
    (spongeLast (padCells (msg.map (Tm.eval ρ)) len) (len / rate + 1))
  rw [h0, h1, hw]
  rfl

end
end LeanVM.Guest.B1.Sig
