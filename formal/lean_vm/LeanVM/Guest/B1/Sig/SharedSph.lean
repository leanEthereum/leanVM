/-
  LeanVM.Guest.B1.Sig.SharedSph

  What leanSPHINCS's honest words share with every module that builds them: bytes of numbers, the
  hinted cells and slots of 20-byte values, the memory's words for range checks and table reads,
  the nodes of a climb, and an addressed hash's step.
-/

module

public import LeanVM.Guest.B1.Sig.KeyStream
public import LeanVM.Guest.B1.Sig.SpToNat
public import Statement.LeanVmGuestProver
import LeanVM.Guest.Value.Tower
import LeanVM.Facts.Lanes
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Shared helpers of the honest words

* `sph_leBytes_leNat`, `lane_leNat`: a number's little-endian bytes and back; a lane read from bytes is
  their number.
* `cellOfBytes_eq`, `sph_lowBytesWord_eq`: the hints' cells (`Prover.cellOfBytes`, `Prover.lowBytesWord`)
  as numbers; `bytesCells_slot`: a 20-byte value's two cells are a canonical slot holding it.
* `rcWord`, `range_rc`, `loadHolds_mul_gen`: a range check and a table read at their words from
  memory.
* `climbAt`: the nodes of a climb.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Little-endian numbers -/

theorem sph_leBytes_succ (n k : ℕ) : leBytes n (k + 1) = UInt8.ofNat n :: leBytes (n / 256) k := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  cases i with
  | zero => simp [getElem_leBytes]
  | succ i => simp [getElem_leBytes, Nat.div_div_eq_div_mul, pow_succ']

theorem leNat_cons (c : UInt8) (b : List UInt8) : leNat (c :: b) = c.toNat + 256 * leNat b := rfl

theorem sph_leNat_lt (b : List UInt8) : leNat b < 256 ^ b.length := by
  induction b with
  | nil => simp [leNat]
  | cons c b ih =>
    rw [leNat_cons, List.length_cons, pow_succ]
    have := c.toNat_lt
    omega

/-- **A byte string is its number's bytes.** -/
theorem sph_leBytes_leNat : ∀ b : List UInt8, leBytes (leNat b) b.length = b
  | [] => rfl
  | c :: b => by
    rw [List.length_cons, sph_leBytes_succ, leNat_cons, show (c.toNat + 256 * leNat b) / 256 = leNat b by
      have := c.toNat_lt; omega, sph_leBytes_leNat b]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [toNat_uint8_ofNat]
    have := c.toNat_lt
    omega

/-- Byte `k` of a number of bytes. -/
theorem leNat_div_mod (c : List UInt8) (k : ℕ) : leNat c / 256 ^ k % 256 = (c.getD k 0).toNat := by
  induction c generalizing k with
  | nil => simp [leNat]
  | cons x c ih =>
    have hx := x.toNat_lt
    cases k with
    | zero =>
      simp only [leNat_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
      omega
    | succ k =>
      rw [List.getD_cons_succ, ← ih k, pow_succ', ← Nat.div_div_eq_div_mul,
        show leNat (x :: c) / 256 = leNat c by rw [leNat_cons]; omega]

/-- **A lane read from bytes is the number of its first eight.** -/
theorem lane_leNat (b : List UInt8) : littleEndianLane b 0 = UInt64.ofNat (leNat (b.take 8)) := by
  have hl : leNat (b.take 8) < 2 ^ 64 := by
    have := sph_leNat_lt (b.take 8)
    have h8 : (b.take 8).length ≤ 8 := by simp
    calc _ < 256 ^ (b.take 8).length := this
      _ ≤ 256 ^ 8 := Nat.pow_le_pow_right (by norm_num) h8
      _ = 2 ^ 64 := by norm_num
  refine eq_of_bytes fun k hk => ?_
  rw [byteOf_littleEndianLane _ hk]
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl,
    show 2 ^ (8 * k) = 256 ^ k by rw [pow_mul]; norm_num, leNat_div_mod,
    show (b.take 8).getD k 0 = b.getD k 0 by
      simp [List.getD_eq_getElem?_getD, hk]]

theorem lane_toNat (b : List UInt8) : (littleEndianLane b 0).toNat = leNat (b.take 8) := by
  have hl : leNat (b.take 8) < 2 ^ 64 := by
    have := sph_leNat_lt (b.take 8)
    have h8 : (b.take 8).length ≤ 8 := by simp
    calc _ < 256 ^ (b.take 8).length := this
      _ ≤ 256 ^ 8 := Nat.pow_le_pow_right (by norm_num) h8
      _ = 2 ^ 64 := by norm_num
  rw [lane_leNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl]

/-- A hint's `K` word of up to eight bytes is the word of their number. -/
theorem sph_lowBytesWord_eq (b : List UInt8) : Prover.lowBytesWord b = word (leNat (b.take 8)) 0 := by
  rw [Prover.lowBytesWord, lane_leNat]
  rfl

/-- A hint's cell of bytes is the cell of the numbers of its two halves. -/
theorem cellOfBytes_eq (b : List UInt8) :
    Prover.cellOfBytes b = cellOf (leNat (b.take 8)) (leNat ((b.drop 8).take 8)) := by
  rw [Prover.cellOfBytes, littleEndianLane_eq_drop b 1, Nat.mul_one, lane_leNat, lane_leNat]
  rfl

/-! ## Cells and slots of values -/

theorem leNat_take_lt (b : List UInt8) (n : ℕ) : leNat (b.take n) < 2 ^ (8 * n) := by
  have := sph_leNat_lt (b.take n)
  have h : (b.take n).length ≤ n := by simp
  calc _ < 256 ^ (b.take n).length := this
    _ ≤ 256 ^ n := Nat.pow_le_pow_right (by norm_num) h
    _ = 2 ^ (8 * n) := by rw [pow_mul]; norm_num

/-- **A cell of sixteen bytes or more holds them.** -/
theorem sph_cellBytes_cellOfBytes {b : List UInt8} (hb : 16 ≤ b.length) :
    cellBytes (Prover.cellOfBytes b) = b.take 16 := by
  have h0 := leNat_take_lt b 8
  have h1 := leNat_take_lt (b.drop 8) 8
  rw [cellOfBytes_eq, cellBytes_cellOf (by simpa using h0) (by simpa using h1)]
  have e0 : leBytes (leNat (b.take 8)) 8 = b.take 8 := by
    have := sph_leBytes_leNat (b.take 8)
    rwa [List.length_take, min_eq_left (by omega)] at this
  have e1 : leBytes (leNat ((b.drop 8).take 8)) 8 = (b.drop 8).take 8 := by
    have := sph_leBytes_leNat ((b.drop 8).take 8)
    rwa [List.length_take, List.length_drop, min_eq_left (by omega)] at this
  rw [e0, e1, ← List.take_add]

/-- The slot cell `j` of a 20-byte value, as the hints give it (`Prover.bytesCells`). -/
def slotCell (v : List UInt8) (j : ℕ) : E := (Prover.bytesCells v).getD j 0

theorem slotCell_zero (v : List UInt8) : slotCell v 0 = Prover.cellOfBytes (v.take 16) := rfl

theorem slotCell_one (v : List UInt8) : slotCell v 1 = Prover.lowBytesWord ((v.drop 16).take 4) := rfl

theorem slotCell_limb2 (v : List UInt8) (j : ℕ) : (slotCell v j).limb 2 = 0 := by
  unfold slotCell Prover.bytesCells
  rcases j with _ | _ | j
  · rfl
  · rfl
  · rw [List.getD_eq_getElem?_getD]
    simp
    exact limb_zero 2

theorem cellNat_word {n : ℕ} (hn : n < 2 ^ 64) : cellNat (word n 0) = n := by
  simp only [cellNat, word, ofLimbs_limb0, ofLimbs_limb1, kToNat_ofBits, K.ofBits_zero,
    Nat.mod_eq_of_lt hn]
  rfl

/-- Four bytes then twelve zeros are the sixteen bytes of their number. -/
theorem leBytes_four {L : List UInt8} (hL : L.length = 4) :
    leBytes (leNat L) 16 = L ++ List.replicate 12 0 := by
  have hlt : leNat L < 256 ^ 4 := by simpa [hL] using sph_leNat_lt L
  have := sph_leBytes_leNat L
  rw [hL] at this
  rw [show (16 : ℕ) = 4 + 12 from rfl, ← leBytes_append, Nat.div_eq_of_lt hlt, this]
  congr 1

/-- A hinted cell of a 20-byte value's last four bytes: its bytes are them then zeros. -/
theorem cellBytes_slotCell_one {v : List UInt8} (hv : v.length = 20) :
    cellBytes (slotCell v 1) = (v.drop 16).take 4 ++ List.replicate 12 0 := by
  have h4 : ((v.drop 16).take 4).length = 4 := by simp [hv]
  have hlt : leNat ((v.drop 16).take 4) < 256 ^ 4 := by simpa [h4] using sph_leNat_lt ((v.drop 16).take 4)
  rw [slotCell_one, sph_lowBytesWord_eq, List.take_of_length_le (by omega), cellBytes_eq_leBytes,
    cellNat_word (by omega), leBytes_four h4]

/-- **A 20-byte value's two hinted cells are a canonical slot holding it.** -/
theorem bytesCells_slot {v : List UInt8} (hv : v.length = 20) :
    slotValue (slotCell v 0) (slotCell v 1) = v ∧ SlotTail (slotCell v 1) := by
  have h4 : ((v.drop 16).take 4).length = 4 := by simp [hv]
  have hlt : leNat ((v.drop 16).take 4) < 256 ^ 4 := by simpa [h4] using sph_leNat_lt ((v.drop 16).take 4)
  refine ⟨?_, ?_⟩
  · rw [slotValue, placedBytes, keccakValueBytes]
    show ((cellsBytes [slotCell v 0, slotCell v 1]).drop (2 * (0 : Fin 8).val)).take 20 = v
    simp only [cellsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_zero,
      Nat.mul_zero, List.drop_zero]
    rw [slotCell_zero, sph_cellBytes_cellOfBytes (by simp [hv]), cellBytes_slotCell_one hv,
      List.take_take, min_self, ← List.append_assoc,
      show (v.drop 16).take 4 = v.drop 16 by rw [List.take_of_length_le (by simp [hv])]]
    simp only [List.take_append_drop]
    exact List.take_left' hv
  · rw [slotCell_one, sph_lowBytesWord_eq, List.take_of_length_le (by omega)]
    refine ⟨?_, rfl⟩
    show (UInt64.ofNat (leNat ((v.drop 16).take 4))) >>> 32 = 0
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (by omega)]
    rfl

/-! ## Memory -/

/-- The word memory holds at `g^i`, `0` where it holds none. -/
def shMemWord (rd : Reader) (i : ℕ) : E := (rd (addressOfIndex i)).getD 0

theorem sh_loadHolds_memWord {rd : Reader} {i : ℕ} (h : (rd (addressOfIndex i)).isSome = true) :
    LoadHolds rd (ofK (addressOfIndex i)) 0 (shMemWord rd i) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  simp only [limb_ofK, shMemWord, hw, Option.getD_some]
  simpa [addressOfIndex] using hw

/-- **A range check of `g^a` under `g^n`**, `a ≤ n`, its witnesses read from a memory defined at
`g^a` and `g^(n - a)`. -/
theorem sh_range_honest {X : Type} {rd : Reader} {ρ : X → E} {x y t1 t2 k : Tm X} {a n : ℕ}
    (ha : a ≤ n) (h1 : (rd (addressOfIndex a)).isSome = true)
    (h2 : (rd (addressOfIndex (n - a))).isSome = true)
    (hx : x.eval ρ = ofK (addressOfIndex a)) (hy : y.eval ρ = ofK (addressOfIndex (n - a)))
    (ht1 : t1.eval ρ = shMemWord rd a) (ht2 : t2.eval ρ = shMemWord rd (n - a))
    (hk : k.eval ρ = ofK (addressOfIndex n)) : Cmd.Sat rd ρ (.range x y t1 t2 k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, ht1]; exact sh_loadHolds_memWord h1
  · rw [hk, hx, hy, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← pow_add,
      Nat.add_sub_cancel' ha]
  · rw [hy, ht2]; exact sh_loadHolds_memWord h2

/-- **A load of table entry `v`**: a table at `p` holding `d` at offset `v`, read at `p · g^v`. -/
theorem sh_loadHolds_mul_gen {rd : Reader} {p d : E} {v : ℕ} (h : LoadHolds rd p v d) :
    LoadHolds rd (p * ofK (addressOfIndex v)) 0 d := by
  obtain ⟨hp, hr⟩ := h
  obtain ⟨a, rfl⟩ := (isInK_iff _).mp hp
  refine ⟨(isInK_iff _).mpr ⟨a * addressOfIndex v, (ofK_mul _ _).symm⟩, ?_⟩
  rw [← ofK_mul]
  simpa using hr

/-- The words of a range check of `g^a` below `g^n`: the complement, then the two words read. -/
def shRcWord (rd : Reader) (n a : ℕ) : ℕ → E
  | 0 => Prover.count (n - a)
  | 1 => shMemWord rd a
  | _ => shMemWord rd (n - a)

theorem count_eq (a : ℕ) : Prover.count a = ofK (addressOfIndex a) := gen_pow_eq_ofK a

/-- **A range check of `g^a` below `g^n`**, `a ≤ n < 256`, on a memory holding its first `256`
words, its witnesses `shRcWord`. -/
theorem sh_range_rc {X : Type} {rd : Reader} {ρ : X → E} (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    {a n : ℕ} (ha : a ≤ n) (hn : n < 256) {x y t1 t2 : X} {k : Tm X} (hx : ρ x = Prover.count a)
    (hy : ρ y = shRcWord rd n a 0) (h1 : ρ t1 = shRcWord rd n a 1) (h2 : ρ t2 = shRcWord rd n a 2)
    (hk : k.eval ρ = Prover.count n) :
    Cmd.Sat rd ρ (.range (.v x) (.v y) (.v t1) (.v t2) k) := by
  simp only [shRcWord] at hy h1 h2
  exact sh_range_honest ha (hm a (by omega)) (hm _ (by omega)) (by rw [Tm.eval, hx, count_eq])
    (by rw [Tm.eval, hy, count_eq]) h1 h2 (by rw [hk, count_eq])

/-! ## An addressed hash's step -/

/-- **`Th(P, ADRS, x)` of the scheme is a step**: the output value of `P ‖ ADRS ‖ x`'s padded block. -/
theorem sph_th_kstep {P adr x : List UInt8} (h : (P ++ adr ++ x).length < 136) :
    Id.run (Sphincs.tweakableHash (m := Id) keccakF1600 P adr x) = kstep (P ++ adr) x := by
  show kHash (P ++ adr ++ x) = _
  rw [kstep_eq_kHash (by simpa using h), List.append_assoc]

theorem sph_length_kHash (bs : List UInt8) : (kHash bs).length = 20 := by
  rw [kHash, List.length_take, length_digestBytes]; rfl

theorem length_tweakableHash (P adr x : List UInt8) :
    (Id.run (Sphincs.tweakableHash (m := Id) keccakF1600 P adr x)).length = 20 :=
  sph_length_kHash _

theorem sph_length_kstep (pre x : List UInt8) : (kstep pre x).length = 20 := by
  rw [kstep, outputValue_eq_take]
  simp [length_digestBytes]

theorem mapM_id' {α β : Type} (f : α → Id β) : ∀ l : List α, Id.run (l.mapM f) = l.map fun a => Id.run (f a)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.map_cons, ← mapM_id' f l]
    rfl

theorem zip_map_range' {α β : Type} (n : ℕ) (f : ℕ → α) (g : ℕ → β) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun i => (f i, g i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem zipIdx_map_range' {α : Type} (n : ℕ) (g : ℕ → α) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i => (g i, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- **A climb is its nodes**: when node `z + 1` is the hash of node `z` and the sibling `z` in the
order of the index's bit `z`, the climb from node `0` over the first `n` siblings reaches node `n`. -/
theorem climb_of_nodes' {node : ℕ → ℕ → List UInt8 → Id (List UInt8)} {index : ℕ}
    {sib cur : ℕ → List UInt8} :
    ∀ n, (∀ z < n, cur (z + 1) = Id.run (node (z + 1) (index / 2 ^ (z + 1))
        (if index / 2 ^ z % 2 = 0 then cur z ++ sib z else sib z ++ cur z))) →
      Id.run (Sphincs.climb node (cur 0) index ((List.range n).map sib)) = cur n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := climb_of_nodes' n fun z hz => h z (by omega)
    unfold Sphincs.climb at ih ⊢
    rw [zipIdx_map_range'] at ih ⊢
    rw [List.range_succ, List.map_append, List.foldlM_append]
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_pure, Id.run_bind]
    rw [ih]
    exact (h n (by omega)).symm

/-- Node `z` of the climb from `v` at the index `s` over the siblings `sib`. -/
def climbAt (node : ℕ → ℕ → List UInt8 → Id (List UInt8)) (v : List UInt8) (s : ℕ)
    (sib : ℕ → List UInt8) : ℕ → List UInt8
  | 0 => v
  | z + 1 => Id.run (node (z + 1) (s / 2 ^ (z + 1))
      (if s / 2 ^ z % 2 = 0 then climbAt node v s sib z ++ sib z else sib z ++ climbAt node v s sib z))

/-- **A climb reaches its last node.** -/
theorem climb_climbAt (node : ℕ → ℕ → List UInt8 → Id (List UInt8)) (v : List UInt8) (s : ℕ)
    (sib : ℕ → List UInt8) (n : ℕ) :
    Id.run (Sphincs.climb node v s ((List.range n).map sib)) = climbAt node v s sib n :=
  climb_of_nodes' (cur := climbAt node v s sib) n fun _ _ => rfl

end
end LeanVM.Guest.B1.Sig
