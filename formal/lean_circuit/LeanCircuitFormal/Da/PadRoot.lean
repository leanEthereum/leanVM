module

public import Statement.LeanDa
public import LeanCircuitFormal.Hash.Constants
public import LeanCircuit.Circuits.FixedDa

/-!
# `FixedDa.padBlobRoot` equals `LeanDa`'s padding blob root

1. `keccak256Lanes_eq`: the generator's `LeanCircuit.Keccak.keccak256Lanes bytes` equals
   `(LeanVM.Protocol.KeccakHash.keccak256 bytes.data.toList).toArray` for any byte array `bytes`,
   by induction on whole 136-byte blocks without evaluating `keccakF1600`.
2. `padBlobRoot_eq`: `FixedDa.padBlobRoot` equals `LeanDa.blobRootWith keccakF1600 cells b`
   for any matrix `cells` of `r` rows and any padding row `b ≥ r`.
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanCircuit.Keccak LeanCircuit.Circuits.FixedDa
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanCircuitFormal.Hash

private theorem range'_zero_eq (n : ℕ) : List.range' 0 n = List.range n := by
  simp [List.range'_eq_map_range]

private theorem forIn_id_foldl {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (g : β → α → β) (h : ∀ a b, f a b = ForInStep.yield (g b a)) :
    forIn l init f = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih => rw [List.forIn_cons, h, List.foldl_cons, ← ih]; rfl

private theorem byteArray_data_push (ba : ByteArray) (b : UInt8) :
    (ba.push b).data.toList = ba.data.toList ++ [b] := by
  cases ba with | mk data => simp [ByteArray.push, Array.toList_push]

private theorem byteArray_data_append (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList :=
  ByteArray.toList_data_append

private theorem byteArray_get!_eq (ba : ByteArray) (i : ℕ) :
    ba.get! i = ba.data.toList.getD i 0 := by
  cases ba with | mk data =>
  change data[i]! = data.toList.getD i 0
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]
  by_cases h : i < data.size
  · rw [getElem!_pos data i h, Array.getElem?_eq_getElem h]; rfl
  · rw [getElem!_neg data i h, Array.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

private theorem byteArray_data_set! (ba : ByteArray) (i : ℕ) (v : UInt8) :
    (ba.set! i v).data.toList = ba.data.toList.set i v := by
  cases ba with | mk data =>
  change (data.set! i v).toList = data.toList.set i v
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]

private theorem foldl_push_zero (a n : ℕ) (ba : ByteArray) :
    ((List.range' a n).foldl (fun p _ ↦ p.push 0) ba).data.toList =
      ba.data.toList ++ List.replicate n 0 := by
  induction n generalizing a ba with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, ih, byteArray_data_push, List.replicate_succ,
      List.append_assoc, List.singleton_append]

private def laneWord (padded : ByteArray) (b l : ℕ) : UInt64 :=
  (List.range 8).foldl
    (fun w k ↦ w ||| ((padded.get! (b * 136 + 8 * l + k)).toUInt64 <<< (8 * k).toUInt64)) 0

private def absorbArr (padded : ByteArray) (b : ℕ) (st : Array UInt64) (m : ℕ) : Array UInt64 :=
  (List.range m).foldl (fun state l ↦ state.set! l (state[l]! ^^^ laneWord padded b l)) st

/-- Absorbing one 17-lane block into a 25-lane array matches `absorbBlockWith`. -/
private theorem absorb_block_eq (padded : ByteArray) (b : ℕ) (blk : List UInt8)
    (hblk : ∀ i < 136, padded.get! (b * 136 + i) = blk.getD i 0) (st : KeccakState) :
    (let st1 := (List.range 17).foldl (fun (state : Array UInt64) l ↦
      let base := b * 136 + 8 * l
      let word := (List.range 8).foldl
        (fun w k ↦ w ||| ((padded.get! (base + k)).toUInt64 <<< (8 * k).toUInt64)) 0
      state.set! l (state[l]! ^^^ word)) st.toArray
     keccakF st1) =
    (Id.run (absorbBlockWith (m := Id) (fun s ↦ pure (keccakF1600 s)) st blk)).toArray := by
  have hword : ∀ l < 17, laneWord padded b l = littleEndianLane blk l := by
    intro l hl
    unfold laneWord littleEndianLane
    have hcongr : ∀ (ks : List ℕ) (w : UInt64), (∀ k ∈ ks, k < 8) →
        ks.foldl (fun w k ↦ w ||| ((padded.get! (b * 136 + 8 * l + k)).toUInt64 <<< (8 * k).toUInt64)) w =
        ks.foldl (fun w k ↦ w ||| ((blk.getD (8 * l + k) 0).toUInt64 <<< (8 * k).toUInt64)) w := by
      intro ks
      induction ks with
      | nil => intro _ _; rfl
      | cons k rest ih =>
        intro w hks
        rw [List.foldl_cons, List.foldl_cons]
        have hk : k < 8 := hks k List.mem_cons_self
        have heq := hblk (8 * l + k) (by omega)
        rw [show b * 136 + (8 * l + k) = b * 136 + 8 * l + k by omega] at heq
        rw [heq]
        exact ih _ fun x hx ↦ hks x (List.mem_cons_of_mem _ hx)
    exact hcongr (List.range 8) 0 fun k hk ↦ List.mem_range.mp hk
  have hst1_inv : ∀ m ≤ 17,
      (absorbArr padded b st.toArray m).size = 25 ∧ ∀ i < 25,
        (absorbArr padded b st.toArray m)[i]! =
          if i < m then Keccak.lane st i ^^^ littleEndianLane blk i else Keccak.lane st i := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp [absorbArr], fun i hi ↦ ?_⟩
      simp only [absorbArr, List.range_zero, List.foldl_nil, Nat.not_lt_zero, ↓reduceIte, Keccak.lane,
        getElem!_pos st.toArray i (by rw [Vector.size_toArray]; exact hi),
        Array.getD_eq_getD_getElem?]
      rw [Array.getElem?_eq_getElem (by rw [Vector.size_toArray]; exact hi)]
      rfl
    | succ m ih =>
      obtain ⟨hsz, hget⟩ := ih (by omega)
      have hstep : absorbArr padded b st.toArray (m + 1) =
          (absorbArr padded b st.toArray m).setIfInBounds m
            ((absorbArr padded b st.toArray m)[m]! ^^^ laneWord padded b m) := by
        unfold absorbArr
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Array.set!_eq_setIfInBounds]
      rw [hstep]
      have hsz' : ((absorbArr padded b st.toArray m).setIfInBounds m
          ((absorbArr padded b st.toArray m)[m]! ^^^ laneWord padded b m)).size = 25 := by
        rw [Array.size_setIfInBounds, hsz]
      refine ⟨hsz', fun i hi ↦ ?_⟩
      rw [getElem!_pos _ i (by rw [hsz']; exact hi)]
      by_cases him : i = m
      · subst him
        rw [Array.getElem_setIfInBounds_self, hget i (by omega), hword i (by omega)]
        simp
      · have hne : m ≠ i := Ne.symm him
        rw [Array.getElem_setIfInBounds_ne (by rw [hsz]; exact hi) hne,
          ← getElem!_pos (absorbArr padded b st.toArray m) i (by rw [hsz]; exact hi), hget i hi]
        have : (i < m + 1) ↔ (i < m) := by omega
        simp [this]
  obtain ⟨hsz, hget⟩ := hst1_inv 17 le_rfl
  let f : Fin 25 → UInt64 := fun i ↦
    if i.val < 17 then Keccak.lane st i ^^^ littleEndianLane blk i else Keccak.lane st i
  have hv_eq : ∀ (arr : Array UInt64) (v : KeccakState),
      arr.size = 25 →
      (∀ i (hi : i < 25), arr[i]! = f ⟨i, hi⟩) →
      (∀ i (hi : i < 25), v[i] = f ⟨i, hi⟩) →
      arr = v.toArray := by
    intro arr v harr ha hv
    apply Array.ext (by rw [Vector.size_toArray]; exact harr)
    intro i h1 h2
    have hi25 : i < 25 := by rw [← harr]; exact h1
    rw [← getElem!_pos arr i h1, ha i hi25, Vector.getElem_toArray, hv i hi25]
  have hst_eq : absorbArr padded b st.toArray 17 = (Vector.ofFn f).toArray :=
    hv_eq (absorbArr padded b st.toArray 17) (Vector.ofFn f) hsz
      (fun i hi ↦ hget i hi) (fun i hi ↦ Vector.getElem_ofFn hi)
  unfold absorbBlockWith
  dsimp only [Id.run, pure]
  have hkf := keccakF_toArray (Vector.ofFn f)
  change keccakF (absorbArr padded b st.toArray 17) = _
  rw [hst_eq, hkf]

private theorem list_modify_getD {α : Type} (l : List α) (idx : ℕ) (f : α → α) (d : α) (j : ℕ)
    (hidx : idx < l.length) :
    (l.modify idx f).getD j d = if j = idx then f (l.getD idx d) else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases h : j = idx
  · subst h
    simp [List.getElem?_eq_getElem hidx]
  · simp [h, Ne.symm h]

private theorem list_set_getD {α : Type} (l : List α) (idx : ℕ) (v d : α) (j : ℕ)
    (hidx : idx < l.length) :
    (l.set idx v).getD j d = if j = idx then v else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = idx
  · subst h
    simp [hidx]
  · simp [h, Ne.symm h]

/-- **The generator's `keccak256Lanes` equals `LeanVM.Protocol.KeccakHash.keccak256`** for every `ByteArray`. -/
theorem keccak256Lanes_eq (bytes : ByteArray) :
    keccak256Lanes bytes = (keccak256 bytes.data.toList).toArray := by
  unfold keccak256Lanes
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    Nat.add_one_sub_one, Nat.div_one, range'_zero_eq, Id.run, pure, bind]
  set n := bytes.size
  set blocks := n / 136 + 1
  have hfor_pad :
      forIn (m := Id) (List.range' n (blocks * 136 - n))
        (ByteArray.emptyWithCapacity (blocks * 136) ++ bytes) (fun _ p ↦ ForInStep.yield (p.push 0)) =
      (List.range' n (blocks * 136 - n)).foldl (fun p _ ↦ p.push 0)
        (ByteArray.emptyWithCapacity (blocks * 136) ++ bytes) :=
    forIn_id_foldl _ _ _ _ (fun _ _ ↦ rfl)
  set padded0 : ByteArray := forIn (m := Id) (List.range' n (blocks * 136 - n))
    (ByteArray.emptyWithCapacity (blocks * 136) ++ bytes) (fun _ p ↦ ForInStep.yield (p.push 0))
  set padded1 : ByteArray := padded0.set! n (padded0.get! n ^^^ 0x01)
  set padded : ByteArray := padded1.set! (blocks * 136 - 1) (padded1.get! (blocks * 136 - 1) ^^^ 0x80)
  have hpad0_list : padded0.data.toList = bytes.data.toList ++ List.replicate (blocks * 136 - n) 0 := by
    rw [show padded0 = _ from hfor_pad, foldl_push_zero, byteArray_data_append]
    have hempty : (ByteArray.emptyWithCapacity (blocks * 136)).data.toList = [] := rfl
    rw [hempty, List.nil_append]
  have hlen_bytes : bytes.data.toList.length = n := by
    cases bytes with | mk data => exact Array.length_toList
  have hblocks_ge : n < blocks * 136 := by
    have := Nat.lt_div_mul_add (a := n) (b := 136) (by omega)
    dsimp only [blocks]
    omega
  have hpad0_len : padded0.data.toList.length = blocks * 136 := by
    rw [hpad0_list, List.length_append, hlen_bytes, List.length_replicate]; omega
  have hpad_get : ∀ pos < blocks * 136,
      padded.get! pos =
        (bytes.data.toList.getD pos 0 ^^^ if pos = n then 0x01 else 0) ^^^
          if pos = blocks * 136 - 1 then 0x80 else 0 := by
    intro pos hpos
    have h0 : ∀ p < blocks * 136, padded0.get! p = bytes.data.toList.getD p 0 := by
      intro p hp
      rw [byteArray_get!_eq, hpad0_list, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      by_cases hpn : p < n
      · rw [List.getElem?_append_left (by omega)]
      · have hrep : (List.replicate (blocks * 136 - n) (0 : UInt8))[p - bytes.data.toList.length]? = some 0 := by
          rw [List.getElem?_replicate, ite_eq_left_iff]; intro hc; exact absurd (by omega) hc
        rw [List.getElem?_append_right (by omega), hrep, List.getElem?_eq_none (by omega)]
        rfl
    have h1 : ∀ p < blocks * 136, padded1.get! p =
        bytes.data.toList.getD p 0 ^^^ if p = n then 0x01 else 0 := by
      intro p hp
      rw [byteArray_get!_eq, byteArray_data_set!, list_set_getD _ _ _ _ _ (by omega)]
      by_cases hpn : p = n
      · simp only [hpn, ↓reduceIte, h0 n (by omega)]
      · simp only [hpn, ↓reduceIte, UInt8.xor_zero]
        rw [← byteArray_get!_eq, h0 p hp]
    rw [byteArray_get!_eq, byteArray_data_set!,
      list_set_getD _ _ _ _ _ (by rw [byteArray_data_set!, List.length_set]; omega)]
    by_cases hplast : pos = blocks * 136 - 1
    · simp only [hplast, ↓reduceIte, h1 (blocks * 136 - 1) (by omega)]
    · simp only [hplast, ↓reduceIte, UInt8.xor_zero]
      rw [← byteArray_get!_eq, h1 pos hpos]
  -- Reduce the outer `for b in [:blocks]` loop to `List.foldl`.
  have hinner8 : ∀ (b l : ℕ),
      (forIn (m := Id) (List.range 8) (0 : UInt64) fun k w ↦
        ForInStep.yield (w ||| ((padded.get! (b * 136 + 8 * l + k)).toUInt64 <<< (8 * k).toUInt64))) =
      (List.range 8).foldl (fun w k ↦
        w ||| ((padded.get! (b * 136 + 8 * l + k)).toUInt64 <<< (8 * k).toUInt64)) 0 :=
    fun _ _ ↦ forIn_id_foldl _ _ _ _ fun _ _ ↦ rfl
  let inner8 (b l : ℕ) : UInt64 :=
    forIn (m := Id) (List.range 8) (0 : UInt64) fun k w ↦
      ForInStep.yield (w ||| ((padded.get! (b * 136 + 8 * l + k)).toUInt64 <<< (8 * k).toUInt64))
  have hblockStep : ∀ (state : Array UInt64) (b : ℕ),
      (forIn (m := Id) (List.range 17) state fun l state ↦
        ForInStep.yield (state.set! l (state[l]! ^^^ inner8 b l))) =
      (List.range 17).foldl (fun state l ↦
        state.set! l (state[l]! ^^^
          (List.range 8).foldl (fun w k ↦
            w ||| ((padded.get! (b * 136 + 8 * l + k)).toUInt64 <<< (8 * k).toUInt64)) 0)) state := by
    intro state b
    refine forIn_id_foldl _ _ _ _ fun l st ↦ ?_
    show ForInStep.yield (st.set! l (st[l]! ^^^ inner8 b l)) = _
    rw [show inner8 b l = _ from hinner8 b l]
  let stepFn (state : Array UInt64) (b : ℕ) : Array UInt64 :=
    keccakF ((List.range 17).foldl (fun state l ↦
      state.set! l (state[l]! ^^^
        (List.range 8).foldl (fun w k ↦
          w ||| ((padded.get! (b * 136 + 8 * l + k)).toUInt64 <<< (8 * k).toUInt64)) 0)) state)
  have houter :
      (forIn (m := Id) (List.range blocks) (Array.replicate 25 0) fun b state ↦
        ForInStep.yield (keccakF (forIn (m := Id) (List.range 17) state fun l state ↦
          ForInStep.yield (state.set! l (state[l]! ^^^ inner8 b l))))) =
      (List.range blocks).foldl stepFn (Array.replicate 25 0) :=
    forIn_id_foldl _ _ _ stepFn fun b st ↦ by
      show ForInStep.yield (keccakF _) = ForInStep.yield (stepFn st b)
      rw [hblockStep st b]
  change (forIn (m := Id) (List.range blocks) (Array.replicate 25 0) fun b state ↦
    ForInStep.yield (keccakF (forIn (m := Id) (List.range 17) state fun l state ↦
      ForInStep.yield (state.set! l (state[l]! ^^^ inner8 b l))))).extract 0 4 = _
  rw [houter]
  -- Prove by induction on `k` whole blocks that `foldl stepFn` matches `absorbWith`.
  have hfold_absorb : ∀ (k b0 : ℕ) (st : KeccakState) (rem : List UInt8),
      b0 + k = n / 136 →
      rem = bytes.data.toList.drop (b0 * 136) →
      (List.range' b0 (k + 1)).foldl stepFn st.toArray =
        (Id.run (absorbWith (m := Id) (fun s ↦ pure (keccakF1600 s)) k st rem)).toArray := by
    intro k
    induction k with
    | zero =>
      intro b0 st rem hb0 hrem
      rw [List.range'_one, List.foldl_cons, List.foldl_nil]
      have hremlen : rem.length = n - b0 * 136 := by
        rw [hrem, List.length_drop, hlen_bytes]
      have hrem_lt : rem.length < 136 := by
        have := Nat.div_add_mod n 136
        omega
      have hblk : ∀ i < 136, padded.get! (b0 * 136 + i) = (padBlock rem).getD i 0 := by
        intro i hi
        have hpos : b0 * 136 + i < blocks * 136 := by dsimp only [blocks]; omega
        rw [hpad_get _ hpos]
        unfold padBlock rate
        have hbase_len : (rem ++ List.replicate (136 - rem.length) 0).length = 136 := by
          rw [List.length_append, List.length_replicate]; omega
        rw [list_modify_getD _ _ _ _ _ (by rw [List.length_modify, hbase_len]; omega),
          list_modify_getD _ _ _ _ _ (by rw [hbase_len]; omega)]
        have hget0 : ∀ j < 136, (rem ++ List.replicate (136 - rem.length) 0).getD j 0 =
            bytes.data.toList.getD (b0 * 136 + j) 0 := by
          intro j hj
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          by_cases hjr : j < rem.length
          · rw [List.getElem?_append_left hjr, hrem, List.getElem?_drop]
          · have hrep : (List.replicate (136 - rem.length) (0 : UInt8))[j - rem.length]? = some 0 := by
              rw [List.getElem?_replicate, ite_eq_left_iff]; intro hc; exact absurd (by omega) hc
            rw [List.getElem?_append_right (by omega), hrep, List.getElem?_eq_none (by omega)]
            rfl
        have hlast_eq : (b0 * 136 + i = blocks * 136 - 1) ↔ (i = 135) := by
          dsimp only [blocks]; omega
        have hn_eq : (b0 * 136 + i = n) ↔ (i = rem.length) := by omega
        by_cases h135 : i = 135
        · subst h135
          have hlast_t : b0 * 136 + 135 = blocks * 136 - 1 := hlast_eq.mpr rfl
          by_cases hnr : rem.length = 135
          · have hnt : b0 * 136 + 135 = n := hn_eq.mpr hnr.symm
            have h0_n : bytes.data.toList.getD n 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            have hget135 := hget0 135 (by omega)
            rw [hnt, h0_n, hnr] at hget135
            simp only [hlast_t, ↓reduceIte, padFirst, padLast]
            rw [show blocks * 136 - 1 = n by omega, h0_n, show (136 : ℕ) - 1 = 135 by decide,
              hnr, hget135]
            simp only [↓reduceIte]
          · have hnf : b0 * 136 + 135 ≠ n := fun hc ↦ hnr (hn_eq.mp hc).symm
            rw [hget0 135 (by omega)]
            simp only [hlast_t, show blocks * 136 - 1 ≠ n by omega, ↓reduceIte, Ne.symm hnr,
              UInt8.xor_zero, padLast]
        · have hlast_f : b0 * 136 + i ≠ blocks * 136 - 1 := fun hc ↦ h135 (hlast_eq.mp hc)
          simp only [h135, hlast_f, ↓reduceIte, UInt8.xor_zero]
          rw [list_modify_getD _ _ _ _ _ (by rw [hbase_len]; exact hrem_lt)]
          by_cases hnr : i = rem.length
          · subst hnr
            have hnt : b0 * 136 + rem.length = n := hn_eq.mpr rfl
            simp only [hnt, ↓reduceIte, hget0 rem.length hrem_lt, padFirst]
          · have hnf : b0 * 136 + i ≠ n := fun hc ↦ hnr (hn_eq.mp hc)
            simp only [hnr, hnf, ↓reduceIte, UInt8.xor_zero, hget0 i hi]
      exact absorb_block_eq padded b0 (padBlock rem) hblk st
    | succ k ih =>
      intro b0 st rem hb0 hrem
      rw [List.range'_succ, List.foldl_cons]
      have hblk : ∀ i < 136, padded.get! (b0 * 136 + i) = (rem.take rate).getD i 0 := by
        intro i hi
        have hlt_n : b0 * 136 + i < n := by
          have := Nat.div_mul_le_self n 136
          omega
        have hpos : b0 * 136 + i < blocks * 136 := lt_trans hlt_n hblocks_ge
        rw [hpad_get _ hpos]
        have hne1 : b0 * 136 + i ≠ n := by omega
        have hne2 : b0 * 136 + i ≠ blocks * 136 - 1 := by omega
        simp only [hne1, hne2, ↓reduceIte, UInt8.xor_zero, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (show i < rate from hi), hrem, List.getElem?_drop]
      have hstep := absorb_block_eq padded b0 (rem.take rate) hblk st
      dsimp only [stepFn]
      rw [hstep]
      have hnext_rem : rem.drop rate = bytes.data.toList.drop ((b0 + 1) * 136) := by
        rw [hrem, List.drop_drop, rate, show b0 * 136 + 136 = (b0 + 1) * 136 by ring]
      exact ih (b0 + 1) _ (rem.drop rate) (by omega) hnext_rem
  have hmain := hfold_absorb (n / 136) 0 (Vector.replicate 25 0) bytes.data.toList (by omega) (by simp)
  rw [range'_zero_eq] at hmain
  have hst0 : (Vector.replicate 25 (0 : UInt64)).toArray = Array.replicate 25 0 := rfl
  rw [hst0] at hmain
  rw [hmain]
  unfold keccak256 keccak256With
  simp only [Id.run, pure, bind, hlen_bytes, rate]
  set s := Id.run (absorbWith (m := Id) (fun s ↦ pure (keccakF1600 s)) (n / 136) (Vector.replicate 25 0) bytes.data.toList)
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.size_extract, Vector.size_toArray] at h1
  have hi4 : i < 4 := by omega
  interval_cases i <;> simp [Keccak.lane]

/-- `Keccak.digestBytes` matches `KeccakHash.digestBytes` on any `Digest256`. -/
theorem digestBytes_keccak_eq (d : Digest256) :
    (LeanCircuit.Keccak.digestBytes d.toArray).data.toList = KeccakHash.digestBytes d := by
  unfold LeanCircuit.Keccak.digestBytes KeccakHash.digestBytes
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    Nat.add_one_sub_one, Nat.div_one, range'_zero_eq, Id.run, pure, bind]
  let innerB (w : UInt64) (out : ByteArray) : ByteArray :=
    forIn (m := Id) (List.range 8) out fun b out ↦
      ForInStep.yield (out.push ((w >>> (b * 8).toUInt64) &&& 0xFF).toUInt8)
  have hinner : ∀ (w : UInt64) (out : ByteArray),
      (innerB w out).data.toList = out.data.toList ++ wordBytes w := by
    intro w out
    have hf := forIn_id_foldl (List.range 8) out
      (fun b out ↦ ForInStep.yield (out.push ((w >>> (b * 8).toUInt64) &&& 0xFF).toUInt8))
      (fun out b ↦ out.push ((w >>> (b * 8).toUInt64) &&& 0xFF).toUInt8) (fun _ _ ↦ rfl)
    change (forIn (m := Id) (List.range 8) out _).data.toList = _
    rw [hf]
    have hbyte : ∀ b : ℕ, ((w >>> (b * 8).toUInt64) &&& 0xFF).toUInt8 = (w >>> (8 * b).toUInt64).toUInt8 := by
      intro b
      rw [Nat.mul_comm b 8]
      apply UInt8.toNat_inj.mp
      simp only [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.reduceToNat,
        show (255 : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hfold : ∀ (l : List ℕ) (acc : ByteArray),
        (l.foldl (fun out b ↦ out.push ((w >>> (b * 8).toUInt64) &&& 0xFF).toUInt8) acc).data.toList =
        acc.data.toList ++ l.map fun b ↦ (w >>> (8 * b).toUInt64).toUInt8 := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons b l ih =>
        intro acc
        rw [List.foldl_cons, ih, byteArray_data_push, hbyte, List.map_cons, List.append_assoc,
          List.singleton_append]
    exact hfold (List.range 8) out
  have houter := forIn_id_foldl (List.range 4) (ByteArray.emptyWithCapacity 32)
    (fun i out ↦ ForInStep.yield (innerB d.toArray[i]! out))
    (fun out i ↦ innerB d.toArray[i]! out) (fun _ _ ↦ rfl)
  change (forIn (m := Id) (List.range 4) (ByteArray.emptyWithCapacity 32)
    fun i out ↦ ForInStep.yield (innerB d.toArray[i]! out)).data.toList = _
  rw [houter]
  have hstep : ∀ (l : List ℕ) (acc : ByteArray),
      (l.foldl (fun out i ↦ innerB d.toArray[i]! out) acc).data.toList =
      acc.data.toList ++ l.flatMap fun i ↦ wordBytes (d.toArray[i]!) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i l ih =>
      intro acc
      rw [List.foldl_cons, ih, hinner, List.flatMap_cons, List.append_assoc]
  rw [hstep]
  have hempty : (ByteArray.emptyWithCapacity 32).data.toList = [] := rfl
  rw [hempty, List.nil_append]
  have hd_list : d.toList = (List.range 4).map fun i ↦ d.toArray[i]! := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList,
      getElem!_pos d.toArray i (by simpa using h1), Vector.getElem_toArray]
  rw [hd_list, List.flatMap_map]

/-- Iterated binary Merkle hashing of a constant leaf `d` up `k` levels. -/
private def constMerkle : ℕ → Digest256 → Digest256
  | 0, d => d
  | k + 1, d => constMerkle k (keccak256 (KeccakHash.digestBytes d ++ KeccakHash.digestBytes d))

private theorem merkleRootWith_const (k : ℕ) (d : Digest256) :
    Id.run (LeanDa.merkleRootWith (m := Id) (fun s ↦ pure (keccakF1600 s)) k (fun _ ↦ pure d)) =
      constMerkle k d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    change Id.run (LeanDa.merkleRootWith (m := Id) (fun s ↦ pure (keccakF1600 s)) k
      (fun _ ↦ pure (keccak256 (KeccakHash.digestBytes d ++ KeccakHash.digestBytes d)))) = _
    exact ih _

private theorem flatten_replicate_replicate {α : Type} (n m : ℕ) (v : α) :
    (List.replicate n (List.replicate m v)).flatten = List.replicate (n * m) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show (n + 1) * m = m + n * m by ring,
      List.replicate_add]

private theorem cellBytes_zero : LeanDa.cellBytes (0 : LeanDa.Cell) = List.replicate 2048 0 := by
  unfold LeanDa.cellBytes LeanDa.cellSymbols
  have hzeroE : E.toBytes (0 : E) = List.replicate 16 0 := by decide
  have hofFn : List.ofFn (0 : LeanDa.Cell) = List.replicate 128 (0 : E) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [hofFn, List.flatMap_replicate, hzeroE, flatten_replicate_replicate]

private theorem byteArray_mk_replicate (n : ℕ) (v : UInt8) :
    (ByteArray.mk (Array.replicate n v)).data.toList = List.replicate n v :=
  Array.toList_replicate

/-- **`FixedDa.padBlobRoot` equals `LeanDa.blobRootWith` for any padding row `b ≥ r`.** -/
theorem padBlobRoot_eq {r : ℕ} (cells : Fin (r * LeanDa.cellsPerRow) → LeanDa.Cell)
    {b : ℕ} (hb : r ≤ b) :
    padBlobRoot =
      (Id.run (LeanDa.blobRootWith (m := Id) (fun s ↦ pure (keccakF1600 s)) cells b)).toArray := by
  have hleaves : LeanDa.cellLeavesWith (m := Id) (fun s ↦ pure (keccakF1600 s)) cells b =
      fun _ ↦ pure (keccak256 (List.replicate 2048 0)) := by
    funext j
    unfold LeanDa.cellLeavesWith LeanDa.paddedCell
    have hnot : ¬ (b < r ∧ j < LeanDa.cellsPerRow) := by omega
    simp only [hnot, ↓reduceDIte, cellBytes_zero]
    rfl
  unfold LeanDa.blobRootWith
  rw [hleaves, merkleRootWith_const]
  unfold padBlobRoot CELL_SYMBOLS
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    Nat.add_one_sub_one, Nat.div_one, range'_zero_eq, Id.run, pure, bind]
  have hfor := forIn_id_foldl (List.range 7)
    (keccak256Lanes (ByteArray.mk (Array.replicate (128 * 16) 0)))
    (fun _ node ↦ ForInStep.yield (keccak256Lanes (LeanCircuit.Keccak.digestBytes node ++ LeanCircuit.Keccak.digestBytes node)))
    (fun node _ ↦ keccak256Lanes (LeanCircuit.Keccak.digestBytes node ++ LeanCircuit.Keccak.digestBytes node))
    (fun _ _ ↦ rfl)
  change forIn (m := Id) (List.range 7) _ _ = _
  rw [hfor, keccak256Lanes_eq, byteArray_mk_replicate]
  have hiter : ∀ (k : ℕ) (d : Digest256),
      (List.range k).foldl
        (fun node _ ↦ keccak256Lanes (LeanCircuit.Keccak.digestBytes node ++ LeanCircuit.Keccak.digestBytes node))
        d.toArray =
      (constMerkle k d).toArray := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [show List.range (k + 1) = 0 :: (List.range k).map (· + 1) from by
        rw [List.range_succ_eq_map], List.foldl_cons, List.foldl_map]
      rw [keccak256Lanes_eq, byteArray_data_append, digestBytes_keccak_eq]
      exact ih (keccak256 (KeccakHash.digestBytes d ++ KeccakHash.digestBytes d))
  exact hiter 7 (keccak256 (List.replicate 2048 0))

end LeanCircuitFormal.Da

end
