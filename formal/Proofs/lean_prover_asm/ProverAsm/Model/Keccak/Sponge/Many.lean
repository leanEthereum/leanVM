module

public import ProverAsm.Model.Keccak.Sponge.Scalar

/-!
# Keccak-256 of many inputs, as the Rust hashes them

`hash_many_from_state_uninit(data, len, state, out)` (`crates/keccak256/src/lanes.rs`): `data`
holds `n` inputs of `len` bytes, `out` gets their `n` digests, each the sponge continued from
`state`. Without the `std` feature `dispatch!` picks the backend the build enables: on the
`x86v3clmul` tier AVX2 (`Avx2`, four states, `vecOps 4`), so `hashManyFromStateUninit` is
`hashManyWith` at `w = 4`. `hash_many_with` hashes the inputs `w` at a time (`hash_group`,
`hashGroup`) and the remainder one at a time with the scalar `hash_from_state`.

`hash_group` holds the `w` states lane-interleaved (register `i` lane `i` of every state), starting
each from `state` (`splat_all`); it absorbs every whole block by XORing each input's words into the
rate (`Lane::absorb`, `absorbWords`) and permuting, then the last block in place: the tail's whole
words, its last partial word zero-extended (`partialWord`), `PAD_FIRST` after the tail and `END_BIT`
into lane `16`, the same in every input (`xorAt`), and permutes with `permute_first_row`, which
computes only the first row, before writing each input's first four lanes' bytes (`digests`).

The proofs: lane `l` of `hash_group` is the scalar `hash_from_state` of input `l`
(`hashGroup_eq`), so `hashManyWith` at any width writes the scalar hash of each input
(`hashManyWith_eq`), the bytes of the Merkle leaf model's `hashFromState` over `keccakF1600`
(`hashManyFromStateUninit_eq`).
-/

@[expose] public section

namespace ProverAsm.Model.Keccak.Sponge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- Input `l` of `inputs`, inputs of `len` bytes: `inputs[l * len..][..len]`. -/
def input (inputs : List UInt8) (len l : Nat) : List UInt8 := (inputs.drop (l * len)).take len

section Group

variable {w : Nat}

/-- `gather(f)`: the lane holding `f(l)` in state `l`. -/
def gatherLane (f : Nat → UInt64) : Vector UInt64 w := Vector.ofFn fun l ↦ f l.val

/-- `splat_all(state)`: every state a copy of `state`. -/
def splatAll (state : KeccakState) : Vector (Vector UInt64 w) 25 := state.map (vecOps w).splat

/-- `Lane::absorb(st, inputs, len, at, words)`: the `words` little-endian words of every input from
byte `off` on XORed into the first `words` lanes, input `l` at `inputs[l * len..]`. -/
def absorbWords (st : Vector (Vector UInt64 w) 25) (inputs : List UInt8) (len off words : Nat) :
    Vector (Vector UInt64 w) 25 :=
  Vector.ofFn fun i ↦ if i.val < words then
    (vecOps w).xor st[i] (gatherLane fun l ↦ fromLeBytes inputs (l * len + off + 8 * i.val))
  else st[i]

/-- `st[i] = st[i].xor(v)`. -/
def xorAt (st : Vector (Vector UInt64 w) 25) (i : Nat) (v : Vector UInt64 w) :
    Vector (Vector UInt64 w) 25 :=
  Vector.ofFn fun j ↦ if j.val = i then (vecOps w).xor st[j] v else st[j]

/-- Input `l`'s last partial word: its `part` bytes from `off`, zero-extended (`bytes[..part]`). -/
def partialWord (inputs : List UInt8) (len off part l : Nat) : UInt64 :=
  laneOf fun k ↦ if k < part then inputs.getD (l * len + off + k) 0 else 0

/-- `Lane::digests(st, out)`: each state's first four lanes' bytes, state by state. -/
def digests (st : Vector (Vector UInt64 w) 25) : List UInt8 :=
  (List.finRange w).flatMap fun l ↦ [st[0][l], st[1][l], st[2][l], st[3][l]].flatMap wordBytes

/-- `hash_group`'s states before `permute_first_row`: every whole block absorbed and permuted, the
last block XORed in. -/
def groupState (inputs : List UInt8) (len : Nat) (state : KeccakState) : Vector (Vector UInt64 w) 25 :=
  let blocks := len / rate
  let tail := len % rate
  let st := (List.range blocks).foldl
    (fun st b ↦ permute (vecOps w) (absorbWords st inputs len (b * rate) 17)) (splatAll state)
  let words := tail / 8
  let part := tail % 8
  let st := absorbWords st inputs len (blocks * rate) words
  let st := if 0 < part then
      xorAt st words (gatherLane fun l ↦ partialWord inputs len (blocks * rate + 8 * words) part l)
    else st
  let st := xorAt st words ((vecOps w).splat (padFirstAt part))
  xorAt st 16 ((vecOps w).splat endBit)

/-- `hash_group::<S>(inputs, len, state, out)`: the digests of the `w` inputs of `len` bytes, input
`l` at `inputs[l * len..]`. -/
def hashGroup (inputs : List UInt8) (len : Nat) (state : KeccakState) : List UInt8 :=
  digests (permuteFirstRow (vecOps w) (groupState inputs len state))

end Group

/-- `hash_many_with::<S>(data, len, state, out)` with `n` inputs on a backend of `w` lanes: the
groups of `w` inputs, then the remainder one at a time. -/
def hashManyWith (w : Nat) (data : List UInt8) (len : Nat) (state : KeccakState) (n : Nat) :
    List UInt8 :=
  (List.range (n / w)).flatMap (fun g ↦ hashGroup (w := w) ((data.drop (g * w * len)).take (w * len))
      len state) ++
    (List.range' (n / w * w) (n - n / w * w)).flatMap fun i ↦
      hashFromState keccakF ((data.drop (i * len)).take len) state

/-- `hash_many_from_state_uninit(data, len, state, out)` with `n = out.len() / OUT_LEN` digests, on
the `x86v3clmul` tier: AVX2, four lanes. The Rust asserts `data.len() == n * len`. -/
def hashManyFromStateUninit (data : List UInt8) (len : Nat) (state : KeccakState) (n : Nat) :
    List UInt8 :=
  hashManyWith 4 data len state n

/-! ## A group's lanes are the scalar sponge -/

section Proofs

variable {w : Nat}

theorem proj_splatAll (l : Fin w) (state : KeccakState) : proj l (splatAll (w := w) state) = state := by
  apply Vector.ext; intro i hi
  simp [proj, splatAll, vecOps]

theorem proj_absorbWords (l : Fin w) (st : Vector (Vector UInt64 w) 25) (inputs : List UInt8)
    (len off words : Nat) :
    proj l (absorbWords st inputs len off words) = Vector.ofFn fun i : Fin 25 ↦
      if i.val < words then (proj l st)[i] ^^^ fromLeBytes inputs (l * len + off + 8 * i.val)
      else (proj l st)[i] := by
  apply Vector.ext; intro i hi
  simp only [proj, absorbWords, Vector.getElem_map, Vector.getElem_ofFn]
  split <;> simp [vecOps, gatherLane]

theorem proj_xorAt (l : Fin w) (st : Vector (Vector UInt64 w) 25) (i : Nat) (v : Vector UInt64 w) :
    proj l (xorAt st i v) = Vector.ofFn fun j : Fin 25 ↦
      if j.val = i then (proj l st)[j] ^^^ v[l] else (proj l st)[j] := by
  apply Vector.ext; intro j hj
  simp only [proj, xorAt, Vector.getElem_map, Vector.getElem_ofFn]
  split <;> simp [vecOps]

theorem flatMap_finRange {α : Type} (f : Nat → List α) :
    (List.finRange w).flatMap (fun l ↦ f l.val) = (List.range w).flatMap f := by
  simp only [List.flatMap]
  congr 1
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

theorem digests_eq (st : Vector (Vector UInt64 w) 25) :
    digests st = (List.finRange w).flatMap fun l ↦ digestOf (proj l st) := by
  simp only [digests, digestOf, proj_getElem]

/-- A word of input `l` read where it lies in `inputs`, inside the input. -/
theorem fromLeBytes_input (inputs : List UInt8) (len l off : Nat) (h : off + 8 ≤ len) :
    fromLeBytes inputs (l * len + off) = fromLeBytes (input inputs len l) off := by
  simp only [fromLeBytes, input]
  exact laneOf_congr fun k hk ↦ by
    rw [getD_take, ite_eq_left (by omega), getD_drop, Nat.add_assoc]

theorem absorbBlocks_succ_last (π : KeccakState → KeccakState) (data : List UInt8) (m : Nat)
    (s : KeccakState) :
    absorbBlocks π data (m + 1) s = absorb π (absorbBlocks π data m s) (blockOf data (m * rate)) := by
  simp only [absorbBlocks, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem xor_ite (c : Prop) [Decidable c] (x a : UInt64) :
    (if c then x ^^^ a else x) = x ^^^ if c then a else 0 := by
  split <;> simp

/-- The whole blocks of the group, lane `l`: the scalar sponge's on input `l`. -/
theorem proj_blocks (l : Fin w) (inputs : List UInt8) (len : Nat) (state : KeccakState) :
    ∀ m ≤ len / rate,
      proj l ((List.range m).foldl
          (fun st b ↦ permute (vecOps w) (absorbWords st inputs len (b * rate) 17)) (splatAll state)) =
        absorbBlocks keccakF (input inputs len l) m state := by
  intro m
  induction m with
  | zero => intro _; simp [absorbBlocks, proj_splatAll]
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, permute_proj,
      proj_absorbWords, ih (by omega), absorbBlocks_succ_last]
    simp only [absorb, keccakF]
    refine congrArg (permute u64Ops) (Vector.ext fun i hi ↦ ?_)
    simp only [Vector.getElem_ofFn, xorRate, blockOf]
    by_cases h : i < 17
    · simp only [h, ↓reduceIte, ↓reduceDIte]
      rw [Nat.add_assoc, fromLeBytes_input _ _ _ _ (by
        have : (m + 1) * rate ≤ len / rate * rate := Nat.mul_le_mul_right _ hm
        have := Nat.div_mul_le_self len rate
        simp only [rate] at *; omega)]
    · simp only [h, ↓reduceIte, ↓reduceDIte]

/-- Lane `j` of the last block the group XORs in, on one lane: the specification's padded block's
lane, for an input of `len` bytes. -/
theorem final_lane (inputs : List UInt8) (len l : Nat) (hl : (input inputs len l).length = len)
    (s : KeccakState) (j : Nat) (hj : j < 25) :
    let blocks := len / rate
    let words := len % rate / 8
    let part := len % rate % 8
    let x := if j < words then s[j] ^^^ fromLeBytes inputs (l * len + blocks * rate + 8 * j) else s[j]
    let x := if 0 < part ∧ j = words then
      x ^^^ partialWord inputs len (blocks * rate + 8 * words) part l else x
    let x := if j = words then x ^^^ padFirstAt part else x
    (if j = 16 then x ^^^ endBit else x) =
      (xorRate s (finalBlock ((input inputs len l).drop (blocks * rate)) padFirst))[j] := by
  intro blocks words part
  have htl : ((input inputs len l).drop (blocks * rate)).length = len % rate := by
    rw [List.length_drop, hl, Nat.mod_eq_sub_div_mul]
  have htr : len % rate < 136 := Nat.mod_lt _ (by decide)
  -- The tail's byte `p`: input `l`'s byte `blocks * rate + p` while inside it.
  have hbyte : ∀ p, ((input inputs len l).drop (blocks * rate)).getD p 0 =
      if p < len % rate then inputs.getD (l * len + (blocks * rate + p)) 0 else 0 := by
    intro p
    rw [getD_drop, input, getD_take, getD_drop]
    have : len = blocks * rate + len % rate := (Nat.div_add_mod' len rate).symm
    by_cases hp : p < len % rate
    · rw [ite_eq_left (by omega), ite_eq_left hp]
    · rw [ite_eq_right (by omega), ite_eq_right hp]
  -- The tail's word `j`: whole, partial, or past it.
  have htail : (laneOf fun k ↦ ((input inputs len l).drop (blocks * rate)).getD (8 * j + k) 0) =
      (if j < words then fromLeBytes inputs (l * len + blocks * rate + 8 * j) else 0) ^^^
        (if 0 < part ∧ j = words then partialWord inputs len (blocks * rate + 8 * words) part l
          else 0) := by
    by_cases h1 : j < words
    · rw [ite_eq_left h1, ite_eq_right (by omega), UInt64.xor_zero, fromLeBytes]
      exact laneOf_congr fun k hk ↦ by
        rw [hbyte, ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right h1, UInt64.zero_xor]
      by_cases h2 : 0 < part ∧ j = words
      · rw [ite_eq_left h2, partialWord]
        exact laneOf_congr fun k hk ↦ by
          rw [hbyte]
          by_cases hk' : k < part
          · rw [ite_eq_left (by omega), ite_eq_left hk']; congr 1; omega
          · rw [ite_eq_right (by omega), ite_eq_right hk']
      · rw [ite_eq_right h2, laneOf_congr (g := fun _ ↦ 0) fun k hk ↦ by
          rw [hbyte, ite_eq_right (by omega)], laneOf_zero]
  simp only [xorRate, Vector.getElem_ofFn]
  by_cases hj17 : j < 17
  · simp only [hj17, ↓reduceDIte]
    rw [finalBlock_getElem _ hj17, lane_padBlock _ (by omega) hj17, htail, htl]
    simp only [xor_ite]
    simp only [UInt64.xor_assoc, words, part, Fin.getElem_fin]
  · simp only [hj17, ↓reduceDIte]
    have : ¬ j < words := by omega
    have : ¬ j = words := by omega
    simp [*, show ¬ j = 16 by omega]

/-- **Lane `l` of `hash_group` is the scalar `hash_from_state` of input `l`.** -/
theorem hashGroup_lane (inputs : List UInt8) (len : Nat) (state : KeccakState) (l : Fin w)
    (hl : (input inputs len l).length = len) :
    digestOf (proj l (permuteFirstRow (vecOps w) (groupState inputs len state))) =
      hashFromState keccakF (input inputs len l) state := by
  rw [permuteFirstRow_proj]
  -- The pre-state: the scalar sponge's before the last permutation.
  have hpre : proj l (groupState (w := w) inputs len state) =
      xorRate (absorbBlocks keccakF (input inputs len l) (len / rate) state)
        (finalBlock ((input inputs len l).drop (len / rate * rate)) padFirst) := by
    simp only [groupState]
    apply Vector.ext; intro j hj
    rw [← final_lane inputs len l hl _ j hj]
    have hp : ∀ (st : Vector (Vector UInt64 w) 25), proj l (if 0 < len % rate % 8 then
        xorAt st (len % rate / 8) (gatherLane fun l ↦
          partialWord inputs len (len / rate * rate + 8 * (len % rate / 8)) (len % rate % 8) l)
        else st) = Vector.ofFn fun j : Fin 25 ↦ if 0 < len % rate % 8 ∧ j.val = len % rate / 8 then
          (proj l st)[j] ^^^ partialWord inputs len (len / rate * rate + 8 * (len % rate / 8))
            (len % rate % 8) l
        else (proj l st)[j] := by
      intro st
      split
      · rw [proj_xorAt]
        apply Vector.ext; intro j hj
        simp [*, gatherLane]
      · apply Vector.ext; intro j hj
        simp [*]
    rw [proj_xorAt, proj_xorAt, hp, proj_absorbWords, proj_blocks l inputs len state _ (Nat.le_refl _)]
    simp [vecOps]
  have hfirst : ∀ s : KeccakState, digestOf (permuteFirstRow u64Ops s) = digestOf (keccakF s) := by
    intro s
    simp only [digestOf, keccakF, permuteFirstRow_u64 s 0 (by decide), permuteFirstRow_u64 s 1 (by decide),
      permuteFirstRow_u64 s 2 (by decide), permuteFirstRow_u64 s 3 (by decide), permute_u64]
  rw [hpre, hfirst, hashFromState, hl]
  rfl

/-- **`hash_group` is the scalar `hash_from_state` of each input.** -/
theorem hashGroup_eq (inputs : List UInt8) (len : Nat) (state : KeccakState)
    (hlen : inputs.length = w * len) :
    hashGroup (w := w) inputs len state =
      (List.range w).flatMap fun l ↦ hashFromState keccakF (input inputs len l) state := by
  rw [← flatMap_finRange, hashGroup, digests_eq]
  simp only [List.flatMap]
  refine congrArg List.flatten (List.map_congr_left fun l _ ↦ hashGroup_lane _ _ _ l ?_)
  simp only [input, List.length_take, List.length_drop, hlen]
  have : l.val * len + len ≤ w * len := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ l.isLt
  omega

end Proofs

/-! ## The batch -/

theorem input_group (data : List UInt8) (w len g l : Nat) (hl : l < w) :
    input ((data.drop (g * w * len)).take (w * len)) len l = input data len (g * w + l) := by
  simp only [input, List.drop_take, List.take_take, List.drop_drop]
  have : l * len + len ≤ w * len := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hl
  rw [Nat.min_eq_left (by omega), Nat.add_mul]

theorem flatMap_groups {α : Type} (f : Nat → List α) (w : Nat) :
    ∀ q, (List.range q).flatMap (fun g ↦ (List.range w).flatMap fun l ↦ f (g * w + l)) =
      (List.range (q * w)).flatMap f
  | 0 => by simp
  | q + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_groups f w q, Nat.succ_mul, List.range_add,
      List.flatMap_append]
    simp [List.flatMap_map]

/-- **`hash_many_with` at any width writes the scalar hash of each input**, for `n` inputs of
`len` bytes. -/
theorem hashManyWith_eq (w : Nat) (data : List UInt8) (len : Nat) (state : KeccakState) (n : Nat)
    (hd : data.length = n * len) :
    hashManyWith w data len state n =
      (List.range n).flatMap fun i ↦ hashFromState keccakF (input data len i) state := by
  have hgroups : (List.range (n / w)).flatMap (fun g ↦
      hashGroup (w := w) ((data.drop (g * w * len)).take (w * len)) len state) =
      (List.range (n / w)).flatMap fun g ↦ (List.range w).flatMap fun l ↦
        hashFromState keccakF (input data len (g * w + l)) state := by
    simp only [List.flatMap]
    refine congrArg List.flatten (List.map_congr_left fun g hg ↦ ?_)
    rw [hashGroup_eq _ _ _ (by
      have : (g + 1) * w ≤ n := by
        have := Nat.div_mul_le_self n w
        have : (g + 1) * w ≤ n / w * w := Nat.mul_le_mul_right _ (List.mem_range.mp hg)
        omega
      have : (g + 1) * w * len ≤ n * len := Nat.mul_le_mul_right _ this
      simp only [List.length_take, List.length_drop, hd]
      rw [Nat.succ_mul, Nat.add_mul] at this
      rw [Nat.mul_comm w len] at *
      omega)]
    simp only [List.flatMap]
    exact congrArg List.flatten (List.map_congr_left fun l hl ↦ by
      rw [input_group _ _ _ _ _ (List.mem_range.mp hl)])
  rw [hashManyWith, hgroups, flatMap_groups (fun i ↦ hashFromState keccakF (input data len i) state),
    List.range'_eq_map_range, List.flatMap_map]
  conv => rhs; rw [← Nat.add_sub_of_le (Nat.div_mul_le_self n w), List.range_add, List.flatMap_append,
    List.flatMap_map]
  rfl

/-- **`hash_many_from_state_uninit` writes, for each input, the bytes of the Merkle leaf model's
`hashFromState`**, the specification's sponge from `state` over `keccakF1600`. -/
theorem hashManyFromStateUninit_eq (data : List UInt8) (len : Nat) (state : KeccakState) (n : Nat)
    (hd : data.length = n * len) :
    hashManyFromStateUninit data len state n =
      (List.range n).flatMap fun i ↦
        digestBytes (Merkle.hashFromState keccakF1600 state (input data len i)) := by
  rw [hashManyFromStateUninit, hashManyWith_eq _ _ _ _ _ hd]
  simp only [hashFromState_eq, keccakF_eq]

end ProverAsm.Model.Keccak.Sponge

end
