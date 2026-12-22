module

public import ProverAsm.Model.Keccak.Sponge.Many
public import ProverAsm.Model.Transcript.Grind

/-!
# The proof-of-work search, as the Rust scans

`first_nonce(template, at, nonces, out, mask)` (`crates/keccak256/src/lanes.rs`): the first nonce of
the range `nonces` that, XORed into lane `at` of `template`, leaves lane `out` of the permuted state
zero under `mask`. Without the `std` feature `dispatch!` picks AVX2 on the `x86v3clmul` tier
(`firstNonce`, `w = 4`). `first_nonce_with` splats the template once (`splat_all`), then scans
`w` nonces at a time from `first = nonces.start`: each lane `l` gets nonce `first + l` (wrapping),
`permute_first_row` computes the first row, the first `n = min(end - first, w)` lanes of lane `out`
are tested in order (`position`), and `first` moves on by `w`, saturating (`firstNonceLoop`).

`firstNonceWith_eq` proves the search, at any width, the Transcript model's `firstNonce` over
`keccakF1600` (the scalar scan, which `grindNonce_eq` proves the specification's `findNonceM`), for
`out < 5`, as the Rust asserts, and `at < 25`.
-/

@[expose] public section

namespace ProverAsm.Model.Keccak.Sponge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

/-- `u64::saturating_add(a, b)`. -/
def saturatingAdd (a : UInt64) (b : Nat) : UInt64 :=
  if a.toNat + b < 2 ^ 64 then a + b.toUInt64 else UInt64.ofNat (2 ^ 64 - 1)

section Search

variable {w : Nat}

/-- One batch: lane `l` of the template gets nonce `first + l` XORed into lane `pos`, the first row
is permuted, and lane `out` of every state is read (`scatter(st[out])`). -/
def nonceBatch (template : Vector (Vector UInt64 w) 25) (pos : Nat) (out : Fin 5) (first : UInt64) :
    List UInt64 :=
  let st := xorAt template pos (gatherLane fun l ↦ first + l.toUInt64)
  let st := permuteFirstRow (vecOps w) st
  (List.finRange w).map fun l ↦ (st[out.val])[l]

theorem saturatingAdd_gt (a : UInt64) {b : Nat} (hb : 0 < b) (ha : a.toNat < 2 ^ 64 - 1) :
    a.toNat < (saturatingAdd a b).toNat := by
  unfold saturatingAdd
  split
  · rename_i hab
    rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt hab]
    omega
  · rw [UInt64.toNat_ofNat']
    omega

/-- `first_nonce_with`'s loop from `first`: a batch while `first < end`, its first passing lane if
any, else the next batch from `first.saturating_add(w)`. -/
def firstNonceLoop (hw : 0 < w) (template : Vector (Vector UInt64 w) 25) (pos : Nat) (stop : UInt64)
    (out : Fin 5) (mask : UInt64) (first : UInt64) : Option UInt64 :=
  if _h : first < stop then
    let n := (min (stop - first) w.toUInt64).toNat
    match ((nonceBatch template pos out first).take n).findIdx? (fun x ↦ x &&& mask == 0) with
    | some l => some (first + l.toUInt64)
    | none => firstNonceLoop hw template pos stop out mask (saturatingAdd first w)
  else none
termination_by stop.toNat - first.toNat
decreasing_by
  have hlt : first.toNat < stop.toNat := UInt64.lt_iff_toNat_lt.mp _h
  have := saturatingAdd_gt first hw (by have := stop.toNat_lt; omega)
  omega

/-- `first_nonce_with::<S>(template, at, start..stop, out, mask)` on a backend of `w > 0` lanes. -/
def firstNonceWith (hw : 0 < w) (template : KeccakState) (pos : Nat) (start stop : UInt64) (out : Fin 5)
    (mask : UInt64) : Option UInt64 :=
  firstNonceLoop hw (splatAll template) pos stop out mask start

end Search

/-- `first_nonce(template, at, start..stop, out, mask)` on the `x86v3clmul` tier: AVX2, four lanes. -/
def firstNonce (template : KeccakState) (pos : Nat) (start stop : UInt64) (out : Fin 5) (mask : UInt64) :
    Option UInt64 :=
  firstNonceWith (w := 4) (by decide) template pos start stop out mask

/-! ## The search is the scalar scan -/

/-- The first index of a list that passes `q`, offset by `a`, is the scalar scan's from `a` when
entry `i` passes `q` exactly when `a + i` passes `p`. -/
theorem findIdx?_eq_firstWith {α : Type} (q : α → Bool) (p : Nat → Bool) :
    ∀ (L : List α) (a : Nat), (∀ i (h : i < L.length), q L[i] = p (a + i)) →
      (L.findIdx? q).map (a + ·) = Transcript.firstWith p a L.length
  | [], _, _ => rfl
  | x :: xs, a, h => by
    rw [List.findIdx?_cons, List.length_cons, Transcript.firstWith]
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [h0]
    split
    · rfl
    · rw [Option.map_map, ← findIdx?_eq_firstWith q p xs (a + 1) fun i hi ↦ by
        have := h (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this]
      congr 1
      funext i
      simp only [Function.comp_apply]
      omega

variable {w : Nat}

theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def, Nat.min_def]
  split <;> split <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

/-- Lane `l` of a batch: the template with nonce `first + l` XORed into lane `pos`, permuted, lane
`out`. -/
theorem nonceBatch_getElem (template : KeccakState) {pos : Nat} (hpos : pos < 25) (out : Fin 5)
    (first : UInt64) (l : Nat) (hl : l < (nonceBatch (splatAll (w := w) template) pos out first).length) :
    (nonceBatch (splatAll (w := w) template) pos out first)[l] =
      Keccak.lane (keccakF1600 (template.setIfInBounds pos
        (Keccak.lane template pos ^^^ (first.toNat + l).toUInt64))) out := by
  have hlw : l < w := by simpa [nonceBatch] using hl
  have hproj := proj_getElem ⟨l, hlw⟩ (permuteFirstRow (vecOps w)
    (xorAt (splatAll template) pos (gatherLane fun l ↦ first + l.toUInt64))) out.val (by omega)
  simp only [nonceBatch, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  rw [← hproj, permuteFirstRow_proj, permuteFirstRow_u64 _ _ out.isLt, lane_eq _ _ (by omega)]
  congr 2
  rw [proj_xorAt, proj_splatAll]
  apply Vector.ext; intro j hj
  rw [Vector.getElem_ofFn, Vector.getElem_setIfInBounds, lane_eq _ _ hpos]
  by_cases h : j = pos
  · subst h; simp [gatherLane]
  · simp [h, Ne.symm h]

/-- **`first_nonce_with`'s loop from `first` is the scalar scan of the nonces `first ..< stop`.** -/
theorem firstNonceLoop_eq (hw : 0 < w) (hw64 : w < 2 ^ 64) (template : KeccakState) {pos : Nat}
    (hpos : pos < 25) (stop : UInt64) (out : Fin 5) (mask : UInt64) :
    ∀ k (first : UInt64), stop.toNat - first.toNat = k →
      (firstNonceLoop hw (splatAll template) pos stop out mask first).map UInt64.toNat =
        Transcript.firstWith (Transcript.passes keccakF1600 template pos out.val mask) first.toNat k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro first hk
  rw [firstNonceLoop]
  by_cases h : first < stop
  · have hlt := UInt64.lt_iff_toNat_lt.mp h
    have hstop := stop.toNat_lt
    simp only [h, ↓reduceDIte]
    -- The batch's length: `min(end - first, w)`.
    have hn : (min (stop - first) w.toUInt64).toNat = min k w := by
      rw [toNat_min, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h), Nat.toUInt64_eq,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw64, hk]
    rw [hn]
    have hlen : ((nonceBatch (splatAll (w := w) template) pos out first).take (min k w)).length =
        min k w := by
      simp [nonceBatch]
    have hbatch := findIdx?_eq_firstWith (fun x ↦ x &&& mask == 0)
      (Transcript.passes keccakF1600 template pos out.val mask)
      ((nonceBatch (splatAll (w := w) template) pos out first).take (min k w)) first.toNat
      fun i hi ↦ by
        rw [List.getElem_take, nonceBatch_getElem template hpos]
        rfl
    rw [hlen] at hbatch
    have hsplit := Transcript.firstWith_add (Transcript.passes keccakF1600 template pos out.val mask)
      (min k w) first.toNat (k - min k w)
    rw [show min k w + (k - min k w) = k by omega, ← hbatch] at hsplit
    rw [hsplit]
    split
    · rename_i l hl
      have hlk : l < min k w := by
        have := List.findIdx?_eq_some_iff_getElem.mp hl
        obtain ⟨hl', _⟩ := this
        rw [hlen] at hl'
        exact hl'
      simp only [Option.map_some]
      rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), hl]
      rfl
    · rename_i hl
      rw [hl]
      simp only [Option.map_none, Option.orElse_none]
      have hgt := saturatingAdd_gt first hw (by omega)
      rw [ih (stop.toNat - (saturatingAdd first w).toNat) (by omega) _ rfl]
      by_cases hkw : k ≤ w
      · rw [show k - min k w = 0 by omega, show stop.toNat - (saturatingAdd first w).toNat = 0 by
          unfold saturatingAdd
          split
          · rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw64,
              Nat.mod_eq_of_lt ‹_›]
            omega
          · rw [UInt64.toNat_ofNat']
            omega]
        rfl
      · have hno : first.toNat + w < 2 ^ 64 := by omega
        have hsat : (saturatingAdd first w).toNat = first.toNat + w := by
          rw [saturatingAdd, ite_eq_left hno, UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt hw64, Nat.mod_eq_of_lt hno]
        rw [hsat, show min k w = w by omega, show stop.toNat - (first.toNat + w) = k - w by omega]
  · simp only [h, ↓reduceDIte, Option.map_none]
    have : k = 0 := by
      have := Nat.not_lt.mp fun h' ↦ h (UInt64.lt_iff_toNat_lt.mpr h')
      omega
    subst this
    rfl

/-- **`first_nonce_with` at any width is the Transcript model's `firstNonce` over `keccakF1600`**:
the first nonce of `start ..< stop` that passes, for `out < 5` and `at < 25`. -/
theorem firstNonceWith_eq (hw : 0 < w) (hw64 : w < 2 ^ 64) (template : KeccakState) {pos : Nat}
    (hpos : pos < 25) (start stop : UInt64) (out : Fin 5) (mask : UInt64) :
    (firstNonceWith hw template pos start stop out mask).map UInt64.toNat =
      Transcript.firstNonce keccakF1600 template pos start.toNat (stop.toNat - start.toNat) out.val mask :=
  firstNonceLoop_eq hw hw64 template hpos stop out mask _ start rfl

/-- **`first_nonce` on a range of naturals is the Transcript model's `firstNonce`**, as the grind
calls it on its batches. -/
theorem firstNonce_eq (template : KeccakState) {pos : Nat} (hpos : pos < 25) (lo count : Nat)
    (h : lo + count < 2 ^ 64) (out : Fin 5) (mask : UInt64) :
    (firstNonce template pos lo.toUInt64 (lo + count).toUInt64 out mask).map UInt64.toNat =
      Transcript.firstNonce keccakF1600 template pos lo count out.val mask := by
  rw [firstNonce, firstNonceWith_eq _ (by decide) template hpos]
  have h1 : lo.toUInt64.toNat = lo := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h2 : (lo + count).toUInt64.toNat = lo + count := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  rw [h1, h2, Nat.add_sub_cancel_left]

end ProverAsm.Model.Keccak.Sponge

end
