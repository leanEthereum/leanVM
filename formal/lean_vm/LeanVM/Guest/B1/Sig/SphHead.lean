/-
  LeanVM.Guest.B1.Sig.SphHead

  `verify_sig_lean_sphincs`'s head is sound: `H_msg`'s two calls hash the claim and the randomizer,
  and the hinted bits are those of the statement's message digest.
-/

module

public import LeanVM.Guest.B1.Sig.SphLayer
import LeanVM.Guest.WithHashBridge
import Common.Codec

/-!
# The head, on the names

* `eOfNat128_part`: a value `w` at bit `16 k + 128 c`, cut at cell `r`: its window's two cells at
  cells `c` and `c + 1`;
* `hmsgX`, `hmsg_cells`: `H_msg`'s 90-byte input, `R ‖ PK.seed ‖ PK.root ‖ M ‖ BE_32(i)`, as a
  number, and its cells, the place windows' sums;
* `sum_bits`: the number of Boolean digits;
* `sph_head`: the head's commands and the `assert_in_k` give a number `N` whose bits the bit names
  hold (`SpBits`), its digest the statement's `H_msg` of the claim's key and message and the
  hinted randomizer.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat kToNat)

@[expose] public section

/-! ## Values at bit offsets -/

/-- **A value at bit `16 k + 128 c`, cut at cell `r`**: its window's first cell at cell `c`, its
second at `c + 1`, zero elsewhere. -/
theorem eOfNat128_part {w k c : ℕ} (hw : w < 2 ^ 144) (hk : k ≤ 7) (r : ℕ) :
    eOfNat128 (2 ^ (16 * k + 128 * c) * w / 2 ^ (128 * r)) =
      if r = c then wcell k w 0 else if r = c + 1 then wcell k w 1 else 0 := by
  have hpart : 2 ^ (16 * k + 128 * c) * w = w * 2 ^ (16 * k) * 2 ^ (128 * c) := by
    rw [pow_add]; ring
  have hwin : w * 2 ^ (16 * k) < 2 ^ (128 * 2) := by
    calc w * 2 ^ (16 * k) < 2 ^ 144 * 2 ^ (16 * k) := Nat.mul_lt_mul_of_pos_right hw (by positivity)
      _ = 2 ^ (144 + 16 * k) := by rw [pow_add]
      _ ≤ 2 ^ (128 * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  split_ifs with h0 h1
  · rw [h0, hpart, Nat.mul_div_cancel _ (by positivity), wcell]
    simp
  · rw [h1, hpart, show 128 * (c + 1) = 128 * c + 128 * 1 by ring, pow_add,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity), wcell]
  · by_cases hlt : r < c
    · obtain ⟨d, hd⟩ : ∃ d, c = r + 1 + d := ⟨c - r - 1, by omega⟩
      rw [hpart, hd, show 128 * (r + 1 + d) = 128 * r + 128 * (1 + d) by ring, pow_add,
        show ∀ A C : ℕ, A * (2 ^ (128 * r) * C) / 2 ^ (128 * r) = A * C from fun A C => by
          rw [mul_comm (2 ^ (128 * r)) C, ← mul_assoc, Nat.mul_div_cancel _ (by positivity)],
        ← eOfNat128_mod,
        show ∀ A : ℕ, A * 2 ^ (128 * (1 + d)) = A * 2 ^ (128 * d) * 2 ^ 128 from fun A => by
          rw [show 128 * (1 + d) = 128 * d + 128 by ring, pow_add, mul_assoc],
        Nat.mul_mod_left]
      rfl
    · rw [Nat.div_eq_of_lt]
      · rfl
      · rw [hpart]
        calc w * 2 ^ (16 * k) * 2 ^ (128 * c) < 2 ^ (128 * 2) * 2 ^ (128 * c) :=
              Nat.mul_lt_mul_of_pos_right hwin (by positivity)
          _ = 2 ^ (128 * (c + 2)) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (128 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## `H_msg`'s input -/

/-- **`H_msg`'s input as a number**: `R`, `PK.seed`, `PK.root` 18 bytes each, the message's two
16-byte halves, then the counter's last byte `i` at byte `89`, by `xor` (disjoint bits). -/
def hmsgX (R S T M0 M1 i : ℕ) : ℕ :=
  2 ^ (16 * 0 + 128 * 0) * R ^^^ 2 ^ (16 * 1 + 128 * 1) * S ^^^ 2 ^ (16 * 2 + 128 * 2) * T ^^^
    2 ^ (16 * 3 + 128 * 3) * M0 ^^^ 2 ^ (16 * 3 + 128 * 4) * M1 ^^^ 2 ^ (16 * 4 + 128 * 5) * (256 * i)

private theorem xor_hi {a s q : ℕ} (ha : a < 2 ^ s) : a ^^^ 2 ^ s * q = a + 2 ^ s * q := by
  rw [Nat.xor_comm, two_pow_mul_xor ha, add_comm]

theorem hmsgX_eq {R S T M0 M1 i : ℕ} (hR : R < 2 ^ 144) (hS : S < 2 ^ 144) (hT : T < 2 ^ 144)
    (hM0 : M0 < 2 ^ 128) (hM1 : M1 < 2 ^ 144) :
    hmsgX R S T M0 M1 i = R + 2 ^ 144 * (S + 2 ^ 144 * (T + 2 ^ 144 * ((M0 + 2 ^ 128 * M1) +
      2 ^ 256 * (2 ^ 24 * i)))) := by
  unfold hmsgX
  rw [show 16 * 0 + 128 * 0 = 0 from rfl, pow_zero, one_mul, show 16 * 1 + 128 * 1 = 144 from rfl,
    show 16 * 2 + 128 * 2 = 288 from rfl, show 16 * 3 + 128 * 3 = 432 from rfl,
    show 16 * 3 + 128 * 4 = 560 from rfl, show 16 * 4 + 128 * 5 = 704 from rfl,
    xor_hi hR, xor_hi (show R + 2 ^ 144 * S < 2 ^ 288 by omega),
    xor_hi (show R + 2 ^ 144 * S + 2 ^ 288 * T < 2 ^ 432 by omega),
    xor_hi (show R + 2 ^ 144 * S + 2 ^ 288 * T + 2 ^ 432 * M0 < 2 ^ 560 by omega),
    xor_hi (show R + 2 ^ 144 * S + 2 ^ 288 * T + 2 ^ 432 * M0 + 2 ^ 560 * M1 < 2 ^ 704 by omega)]
  omega

/-- The cells of `hmsgX`, the place windows' sums `H_msg`'s message cells are. -/
theorem hmsg_cells {R S T M0 M1 i : ℕ} (hR : R < 2 ^ 144) (hS : S < 2 ^ 144) (hT : T < 2 ^ 144)
    (hM0 : M0 < 2 ^ 144) (hM1 : M1 < 2 ^ 144) (hi : i < 2) :
    (List.range 8).map (fun r => eOfNat128 (hmsgX R S T M0 M1 i / 2 ^ (128 * r))) =
      [wcell 0 R 0, wcell 0 R 1 + wcell 1 S 0, wcell 1 S 1 + wcell 2 T 0, wcell 2 T 1 + wcell 3 M0 0,
        wcell 3 M0 1 + wcell 3 M1 0, wcell 3 M1 1 + wcell 4 (256 * i) 0, 0, 0] := by
  have hx : ∀ t, eOfNat128 (hmsgX R S T M0 M1 i / 2 ^ t) =
      eOfNat128 (2 ^ (16 * 0 + 128 * 0) * R / 2 ^ t) + eOfNat128 (2 ^ (16 * 1 + 128 * 1) * S / 2 ^ t) +
        eOfNat128 (2 ^ (16 * 2 + 128 * 2) * T / 2 ^ t) + eOfNat128 (2 ^ (16 * 3 + 128 * 3) * M0 / 2 ^ t) +
        eOfNat128 (2 ^ (16 * 3 + 128 * 4) * M1 / 2 ^ t) +
        eOfNat128 (2 ^ (16 * 4 + 128 * 5) * (256 * i) / 2 ^ t) := fun t => by
    simp only [hmsgX, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, eOfNat128_xor]
  have hc : 256 * i < 2 ^ 144 := by omega
  have h41 : wcell 4 (256 * i) 1 = 0 := by
    rw [wcell, Nat.div_eq_of_lt (by omega)]
    exact eOfNat128_zero
  have hcell : ∀ r, eOfNat128 (hmsgX R S T M0 M1 i / 2 ^ (128 * r)) =
      (if r = 0 then wcell 0 R 0 else if r = 0 + 1 then wcell 0 R 1 else 0) +
      (if r = 1 then wcell 1 S 0 else if r = 1 + 1 then wcell 1 S 1 else 0) +
      (if r = 2 then wcell 2 T 0 else if r = 2 + 1 then wcell 2 T 1 else 0) +
      (if r = 3 then wcell 3 M0 0 else if r = 3 + 1 then wcell 3 M0 1 else 0) +
      (if r = 4 then wcell 3 M1 0 else if r = 4 + 1 then wcell 3 M1 1 else 0) +
      (if r = 5 then wcell 4 (256 * i) 0 else if r = 5 + 1 then wcell 4 (256 * i) 1 else 0) := fun r => by
    rw [hx, eOfNat128_part hR (by norm_num), eOfNat128_part hS (by norm_num),
      eOfNat128_part hT (by norm_num), eOfNat128_part hM0 (by norm_num), eOfNat128_part hM1 (by norm_num),
      eOfNat128_part hc (by norm_num)]
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, hcell]
  simp [h41]

/-! ## Booleans and their number -/

theorem bool_of_sq {x : E} (h : x = x * x) : x = 0 ∨ x = 1 := by
  have h2 : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact .inl h3
  · exact .inr (sub_eq_zero.mp h3)

/-- **The number of Boolean digits**: below `2^n`, its bit `p` the digit `p`. -/
theorem sum_bits (d : ℕ → ℕ) (hd : ∀ q, d q < 2) : ∀ n,
    ∑ q ∈ Finset.range n, d q * 2 ^ q < 2 ^ n ∧
      ∀ p < n, (∑ q ∈ Finset.range n, d q * 2 ^ q) / 2 ^ p % 2 = d p
  | 0 => ⟨by simp, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hlt, hbit⟩ := sum_bits d hd n
    rw [Finset.sum_range_succ]
    have hdn := hd n
    refine ⟨?_, fun p hp => ?_⟩
    · rw [pow_succ]
      interval_cases (d n) <;> omega
    · rcases (show p < n ∨ p = n by omega) with hpn | rfl
      · rw [show d n * 2 ^ n = 2 ^ p * (d n * 2 ^ (n - p)) by
          rw [show n = p + (n - p) by omega, pow_add]; ring_nf; rw [show p + (n - p) - p = n - p by omega]]
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod,
          show d n * 2 ^ (n - p) % 2 = 0 by
            rw [Nat.mul_mod, Nat.pow_mod]; simp [show n - p ≠ 0 by omega],
          add_zero, Nat.mod_mod, hbit p hpn]
      · rw [show (∑ q ∈ Finset.range p, d q * 2 ^ q + d p * 2 ^ p) = ∑ q ∈ Finset.range p, d q * 2 ^ q +
            2 ^ p * d p by ring, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
          Nat.mod_eq_of_lt hdn]

theorem eOfNat128_cellNat (x : E) : eOfNat128 (cellNat x) = x := by
  have h0 := kToNat_lt (x.limb 0)
  have h1 := kToNat_lt (x.limb 1)
  conv_rhs => rw [eq_ofLimbs x]
  simp only [eOfNat128, cellNat, ofLimbs_inj]
  constructor
  · rw [← K.ofBits_mod, show (kToNat (x.limb 0) + 2 ^ 64 * kToNat (x.limb 1)) % 2 ^ 64 = kToNat (x.limb 0) by
      omega, ofBits_kToNat]
  · rw [show (kToNat (x.limb 0) + 2 ^ 64 * kToNat (x.limb 1)) / 2 ^ 64 = kToNat (x.limb 1) by omega,
      ofBits_kToNat]

theorem toNat_cellPairVal (lo hi : E) : (cellPairVal lo hi).toNat = cellNat lo + 2 ^ 128 * cellNat hi := by
  have h0 := cellNat_lt lo
  rw [cellPairVal, BitVec.toNat_append, toNat_cellVal, toNat_cellVal, Nat.shiftLeft_eq, mul_comm,
    two_pow_mul_or h0]
  ring

/-! ## A one-block hash on cells -/

private theorem cells13_spongeIn0 {ρ : SphName → E} (P : List T) (c : Fin 13) :
    cells13 ((spongeIn (fun _ _ => .const 0) P 0).map (Tm.eval ρ)) c =
      if c.val < 9 then (P.map (Tm.eval ρ)).getD c.val 0 else 0 := by
  simp only [cells13, spongeIn_eq, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range c.isLt, Option.map_some, Option.getD_some, Function.comp_apply, ite_true]
  split_ifs
  · cases P[c.val]? <;> rfl
  · rfl

/-- **A one-block `KECCAK` of eight message cells** holding the number `X` of 90 bytes, read in
cell mode: the cells it writes are the first of a state whose first two cells are the digest's of
`X`'s bytes. -/
theorem keccak_hmsg {ρ : SphName → E} {msg : List T} {X : ℕ} (hX : X < 2 ^ 720)
    (hm : msg.map (Tm.eval ρ) = (List.range 8).map fun r => eOfNat128 (X / 2 ^ (128 * r)))
    {outs : List E} (h : KeccakWords ((spongeIn (fun _ _ => .const 0) (padTerms msg 90) 0).map (Tm.eval ρ))
      outs false false) :
    ∃ O : Fin 13 → E, (O 0, O 1) = digestHalves (keccak256 (leBytes X 90)) ∧
      ∀ c : Fin 13, c.val < outs.length → cells13 outs c = O c := by
  obtain ⟨-, oc, hoc, hrel⟩ := h
  set I := cells13 ((spongeIn (fun _ _ => .const 0) (padTerms msg 90) 0).map (Tm.eval ρ))
  have hX' : X < 2 ^ (128 * 8) := by omega
  have hcells : cellsBytes (msg.map (Tm.eval ρ)) = leBytes X 128 := by
    rw [cellsBytes_eq, hm, cellsNat_shifts X 8 hX']
    simp
  have hK : KeccakCellsRelation I (cellsOfState (keccakF1600 (stateOfCells I false)) false)
      (.cells false false .all) := fun _ _ => rfl
  have hlen : (msg.map (Tm.eval ρ)).length = 8 := by rw [hm]; simp
  obtain ⟨-, hd⟩ := keccak_one (cells := msg.map (Tm.eval ρ)) (len := 90) (by rw [hlen]; norm_num)
    (by simp [rate]) (fun j hj => by
      rw [hcells]
      by_cases hj' : j < 128
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj'), Option.getD_some,
          getElem_leBytes,
          Nat.div_eq_of_lt (lt_of_lt_of_le hX (by
            rw [show (2 : ℕ) ^ 720 = 256 ^ 90 by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]]
            exact Nat.pow_le_pow_right (by norm_num) hj))]
        rfl
      · exact getD_of_length_le (by simp; omega))
    (fun c hc => by
      simp only [I, cells13_spongeIn0, hc, ↓reduceIte, eval_padTerms]) (fun c hc => by
      have hc' : ¬ c.val < 9 := by omega
      simp only [I, cells13_spongeIn0, hc', ↓reduceIte]) hK
  refine ⟨cellsOfState (keccakF1600 (stateOfCells I false)) false, ?_, fun c hc => ?_⟩
  · rw [hd, hcells, take_leBytes _ (by norm_num)]
  · exact hrel c (by show c.val < oc.cellCount; rw [← hoc]; exact hc)

/-! ## The head -/

theorem cellNat_zero' : cellNat (0 : E) = 0 := by
  rw [← eOfNat128_zero, cellNat_eOfNat128 (by norm_num)]

theorem toNat_valueOf_zero (x : E) : (valueOf x 0).toNat = cellNat x := by
  rw [toNat_valueOf, cellNat_zero']
  simp

theorem lit_y_inv : lit (2 ^ 64 + 2) = y⁻¹ := by
  rw [y_inv]
  simp only [lit, word]
  norm_num
  rfl

/-- `H_msg`'s input bytes, as the number `hmsgX`. -/
theorem hmsg_bytes {R S T M0 M1 i : ℕ} (hR : R < 2 ^ 144) (hS : S < 2 ^ 144) (hT : T < 2 ^ 144)
    (hM0 : M0 < 2 ^ 128) (hM1 : M1 < 2 ^ 128) :
    leBytes (hmsgX R S T M0 M1 i) 90 = leBytes R 18 ++ leBytes S 18 ++ leBytes T 18 ++
      leBytes (M0 + 2 ^ 128 * M1) 32 ++ leBytes (2 ^ 24 * i) 4 := by
  have e144 : (2 : ℕ) ^ 144 = 256 ^ 18 := by
    show (2 : ℕ) ^ (8 * 18) = (2 ^ 8) ^ 18
    rw [pow_mul]
  have e256 : (2 : ℕ) ^ 256 = 256 ^ 32 := by
    show (2 : ℕ) ^ (8 * 32) = (2 ^ 8) ^ 32
    rw [pow_mul]
  have hM : M0 + 2 ^ 128 * M1 < 256 ^ 32 := by rw [← e256]; omega
  rw [hmsgX_eq hR hS hT hM0 (by omega), show 90 = 18 + (18 + (18 + (32 + 4))) from rfl, e256, e144,
    leBytes_add_mul _ _ _ _ (by rw [← e144]; exact hR), leBytes_add_mul _ _ _ _ (by rw [← e144]; exact hS),
    leBytes_add_mul _ _ _ _ (by rw [← e144]; exact hT), leBytes_add_mul _ _ _ _ hM]
  simp only [List.append_assoc]

theorem digestValue_two (outputs : Sphincs.DigestCall → HashSig.HashOutput) :
    Sphincs.digestValue outputs = (outputs 0).toNat + (outputs 1).toNat * 2 ^ 256 := by
  rw [Sphincs.digestValue]
  exact (Fin.sum_univ_two _).trans (by simp; rfl)

theorem messageDigest_eq (pk : Sphincs.PublicKeyFields) (R : Sphincs.Randomizer) (msg : HashSig.Message) :
    Sphincs.Verification.messageDigest (m := Id) keccakF1600 pk R msg =
      Sphincs.truncateMessageDigest (fun c => Sphincs.Verification.messageDigestCall (m := Id)
        keccakF1600 R pk.publicSeed pk.root msg c) := by
  show Sphincs.truncateMessageDigest (HashSig.OverPermutation.sequenceFin fun c =>
    Sphincs.Verification.messageDigestCall (m := Id) keccakF1600 R pk.publicSeed pk.root msg c) = _
  rw [sequenceFin_id']

/-- **The head, from the unused byte**: its commands and the `assert_in_k`, the unused byte the word
`u < 256`, give a number `N` whose bits the bit names hold, its digest `H_msg` of the claim's key and
message and the hinted randomizer. -/
theorem sph_head_of {rd : Reader} {ρ : SphName → E} (hh : Cmd.SatList rd ρ headCmds)
    (hk : IsInK (highT.eval ρ)) {u : ℕ} (hu : ρ .unByte = eOfNat u) (hu' : u < 256) :
    ∃ N, SpBits ρ N ∧ spDigestOf N = Sphincs.Verification.messageDigest (m := Id) keccakF1600
      ⟨valueOf (ρ .seedLo) (ρ .seedTail), valueOf (ρ (.pkRoot 0)) (ρ (.pkRoot 1))⟩
      (valueOf (ρ (.rand 0)) (ρ (.rand 1)))
      (HashSig.Message.ofValue (cellPairVal (ρ (.msg 0)) (ρ (.msg 1)))) := by
  simp only [headCmds, appR_eq, Cmd.satList_append] at hh
  obtain ⟨h13, hb01, hb2, h4⟩ := hh
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at h13 h4
  obtain ⟨-, -, hp1, hp2, -, -, hp3, -, hp4, -, hp5, hk0, hk1⟩ := h13
  obtain ⟨he0, he1, -, -⟩ := h4
  rw [Cmd.satList_unroll] at hb01 hb2
  -- the bits
  set β : ℕ → ℕ := fun p => if ρ (bitN p) = 0 then 0 else 1
  have hβ2 : ∀ p, β p < 2 := fun p => by simp only [β]; split <;> omega
  have hbool : ∀ p < 312, ρ (bitN p) = eOfNat (β p) := fun p hp => by
    have hsq : ρ (bitN p) = ρ (bitN p) * ρ (bitN p) := by
      rcases (show p / 128 < 2 ∨ p / 128 = 2 by omega) with h | h
      · have := hb01 (p % 128) (Nat.zero_le _) (Nat.mod_lt _ (by norm_num))
        simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, vT] at this
        rcases (show p / 128 = 0 ∨ p / 128 = 1 by omega) with h' | h'
        · simpa [bitN, h'] using this.1
        · simpa [bitN, h'] using this.2
      · have := hb2 (p % 128) (Nat.zero_le _) (by omega)
        simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, vT] at this
        simpa [bitN, h] using this
    simp only [β]
    rcases bool_of_sq hsq with h0 | h1
    · rw [h0]; simp [eOfNat_zero]
    · rw [h1]; simp [eOfNat_one]
  set N := ∑ q ∈ Finset.range 312, β q * 2 ^ q
  obtain ⟨hNlt, hNbit⟩ := sum_bits β hβ2 312
  have hSp : SpBits ρ N := fun a b hab => by
    have hp : 128 * a + b < 312 := by omega
    have e : bitN (128 * a + b) = .bit a b := by
      rw [bitN, show (128 * a + b) / 128 = a by omega, show (128 * a + b) % 128 = b by omega]
    rw [← e, hbool _ hp, ← hNbit _ hp]
  -- the place windows
  have q1 := sat_placeS_iff.mp hp1
  have q2 := sat_placeS_iff.mp hp2
  have q3 := sat_placeS_iff.mp hp3
  have q4 := sat_placeS_iff.mp hp4
  have q5 := sat_placeS_iff.mp hp5
  simp only [vT, tailT, Tm.eval, List.cons.injEq, and_true, toNat_valueOf_zero] at q1 q2 q3 q4 q5
  set R := (valueOf (ρ (.rand 0)) (ρ (.rand 1))).toNat
  set S := (valueOf (ρ .seedLo) (ρ .seedTail)).toNat
  set Tr := (valueOf (ρ (.pkRoot 0)) (ρ (.pkRoot 1))).toNat
  set M0 := cellNat (ρ (.msg 0))
  set M1 := cellNat (ρ (.msg 1))
  have hR : R < 2 ^ 144 := BitVec.isLt _
  have hS : S < 2 ^ 144 := BitVec.isLt _
  have hT : Tr < 2 ^ 144 := BitVec.isLt _
  have hM0 : M0 < 2 ^ 128 := cellNat_lt _
  have hM1 : M1 < 2 ^ 128 := cellNat_lt _
  have hcells : ∀ i < 2, (hmsgCells (2 ^ 72 * i)).map (Tm.eval ρ) =
      (List.range 8).map (fun r => eOfNat128 (hmsgX R S Tr M0 M1 i / 2 ^ (128 * r))) := by
    intro i hi
    rw [hmsg_cells hR hS hT (by omega) (by omega) hi]
    have h4 : wcell 4 (256 * i) 0 = lit (2 ^ 72 * i) := by
      rw [wcell, lit_eq_eOfNat128, Nat.mul_zero, pow_zero, Nat.div_one]
      congr 1
      ring
    rw [h4]
    interval_cases i
    · simp [hmsgCells, addZ, vT, Tm.eval, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2,
        lit_zero']
    · simp [hmsgCells, addZ, vT, Tm.eval, cT, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2]
  have hX : ∀ i < 2, hmsgX R S Tr M0 M1 i < 2 ^ 720 := fun i hi => by
    rw [hmsgX_eq hR hS hT hM0 (by omega)]
    omega
  -- the two calls' cells
  obtain ⟨O0, hO0, hOc0⟩ := keccak_hmsg (msg := hmsgCells (2 ^ 72 * 0)) (hX 0 (by norm_num))
    (hcells 0 (by norm_num)) hk0
  obtain ⟨O1, hO1, hOc1⟩ := keccak_hmsg (msg := hmsgCells (2 ^ 72 * 1)) (hX 1 (by norm_num))
    (hcells 1 (by norm_num)) hk1
  have hd00 : ρ (.d0 0) = O0 0 := by simpa [cells13, vT, Tm.eval] using hOc0 0 (by simp)
  have hd01 : ρ (.d0 1) = O0 1 := by simpa [cells13, vT, Tm.eval] using hOc0 1 (by simp)
  have hd1 : ρ .d1 = O1 0 := by simpa [cells13, vT, Tm.eval] using hOc1 0 (by simp)
  -- the statement's calls
  have hmd : Sphincs.Verification.messageDigest (m := Id) keccakF1600
      ⟨valueOf (ρ .seedLo) (ρ .seedTail), valueOf (ρ (.pkRoot 0)) (ρ (.pkRoot 1))⟩
      (valueOf (ρ (.rand 0)) (ρ (.rand 1))) (HashSig.Message.ofValue (cellPairVal (ρ (.msg 0)) (ρ (.msg 1)))) =
      Sphincs.truncateMessageDigest (fun c => Sphincs.Verification.messageDigestCall (m := Id) keccakF1600
        (valueOf (ρ (.rand 0)) (ρ (.rand 1))) (valueOf (ρ .seedLo) (ρ .seedTail))
        (valueOf (ρ (.pkRoot 0)) (ρ (.pkRoot 1)))
        (HashSig.Message.ofValue (cellPairVal (ρ (.msg 0)) (ρ (.msg 1)))) c) := by
    exact messageDigest_eq _ _ _
  have hcall : ∀ c : Sphincs.DigestCall, (Sphincs.Verification.messageDigestCall (m := Id) keccakF1600
      (valueOf (ρ (.rand 0)) (ρ (.rand 1))) (valueOf (ρ .seedLo) (ρ .seedTail))
      (valueOf (ρ (.pkRoot 0)) (ρ (.pkRoot 1)))
      (HashSig.Message.ofValue (cellPairVal (ρ (.msg 0)) (ρ (.msg 1)))) c).toNat =
      cellNat (digestHalves (keccak256 (leBytes (hmsgX R S Tr M0 M1 c.val) 90))).1 +
        2 ^ 128 * cellNat (digestHalves (keccak256 (leBytes (hmsgX R S Tr M0 M1 c.val) 90))).2 := by
    intro c
    rw [← keccakBits_toNat]
    unfold Sphincs.Verification.messageDigestCall
    rw [keccakHash_keccakF1600]
    congr 2
    rw [hmsg_bytes hR hS hT hM0 hM1]
    have b1 : HashSig.littleEndianBytes 18 (valueOf (ρ (.rand 0)) (ρ (.rand 1))) = leBytes R 18 :=
      bytesLE_eq 18 _
    have b2 : HashSig.littleEndianBytes 18 (valueOf (ρ .seedLo) (ρ .seedTail)) = leBytes S 18 :=
      bytesLE_eq 18 _
    have b3 : HashSig.littleEndianBytes 18 (valueOf (ρ (.pkRoot 0)) (ρ (.pkRoot 1))) = leBytes Tr 18 :=
      bytesLE_eq 18 _
    have bm : (HashSig.Message.ofValue (cellPairVal (ρ (.msg 0)) (ρ (.msg 1)))).bytes.toList =
        leBytes (M0 + 2 ^ 128 * M1) 32 := by
      rw [HashSig.Message.ofValue_bytes, bytesLE_eq, toNat_cellPairVal]
    have bc : Sphincs.bigEndianBytes 4 (BitVec.ofNat 32 c.val) = leBytes (2 ^ 24 * c.val) 4 := by
      obtain ⟨i, hi⟩ := c
      change i < 2 at hi
      interval_cases i
      · show Sphincs.bigEndianBytes 4 (BitVec.ofNat 32 0) = leBytes (2 ^ 24 * 0) 4
        decide
      · show Sphincs.bigEndianBytes 4 (BitVec.ofNat 32 1) = leBytes (2 ^ 24 * 1) 4
        decide
    rw [b1, b2, b3, bm, bc]
  -- the bits' cells
  have hc0 : ρ (.d0 0) = eOfNat128 (N % 2 ^ 128) := by
    have := he0
    simp only [Cmd.Sat, vT, Tm.eval] at this
    rw [this, sp_cell0 hSp]
  have hc1 : ρ (.d0 1) = eOfNat128 (N / 2 ^ 128 % 2 ^ 128) := by
    have := he1
    simp only [Cmd.Sat, vT, Tm.eval] at this
    rw [this, sp_cell1 hSp]
  -- the second call's low limb
  have hlow : (ρ .d1).limb 0 = K.ofBits (N / 2 ^ 256 % 2 ^ 56 + 2 ^ 56 * u) := by
    rw [sp_highT hSp hu hu', lit_y_inv] at hk
    have := (split_iff (ρ .d1) (eOfNat (N / 2 ^ 256 % 2 ^ 56 + 2 ^ 56 * u))).mp ⟨eOfNat_isInK _, hk⟩
    exact (ofK_injective this).symm
  have hlow' : cellNat (ρ .d1) % 2 ^ 56 = N / 2 ^ 256 % 2 ^ 56 := by
    have hk0 := congrArg kToNat hlow
    rw [kToNat_ofBits] at hk0
    have hlt : N / 2 ^ 256 % 2 ^ 56 + 2 ^ 56 * u < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt] at hk0
    simp only [cellNat]
    omega
  refine ⟨N, hSp, ?_⟩
  rw [hmd]
  apply BitVec.eq_of_toNat_eq
  simp only [spDigestOf, Sphincs.truncateMessageDigest, digestValue_two, BitVec.toNat_ofNat, hcall]
  have e0 := congrArg Prod.fst hO0
  have e1 := congrArg Prod.snd hO0
  have e2 := congrArg Prod.fst hO1
  simp only at e0 e1 e2
  have hv0 : ((0 : Sphincs.DigestCall) : ℕ) = 0 := rfl
  have hv1 : ((1 : Sphincs.DigestCall) : ℕ) = 1 := rfl
  simp only [hv0, hv1, ← e0, ← e1, ← e2, ← hd00, ← hd01, ← hd1, hc0, hc1]
  rw [cellNat_eOfNat128 (Nat.mod_lt _ (by positivity)), cellNat_eOfNat128 (Nat.mod_lt _ (by positivity))]
  simp only [Sphincs.digestByteCount]
  have hC : N / 2 ^ 256 < 2 ^ 56 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 56 + 256 = 312 from rfl]
    exact hNlt
  have hNs : N = N % 2 ^ 128 + 2 ^ 128 * (N / 2 ^ 128 % 2 ^ 128) + 2 ^ 256 * (N / 2 ^ 256) := by
    have h1 := Nat.mod_add_div N (2 ^ 128)
    have h2 := Nat.mod_add_div (N / 2 ^ 128) (2 ^ 128)
    have h3 : N / 2 ^ 128 / 2 ^ 128 = N / 2 ^ 256 := by rw [Nat.div_div_eq_div_mul]; norm_num
    rw [h3] at h2
    linarith
  have hA := Nat.mod_lt N (show 2 ^ 128 > 0 by positivity)
  have hB := Nat.mod_lt (N / 2 ^ 128) (show 2 ^ 128 > 0 by positivity)
  generalize N % 2 ^ 128 = A at hA hNs ⊢
  generalize N / 2 ^ 128 % 2 ^ 128 = B at hB hNs ⊢
  generalize N / 2 ^ 256 = C at hC hNs hlow' ⊢
  generalize cellNat (ρ .d1) = o at hlow' ⊢
  rw [Nat.mod_eq_of_lt hC] at hlow'
  omega

end
end LeanVM.Guest.B1.Sig
