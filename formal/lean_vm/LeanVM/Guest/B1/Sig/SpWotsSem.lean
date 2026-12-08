/-
  LeanVM.Guest.B1.Sig.SpWotsSem

  What `sp_wots`'s reference function checks, on its names: the digit words its `match`es take,
  their digit sum and encoding, and the leaf of the chains from the hinted starts.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsRef
public import LeanVM.Guest.B1.Sig.SpShared
import LeanVM.Guest.Value.Bits

/-!
# `sp_wots`'s commands, on the names

A chain's 18-byte values are numbers below `2^144`. The step leaving position `s` of chain `i`
hashes `spStepCells` (`PK.seed`'s first cell, `c1`, `c2` with the chain index, the value at byte
`2` of the next two cells after the hash address `s`), its first 68 bytes (`spStep`); `spChainN`
walks `n` steps; the leaf is `T_v` of the tips' windows (`spLeafCells`, `spLeafV`).

* `spArm ρ p`: the arm group `p`'s `match` takes; `spDig ρ i`: chain `i`'s digit there;
  `spStartV ρ i`: chain `i`'s hinted start in that arm; `spTipV ρ i`: its tip;
* `spWotsRef_sat`: what the commands give: each group's word and its range check, the digits'
  sum `142`, the encoding's two cells, the side's bit and range check, the leaf's two cells.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The values -/

/-- The input cells of chain `i`'s step leaving position `s` from the value `v`, but the last:
`PK.seed`'s first cell, `c1`, `c2` with the chain index, the hash address `s` then `v`'s first 14
bytes. -/
def spStepCells (seedLo c1 c2 : E) (i s v : ℕ) : List E :=
  [seedLo, c1, c2 + lit (i * spWord2), wcell 1 v 0 + lit (256 * s)]

/-- **Chain `i`'s step leaving position `s`**: the truncated hash of the 68 bytes of
`spStepCells` and `v`'s last four bytes. -/
def spStep (seedLo c1 c2 : E) (i s v : ℕ) : ℕ :=
  hashV (spStepCells seedLo c1 c2 i s v ++ [wcell 1 v 1]) 68

/-- `n` steps of chain `i` from position `d`. -/
def spChainN (seedLo c1 c2 : E) (i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | n + 1, d, v => spChainN seedLo c1 c2 i n (d + 1) (spStep seedLo c1 c2 i d v)

/-- Cell `r` of a payload of `n` values from byte `2` (`value_cell`), value `i`'s window the cells
`val i 0`, `val i 1`. -/
def valueCellE (val : ℕ → ℕ → E) (n r : ℕ) : E :=
  if (16 * r + 15) / 18 = 0 then val 0 0
  else if n ≤ (16 * r + 15) / 18 then val ((16 * r + 15) / 18 - 1) 1
  else if (2 + 18 * ((16 * r + 15) / 18)) / 16 ≠ r then val ((16 * r + 15) / 18 - 1) 1
  else if 2 + 18 * ((16 * r + 15) / 18) = 16 * r then val ((16 * r + 15) / 18) 0
  else val ((16 * r + 15) / 18 - 1) 1 + val ((16 * r + 15) / 18) 0

/-- The leaf's input cells for the tips `w`: `PK.seed`'s first cell, `c1`, `c2` with the leaf's
type, then the tips, tip `i` at byte `2 + 18 i` of the payload. -/
def spLeafCells (seedLo c1 c2 : E) (w : ℕ → ℕ) : List E :=
  seedLo :: c1 :: (c2 + lit spWotsPk) ::
    (List.range 82).map (valueCellE (fun i j => wcell ((1 + i) % 8) (w i) j) 72)

/-- **The one-time key's leaf** of the tips `w`: `T_v`, the truncated hash of `spLeafCells`'s
first 1346 bytes. -/
def spLeafV (seedLo c1 c2 : E) (w : ℕ → ℕ) : ℕ := hashV (spLeafCells seedLo c1 c2 w) spLeafLen

/-! ## On the names -/

/-- The arm group `p`'s `match` takes. -/
noncomputable def spArm (ρ : SpName → E) (p : ℕ) : ℕ := logG (ρ (.group p)) 64

/-- Chain `i`'s digit, in the arm its group takes. -/
noncomputable def spDig (ρ : SpName → E) (i : ℕ) : ℕ := spDigit i (spArm ρ (i / 3))

/-- Chain `i`'s hinted start, in the arm its group takes, as a number. -/
noncomputable def spStartV (ρ : SpName → E) (i : ℕ) : ℕ :=
  (valueOf (ρ (.start i (spArm ρ (i / 3)) 0)) (ρ (.start i (spArm ρ (i / 3)) 1))).toNat

/-- Chain `i`'s tip: its start walked from its digit to the end. -/
noncomputable def spTipV (ρ : SpName → E) (i : ℕ) : ℕ :=
  spChainN (ρ .seedLo) (ρ .c1) (ρ .c2) i (3 - spDig ρ i) (spDig ρ i) (spStartV ρ i)

/-! ## Proofs -/

variable {rd : Reader} {ρ : SpName → E}

theorem lit_zero' : lit 0 = 0 := by
  simp only [lit, Nat.zero_mod, Nat.zero_div, word, K.ofBits_zero]
  exact Value.zero_eq_ofLimbs.symm

theorem wcell_lt {k v : ℕ} (hv : v < 2 ^ 144) (hk : k ≤ 7) :
    cellNat (wcell k v 1) < 2 ^ (16 * k + 16) := by
  have h : v * 2 ^ (16 * k) / 2 ^ (128 * 1) < 2 ^ (16 * k + 16) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 16 * k + 16 + 128 * 1 = 144 + 16 * k by ring,
      pow_add]
    exact Nat.mul_lt_mul_of_pos_right hv (by positivity)
  rw [wcell, cellNat_eOfNat128 (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  exact h

theorem spChainN_succ (seedLo c1 c2 : E) (i : ℕ) :
    ∀ (n d v : ℕ), spChainN seedLo c1 c2 i (n + 1) d v =
      spStep seedLo c1 c2 i (d + n) (spChainN seedLo c1 c2 i n d v)
  | 0, _, _ => by simp [spChainN]
  | n + 1, d, v => by
    rw [spChainN, spChainN_succ seedLo c1 c2 i n (d + 1), spChainN, show d + 1 + n = d + (n + 1) by omega]

theorem spChainN_lt (seedLo c1 c2 : E) (i : ℕ) :
    ∀ (n d v : ℕ), v < 2 ^ 144 → spChainN seedLo c1 c2 i n d v < 2 ^ 144
  | 0, _, _, h => h
  | n + 1, d, _, _ => spChainN_lt seedLo c1 c2 i n (d + 1) _ (hashV_lt _ _)

theorem eval_spAddC (a : Tm SpName) (n : ℕ) : (spAddC a n).eval ρ = a.eval ρ + lit n := by
  unfold spAddC
  split
  · rename_i h; rw [h, lit_zero', add_zero]
  · rfl

/-- **A step's `KECCAK`**: from position `s`'s window holding `v`, it writes the window of
`spStep … s v`. -/
theorem sat_step_iff {i k s w : ℕ} {o0 o1 : Tm SpName} {v : ℕ} (hv : v < 2 ^ 144)
    (h0 : ρ (.run i k s 0) = wcell 1 v 0) (h1 : ρ (.run i k s 1) = wcell 1 v 1) :
    Cmd.Sat rd ρ (.keccakM (stepIns i k s) [o0, o1] (.window false (spWin w))) ↔
    [o0.eval ρ, o1.eval ρ] = [wcell (w % 8) (spStep (ρ .seedLo) (ρ .c1) (ρ .c2) i s v) 0,
      wcell (w % 8) (spStep (ρ .seedLo) (ρ .c1) (ρ .c2) i s v) 1] := by
  have e : (stepIns i k s).map (Tm.eval ρ) =
      spStepCells (ρ .seedLo) (ρ .c1) (ρ .c2) i s v ++
        [wcell 1 v 1 + byteCell (16 * (spStepCells (ρ .seedLo) (ρ .c1) (ρ .c2) i s v).length + 4) 1] ++
        List.replicate (7 - (spStepCells (ρ .seedLo) (ρ .c1) (ρ .c2) i s v).length) 0 ++
        [byteCell 135 0x80, 0, 0, 0, 0] := by
    have hb1 : byteCell 68 1 = lit spFPad := by simp [byteCell, lit, spFPad]
    have hb2 : byteCell 135 0x80 = lit padLastC := by simp [byteCell, lit, padLastC]
    simp only [stepIns, spStepCells, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      eval_spAddC]
    rw [hb2]
    by_cases hs : s = 0
    · subst hs
      simp [Tm.eval, h0, h1, hb1, lit_zero']
    · simp [Tm.eval, h0, h1, hb1, hs]
  have hl : (spStepCells (ρ .seedLo) (ρ .c1) (ρ .c2) i s v).length = 4 := rfl
  rw [Cmd.Sat, e, keccakWordsM_short _ _ 4 _ (by simp [spStepCells]) (by norm_num)
    (lt_of_lt_of_le (wcell_lt hv (by norm_num)) (by norm_num)), hl]
  simp [spStep, spWin]

/-- **A `keccak_place`** writes the window of the value its two cells hold. -/
theorem sat_place_iff {a b : Tm SpName} {o0 o1 : Tm SpName} {w : ℕ} :
    Cmd.Sat rd ρ (.keccakM (placeIns a b) [o0, o1] (.place (spWin w))) ↔
    [o0.eval ρ, o1.eval ρ] = [wcell (w % 8) (valueOf (a.eval ρ) (b.eval ρ)).toNat 0,
      wcell (w % 8) (valueOf (a.eval ρ) (b.eval ρ)).toNat 1] := by
  rw [Cmd.Sat, keccakWordsM_place (by simp [placeIns])]
  simp [placeIns, cells13, spWin]

/-- **A walk reaches its tip**: chain `i` in arm `k` from digit `d`, its start walked `3 - d`
steps. -/
theorem sat_spWalk {i k d : ℕ} (hd : d ≤ 3) (h : Cmd.SatList rd ρ (spWalk i k d)) :
    ρ (.tip i 0) = wcell ((1 + i) % 8) (spChainN (ρ .seedLo) (ρ .c1) (ρ .c2) i (3 - d) d
        (valueOf (ρ (.start i k 0)) (ρ (.start i k 1))).toNat) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (spChainN (ρ .seedLo) (ρ .c1) (ρ .c2) i (3 - d) d
        (valueOf (ρ (.start i k 0)) (ρ (.start i k 1))).toNat) 1 := by
  set v := (valueOf (ρ (.start i k 0)) (ρ (.start i k 1))).toNat
  have hv : v < 2 ^ 144 := BitVec.isLt _
  unfold spWalk at h
  split at h
  · rename_i h3
    subst h3
    have := sat_place_iff.mp (Cmd.satList_cons.mp h).1
    simp only [Tm.eval, List.cons.injEq, and_true, Nat.mod_mod] at this
    simpa [spChainN] using this
  · rename_i h3
    obtain ⟨hp, hu⟩ := Cmd.satList_cons.mp h
    rw [Cmd.satList_unroll] at hu
    have hp' := sat_place_iff.mp hp
    simp only [Tm.eval, List.cons.injEq, and_true] at hp'
    have run : ∀ n, d + n < 3 → ρ (.run i k (d + n) 0) =
        wcell 1 (spChainN (ρ .seedLo) (ρ .c1) (ρ .c2) i n d v) 0 ∧
        ρ (.run i k (d + n) 1) = wcell 1 (spChainN (ρ .seedLo) (ρ .c1) (ρ .c2) i n d v) 1 := by
      intro n
      induction n with
      | zero => intro _; simpa [spChainN] using hp'
      | succ n ih =>
        intro hn
        obtain ⟨h0, h1⟩ := ih (by omega)
        have hs := Cmd.satList_cons.mp (hu (d + n) (by omega) (by omega))
        rw [ite_eq_right (show ¬ d + n = 2 by omega)] at hs
        have := (sat_step_iff (spChainN_lt _ _ _ _ _ _ _ hv) h0 h1).mp hs.1
        simp only [Tm.eval, List.cons.injEq, and_true] at this
        rw [show d + (n + 1) = d + n + 1 by omega, spChainN_succ]
        simpa using this
    obtain ⟨h0, h1⟩ := run (2 - d) (by omega)
    have hs := Cmd.satList_cons.mp (hu 2 (by omega) (by omega))
    rw [ite_eq_left rfl] at hs
    rw [show d + (2 - d) = 2 by omega] at h0 h1
    have := (sat_step_iff (spChainN_lt _ _ _ _ _ _ _ hv) h0 h1).mp hs.1
    simp only [Tm.eval, List.cons.injEq, and_true, Nat.mod_mod] at this
    rw [show 3 - d = 2 - d + 1 by omega, spChainN_succ, show d + (2 - d) = 2 by omega]
    exact this

/-- **Arm `k` of group `p`**: its three walks, the next product and encoding. -/
theorem satList_spGroup_iff {p k : ℕ} : Cmd.SatList rd ρ (spGroup p k) ↔
    (∀ r < 3, Cmd.SatList rd ρ (spWalk (3 * p + r) k (spDigit (3 * p + r) k))) ∧
      ρ (.prod (p + 1)) = (if p = 0 then 1 else ρ (.prod p)) * word (2 ^ digitSum k 3) 0 ∧
      ρ (.enc (p + 1)) = (if p = 0 ∨ p = 16 then 0 else ρ (.enc p)) + lit (spDigitsC p k) := by
  simp only [spGroup, appR_eq, ref_norm, and_true, zero_le, true_implies]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · split_ifs <;> simp [Tm.eval]
  · split_ifs <;> simp [Tm.eval]

theorem sat_spGroup {p k : ℕ} (h : Cmd.SatList rd ρ (spGroup p k)) :
    (∀ r < 3, Cmd.SatList rd ρ (spWalk (3 * p + r) k (spDigit (3 * p + r) k))) ∧
      ρ (.prod (p + 1)) = (if p = 0 then 1 else ρ (.prod p)) * word (2 ^ digitSum k 3) 0 ∧
      ρ (.enc (p + 1)) = (if p = 0 ∨ p = 16 then 0 else ρ (.enc p)) + lit (spDigitsC p k) :=
  satList_spGroup_iff.mp h

theorem eval_valueCell {w : ℕ → ℕ}
    (ht : ∀ i < 72, ρ (.tip i 0) = wcell ((1 + i) % 8) (w i) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (w i) 1) {r : ℕ} (hr : r < 82) :
    (valueCell (fun i j => .v (.tip i j)) 72 r).eval ρ =
      valueCellE (fun i j => wcell ((1 + i) % 8) (w i) j) 72 r := by
  have ha : (16 * r + 15) / 18 ≤ 72 := by omega
  unfold valueCell valueCellE
  simp only
  split_ifs with h0 h1 h2 h3
  · simp only [Tm.eval, (ht 0 (by norm_num)).1]
  · simp only [Tm.eval, (ht ((16 * r + 15) / 18 - 1) (by omega)).2]
  · simp only [Tm.eval, (ht ((16 * r + 15) / 18 - 1) (by omega)).2]
  · simp only [Tm.eval, (ht ((16 * r + 15) / 18) (by omega)).1]
  · simp only [Tm.eval, (ht ((16 * r + 15) / 18) (by omega)).1,
      (ht ((16 * r + 15) / 18 - 1) (by omega)).2]

/-- **Arm `b` of the side's `match`**, with chain `i`'s tip the window of `w i`: the leaf sponge's
states are the absorbed blocks', the leaf is the window at byte `2 + 2b` of `T_v` of the tips, and
the bit is `b`. -/
theorem satList_spLeaf_iff {b : ℕ} {w : ℕ → ℕ} (hw : ∀ i < 72, w i < 2 ^ 144)
    (ht : ∀ i < 72, ρ (.tip i 0) = wcell ((1 + i) % 8) (w i) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (w i) 1) :
    Cmd.SatList rd ρ (spLeaf b) ↔
      (∀ blk, 0 < blk → blk < 10 → ∀ c : Fin 13, ρ (.st b blk c) =
          spongeSt (padCells (spLeafCells (ρ .seedLo) (ρ .c1) (ρ .c2) w) spLeafLen) 10 blk c) ∧
      ρ (.leaf 0) = wcell ((1 + b) % 8) (spLeafV (ρ .seedLo) (ρ .c1) (ρ .c2) w) 0 ∧
      ρ (.leaf 1) = wcell ((1 + b) % 8) (spLeafV (ρ .seedLo) (ρ .c1) (ρ .c2) w) 1 ∧
      ρ .bit = lit b := by
  have hm : leafMsg.map (Tm.eval ρ) = spLeafCells (ρ .seedLo) (ρ .c1) (ρ .c2) w := by
    simp only [leafMsg, spLeafCells, List.map_cons, List.map_map, Tm.eval]
    congr 3
    exact List.map_congr_left fun r hr => eval_valueCell ht (List.mem_range.mp hr)
  have hsplit : spLeafCells (ρ .seedLo) (ρ .c1) (ρ .c2) w =
      (ρ .seedLo :: ρ .c1 :: (ρ .c2 + lit spWotsPk) ::
        (List.range 81).map (valueCellE (fun i j => wcell ((1 + i) % 8) (w i) j) 72)) ++
      [wcell 0 (w 71) 1] := by
    rw [spLeafCells, List.range_succ, List.map_append]
    simp [valueCellE]
  have hz : ∀ j, spLeafLen ≤ j → (cellsBytes (leafMsg.map (Tm.eval ρ))).getD j 0 = 0 := by
    intro j hj
    rw [hm, hsplit]
    refine getD_cellsBytes_last _ (m := 2) ?_ j (by simp [spLeafLen] at hj ⊢; omega)
    exact lt_of_lt_of_le (wcell_lt (hw 71 (by norm_num)) (by norm_num)) (by norm_num)
  have hB : spLeafLen / LeanVM.Protocol.KeccakHash.rate + 1 = 10 := by
    simp [spLeafLen, LeanVM.Protocol.KeccakHash.rate]
  simp only [spLeaf, appR_eq, Cmd.satList_append]
  rw [satList_spongeW_hash _ _ _ _ _ rfl (by simp [leafMsg, spLeafLen]) hz, hm, hB]
  simp only [Tm.eval, List.map_cons, List.map_nil, List.cons.injEq, and_true, spWin, ref_norm]
  constructor
  · rintro ⟨⟨hs, h0, h1⟩, he⟩; exact ⟨hs, h0, h1, he⟩
  · rintro ⟨hs, h0, h1, he⟩; exact ⟨⟨hs, h0, h1⟩, he⟩

theorem sat_spLeaf {b : ℕ} {w : ℕ → ℕ} (hw : ∀ i < 72, w i < 2 ^ 144)
    (ht : ∀ i < 72, ρ (.tip i 0) = wcell ((1 + i) % 8) (w i) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (w i) 1)
    (h : Cmd.SatList rd ρ (spLeaf b)) :
    ρ (.leaf 0) = wcell ((1 + b) % 8) (spLeafV (ρ .seedLo) (ρ .c1) (ρ .c2) w) 0 ∧
      ρ (.leaf 1) = wcell ((1 + b) % 8) (spLeafV (ρ .seedLo) (ρ .c1) (ρ .c2) w) 1 ∧
      ρ .bit = lit b :=
  ((satList_spLeaf_iff hw ht).mp h).2

theorem word_eq_eOfNat' (n : ℕ) : word n 0 = eOfNat n := by
  simp only [word, eOfNat, K.ofBits_zero]
  exact (ofK_eq_ofLimbs _).symm

theorem word_two_pow {n : ℕ} (hn : n < 64) : word (2 ^ n) 0 = gen ^ n := by
  rw [word_eq_eOfNat', Value.gen_pow_eq_eOfNat hn]

/-- `g^142`. -/
theorem spTarget_eq : spTarget = gen ^ 142 := by
  rw [gen_pow_eq_ofK, spTarget, word, K.ofBits_zero, ← ofK_eq_ofLimbs]
  exact congrArg ofK (by decide +kernel)

theorem digitSum_le (k : ℕ) : digitSum k 3 ≤ 9 := by
  rw [digitSum_three]; omega

/-- **What `sp_wots`'s commands give**, on the names: each group's word, an arm below `64`, and
its range check; the digits' sum `142`; the encoding's cells, the groups' digits where the digest
holds them; the side `g^b`, `b < 2`, its range check, the bit `b`, and the leaf: the window at
byte `2 + 2b` of `T_v` of the tips. -/
theorem spWotsRef_sat (h : Cmd.SatList rd ρ spWotsRef.body) :
    (∀ p < 24, spArm ρ p < 64 ∧ ρ (.group p) = ofK (addressOfIndex (spArm ρ p)) ∧
      LoadHolds rd (ρ (.group p)) 0 (ρ (.rc p 1)) ∧ word (2 ^ 63) 0 = ρ (.group p) * ρ (.rc p 0) ∧
      LoadHolds rd (ρ (.rc p 0)) 0 (ρ (.rc p 2))) ∧
    ∑ i ∈ Finset.range 72, spDig ρ i = 142 ∧
    ρ .encLo = ∑ p ∈ Finset.range 16, lit (spDigitsC p (spArm ρ p)) ∧
    ρ .encHi = ∑ q ∈ Finset.range 8, lit (spDigitsC (16 + q) (spArm ρ (16 + q))) ∧
    ∃ b < 2, ρ .side = ofK (addressOfIndex b) ∧ LoadHolds rd (ρ .side) 0 (ρ (.sideRc 1)) ∧
      word 2 0 = ρ .side * ρ (.sideRc 0) ∧ LoadHolds rd (ρ (.sideRc 0)) 0 (ρ (.sideRc 2)) ∧
      ρ .bit = lit b ∧
      ρ (.leaf 0) = wcell (1 + b) (spLeafV (ρ .seedLo) (ρ .c1) (ρ .c2) (spTipV ρ)) 0 ∧
      ρ (.leaf 1) = wcell (1 + b) (spLeafV (ρ .seedLo) (ρ .c1) (ρ .c2) (spTipV ρ)) 1 := by
  simp only [spWotsRef, appR_eq, Cmd.satList_append, Cmd.satList_unroll, zero_le, true_implies] at h
  obtain ⟨hgrp, htail⟩ := h
  simp only [ref_norm, and_true] at hgrp htail
  -- each group's arm
  have harm : ∀ p < 24, spArm ρ p < 64 ∧ ρ (.group p) = ofK (addressOfIndex (spArm ρ p)) ∧
      Cmd.SatList rd ρ (spGroup p (spArm ρ p)) := by
    intro p hp
    obtain ⟨i, hi, hx, ha⟩ := (Cmd.satArms_iff 0 _).mp (hgrp p hp).2
    simp only [List.length_map, List.length_range, Nat.zero_add, List.getElem_map,
      List.getElem_range] at hi hx ha
    obtain rfl : spArm ρ p = i := logG_eq hi (by norm_num) hx
    exact ⟨hi, hx, ha⟩
  have hg := fun p (hp : p < 24) => sat_spGroup (harm p hp).2.2
  -- the tips
  have htip : ∀ i < 72, ρ (.tip i 0) = wcell ((1 + i) % 8) (spTipV ρ i) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (spTipV ρ i) 1 := by
    intro i hi
    have e : 3 * (i / 3) + i % 3 = i := by omega
    have hw := (hg (i / 3) (by omega)).1 (i % 3) (Nat.mod_lt _ (by norm_num))
    rw [e] at hw
    exact sat_spWalk (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))) hw
  -- the product
  have hprod : ∀ n < 24, ρ (.prod (n + 1)) =
      gen ^ ∑ p ∈ Finset.range (n + 1), digitSum (spArm ρ p) 3 := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [(hg 0 (by norm_num)).2.1, ite_eq_left rfl, one_mul, Finset.sum_range_one,
        word_two_pow (by have := digitSum_le (spArm ρ 0); omega)]
    | succ n ih =>
      intro hn
      rw [(hg (n + 1) hn).2.1, ite_eq_right (by omega), ih (by omega), Finset.sum_range_succ (n := n + 1),
        word_two_pow (by have := digitSum_le (spArm ρ (n + 1)); omega), pow_add]
  have hsum : ∑ p ∈ Finset.range 24, digitSum (spArm ρ p) 3 = 142 := by
    have e := (htail.2.2.1).symm.trans (hprod 23 (by norm_num)) |>.symm
    rw [spTarget_eq] at e
    have hle : ∑ p ∈ Finset.range 24, digitSum (spArm ρ p) 3 ≤ ∑ _p ∈ Finset.range 24, 9 :=
      Finset.sum_le_sum fun p _ => digitSum_le _
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact gen_pow_inj (by omega) (by norm_num) e
  -- the encoding
  have henc : ∀ n < 16, ρ (.enc (n + 1)) =
      ∑ p ∈ Finset.range (n + 1), lit (spDigitsC p (spArm ρ p)) := by
    intro n
    induction n with
    | zero => intro _; rw [(hg 0 (by norm_num)).2.2, ite_eq_left (.inl rfl), zero_add, Finset.sum_range_one]
    | succ n ih =>
      intro hn
      rw [(hg (n + 1) (by omega)).2.2, ite_eq_right (by omega), ih (by omega),
        Finset.sum_range_succ (n := n + 1)]
  have henc' : ∀ n < 8, ρ (.enc (17 + n)) =
      ∑ q ∈ Finset.range (n + 1), lit (spDigitsC (16 + q) (spArm ρ (16 + q))) := by
    intro n
    induction n with
    | zero => intro _; rw [(hg 16 (by norm_num)).2.2, ite_eq_left (.inr rfl), zero_add, Finset.sum_range_one]
    | succ n ih =>
      intro hn
      rw [show 17 + (n + 1) = 16 + (n + 1) + 1 by omega, (hg (16 + (n + 1)) (by omega)).2.2,
        ite_eq_right (by omega), show 16 + (n + 1) = 17 + n by omega, ih (by omega),
        Finset.sum_range_succ (n := n + 1), show 16 + (n + 1) = 17 + n by omega]
  -- the side
  obtain ⟨b, hb, hx, hl⟩ := (Cmd.satArms_iff 0 _).mp htail.2.2.2.2
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hb hx
  have hlf : Cmd.SatList rd ρ (spLeaf b) := by
    match b, hb with
    | 0, _ => exact hl
    | 1, _ => exact hl
  obtain ⟨l0, l1, hbit⟩ := sat_spLeaf (w := spTipV ρ)
    (fun i _ => spChainN_lt _ _ _ _ _ _ _ (BitVec.isLt _)) htip hlf
  obtain ⟨rc1, rc2, rc3⟩ := htail.2.2.2.1
  refine ⟨fun p hp => ⟨(harm p hp).1, (harm p hp).2.1, (hgrp p hp).1⟩, ?_, ?_, ?_,
    ⟨b, hb, hx, rc1, rc2, rc3, hbit, ?_, ?_⟩⟩
  · rw [sum_range_three_mul (fun i => spDig ρ i) 24, ← hsum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [spDig, spDigit, show (3 * p) / 3 = p by omega, show (3 * p + 1) / 3 = p by omega,
      show (3 * p + 2) / 3 = p by omega, show (3 * p) % 3 = 0 by omega,
      show (3 * p + 1) % 3 = 1 by omega, show (3 * p + 2) % 3 = 2 by omega, digitSum_three]
    norm_num
  · rw [← henc 15 (by norm_num)]; exact htail.1.symm
  · rw [← henc' 7 (by norm_num)]; exact htail.2.1.symm
  · rwa [Nat.mod_eq_of_lt (by omega)] at l0
  · rwa [Nat.mod_eq_of_lt (by omega)] at l1

end
end LeanVM.Guest.B1.Sig
