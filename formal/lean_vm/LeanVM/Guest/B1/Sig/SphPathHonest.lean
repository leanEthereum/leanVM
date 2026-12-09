/-
  LeanVM.Guest.B1.Sig.SphPathHonest

  A path of `verify_sig_lean_sphincs`'s reference function holds on the honest words: each window
  takes the arm the leaf index spells, whose levels hash the honest nodes and siblings.
-/

module

public import LeanVM.Guest.B1.Sig.SphPath

/-!
# A path, complete

`sat_range_mem`: a range check of `g^a` below `B ≤ 256` holds with its complement `g^(B - 1 - a)`
and the memory's words there (`spMemW`). `sph_path_honest`: a path of height `8` or `10` holds when
its names hold the honest words of the leaf index `L`, the leaf's value `V0` and the siblings `S`:
each window's word `g` to `L`'s bits there (`pathK`), its range check's, the taken arm's siblings
and their placed windows, the nodes the windows of `spPathV` (the converse of `sph_path`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

/-- The memory's word at `g^i`. -/
noncomputable def spMemW (rd : Reader) (i : ℕ) : E := (rd (addressOfIndex i)).getD 0

theorem load_spMemW {rd : Reader} (hm : MemOK rd 256) {i : ℕ} (hi : i < 256) :
    LoadHolds rd (ofK (addressOfIndex i)) 0 (spMemW rd i) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hm i hi)
  have e : spMemW rd i = w := by rw [spMemW, hw, Option.getD_some]
  rw [e]
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  simp only [limb_ofK, Fin.isValue, addressOfIndex, pow_zero, mul_one]
  simpa [addressOfIndex] using hw

/-- **A range check of `g^a` below `B ≤ 256`** holds with its complement and the memory's words. -/
theorem sat_range_mem {X : Type} {rd : Reader} {ρ : X → E} (hm : MemOK rd 256) {x y t1 t2 k : Tm X}
    {a B : ℕ} (hB : B ≤ 256) (ha : a < B) (hx : x.eval ρ = ofK (addressOfIndex a))
    (hy : y.eval ρ = ofK (addressOfIndex (B - 1 - a))) (h1 : t1.eval ρ = spMemW rd a)
    (h2 : t2.eval ρ = spMemW rd (B - 1 - a)) (hk : k.eval ρ = ofK (addressOfIndex (B - 1))) :
    Cmd.Sat rd ρ (.range x y t1 t2 k) := by
  refine ⟨by rw [hx, h1]; exact load_spMemW hm (by omega), ?_,
    by rw [hy, h2]; exact load_spMemW hm (by omega)⟩
  rw [hk, hx, hy, ← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
  congr 2
  omega

/-- `2^a` below `2^64` is `g^a`. -/
theorem lit_two_pow {a : ℕ} (ha : a < 64) : lit (2 ^ a) = ofK (addressOfIndex a) := by
  have h : (2 : ℕ) ^ a < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) ha
  rw [show lit (2 ^ a) = eOfNat (2 ^ a) by
      simp only [lit, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.zero_mod, word_eq_eOfNat'],
    ← gen_pow_eq_eOfNat ha, addressOfIndex, ofK_pow]
  rfl

/-- The window a sibling is placed at: `2` for a left node (its sibling on the right), else `1`. -/
def sibW (b : ℕ) : ℕ := if b = 0 then 2 else 1

variable {rd : Reader} {ρ : SphName → E}

/-- **A level, honest**: from the node at height `z` in the window `1 + b` holding `V`, the sibling
`S` hinted in its cells and placed in its window, and the written names holding the window `s` of
their parent, the level holds. -/
theorem sat_spNode_honest (P : PathD) {z k b s V S : ℕ} (hb : b < 2) (hV : V < 2 ^ 144)
    (hS : S < 2 ^ 144) (h0 : (P.node z 0).eval ρ = wcell (1 + b) V 0)
    (h1 : (P.node z 1).eval ρ = wcell (1 + b) V 1)
    (hsib : valueOf (ρ (P.sib z k 0)) (ρ (P.sib z k 1)) = BitVec.ofNat 144 S)
    (hsw : ∀ j < 2, ρ (P.sw z k j) = wcell (sibW b) S j)
    (hout : ∀ j < 2, ρ (spOut P z j) = wcell (s % 8)
      (if b = 0 then pathH ρ P z V S else pathH ρ P z S V) j) :
    Cmd.SatList rd ρ (spNode P z k b s) := by
  have hsv : (valueOf (ρ (P.sib z k 0)) (ρ (P.sib z k 1))).toNat = S := by
    rw [hsib, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS]
  have houts : ∀ X, (∀ j < 2, ρ (spOut P z j) = wcell (s % 8) X j) →
      (if z + 1 = P.height then [vT (P.rootN 0), vT (P.rootN 1)]
        else [vT (P.nodeN (z + 1) 0), vT (P.nodeN (z + 1) 1)]).map (Tm.eval ρ) =
        [wcell (s % 8) X 0, wcell (s % 8) X 1] := by
    intro X hX
    have e0 := hX 0 (by norm_num)
    have e1 := hX 1 (by norm_num)
    unfold spOut at e0 e1
    split_ifs at e0 e1 ⊢ <;> simp [Tm.eval, vT, e0, e1]
  unfold spNode
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [ite_true, Cmd.satList_cons, Cmd.satList_nil, and_true]
    refine ⟨sat_placeS_iff.mpr ?_, (sat_nodeK (A := V) (B := S) hS (by simpa using h0)
      (by simpa using h1) ?_ ?_).mpr (houts _ ?_)⟩
    · simp only [Tm.eval, vT, hsv, hsw 0 (by norm_num), hsw 1 (by norm_num), sibW, ite_true]
    · simp [Tm.eval, vT, hsw 0 (by norm_num), sibW]
    · simp [Tm.eval, vT, hsw 1 (by norm_num), sibW]
    · intro j hj
      rw [hout j hj]
      simp [pathH]
  · simp only [show (1 : ℕ) ≠ 0 from by decide, ite_false, Cmd.satList_cons, Cmd.satList_nil,
      and_true]
    refine ⟨sat_placeS_iff.mpr ?_, (sat_nodeK (A := S) (B := V) hV ?_ ?_ (by simpa using h0)
      (by simpa using h1)).mpr (houts _ ?_)⟩
    · simp only [Tm.eval, vT, hsv, hsw 0 (by norm_num), hsw 1 (by norm_num), sibW,
        show (1 : ℕ) ≠ 0 from by decide, ite_false]
    · simp [Tm.eval, vT, hsw 0 (by norm_num), sibW]
    · simp [Tm.eval, vT, hsw 1 (by norm_num), sibW]
    · intro j hj
      rw [hout j hj]
      simp [pathH]

/-- **A path, honest**: of height `8` or `10`, at the leaf index `L`, from the leaf's value `V0` in
the window of `L`'s low bit, with the siblings `S`: when each window's word is `g` to `L`'s bits
there with its range check's words, its spelled value those bits, its lead holding at its arm, the
taken arms' siblings hinted and placed, and the nodes and the root the windows of `spPathV`, every
window holds. -/
theorem sph_path_honest (hm : MemOK rd 256) (P : PathD) (hh : P.height = 8 ∨ P.height = 10)
    {L V0 : ℕ} (hV0 : V0 < 2 ^ 144) {S : ℕ → ℕ} (hS : ∀ z, S z < 2 ^ 144) (hrw : P.rootW < 8)
    {win : ℕ → SphName} {rc : ℕ → ℕ → SphName} {spelled : ℕ → T}
    {lead : ℕ → ℕ → List (Cmd SphName)}
    (hsp : ∀ w < 3, (spelled w).eval ρ = lit (pathK P.height L w))
    (hwin : ∀ w < 3, ρ (win w) = ofK (addressOfIndex (pathK P.height L w)))
    (hrc : ∀ w < 3, ρ (rc w 0) =
        ofK (addressOfIndex (2 ^ winBits P.height w - 1 - pathK P.height L w)) ∧
      ρ (rc w 1) = spMemW rd (pathK P.height L w) ∧
      ρ (rc w 2) = spMemW rd (2 ^ winBits P.height w - 1 - pathK P.height L w))
    (hlead : ∀ w < 3, Cmd.SatList rd ρ (lead w (pathK P.height L w)))
    (h0 : (P.node 0 0).eval ρ = wcell (1 + L % 2) V0 0)
    (h1 : (P.node 0 1).eval ρ = wcell (1 + L % 2) V0 1)
    (hsib : ∀ z < P.height, valueOf (ρ (P.sib z (pathK P.height L (pathWin z)) 0))
      (ρ (P.sib z (pathK P.height L (pathWin z)) 1)) = BitVec.ofNat 144 (S z))
    (hsw : ∀ z < P.height, ∀ j < 2,
      ρ (P.sw z (pathK P.height L (pathWin z)) j) = wcell (sibW (L / 2 ^ z % 2)) (S z) j)
    (hnode : ∀ z j, 1 ≤ z → P.node z j = vT (P.nodeN z j))
    (hnv : ∀ z, 1 ≤ z → z < P.height → ∀ j < 2,
      ρ (P.nodeN z j) = wcell (1 + L / 2 ^ z % 2) (spPathV (pathH ρ P) L S V0 z) j)
    (hroot : ∀ j < 2, ρ (P.rootN j) = wcell P.rootW (spPathV (pathH ρ P) L S V0 P.height) j) :
    ∀ w < 3, Cmd.SatList rd ρ (spWindow P (win w) (rc w) (spelled w) (lead w) w) := by
  have hH : ∀ z A B, pathH ρ P z A B < 2 ^ 144 := fun _ _ _ => hashV_lt _ _
  have hpv := spPathV_lt hH hV0 (L := L) (S := S)
  -- the node at height `z` in its window
  have hnz : ∀ z < P.height, ∀ j < 2,
      (P.node z j).eval ρ = wcell (1 + L / 2 ^ z % 2) (spPathV (pathH ρ P) L S V0 z) j := by
    intro z hz j hj
    rcases Nat.eq_zero_or_pos z with rfl | hz1
    · interval_cases j
      · simpa [spPathV] using h0
      · simpa [spPathV] using h1
    · rw [hnode z j hz1]
      exact hnv z hz1 hz j hj
  -- each level at its bit
  have hlevel : ∀ z < P.height, Cmd.SatList rd ρ (spNode P z (pathK P.height L (pathWin z))
      (L / 2 ^ z % 2) (if z + 1 = P.height then P.rootW else 1 + L / 2 ^ (z + 1) % 2)) := by
    intro z hz
    have hb : L / 2 ^ z % 2 < 2 := Nat.mod_lt _ (by norm_num)
    refine sat_spNode_honest P hb (hpv z) (hS z) (hnz z hz 0 (by norm_num))
      (hnz z hz 1 (by norm_num)) (hsib z hz) (hsw z hz) fun j hj => ?_
    have hstep : spPathV (pathH ρ P) L S V0 (z + 1) =
        if L / 2 ^ z % 2 = 0 then pathH ρ P z (spPathV (pathH ρ P) L S V0 z) (S z)
        else pathH ρ P z (S z) (spPathV (pathH ρ P) L S V0 z) := rfl
    unfold spOut
    by_cases hz1 : z + 1 = P.height
    · simp only [hz1, ↓reduceIte, Nat.mod_eq_of_lt hrw]
      rw [hroot j hj, ← hstep, hz1]
    · simp only [hz1, ↓reduceIte]
      rw [hnv (z + 1) (by omega) (by omega) j hj, ← hstep]
      have := Nat.mod_lt (L / 2 ^ (z + 1)) (show 2 > 0 by norm_num)
      rw [Nat.mod_eq_of_lt (show 1 + L / 2 ^ (z + 1) % 2 < 8 by omega)]
  intro w hw
  have hb4 := winBits_le hh hw
  have hk : pathK P.height L w < 2 ^ winBits P.height w := Nat.mod_lt _ (by positivity)
  have hB : 2 ^ winBits P.height w ≤ 256 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hb4) (by norm_num)
  unfold spWindow
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
  obtain ⟨r0, r1, r2⟩ := hrc w hw
  refine ⟨sat_range_mem hm hB hk (by simp [Tm.eval, vT, hwin w hw]) (by simp [Tm.eval, vT, r0])
    (by simp [Tm.eval, vT, r1]) (by simp [Tm.eval, vT, r2]) ?_, ?_⟩
  · simp only [Tm.eval, cT]
    rw [lit_two_pow (by
      have : 2 ^ winBits P.height w ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hb4
      omega)]
  · rw [Cmd.Sat, Cmd.satArms_iff]
    refine ⟨pathK P.height L w, by simpa using hk, by simp [Tm.eval, vT, hwin w hw], ?_⟩
    simp only [List.getElem_map, List.getElem_range, appR_eq, Cmd.satList_append, spLevels,
      Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true]
    refine ⟨⟨hlead w hw, fun r _ hr => ?_⟩, ?_⟩
    · -- level `z = 3 w + r` of window `w`
      have hz : 3 * w + r < P.height := by
        rcases hh with h | h <;> rw [h] at hr ⊢ <;> unfold winN at hr <;>
          interval_cases w <;> simp at hr <;> omega
      have hpw : pathWin (3 * w + r) = w := by
        rcases hh with h | h <;> rw [h] at hr <;> unfold winN at hr <;>
          interval_cases w <;> simp at hr <;> simp [pathWin] <;> omega
      obtain ⟨-, -, -, hbits, hnext⟩ := pathWin_facts hh hz
      rw [hpw] at hbits hnext
      have e1 : pathK P.height L w / 2 ^ r % 2 = L / 2 ^ (3 * w + r) % 2 := by
        rw [pathK, bit_window _ _ _ _ (by omega)]
      have h := hlevel (3 * w + r) hz
      rw [hpw, ← e1] at h
      by_cases hz1 : 3 * w + r + 1 = P.height
      · simpa [hz1] using h
      · have e2 : pathK P.height L w / 2 ^ (r + 1) % 2 = L / 2 ^ (3 * w + r + 1) % 2 := by
          rw [pathK, bit_window _ _ _ _ (by have := hnext (by omega); omega)]
          ring_nf
        simpa [hz1, e2] using h
    · simp [Cmd.Sat, Tm.eval, cT, hsp w hw]

end
end LeanVM.Guest.B1.Sig
