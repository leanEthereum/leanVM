/-
  LeanVM.Guest.B1.Sig.SphPath

  What a path of `verify_sig_lean_sphincs`'s reference function checks (`sp_path`), for any path's
  data (`PathD`): its windows' arms, and the root its nodes reach.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SpWotsSem
public import LeanVM.Guest.B1.Sig.SphincsSig

/-!
# A path, on the names

A node is an 18-byte value held as the window at byte `2` (a left child) or `4` (a right child)
of its two cells, the window its parent's hash reads it at. The parent of `A` and `B` hashes
`PK.seed`'s first cell, the address cells `c1`, `c2` and the index cell `ix`, `A` from byte `2`
and `B` from byte `20` of the payload: `nodeHV`.

* `sat_spNode`: a level: from the node in the window of its side `b`, the cells it writes hold the
  window of its parent;
* `sat_spWindow`: a window's dispatch takes the arm its word is `g` to, whose levels hold and whose
  word is the one the digest spells;
* `sph_path`: a path of height `8` or `10` whose windows spell the leaf index `L`: each window's word
  is `g` to `L`'s bits there (`pathK`), and the root's cells hold the window of `spPathV`, the
  leaf's value folded up with the siblings the arms hold.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-- **A node's hash**: the truncated hash of the 86 bytes of `PK.seed`'s first cell, the address
cells, the index cell, then `A` at byte `2` and `B` at byte `20` of the payload. -/
def nodeHV (s0 c1 c2 ix : E) (A B : ℕ) : ℕ :=
  hashV [s0, c1, c2, ix + wcell 1 A 0, wcell 1 A 1 + wcell 2 B 0, wcell 2 B 1] 86

/-- The names level `z` writes: the next node, or the root at the top. -/
def spOut (P : PathD) (z j : ℕ) : SphName :=
  if z + 1 = P.height then P.rootN j else P.nodeN (z + 1) j

/-- The sibling at height `z` hinted in arm `k`, as a number. -/
def sibV (ρ : SphName → E) (P : PathD) (z k : ℕ) : ℕ :=
  (valueOf (ρ (P.sib z k 0)) (ρ (P.sib z k 1))).toNat

/-- The arm window `w` of a path of height `h` takes for the leaf index `L`: its bits there. -/
def pathK (h L w : ℕ) : ℕ := L / 2 ^ (3 * w) % 2 ^ winBits h w

/-- The parent's hash at height `z + 1` of a path, on the names. -/
def pathH (ρ : SphName → E) (P : PathD) (z A B : ℕ) : ℕ :=
  nodeHV (ρ .seedLo) (P.c1.eval ρ) ((P.c2 (z + 1)).eval ρ) ((P.idx (z + 1)).eval ρ) A B

/-- **The nodes up a path**: from the leaf's value `V0`, the node at height `z + 1` the hash `H z`
of the node at `z` and its sibling `S z`, in the order bit `z` of `L` gives. -/
def spPathV (H : ℕ → ℕ → ℕ → ℕ) (L : ℕ) (S : ℕ → ℕ) (V0 : ℕ) : ℕ → ℕ
  | 0 => V0
  | z + 1 => if L / 2 ^ z % 2 = 0 then H z (spPathV H L S V0 z) (S z)
    else H z (S z) (spPathV H L S V0 z)

variable {rd : Reader} {ρ : SphName → E}

theorem lit_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : lit a = lit b) : a = b := by
  simp only [lit, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
    Nat.zero_mod, word_eq_eOfNat'] at h
  exact eOfNat_inj ha hb h

/-- **A `keccak_place`** writes the window of the value its two cells hold. -/
theorem sat_placeS_iff {a b : Tm SphName} {o0 o1 : Tm SphName} {w : ℕ} :
    Cmd.Sat rd ρ (.keccakM (placeInsS a b) [o0, o1] (.place (spWin w))) ↔
    [o0.eval ρ, o1.eval ρ] = [wcell (w % 8) (valueOf (a.eval ρ) (b.eval ρ)).toNat 0,
      wcell (w % 8) (valueOf (a.eval ρ) (b.eval ρ)).toNat 1] := by
  rw [Cmd.Sat, keccakWordsM_place (by simp [placeInsS])]
  simp [placeInsS, cells13, spWin]

theorem spPathV_lt {H : ℕ → ℕ → ℕ → ℕ} (hH : ∀ z A B, H z A B < 2 ^ 144) {L : ℕ} {S : ℕ → ℕ}
    {V0 : ℕ} (hV0 : V0 < 2 ^ 144) : ∀ z, spPathV H L S V0 z < 2 ^ 144
  | 0 => hV0
  | z + 1 => by unfold spPathV; split <;> exact hH _ _ _

/-- The node hash's `KECCAK`: `A` and `B` in their windows, the padding, the capacity. -/
theorem sat_nodeK {c1 c2 ix a0 a1 b0 b1 : Tm SphName} {o : List (Tm SphName)} {s A B : ℕ}
    (hB : B < 2 ^ 144) (ha0 : a0.eval ρ = wcell 1 A 0) (ha1 : a1.eval ρ = wcell 1 A 1)
    (hb0 : b0.eval ρ = wcell 2 B 0) (hb1 : b1.eval ρ = wcell 2 B 1) :
    Cmd.Sat rd ρ (.keccakM ([vT .seedLo, c1, c2, .add ix a0, .add a1 b0, .add b1 (cT (2 ^ 48)),
        .const 0, .const 0] ++ capT) o (.window false (spWin s))) ↔
      o.map (Tm.eval ρ) = [wcell (s % 8) (nodeHV (ρ .seedLo) (c1.eval ρ) (c2.eval ρ) (ix.eval ρ) A B) 0,
        wcell (s % 8) (nodeHV (ρ .seedLo) (c1.eval ρ) (c2.eval ρ) (ix.eval ρ) A B) 1] := by
  have e : ([vT .seedLo, c1, c2, .add ix a0, .add a1 b0, .add b1 (cT (2 ^ 48)), .const 0, .const 0] ++
      capT).map (Tm.eval ρ) =
      [ρ .seedLo, c1.eval ρ, c2.eval ρ, ix.eval ρ + wcell 1 A 0, wcell 1 A 1 + wcell 2 B 0] ++
        [wcell 2 B 1 + byteCell (16 * 5 + 6) 1] ++ List.replicate (7 - 5) 0 ++
        [byteCell 135 0x80, 0, 0, 0, 0] := by
    have hb1' : byteCell (16 * 5 + 6) 1 = lit (2 ^ 48) := by simp [byteCell, lit]
    have hb2 : byteCell 135 0x80 = lit (2 ^ 63) := by simp [byteCell, lit]
    rw [hb1', hb2]
    simp [capT, Tm.eval, vT, cT, ha0, ha1, hb0, hb1]
  have hl : [ρ .seedLo, c1.eval ρ, c2.eval ρ, ix.eval ρ + wcell 1 A 0, wcell 1 A 1 + wcell 2 B 0].length = 5 :=
    rfl
  rw [Cmd.Sat, e, ← hl, keccakWordsM_short _ _ 6 _ (by simp) (by norm_num)
    (lt_of_lt_of_le (wcell_lt hB (by norm_num)) (by norm_num)), hl]
  simp [nodeHV, spWin]

/-- **A level**: from the node at height `z` in the window `1 + b` holding `V`, the names it writes
hold the window `s` of its parent, the hash of `V` and the sibling in arm `k` in the order `b`
gives. -/
theorem sat_spNode (P : PathD) {z k b s V : ℕ} (hb : b < 2) (hV : V < 2 ^ 144)
    (h0 : (P.node z 0).eval ρ = wcell (1 + b) V 0) (h1 : (P.node z 1).eval ρ = wcell (1 + b) V 1)
    (h : Cmd.SatList rd ρ (spNode P z k b s)) :
    ρ (spOut P z 0) = wcell (s % 8) (if b = 0 then pathH ρ P z V (sibV ρ P z k)
        else pathH ρ P z (sibV ρ P z k) V) 0 ∧
      ρ (spOut P z 1) = wcell (s % 8) (if b = 0 then pathH ρ P z V (sibV ρ P z k)
        else pathH ρ P z (sibV ρ P z k) V) 1 := by
  have hS : sibV ρ P z k < 2 ^ 144 := BitVec.isLt _
  have hout : ∀ (o : List (Tm SphName)), o = (if z + 1 = P.height then [vT (P.rootN 0), vT (P.rootN 1)]
      else [vT (P.nodeN (z + 1) 0), vT (P.nodeN (z + 1) 1)]) → ∀ X : ℕ,
      o.map (Tm.eval ρ) = [wcell (s % 8) X 0, wcell (s % 8) X 1] →
      ρ (spOut P z 0) = wcell (s % 8) X 0 ∧ ρ (spOut P z 1) = wcell (s % 8) X 1 := by
    intro o ho X hX
    unfold spOut
    split_ifs at ho ⊢ <;> subst ho <;> simpa [Tm.eval, vT] using hX
  unfold spNode at h
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [ite_true, Cmd.satList_cons, Cmd.satList_nil, and_true] at h
    obtain ⟨hp, hk⟩ := h
    have hp' := sat_placeS_iff.mp hp
    simp only [List.cons.injEq, and_true, vT, Tm.eval] at hp'
    refine hout _ rfl _ ((sat_nodeK (A := V) (B := sibV ρ P z k) hS
      (by simpa using h0) (by simpa using h1) ?_ ?_).mp hk)
    · simpa [Tm.eval, vT, sibV] using hp'.1
    · simpa [Tm.eval, vT, sibV] using hp'.2
  · simp only [show (1 : ℕ) ≠ 0 from by decide, ite_false, Cmd.satList_cons, Cmd.satList_nil,
      and_true] at h
    obtain ⟨hp, hk⟩ := h
    have hp' := sat_placeS_iff.mp hp
    simp only [List.cons.injEq, and_true, vT, Tm.eval] at hp'
    refine hout _ rfl _ ((sat_nodeK (A := sibV ρ P z k) (B := V) hV
      ?_ ?_ (by simpa using h0) (by simpa using h1)).mp hk)
    · simpa [Tm.eval, vT, sibV] using hp'.1
    · simpa [Tm.eval, vT, sibV] using hp'.2

/-- **A window**: its dispatch takes an arm `k`, the word `g^k`; the arm's lead and levels hold, and
the word the digest spells is `k`. -/
theorem sat_spWindow {P : PathD} {win : SphName} {rc : ℕ → SphName} {spelled : T}
    {lead : ℕ → List (Cmd SphName)} {w : ℕ} (h : Cmd.SatList rd ρ (spWindow P win rc spelled lead w)) :
    ∃ k < 2 ^ winBits P.height w, ρ win = ofK (addressOfIndex k) ∧ Cmd.SatList rd ρ (lead k) ∧
      (∀ r < winN P.height w, Cmd.SatList rd ρ (spNode P (3 * w + r) k (k / 2 ^ r % 2)
        (if 3 * w + r + 1 = P.height then P.rootW else 1 + k / 2 ^ (r + 1) % 2))) ∧
      spelled.eval ρ = lit k := by
  unfold spWindow at h
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at h
  obtain ⟨-, hm⟩ := h
  rw [Cmd.Sat, Cmd.satArms_iff] at hm
  obtain ⟨i, hi, hw, ha⟩ := hm
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, appR_eq, Cmd.satList_append, spLevels,
    Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true] at ha
  obtain ⟨⟨hl, hlev⟩, heq⟩ := ha
  refine ⟨i, hi, by simpa [vT, Tm.eval] using hw, hl, fun r hr => hlev r (Nat.zero_le _) hr, ?_⟩
  simpa [Cmd.Sat, Tm.eval, cT] using heq

/-- Bit `r` of a window of `L`'s bits from bit `a` is `L`'s bit `a + r`. -/
theorem bit_window (L a b r : ℕ) (hr : r < b) : L / 2 ^ a % 2 ^ b / 2 ^ r % 2 = L / 2 ^ (a + r) % 2 := by
  rw [show 2 ^ b = 2 ^ r * 2 ^ (b - r) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)),
    Nat.div_div_eq_div_mul, ← pow_add]

/-- The windows of a path of height `8` or `10`: level `z` is level `z - 3 w` of window
`w = pathWin z`, within its levels and its bits, the next level's bit within its bits too. -/
theorem pathWin_facts {h z : ℕ} (hh : h = 8 ∨ h = 10) (hz : z < h) :
    pathWin z < 3 ∧ 3 * pathWin z ≤ z ∧ z - 3 * pathWin z < winN h (pathWin z) ∧
      z - 3 * pathWin z < winBits h (pathWin z) ∧
      (z + 1 < h → z - 3 * pathWin z + 1 < winBits h (pathWin z)) := by
  rcases hh with rfl | rfl <;> interval_cases z <;> decide

theorem winBits_le {h w : ℕ} (hh : h = 8 ∨ h = 10) (hw : w < 3) : winBits h w ≤ 4 := by
  rcases hh with rfl | rfl <;> interval_cases w <;> decide

/-- **A path**: of height `8` or `10`, its windows spelling the leaf index `L` and its leaf's value
`V0` in the window of `L`'s low bit, each window's word is `g` to `L`'s bits there, and the root's
cells hold the window `rootW` of the leaf's value folded up (`spPathV`) with the siblings the arms
taken hold. -/
theorem sph_path (P : PathD) (hh : P.height = 8 ∨ P.height = 10) {L V0 : ℕ} (hV0 : V0 < 2 ^ 144)
    (hrw : P.rootW < 8) {win : ℕ → SphName} {rc : ℕ → ℕ → SphName} {spelled : ℕ → T}
    {lead : ℕ → ℕ → List (Cmd SphName)}
    (hwin : ∀ w < 3, Cmd.SatList rd ρ (spWindow P (win w) (rc w) (spelled w) (lead w) w))
    (hsp : ∀ w < 3, (spelled w).eval ρ = lit (pathK P.height L w))
    (hlead : Cmd.SatList rd ρ (lead 0 (pathK P.height L 0)) →
      (P.node 0 0).eval ρ = wcell (1 + L % 2) V0 0 ∧ (P.node 0 1).eval ρ = wcell (1 + L % 2) V0 1)
    (hnode : ∀ z j, 1 ≤ z → P.node z j = vT (P.nodeN z j)) :
    (∀ w < 3, ρ (win w) = ofK (addressOfIndex (pathK P.height L w))) ∧
      ρ (P.rootN 0) = wcell P.rootW (spPathV (pathH ρ P) L
        (fun z => sibV ρ P z (pathK P.height L (pathWin z))) V0 P.height) 0 ∧
      ρ (P.rootN 1) = wcell P.rootW (spPathV (pathH ρ P) L
        (fun z => sibV ρ P z (pathK P.height L (pathWin z))) V0 P.height) 1 := by
  -- each window's arm is the one the leaf index spells
  have harm : ∀ w < 3, ρ (win w) = ofK (addressOfIndex (pathK P.height L w)) ∧
      Cmd.SatList rd ρ (lead w (pathK P.height L w)) ∧
      ∀ r < winN P.height w, Cmd.SatList rd ρ (spNode P (3 * w + r) (pathK P.height L w)
        (pathK P.height L w / 2 ^ r % 2) (if 3 * w + r + 1 = P.height then P.rootW
          else 1 + pathK P.height L w / 2 ^ (r + 1) % 2)) := by
    intro w hw
    obtain ⟨k, hk, hwk, hl, hlev, hs⟩ := sat_spWindow (hwin w hw)
    have hb := winBits_le hh hw
    have hk16 : k < 2 ^ 64 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hK : pathK P.height L w < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have e : k = pathK P.height L w := lit_inj hk16 hK (by rw [← hs, hsp w hw])
    subst e
    exact ⟨hwk, hl, hlev⟩
  -- each level holds, at the leaf index's bits
  have hlev : ∀ z < P.height, Cmd.SatList rd ρ (spNode P z (pathK P.height L (pathWin z))
      (L / 2 ^ z % 2) (if z + 1 = P.height then P.rootW else 1 + L / 2 ^ (z + 1) % 2)) := by
    intro z hz
    obtain ⟨hw3, hle, hn, hbits, hnext⟩ := pathWin_facts hh hz
    have h := (harm _ hw3).2.2 (z - 3 * pathWin z) hn
    rw [show 3 * pathWin z + (z - 3 * pathWin z) = z by omega] at h
    have hb0 : pathK P.height L (pathWin z) / 2 ^ (z - 3 * pathWin z) % 2 = L / 2 ^ z % 2 := by
      rw [pathK, bit_window _ _ _ _ hbits, show 3 * pathWin z + (z - 3 * pathWin z) = z by omega]
    rw [hb0] at h
    by_cases hz1 : z + 1 = P.height
    · simpa [hz1] using h
    · have hb1 : pathK P.height L (pathWin z) / 2 ^ (z - 3 * pathWin z + 1) % 2 = L / 2 ^ (z + 1) % 2 := by
        rw [pathK, bit_window _ _ _ _ (hnext (by omega)),
          show 3 * pathWin z + (z - 3 * pathWin z + 1) = z + 1 by omega]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hz1), hb1] at h
      simpa [hz1] using h
  -- the nodes, up from the leaf
  set S := fun z => sibV ρ P z (pathK P.height L (pathWin z))
  have hH : ∀ z A B, pathH ρ P z A B < 2 ^ 144 := fun _ _ _ => hashV_lt _ _
  have hnodes : ∀ z < P.height, (P.node z 0).eval ρ =
      wcell (1 + L / 2 ^ z % 2) (spPathV (pathH ρ P) L S V0 z) 0 ∧
      (P.node z 1).eval ρ = wcell (1 + L / 2 ^ z % 2) (spPathV (pathH ρ P) L S V0 z) 1 := by
    intro z
    induction z with
    | zero =>
      intro _
      simpa [spPathV] using hlead (harm 0 (by norm_num)).2.1
    | succ z ih =>
      intro hz
      obtain ⟨g0, g1⟩ := ih (by omega)
      have hb : L / 2 ^ z % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have := sat_spNode P hb (spPathV_lt hH hV0 z) g0 g1 (hlev z (by omega))
      have hz1 : ¬ z + 1 = P.height := by omega
      have hs : (1 + L / 2 ^ (z + 1) % 2) % 8 = 1 + L / 2 ^ (z + 1) % 2 := by
        have := Nat.mod_lt (L / 2 ^ (z + 1)) (show 2 > 0 by norm_num); omega
      simp only [hz1, ite_false, hs, spOut] at this
      rw [hnode _ 0 (by omega), hnode _ 1 (by omega)]
      simpa [spPathV, Tm.eval, vT, S] using this
  refine ⟨fun w hw => (harm w hw).1, ?_⟩
  have hp : 0 < P.height := by rcases hh with h | h <;> omega
  obtain ⟨g0, g1⟩ := hnodes (P.height - 1) (by omega)
  have hb : L / 2 ^ (P.height - 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have := sat_spNode P hb (spPathV_lt hH hV0 _) g0 g1 (hlev (P.height - 1) (by omega))
  have hz1 : P.height - 1 + 1 = P.height := by omega
  simp only [hz1, ite_true, spOut, Nat.mod_eq_of_lt hrw] at this
  have e : spPathV (pathH ρ P) L S V0 P.height = spPathV (pathH ρ P) L S V0 (P.height - 1 + 1) := by
    rw [hz1]
  rw [e]
  simpa [spPathV, S] using this

/-! ## The statement's fold -/

/-- A number as a digest, its low 144 bits. -/
def dgN (v : ℕ) : Sphincs.Digest := BitVec.ofNat Sphincs.digestBits v

theorem toNat_dgN {v : ℕ} (h : v < 2 ^ 144) : (dgN v).toNat = v := by
  show v % 2 ^ 144 = v
  exact Nat.mod_eq_of_lt h

theorem dgN_toNat (x : Sphincs.Digest) : dgN x.toNat = x :=
  BitVec.eq_of_toNat_eq (by
    show x.toNat % 2 ^ 144 = x.toNat
    exact Nat.mod_eq_of_lt x.isLt)

theorem dgN_valueOf (a b : E) : dgN (valueOf a b).toNat = valueOf a b :=
  BitVec.eq_of_toNat_eq (by
    show (valueOf a b).toNat % 2 ^ 144 = (valueOf a b).toNat
    exact Nat.mod_eq_of_lt (valueOf a b).isLt)

theorem bytesLE_dgN {v : ℕ} (hv : v < 2 ^ 144) : HashSig.littleEndianBytes 18 (dgN v) = leBytes v 18 :=
  (bytesLE_eq 18 (dgN v)).trans (congrArg (fun x => leBytes x 18) (toNat_dgN hv))

theorem foldPath_succ {node : ℕ → ℕ → HashSig.HashInput → Id Sphincs.Digest} {L : ℕ}
    {sib : ℕ → Sphincs.Digest} (n : ℕ) (v : Sphincs.Digest) :
    Sphincs.foldPath (m := Id) node L sib (n + 1) v =
      node n (L / 2 ^ (n + 1)) (if L.testBit n then Sphincs.nodePayload (sib n)
          (Sphincs.foldPath (m := Id) node L sib n v)
        else Sphincs.nodePayload (Sphincs.foldPath (m := Id) node L sib n v) (sib n)) := rfl

/-- **The statement's fold of a path is `spPathV`**, its node hashes and siblings as numbers. -/
theorem foldPath_spPathV {node : ℕ → ℕ → HashSig.HashInput → Id Sphincs.Digest}
    {H : ℕ → ℕ → ℕ → ℕ} {L : ℕ} {sib : ℕ → Sphincs.Digest} {S : ℕ → ℕ} {V0 n0 : ℕ}
    (hS : ∀ z < n0, sib z = dgN (S z)) (hSl : ∀ z, S z < 2 ^ 144)
    (hH : ∀ z < n0, ∀ A B, A < 2 ^ 144 → B < 2 ^ 144 →
      H z A B = (node z (L / 2 ^ (z + 1)) (Sphincs.nodePayload (dgN A) (dgN B))).toNat)
    (hH' : ∀ z A B, H z A B < 2 ^ 144) (hV0 : V0 < 2 ^ 144) :
    ∀ n ≤ n0, (Sphincs.foldPath (m := Id) node L sib n (dgN V0)).toNat = spPathV H L S V0 n
  | 0, _ => toNat_dgN hV0
  | n + 1, hn => by
    have ih := foldPath_spPathV hS hSl hH hH' hV0 n (by omega)
    have hc : Sphincs.foldPath (m := Id) node L sib n (dgN V0) = dgN (spPathV H L S V0 n) := by
      rw [← ih, dgN_toNat]
    rw [foldPath_succ, hc, hS n (by omega), spPathV, Nat.testBit_eq_decide_div_mod_eq]
    have hb := Nat.mod_lt (L / 2 ^ n) (show 2 > 0 by norm_num)
    split_ifs with h1 h2
    · simp at h1; omega
    · rw [hH n (by omega) _ _ (hSl n) (spPathV_lt hH' hV0 n)]
    · rw [hH n (by omega) _ _ (spPathV_lt hH' hV0 n) (hSl n)]
    · simp at h1; omega

end
end LeanVM.Guest.B1.Sig
