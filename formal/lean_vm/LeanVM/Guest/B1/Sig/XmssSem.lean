/-
  LeanVM.Guest.B1.Sig.XmssSem

  What `verify_lean_xmss`'s reference function checks of its one-time signature, on its names: the
  digit words its `match`es take, their digit sum and the digest's digits, the chains from the
  hinted starts and the leaf of their tips.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.SpShared
public import LeanVM.Guest.B1.Sig.Codeword
public import LeanVM.Guest.B1.Sig.SpWotsSem
import LeanVM.Guest.Value.Bits

/-!
# `verify_lean_xmss`'s one-time signature, on the names

A chain's 18-byte values are numbers below `2^144`, held as windows (`wcell`). The step of chain
`i` leaving position `s` hashes `P`'s first cell, its address cell `lxStepAt` and the value at
byte `2` of the next two cells: the truncated Keccak-256 of those 52 bytes (`lxStep`); `lxChainN`
walks `n` steps. The leaf is the truncated hash of `P`'s first cell, its address cell and the tips'
windows end to end (`lxLeafCells`, `lxLeafV`).

* `lxArmOf ρ p`: the arm group `p`'s `match` takes; `lxDig ρ i`: chain `i`'s digit there;
  `lxStartV ρ i`: chain `i`'s hinted start in that arm; `lxTipV ρ i`: its tip;
* `sat_lxWalk`, `satList_lxGroup_iff`, `satList_lxLeaf_iff`: a walk, a group's arm, the leaf;
* `lxCodeword_sat`: what the prologue's range checks and the codeword give: each group's arm, the
  digits' sum `147`, the digest's two cells the digits' literals, the tips.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The values -/

/-- Chain `i`'s address cell for the step leaving position `s`, from the step cells `st`. -/
def lxStepAt (st : ℕ → E) (i s : ℕ) : E := if i = 0 then st s else st s + lit (i * lxHiMul)

/-- The input cells of a step from the value `v` with the address cell `at_`, but the last: `P`'s
first cell, the address cell, then `v`'s first 14 bytes. -/
def lxStepCells (plo at_ : E) (v : ℕ) : List E := [plo, at_, wcell 1 v 0]

/-- **A chain step**: the truncated hash of the 52 bytes of `lxStepCells` and `v`'s last four
bytes. -/
def lxStep (plo at_ : E) (v : ℕ) : ℕ := hashV (lxStepCells plo at_ v ++ [wcell 1 v 1]) 52

/-- `n` steps from position `d`, the step leaving `s` at the address cell `at_ s`. -/
def lxChainN (plo : E) (at_ : ℕ → E) : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | n + 1, d, v => lxChainN plo at_ n (d + 1) (lxStep plo (at_ d) v)

/-- The leaf's input cells for the tips `w`: `P`'s first cell, the leaf's address cell `at_`, then
the tips, tip `i` at byte `2 + 18 i` of the payload. -/
def lxLeafCells (plo at_ : E) (w : ℕ → ℕ) : List E :=
  plo :: at_ :: (List.range 82).map (valueCellE (fun i j => wcell ((1 + i) % 8) (w i) j) 72)

/-- **The one-time key's leaf** of the tips `w`: the truncated hash of `lxLeafCells`'s first 1330
bytes. -/
def lxLeafV (plo at_ : E) (w : ℕ → ℕ) : ℕ := hashV (lxLeafCells plo at_ w) lxLeafLen

/-! ## On the names -/

/-- The arm group `p`'s `match` takes. -/
noncomputable def lxArmOf (ρ : LxName → E) (p : ℕ) : ℕ := logG (ρ (.grp p)) 64

/-- Chain `i`'s digit, in the arm its group takes. -/
noncomputable def lxDig (ρ : LxName → E) (i : ℕ) : ℕ := lxArmOf ρ (i / 3) / 4 ^ (i % 3) % 4

/-- Chain `i`'s hinted start, in the arm its group takes, as a number. -/
noncomputable def lxStartV (ρ : LxName → E) (i : ℕ) : ℕ :=
  (valueOf (ρ (.start i (lxArmOf ρ (i / 3)) 0)) (ρ (.start i (lxArmOf ρ (i / 3)) 1))).toNat

/-- Chain `i`'s tip: its start walked from its digit to the end. -/
noncomputable def lxTipV (ρ : LxName → E) (i : ℕ) : ℕ :=
  lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (3 - lxDig ρ i) (lxDig ρ i) (lxStartV ρ i)

/-! ## Proofs -/

variable {rd : Reader} {ρ : LxName → E}

theorem lxChainN_succ (plo : E) (at_ : ℕ → E) :
    ∀ (n d v : ℕ), lxChainN plo at_ (n + 1) d v = lxStep plo (at_ (d + n)) (lxChainN plo at_ n d v)
  | 0, _, _ => by simp [lxChainN]
  | n + 1, d, v => by
    rw [lxChainN, lxChainN_succ plo at_ n (d + 1), lxChainN, show d + 1 + n = d + (n + 1) by omega]

theorem lxChainN_lt (plo : E) (at_ : ℕ → E) :
    ∀ (n d v : ℕ), v < 2 ^ 144 → lxChainN plo at_ n d v < 2 ^ 144
  | 0, _, _, h => h
  | n + 1, d, _, _ => lxChainN_lt plo at_ n (d + 1) _ (hashV_lt _ _)

private theorem byteCell_step : byteCell 52 1 = word (2 ^ 32) 0 := by simp [byteCell]

private theorem byteCell_last : byteCell 135 0x80 = lit lxPadLast := by
  simp [byteCell, lit, lxPadLast]

private theorem eval_tz : tz.eval ρ = 0 := by simp [tz, Tm.eval, word_zero]

/-- **A step's `KECCAK`**: from position `s`'s window holding `v`, it writes the window of
`lxStep` of `v` at the step's address cell. -/
theorem sat_lxStep_iff {i k s : ℕ} {kw : Fin 8} {o0 o1 : Tm LxName} {v : ℕ} (hv : v < 2 ^ 144)
    (h0 : ρ (lxRunAt i k s 0) = wcell 1 v 0) (h1 : ρ (lxRunAt i k s 1) = wcell 1 v 1) :
    Cmd.Sat rd ρ (.keccakM ([.v .plo, if i = 0 then .v (.step s) else .add (.v (.step s)) (tl (i * lxHiMul)),
        .v (lxRunAt i k s 0), .add (.v (lxRunAt i k s 1)) (.const (word (2 ^ 32) 0)), tz, tz, tz, tz] ++
        lxCap) [o0, o1] (.window false kw)) ↔
    [o0.eval ρ, o1.eval ρ] =
      [wcell kw.val (lxStep (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i s) v) 0,
        wcell kw.val (lxStep (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i s) v) 1] := by
  have e : ([.v .plo, if i = 0 then .v (.step s) else .add (.v (.step s)) (tl (i * lxHiMul)),
        .v (lxRunAt i k s 0), .add (.v (lxRunAt i k s 1)) (.const (word (2 ^ 32) 0)), tz, tz, tz, tz] ++
        lxCap).map (Tm.eval ρ) =
      lxStepCells (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i s) v ++
        [wcell 1 v 1 + byteCell (16 * (lxStepCells (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i s) v).length + 4) 1] ++
        List.replicate (7 - (lxStepCells (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i s) v).length) 0 ++
        [byteCell 135 0x80, 0, 0, 0, 0] := by
    rw [byteCell_last]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [lxStepCells, lxStepAt, lxCap, Tm.eval, tl, h0, h1, byteCell_step, eval_tz]
    · simp [lxStepCells, lxStepAt, lxCap, Nat.pos_iff_ne_zero.mp hi, Tm.eval, tl, h0, h1, byteCell_step,
        eval_tz]
  have hl : (lxStepCells (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i s) v).length = 3 := rfl
  rw [Cmd.Sat, e, keccakWordsM_short _ _ 4 _ (by simp [lxStepCells]) (by norm_num)
    (lt_of_lt_of_le (wcell_lt hv (by norm_num)) (by norm_num)), hl]
  simp only [lxStep, List.map_cons, List.map_nil]

/-- **A `keccak_place`** of two cells writes the window of the value they hold. -/
theorem sat_lxPlace_iff {a b : Tm LxName} {o : ℕ → LxName} {kw : Fin 8} :
    Cmd.Sat rd ρ (lxPlace [a, b] o kw) ↔
    [ρ (o 0), ρ (o 1)] = [wcell kw.val (valueOf (a.eval ρ) (b.eval ρ)).toNat 0,
      wcell kw.val (valueOf (a.eval ρ) (b.eval ρ)).toNat 1] := by
  rw [lxPlace, Cmd.Sat, keccakWordsM_place (by simp [lxPlaceIn])]
  simp [lxPlaceIn, cells13, Tm.eval, tz, word_zero]

/-- **A walk reaches its tip**: chain `i` in arm `k` from digit `d`, its start walked `3 - d`
steps. -/
theorem sat_lxWalk {i k d : ℕ} (hd : d ≤ 3) (h : Cmd.SatList rd ρ (lxWalk i d k)) :
    ρ (.tip i 0) = wcell ((1 + i) % 8) (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (3 - d) d
        (valueOf (ρ (.start i k 0)) (ρ (.start i k 1))).toNat) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (3 - d) d
        (valueOf (ρ (.start i k 0)) (ρ (.start i k 1))).toNat) 1 := by
  set v := (valueOf (ρ (.start i k 0)) (ρ (.start i k 1))).toNat
  have hv : v < 2 ^ 144 := BitVec.isLt _
  unfold lxWalk at h
  obtain ⟨hp, hu⟩ := Cmd.satList_cons.mp h
  have hp' := sat_lxPlace_iff.mp hp
  simp only [Tm.eval, List.cons.injEq, and_true] at hp'
  by_cases h3 : d = 3
  · subst h3
    simp only [lxRunAt, ite_true, lxTipWin] at hp'
    simpa [lxChainN] using hp'
  · rw [Cmd.satList_unroll] at hu
    simp only [h3, ite_false, Fin.val_one] at hp'
    have run : ∀ n, d + n < 3 → ρ (.run i k (d + n) 0) =
        wcell 1 (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) n d v) 0 ∧
        ρ (.run i k (d + n) 1) = wcell 1 (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) n d v) 1 := by
      intro n
      induction n with
      | zero => intro _; simpa [lxChainN, lxRunAt, h3] using hp'
      | succ n ih =>
        intro hn
        obtain ⟨h0, h1⟩ := ih (by omega)
        have hs := Cmd.satList_cons.mp (hu (d + n) (by omega) (by omega))
        have h0' : ρ (lxRunAt i k (d + n) 0) =
            wcell 1 (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) n d v) 0 := by
          rw [lxRunAt, ite_eq_right (by omega)]; exact h0
        have h1' : ρ (lxRunAt i k (d + n) 1) =
            wcell 1 (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) n d v) 1 := by
          rw [lxRunAt, ite_eq_right (by omega)]; exact h1
        rw [ite_eq_right (show ¬ d + n = 2 by omega)] at hs
        have := (sat_lxStep_iff (lxChainN_lt _ _ _ _ _ hv) h0' h1').mp hs.1
        simp only [Tm.eval, List.cons.injEq, and_true, lxRunAt, ite_eq_right (show ¬ d + n + 1 = 3 by omega),
          Fin.val_one] at this
        rw [show d + (n + 1) = d + n + 1 by omega, lxChainN_succ]
        exact this
    obtain ⟨h0, h1⟩ := run (2 - d) (by omega)
    rw [show d + (2 - d) = 2 by omega] at h0 h1
    have hs := Cmd.satList_cons.mp (hu 2 (by omega) (by omega))
    simp only [↓reduceIte] at hs
    have h0' : ρ (lxRunAt i k 2 0) =
        wcell 1 (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (2 - d) d v) 0 := by
      rw [lxRunAt, ite_eq_right (by omega)]; exact h0
    have h1' : ρ (lxRunAt i k 2 1) =
        wcell 1 (lxChainN (ρ .plo) (lxStepAt (fun s => ρ (.step s)) i) (2 - d) d v) 1 := by
      rw [lxRunAt, ite_eq_right (by omega)]; exact h1
    have := (sat_lxStep_iff (lxChainN_lt _ _ _ _ _ hv) h0' h1').mp hs.1
    simp only [Tm.eval, List.cons.injEq, and_true, lxRunAt, show (2 + 1 = 3) from rfl, ite_true,
      lxTipWin] at this
    rw [show 3 - d = 2 - d + 1 by omega, lxChainN_succ, show d + (2 - d) = 2 by omega]
    exact this

/-- **Arm `k` of group `p`**: its three walks, the next product and encoding. -/
theorem satList_lxGroup_iff {p k : ℕ} : Cmd.SatList rd ρ (lxGroup p k) ↔
    (∀ r < 3, Cmd.SatList rd ρ (lxWalk (3 * p + r) (k / 4 ^ r % 4) k)) ∧
      ρ (.prod (p + 1)) = (if p = 0 then 1 else ρ (.prod p)) * word (2 ^ digitSum k 3) 0 ∧
      ρ (.enc (p + 1)) = (if p = 0 ∨ p = 16 then 0 else ρ (.enc p)) + lit (lxDigitsC p k) := by
  simp only [lxGroup, ref_norm, and_true, zero_le, true_implies]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · split_ifs <;> simp [Tm.eval, tpow]
  · split_ifs <;> simp [Tm.eval, tl]

/-- A payload cell's term, evaluated. -/
theorem eval_lxValueCellT (val : ℕ → ℕ → Tm LxName) (n r : ℕ) :
    (lxValueCellT val n r).eval ρ = valueCellE (fun i j => (val i j).eval ρ) n r := by
  unfold lxValueCellT valueCellE
  split_ifs <;> rfl

/-- The tips' payload cells, on the names. -/
theorem eval_lxValueCell {w : ℕ → ℕ}
    (ht : ∀ i < 72, ρ (.tip i 0) = wcell ((1 + i) % 8) (w i) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (w i) 1) {r : ℕ} (hr : r < 82) :
    (lxValueCell r).eval ρ = valueCellE (fun i j => wcell ((1 + i) % 8) (w i) j) 72 r := by
  have ha : (16 * r + 15) / 18 ≤ 72 := by omega
  rw [lxValueCell, eval_lxValueCellT]
  unfold valueCellE
  split_ifs with h0 h1 h2 h3
  · simp only [Tm.eval, (ht 0 (by norm_num)).1]
  · simp only [Tm.eval, (ht ((16 * r + 15) / 18 - 1) (by omega)).2]
  · simp only [Tm.eval, (ht ((16 * r + 15) / 18 - 1) (by omega)).2]
  · simp only [Tm.eval, (ht ((16 * r + 15) / 18) (by omega)).1]
  · simp only [Tm.eval, (ht ((16 * r + 15) / 18) (by omega)).1,
      (ht ((16 * r + 15) / 18 - 1) (by omega)).2]

/-- `g^147`. -/
theorem lxTarget_eq : lxTarget = gen ^ 147 := by
  rw [gen_pow_eq_ofK, lxTarget, word, K.ofBits_zero, ← ofK_eq_ofLimbs]
  exact congrArg ofK (by decide +kernel)

/-- **What the digit words' range checks and the codeword give**, on the names: each group's word,
an arm below `64`, and its range check; the digits' sum `147`; the digest's two cells the groups'
digit literals, from byte `ENC_AT` of the first and byte `0` of the second; the tips the chains
from their starts. -/
theorem lxCodeword_sat
    (hr : ∀ p < 24, Cmd.Sat rd ρ (.range (.v (.grp p)) (.v (.grc p 0)) (.v (.grc p 1)) (.v (.grc p 2))
      (tpow 63)))
    (h : Cmd.SatList rd ρ lxCodeword) :
    (∀ p < 24, lxArmOf ρ p < 64 ∧ ρ (.grp p) = ofK (addressOfIndex (lxArmOf ρ p)) ∧
      LoadHolds rd (ρ (.grp p)) 0 (ρ (.grc p 1)) ∧ word (2 ^ 63) 0 = ρ (.grp p) * ρ (.grc p 0) ∧
      LoadHolds rd (ρ (.grc p 0)) 0 (ρ (.grc p 2))) ∧
    ∑ i ∈ Finset.range 72, lxDig ρ i = 147 ∧
    ρ (.dig 0) = ∑ p ∈ Finset.range 16, lit (lxDigitsC p (lxArmOf ρ p)) ∧
    ρ (.dig 1) = ∑ q ∈ Finset.range 8, lit (lxDigitsC (16 + q) (lxArmOf ρ (16 + q))) ∧
    ∀ i < 72, ρ (.tip i 0) = wcell ((1 + i) % 8) (lxTipV ρ i) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (lxTipV ρ i) 1 := by
  simp only [lxCodeword, Cmd.satList_append, Cmd.satList_unroll, zero_le, true_implies] at h
  obtain ⟨hgrp, htail⟩ := h
  simp only [ref_norm, and_true] at hgrp htail
  -- each group's arm
  have harm : ∀ p < 24, lxArmOf ρ p < 64 ∧ ρ (.grp p) = ofK (addressOfIndex (lxArmOf ρ p)) ∧
      Cmd.SatList rd ρ (lxGroup p (lxArmOf ρ p)) := by
    intro p hp
    obtain ⟨i, hi, hx, ha⟩ := (Cmd.satArms_iff 0 _).mp (hgrp p hp)
    simp only [List.length_map, List.length_range, Nat.zero_add, List.getElem_map,
      List.getElem_range] at hi hx ha
    obtain rfl : lxArmOf ρ p = i := logG_eq hi (by norm_num) hx
    exact ⟨hi, hx, ha⟩
  have hg := fun p (hp : p < 24) => satList_lxGroup_iff.mp (harm p hp).2.2
  -- the tips
  have htip : ∀ i < 72, ρ (.tip i 0) = wcell ((1 + i) % 8) (lxTipV ρ i) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (lxTipV ρ i) 1 := by
    intro i hi
    have e : 3 * (i / 3) + i % 3 = i := by omega
    have hw := (hg (i / 3) (by omega)).1 (i % 3) (Nat.mod_lt _ (by norm_num))
    rw [e] at hw
    exact sat_lxWalk (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))) hw
  -- the product
  have hprod : ∀ n < 24, ρ (.prod (n + 1)) =
      gen ^ ∑ p ∈ Finset.range (n + 1), digitSum (lxArmOf ρ p) 3 := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [(hg 0 (by norm_num)).2.1, ite_eq_left rfl, one_mul, Finset.sum_range_one,
        word_two_pow (by have := digitSum_le (lxArmOf ρ 0); omega)]
    | succ n ih =>
      intro hn
      rw [(hg (n + 1) hn).2.1, ite_eq_right (by omega), ih (by omega),
        Finset.sum_range_succ (n := n + 1),
        word_two_pow (by have := digitSum_le (lxArmOf ρ (n + 1)); omega), pow_add]
  have hsum : ∑ p ∈ Finset.range 24, digitSum (lxArmOf ρ p) 3 = 147 := by
    have e := (htail.2.2).symm.trans (hprod 23 (by norm_num)) |>.symm
    rw [lxTarget_eq] at e
    have hle : ∑ p ∈ Finset.range 24, digitSum (lxArmOf ρ p) 3 ≤ ∑ _p ∈ Finset.range 24, 9 :=
      Finset.sum_le_sum fun p _ => digitSum_le _
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact gen_pow_inj (by omega) (by norm_num) e
  -- the encoding
  have henc : ∀ n < 16, ρ (.enc (n + 1)) =
      ∑ p ∈ Finset.range (n + 1), lit (lxDigitsC p (lxArmOf ρ p)) := by
    intro n
    induction n with
    | zero =>
      intro _; rw [(hg 0 (by norm_num)).2.2, ite_eq_left (.inl rfl), zero_add, Finset.sum_range_one]
    | succ n ih =>
      intro hn
      rw [(hg (n + 1) (by omega)).2.2, ite_eq_right (by omega), ih (by omega),
        Finset.sum_range_succ (n := n + 1)]
  have henc' : ∀ n < 8, ρ (.enc (17 + n)) =
      ∑ q ∈ Finset.range (n + 1), lit (lxDigitsC (16 + q) (lxArmOf ρ (16 + q))) := by
    intro n
    induction n with
    | zero =>
      intro _; rw [(hg 16 (by norm_num)).2.2, ite_eq_left (.inr rfl), zero_add, Finset.sum_range_one]
    | succ n ih =>
      intro hn
      rw [show 17 + (n + 1) = 16 + (n + 1) + 1 by omega, (hg (16 + (n + 1)) (by omega)).2.2,
        ite_eq_right (by omega), show 16 + (n + 1) = 17 + n by omega, ih (by omega),
        Finset.sum_range_succ (n := n + 1), show 16 + (n + 1) = 17 + n by omega]
  refine ⟨fun p hp => ⟨(harm p hp).1, (harm p hp).2.1, by simpa [ref_norm, tpow] using hr p hp⟩,
    ?_, ?_, ?_, htip⟩
  · rw [sum_range_three_mul (fun i => lxDig ρ i) 24, ← hsum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [lxDig, show (3 * p) / 3 = p by omega, show (3 * p + 1) / 3 = p by omega,
      show (3 * p + 2) / 3 = p by omega, show (3 * p) % 3 = 0 by omega,
      show (3 * p + 1) % 3 = 1 by omega, show (3 * p + 2) % 3 = 2 by omega, digitSum_three]
    norm_num
  · rw [← henc 15 (by norm_num)]; exact htail.1
  · rw [← henc' 7 (by norm_num)]; exact htail.2.1

end
end LeanVM.Guest.B1.Sig
