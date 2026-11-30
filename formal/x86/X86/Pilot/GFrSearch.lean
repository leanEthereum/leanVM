module

public import X86.Pilot.GFrPred
public import X86.Pilot.GrindTask
public import X86.Cfg.Tac2

/-!
# `grind_from`'s search: what each batch and each window finds

`n0` is the least passing nonce at least `from`, below `2 ^ 64 - 1`. Batch `b` (`first_nonce` over
`max(64 b, from)..(64 b).saturating_add(64)`) finds `n0` if `b = n0 / 64` and nothing if `b < n0 / 64`
(`batch_res`). Window `w`'s predicate at `i`, `FoldReduce.predV`, holds for `w + i ≤ n0 / 64` exactly at
`w + i = n0 / 64` (`predV_iff`). The window (`winF`): `2 ^ (min(bits, 26) - 2) / 64` from ten bits.
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Model.Keccak X86.Pilot.ProverTr X86.Pilot.GrindN
open X86.Pilot.FoldReduce (firstIn bbV stV enV predV)

@[expose] public section

/-- A batch's start: `max(bb, from)`. -/
def stB (bb fr : BitVec 64) : BitVec 64 := if fr.toNat < bb.toNat then bb else fr
/-- A batch's end: `bb.saturating_add(64)`. -/
def enB (bb : BitVec 64) : BitVec 64 := if bb.toNat + 64 < 2 ^ 64 then bb + 64 else BitVec.allOnes 64

theorem stB_toNat (bb fr : BitVec 64) : bb.toNat ≤ (stB bb fr).toNat ∧ fr.toNat ≤ (stB bb fr).toNat ∧
    ((stB bb fr).toNat = bb.toNat ∨ (stB bb fr).toNat = fr.toNat) := by
  unfold stB; split <;> omega

theorem enB_toNat {bb : BitVec 64} : (bb.toNat + 64 < 2 ^ 64 → (enB bb).toNat = bb.toNat + 64) ∧
    (2 ^ 64 ≤ bb.toNat + 64 → (enB bb).toNat = 2 ^ 64 - 1) := by
  unfold enB
  constructor
  · intro h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), BitVec.toNat_add, show (64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt h]
  · intro h
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), BitVec.toNat_allOnes]

variable {t : T} {bits frm n0 : Nat}

/-- Below `n0`'s batch no nonce of a batch passes. -/
theorem batch_none (hl : IsNonce t bits frm n0) {b : Nat} (hb : b < n0 / 64) :
    ∀ g, max (64 * b) frm ≤ g → g < 64 * b + 64 → ¬passes t bits g :=
  fun g h1 h2 => hl.2.2.2 g (by omega) (by omega)

/-- **What `first_nonce` finds over batch `b ≤ n0 / 64`**, its range as the binary computes it. -/
theorem batch_res (hl : IsNonce t bits frm n0) (hn0 : n0 + 1 < 2 ^ 64) (hn : t.n ≤ 4) (hb64 : bits < 64) {b : Nat}
    (hb : b ≤ n0 / 64) {rax rdx : BitVec 64}
    (hres : (rax = 1 ∧ ∃ g, rdx = BitVec.ofNat 64 g ∧
        (stB (BitVec.ofNat 64 (64 * b)) (BitVec.ofNat 64 frm)).toNat ≤ g ∧
        g < (enB (BitVec.ofNat 64 (64 * b))).toNat ∧
        FirstNonce.good (stT (tA t)) (laneN t) ((1 : BitVec 64) <<< bits - 1) g ∧
        ∀ g', (stB (BitVec.ofNat 64 (64 * b)) (BitVec.ofNat 64 frm)).toNat ≤ g' → g' < g →
          ¬FirstNonce.good (stT (tA t)) (laneN t) ((1 : BitVec 64) <<< bits - 1) g') ∨
      (rax = 0 ∧ ∀ g, (stB (BitVec.ofNat 64 (64 * b)) (BitVec.ofNat 64 frm)).toNat ≤ g →
        g < (enB (BitVec.ofNat 64 (64 * b))).toNat →
        ¬FirstNonce.good (stT (tA t)) (laneN t) ((1 : BitVec 64) <<< bits - 1) g)) :
    (rax = 1 ∧ rdx = BitVec.ofNat 64 n0 ∧ b = n0 / 64) ∨ (rax = 0 ∧ b < n0 / 64) := by
  have hf0 := hl.1
  have hfrm : frm < 2 ^ 64 := by omega_only [hf0, hn0]
  have hb6 : 64 * b ≤ n0 := by omega_only [hb]
  have e1 : (BitVec.ofNat 64 (64 * b)).toNat = 64 * b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hb6, hn0])]
  have e2 : (BitVec.ofNat 64 frm).toNat = frm := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfrm]
  obtain ⟨s1, s2, s3⟩ := stB_toNat (BitVec.ofNat 64 (64 * b)) (BitVec.ofNat 64 frm)
  obtain ⟨n1, n2⟩ := enB_toNat (bb := BitVec.ofNat 64 (64 * b))
  rw [e1] at s1 s3 n1 n2
  rw [e2] at s2 s3
  have hen : n0 / 64 = b → n0 < (enB (BitVec.ofNat 64 (64 * b))).toNat := fun hq => by
    by_cases hc : 64 * b + 64 < 2 ^ 64
    · rw [n1 hc]; omega_only [hq]
    · rw [n2 (by omega_only [hc])]; omega_only [hn0]
  have hen2 : (enB (BitVec.ofNat 64 (64 * b))).toNat ≤ 64 * b + 64 := by
    by_cases hc : 64 * b + 64 < 2 ^ 64
    · rw [n1 hc]; exact Nat.le_refl _
    · rw [n2 (by omega_only [hc])]; omega_only [hc]
  simp only [good_iff hn hb64] at hres
  rcases hres with ⟨h1, g, hg, g1, g2, g3, g4⟩ | ⟨h0, hn'⟩
  · have hge : n0 ≤ g := Classical.byContradiction fun hc =>
      hl.2.2.2 g (by omega_only [g1, s2]) (Nat.lt_of_not_le hc) g3
    have hle : g ≤ n0 := Classical.byContradiction fun hc =>
      g4 n0 (by omega_only [s3, hb6, hf0]) (Nat.lt_of_not_le hc) hl.2.2.1
    have hgn : g = n0 := by omega_only [hge, hle]
    refine .inl ⟨h1, by rw [hg, hgn], ?_⟩
    have : n0 < 64 * b + 64 := by omega_only [g2, hen2, hgn]
    omega_only [this, hb]
  · refine .inr ⟨h0, Classical.byContradiction fun hc => hn' n0 (by omega_only [s3, hb6, hf0])
      (hen (by omega_only [hc, hb])) hl.2.2.1⟩

/-- **Window `w`'s predicate at `i`**, below `n0`'s batch and at it. -/
theorem predV_iff (hl : IsNonce t bits frm n0) (hn0 : n0 + 1 < 2 ^ 64) (hn : t.n ≤ 4) (hb64 : bits < 64)
    {w i : Nat} (hw : w + i ≤ n0 / 64) :
    predV (stT (tA t)) (laneN t) (BitVec.ofNat 64 w) (BitVec.ofNat 64 frm) bits i ↔ w + i = n0 / 64 := by
  have hf0 := hl.1
  have hn64 := hl.2.1
  have hfrm : frm < 2 ^ 64 := by omega_only [hf0, hn0]
  have hwi : 64 * (w + i) ≤ n0 := by omega_only [hw]
  have h58 : w + i < 2 ^ 58 := by omega_only [hwi, hn0]
  have eb : bbV (BitVec.ofNat 64 w) i = BitVec.ofNat 64 (64 * (w + i)) := by
    unfold bbV
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := i) (by omega_only [h58]),
      Nat.mod_eq_of_lt (a := w) (by omega_only [h58]),
      Nat.mod_eq_of_lt (a := i + w) (by omega_only [h58]), Nat.mod_eq_of_lt (a := 64 * (w + i)) (by omega_only [h58]),
      show 2 ^ 6 = 64 from rfl, Nat.add_comm i w, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by omega_only [h58])
  have e1 : (BitVec.ofNat 64 (64 * (w + i))).toNat = 64 * (w + i) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [h58])]
  have e2 : (BitVec.ofNat 64 frm).toNat = frm := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfrm]
  have hs : (stV (BitVec.ofNat 64 w) (BitVec.ofNat 64 frm) i) = stB (BitVec.ofNat 64 (64 * (w + i)))
      (BitVec.ofNat 64 frm) := by
    unfold stV stB; rw [eb]
  have he : (enV (BitVec.ofNat 64 w) i) = enB (BitVec.ofNat 64 (64 * (w + i))) := by
    unfold enV enB; rw [eb]
  obtain ⟨s1, s2, s3⟩ := stB_toNat (BitVec.ofNat 64 (64 * (w + i))) (BitVec.ofNat 64 frm)
  obtain ⟨n1, n2⟩ := enB_toNat (bb := BitVec.ofNat 64 (64 * (w + i)))
  rw [e1] at s1 s3 n1 n2
  rw [e2] at s2 s3
  have hen2 : (enB (BitVec.ofNat 64 (64 * (w + i)))).toNat ≤ 64 * (w + i) + 64 := by
    by_cases hc : 64 * (w + i) + 64 < 2 ^ 64
    · rw [n1 hc]; exact Nat.le_refl _
    · rw [n2 (by omega_only [hc])]; omega_only [hc]
  unfold predV
  rw [hs, he]
  simp only [good_iff hn hb64]
  constructor
  · rintro ⟨g, g1, g2, g3⟩
    refine Classical.byContradiction fun hc => hl.2.2.2 g (by omega_only [g1, s2]) ?_ g3
    omega_only [g2, hen2, hc, hw]
  · intro hq
    refine ⟨n0, by omega_only [s3, hwi, hf0], ?_, hl.2.2.1⟩
    by_cases hc : 64 * (w + i) + 64 < 2 ^ 64
    · rw [n1 hc]; omega_only [hq]
    · rw [n2 (by omega_only [hc])]; omega_only [hn0]

/-! ## The window -/

/-- The window's exponent, flag, quotient and window, as `GFrWalks`' terms evaluate on R13. -/
def kF (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .and .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 62)
    (if CmpOp.apply .ult .W32 x (BitVec.ofNat 64 26) then UnOp.apply .trunc .W32 x else BitVec.ofNat 64 26))
    (BitVec.ofNat 64 63)
def flagF (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if CmpOp.apply .ult .W32 (kF x) (BitVec.ofNat 64 6) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)
def qF (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (kF x)) (BitVec.ofNat 64 6)
def winF (x : BitVec 64) : BitVec 64 := BinOp.apply .add .W64 (flagF x) (qF x)

/-- The window from ten bits. -/
def Wn (bits : Nat) : Nat := 2 ^ (min bits 26 - 2) / 64

theorem win_tab : ∀ b : Fin 64, 10 ≤ b.val →
    winF (BitVec.ofNat 64 b.val) = BitVec.ofNat 64 (Wn b.val) ∧ flagF (BitVec.ofNat 64 b.val) = 0 ∧
      qF (BitVec.ofNat 64 b.val) = BitVec.ofNat 64 (Wn b.val) ∧ 4 ≤ Wn b.val ∧ Wn b.val ≤ 2 ^ 18 := by
  decide +kernel

end

end X86.Pilot.GFr
