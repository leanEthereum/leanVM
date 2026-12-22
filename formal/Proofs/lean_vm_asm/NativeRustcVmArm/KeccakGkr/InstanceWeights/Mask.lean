module

public import NativeRustcVmArm.KeccakGkr.Common
public import NativeVm.Equiv.KeccakRmfe

/-!
# `instance_weights`: the sums as masks

The assembly selects each power's limbs with the corresponding bit of the embedding mask,
then accumulates even and odd powers separately. `outExpr` describes the three XOR trees
written at the end of one outer iteration. `iw_word` identifies their sum with the model.
-/

namespace NativeRustcVmArm.KeccakGkr.InstanceWeights

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Parameters

@[expose] public section

/-- The words `f b` of the bits `b < n` of `M`, summed. -/
def xorN (f : Nat → BitVec 64) (M : Nat) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => xorN f M n ^^^ (if M.testBit n then f n else 0)

/-- The words `f b` of `M`'s bits `b < 24`, summed. -/
abbrev xorOf (f : Nat → BitVec 64) (M : Nat) : BitVec 64 := xorN f M 24

/-- The powers' buffer starts eight bytes into the frame. -/
abbrev powOff : Nat := 8

/-- The compact table is indexed by the outer loop's X11. -/
def maskLoad : Sym := .loadx 1 0 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X11)) 8

/-- A word from a power, selected by its bit in the embedding mask. -/
def selected (d b : Nat) : Sym :=
  .ite (.cmp .eq .W64 (.bin .and .W64 (.lit (2 ^ b)) maskLoad) (.lit 0))
    (.lit 0) (.load 0 (powOff + 24 * b + d) 8)

/-- One of the two accumulators for a limb, covering either even or odd powers. -/
def parityExpr (d parity : Nat) : Nat → Sym
  | 0 => .lit 0
  | n + 1 => .bin .eor .W64 (parityExpr d parity n) (selected d (2 * n + parity))

/-- The machine XORs the two accumulators in this order before storing. -/
def outExpr (d : Nat) : Sym := .bin .eor .W64 (parityExpr d 1 12) (parityExpr d 0 12)

/-- The word a list of writes leaves at offset `o` of region `r`: the newest write covering it, if
it is the 8 bytes at `o` and no newer write touches them. -/
def wordW (r o : Nat) : List Write → Option Sym
  | [] => none
  | w :: ws =>
    if w.r = r ∧ w.off = o ∧ w.n = 8 then some w.v
    else if w.r ≠ r ∨ w.off + w.n ≤ o ∨ o + 8 ≤ w.off then wordW r o ws
    else none

/-- The mask of weight `e`: `RMFE_EMBED`'s word. -/
def iwMask (e : Nat) : Nat := (rmfeEmbedW.getD e 0).toNat % 2 ^ 24

end

public section

private theorem single_bit (w : BitVec 64) {b : Nat} (hb : b < 24) :
    BitVec.ofNat 64 (2 ^ b) &&& w =
      (if (w.toNat % 2 ^ 24).testBit b then BitVec.ofNat 64 (2 ^ b) else 0) := by
  simp only [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hl : (BitVec.ofNat 64 (2 ^ b)).getLsbD i = decide (b = i) := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow, decide_eq_true hi, Bool.true_and]
  rw [BitVec.getLsbD_and, hl]
  by_cases h : b = i
  · subst i
    rw [← BitVec.testBit_toNat]
    split
    · simp [*]
    · simp_all
  · split <;> simp [h, hl]

private theorem selected_eval {L : Kraken.Labels} (env : Env) (d : Nat) {b : Nat} (hb : b < 24) :
    (selected d b).eval env =
      (if ((maskLoad.eval env).toNat % 2 ^ 24).testBit b then env.load 0 (powOff + 24 * b + d) 8 else 0) := by
  have hpow : 2 ^ b < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hne : BitVec.ofNat 64 (2 ^ b) ≠ 0#64 := by
    intro h
    have h := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow] at h
    exact (Nat.ne_of_gt (Nat.two_pow_pos b)) h
  simp only [selected, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext, single_bit _ hb]
  cases ((maskLoad.eval env).toNat % 2 ^ 24).testBit b
  · simp
  · simp [hne]

private theorem parity_eval {L : Kraken.Labels} (env : Env) (d : Nat) {n : Nat} (hn : n ≤ 12) :
    (parityExpr d 1 n).eval env ^^^ (parityExpr d 0 n).eval env =
      xorN (fun b ↦ env.load 0 (powOff + 24 * b + d) 8) ((maskLoad.eval env).toNat % 2 ^ 24) (2 * n) := by
  induction n with
  | zero => simp [parityExpr, Sym.eval, xorN]
  | succ n ih =>
    simp only [parityExpr, Sym.eval, BinOp.apply, ext, low_W64, Nat.add_zero]
    rw [selected_eval env d (by omega), selected_eval env d (by omega),
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, xorN, xorN, ← ih (by omega)]
    ac_rfl

theorem outExpr_eval {L : Kraken.Labels} (env : Env) (d : Nat) :
    (outExpr d).eval env =
      xorOf (fun b ↦ env.load 0 (powOff + 24 * b + d) 8) ((maskLoad.eval env).toNat % 2 ^ 24) :=
  by simpa only [outExpr, Sym.eval, BinOp.apply, low_W64, ext] using parity_eval env d (Nat.le_refl 12)


/-- **The word a list of writes leaves**, byte by byte. -/
theorem wordW_findWrite {r o : Nat} :
    ∀ {mem : List Write} {v : Sym}, wordW r o mem = some v →
      ∀ i < 8, findWrite r (o + i) mem = some (v, i)
  | [], _, h => by simp [wordW] at h
  | w :: ws, v, h => by
    intro i hi
    simp only [wordW] at h
    rw [findWrite_cons]
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      cases h
      split
      · congr; omega
      · rename_i hn; exact absurd ⟨h1, by omega, by omega⟩ hn
    · split at h
      · rename_i hc0 hc
        split
        · rename_i hn; omega
        · exact wordW_findWrite h i hi
      · cases h

/-- A sum over a word's bits, word by word. -/
theorem sumE_bits (P : Nat → EW) (w : UInt64) (f : EW → UInt64)
    (hf : ∀ x y, f (x + y) = f x ^^^ f y) (h0 : f 0 = 0) {n : Nat} (hn : n ≤ 24) :
    (f (sumE ((Array.range n).filterMap fun b ↦ if testBitW w b then some (P b) else none))).toBitVec =
      xorN (fun b ↦ (f (P b)).toBitVec) (w.toNat % 2 ^ 24) n := by
  induction n with
  | zero =>
    have e0 : (Array.range 0).filterMap (fun b ↦ if testBitW w b then some (P b) else none) = #[] :=
      Array.toList_inj.mp (by rw [Array.toList_filterMap, Array.toList_range]; rfl)
    rw [e0]
    simp [sumE, xorN, h0]
  | succ n ih =>
    have e : (Array.range (n + 1)).filterMap (fun b ↦ if testBitW w b then some (P b) else none) =
        ((Array.range n).filterMap fun b ↦ if testBitW w b then some (P b) else none) ++
          (if testBitW w n then #[P n] else #[]) := by
      apply Array.toList_inj.mp
      rw [Array.toList_filterMap, Array.toList_range, List.range_succ, List.filterMap_append,
        Array.toList_append, Array.toList_filterMap, Array.toList_range]
      split <;> simp_all
    rw [e, xorN, ← ih (by omega), NativeVm.Equiv.testBitW_eq w (by omega), Nat.testBit_mod_two_pow,
      decide_eq_true (show n < 24 by omega), Bool.true_and]
    cases w.toNat.testBit n <;> simp [sumE, hf]

/-- **The model's weight `e`**, word by word: the sum of the powers' words over its mask. -/
theorem iw_word (s : EW) {e : Nat} (he : e < 16) (f : EW → UInt64)
    (hf : ∀ x y, f (x + y) = f x ^^^ f y) (h0 : f 0 = 0) :
    (f ((keccakInstanceWeights s).getD e 0)).toBitVec =
      xorOf (fun b ↦ (f ((powers s 24).getD b 0)).toBitVec) (iwMask e) := by
  have hsz : e < rmfeEmbedW.size := by
    simp only [rmfeEmbedW, Array.size_map, List.size_toArray, NativeVm.Equiv.rmfeEmbed_length]
    exact he
  rw [keccakInstanceWeights, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem hsz, Option.map_some, Option.getD_some, iwMask,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
  exact sumE_bits _ _ f hf h0 (Nat.le_refl _)

end

end NativeRustcVmArm.KeccakGkr.InstanceWeights
