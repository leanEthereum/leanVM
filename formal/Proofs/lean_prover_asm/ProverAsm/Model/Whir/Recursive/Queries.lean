module

public import ProverAsm.Model.Whir.Recursive.Basic
import Mathlib.Tactic.Ring

/-!
# The query positions, as the Rust reads them

`sample_queries_ordered` (`crates/prover/pcs/src/whir.rs`): `count` positions in a block of
`block_len = 2^d` rows, `d` its trailing zeros. While fewer than `count` are out, it samples a
challenge and takes `min(⌊192/d⌋, count - out.len())` positions from it, position `j` the `d`-bit
window at bit `j·d` of the challenge's limbs `[c0, c1, c2, 0]`: the 128 bits of limbs `j·d / 64`
and the next shifted right by `j·d mod 64`, cut to a `usize` and masked by `block_len - 1`.

`window_eq` proves a window the specification's chunk `(eToNat c >>> j·d) mod 2^d`, and
`sampleQueriesOrdered_eq` the positions and their challenges the specification's `sampleQueries`
as the prover follows it (`Script.follow`). The loop's fuel is `count`, the specification's: each
pass takes at least one position, as `d ≤ 192`.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Recursive

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- Position `j` of a challenge `c` in a block of `block_len` rows of `d` bits: the window of limbs
`j·d / 64` and `j·d / 64 + 1` of `[c0, c1, c2, 0]` shifted right by `j·d mod 64`, cut to 64 bits,
masked by `block_len - 1`. -/
def window (c : E) (d blockLen j : Nat) : Nat :=
  let limbs : List Nat := [kToNat c.c0, kToNat c.c1, kToNat c.c2, 0]
  let limb := j * d / 64
  let shift := j * d % 64
  ((limbs.getD limb 0 ||| limbs.getD (limb + 1) 0 <<< 64) >>> shift) % 2 ^ 64 &&& (blockLen - 1)

/-- The loop of `sample_queries_ordered`, from the positions `out`, `per = ⌊192/d⌋` a challenge. -/
def sampleLoop (blockLen d per count : Nat) : Nat → List Nat → Script (List Nat)
  | 0, out => .ret out
  | fuel + 1, out =>
    if out.length < count then
      .sample fun c ↦ sampleLoop blockLen d per count fuel
        (out ++ (List.range (min per (count - out.length))).map (window c d blockLen))
    else .ret out

/-- `sample_queries_ordered`: `count` positions in a block of `block_len` rows, in transcript
order, duplicates kept; `d` is `block_len`'s trailing zeros, its base-2 logarithm. -/
def sampleQueriesOrdered (blockLen count : Nat) : Script (List Nat) :=
  let d := blockLen.log2
  sampleLoop blockLen d (192 / d) count count []

/-! ## The windows are the specification's chunks -/

private theorem kToNat_lt (a : K) : kToNat a < 2 ^ 64 := a.lane.toNat_lt

private theorem testBit_eToNat (c : E) (t : Nat) :
    (eToNat c).testBit t =
      if t < 64 then (kToNat c.c0).testBit t
      else if t < 128 then (kToNat c.c1).testBit (t - 64) else (kToNat c.c2).testBit (t - 128) := by
  have h : eToNat c = 2 ^ 64 * (2 ^ 64 * kToNat c.c2 + kToNat c.c1) + kToNat c.c0 := by
    simp only [eToNat, E.limb]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  rw [h, Nat.testBit_two_pow_mul_add _ (kToNat_lt _)]
  split
  · rfl
  · rw [Nat.testBit_two_pow_mul_add _ (kToNat_lt _)]
    by_cases h : t < 128
    · simp only [h, show t - 64 < 64 by omega, ↓reduceIte]
    · simp only [h, show ¬ t - 64 < 64 by omega, ↓reduceIte, show t - 64 - 64 = t - 128 by omega]

private theorem testBit_limb (a : K) (t : Nat) (h : 64 ≤ t) : (kToNat a).testBit t = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (kToNat_lt a) (Nat.pow_le_pow_right (by decide) h))

private theorem testBit_pair (L M t : Nat) (hL : L < 2 ^ 64) :
    (L ||| M <<< 64).testBit t = if t < 64 then L.testBit t else M.testBit (t - 64) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  split
  · simp [show ¬ 64 ≤ t by omega]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [show 64 ≤ t by omega]

/-- **A window is the specification's chunk**: for `d ≤ 64` and a window inside the 192 bits. -/
theorem window_eq (c : E) (d j : Nat) (hd : d ≤ 64) (hj : j * d + d ≤ 192) :
    window c d (2 ^ d) j = (eToNat c >>> (j * d)) % 2 ^ d := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · have hi64 : i < 64 := by omega
    unfold window
    simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, hi, hi64, decide_true, Bool.true_and, Bool.and_true]
    have hl : j * d / 64 = 0 ∨ j * d / 64 = 1 ∨ j * d / 64 = 2 := by omega
    rw [testBit_eToNat]
    rcases hl with hl | hl | hl <;> simp only [hl, List.getD_cons_zero, List.getD_cons_succ] <;>
      rw [testBit_pair _ _ _ (kToNat_lt _)] <;> split_ifs
    all_goals first | (exfalso; omega) | exact congrArg _ (by omega)
  · simp [window, hi]

/-! ## The loop follows the specification's program -/

/-- A program that only samples and returns. -/
def SamplesOnly {α : Type} : LeanVM.Protocol.Compile.VerifierProgram α → Prop
  | .ret _ => True
  | .sample k => ∀ x, SamplesOnly (k x)
  | _ => False

theorem follow_bind {α β : Type} [Inhabited α] [Inhabited β] :
    ∀ (p : LeanVM.Protocol.Compile.VerifierProgram α), SamplesOnly p →
      ∀ f : α → LeanVM.Protocol.Compile.VerifierProgram β,
        Script.follow (p.bind f) = (Script.follow p).bind fun a ↦ Script.follow (f a)
  | .ret _, _, _ => rfl
  | .sample k, hp, f => by
    simp only [LeanVM.Protocol.Compile.VerifierProgram.bind, Script.follow,
      LeanVM.Prover.Script.bind]
    congr 1
    funext c
    exact follow_bind (k c) (hp c) f

theorem samplesOnly_bind {α β : Type} {f : α → LeanVM.Protocol.Compile.VerifierProgram β}
    (hf : ∀ a, SamplesOnly (f a)) :
    ∀ p : LeanVM.Protocol.Compile.VerifierProgram α, SamplesOnly p → SamplesOnly (p.bind f)
  | .ret a, _ => hf a
  | .sample k, hp => fun x ↦ samplesOnly_bind hf (k x) (hp x)

theorem samplesOnly_aux (d : Nat) : ∀ fuel rem, SamplesOnly (sampleQueriesAux d fuel rem)
  | 0, _ => trivial
  | fuel + 1, rem => by
    unfold sampleQueriesAux
    split
    · trivial
    · intro c
      dsimp only [LeanVM.Protocol.Compile.VerifierProgram.bind]
      refine samplesOnly_bind ?_ _ (samplesOnly_aux d fuel _)
      intro a
      trivial

theorem sampleLoop_eq (d count : Nat) (hd : d ≤ 64) :
    ∀ fuel out, out.length ≤ count →
      sampleLoop (2 ^ d) d (192 / d) count fuel out =
        (Script.follow (sampleQueriesAux d fuel (count - out.length))).bind
          fun rest ↦ .ret (out ++ rest)
  | 0, out, _ => by
    show Script.ret out = Script.ret (out ++ [])
    rw [List.append_nil]
  | fuel + 1, out, h => by
    unfold sampleLoop sampleQueriesAux
    split
    · rename_i hlt
      simp only [show ¬ count - out.length = 0 by omega, ↓reduceIte]
      have hwin : ∀ c : E, (List.range (min (192 / d) (count - out.length))).map (window c d (2 ^ d)) =
          (List.range (min (192 / d) (count - out.length))).map
            fun j ↦ eToNat c >>> (j * d) % 2 ^ d := by
        intro c
        refine List.map_congr_left fun j hj ↦ window_eq c d j hd ?_
        have hj : j + 1 ≤ 192 / d := by simp at hj; omega
        have := (Nat.le_div_iff_mul_le (show 0 < d by rcases Nat.eq_zero_or_pos d with h0 | h0 <;>
          [simp [h0] at hj; exact h0])).mp hj
        rw [Nat.succ_mul] at this
        exact this
      have key : ∀ c : E, sampleLoop (2 ^ d) d (192 / d) count fuel
          (out ++ (List.range (min (192 / d) (count - out.length))).map (window c d (2 ^ d))) =
          (Script.follow ((sampleQueriesAux d fuel
              (count - out.length - min (192 / d) (count - out.length))).bind fun rest ↦
            .ret ((List.range (min (192 / d) (count - out.length))).map
              (fun j ↦ eToNat c >>> (j * d) % 2 ^ d) ++ rest))).bind
            fun rest ↦ .ret (out ++ rest) := by
        intro c
        rw [sampleLoop_eq d count hd fuel _ (by simp; omega), follow_bind _ (samplesOnly_aux d fuel _),
          Script.bind_assoc, hwin]
        simp only [List.length_append, List.length_map, List.length_range,
          show count - (out.length + min (192 / d) (count - out.length)) =
            count - out.length - min (192 / d) (count - out.length) by omega]
        refine Script.bind_congr fun rest ↦ ?_
        show Script.ret _ = Script.ret _
        rw [List.append_assoc]
      exact congrArg Script.sample (funext key)
    · simp only [show count - out.length = 0 by omega, ↓reduceIte]
      show Script.ret out = Script.ret (out ++ [])
      rw [List.append_nil]

/-- **The query positions are the specification's**: `sample_queries_ordered` in a block of
`2^d` rows, `d ≤ 64`, samples and returns as the prover follows `sampleQueries d count`. -/
theorem sampleQueriesOrdered_eq (d count : Nat) (hd : d ≤ 64) :
    sampleQueriesOrdered (2 ^ d) count = Script.follow (sampleQueries d count) := by
  unfold sampleQueriesOrdered sampleQueries
  rw [Nat.log2_two_pow, sampleLoop_eq d count hd count [] (Nat.zero_le _), List.length_nil,
    Nat.sub_zero]
  exact Script.bind_ret _

end ProverAsm.Model.Whir.Recursive

end
