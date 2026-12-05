/-
  LeanVM.Guest.B1.Sig.XmssSigPops

  The witness-stream entries leanXMSS's check inline in `main_loop2` pops are the honest hint
  generator's pushes for the signature (`Hints.xmssHints`), stream by stream.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegPops
public import LeanVM.Guest.B1.Sig.XmssPathPops
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»

/-!
# A leanXMSS signature's pops are its hints

* `xmssHints_eq`: the signature's pushes are its shifts' and windows', its siblings', then its
  randomizer's, its digit words' (`lxK` of its digest) and its starts';
* `xSegPops_sameStreams`: the check's pops are `xmssHints`', the siblings moved after the rest;
* `verify_lean_xmss_complete_pops`: `verify_lean_xmss` completes popping, on every valuation
  agreeing below its end, entries that are `xmssHints pk m sig`, stream by stream.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The scheme over Keccak-f[1600] -/

theorem messageDigest_keccak (P : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (M : HashSig.Message) (R : HashSig.Randomizer) :
    Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600 P key M R) =
      @LeanXmss.Verification.messageDigestWithHash Id _ ⟨Node.keccakBits⟩ P key M R := by
  rw [← keccakHash_keccakF1600]; rfl

/-! ## Lists -/

theorem map_finRange_val {α : Type} (n : Nat) (f : Nat → α) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f :=
  List.ext_getElem (by simp) (fun _ _ _ => by simp)

theorem flatten_map_singleton {α β : Type} (l : List α) (f : α → β) : (l.map fun i => [f i]).flatten = l.map f := by
  induction l <;> simp_all

theorem take_drop_map_range (d : Nat → Nat) (a j n : Nat) :
    (((List.range n).map d).drop a).take j = (List.range' a (min j (n - a))).map d := by
  have ht : ∀ m, List.take j (List.range' a m) = List.range' a (min j m) := fun m =>
    List.ext_getElem (by simp) (fun _ _ _ => by simp [List.getElem_range'])
  rw [← List.map_drop, List.range_eq_range', List.drop_range', Nat.zero_add, Nat.mul_one, ← List.map_take, ht]

theorem foldr_digits (N : Nat) : ∀ j a, ((List.range' a j).map fun i => N / 4 ^ i % 4).foldr (· + 4 * ·) 0 =
    N / 4 ^ a % 4 ^ j
  | 0, a => by simp [Nat.mod_one]
  | j + 1, a => by
      rw [List.range'_succ, List.map_cons, List.foldr_cons, foldr_digits N j (a + 1),
        show N / 4 ^ (a + 1) = N / 4 ^ a / 4 by rw [pow_succ, Nat.div_div_eq_div_mul],
        show (4 : Nat) ^ (j + 1) = 4 * 4 ^ j from pow_succ' 4 j, Nat.mod_mul]

theorem count_eq {n : Nat} (_h : n < 2 ^ 64) : Hints.count n = ofK (addressOfIndex n) := by
  rw [Hints.count, LeanVM.Protocol.Verifier.gpow, gen_pow_eq_ofK]

/-- **A digest's digit words**: its base-4 digits four at a time, in the exponent, are the groups
`lxK` of its number. -/
theorem digitHints_lx (D : HashSig.Digest) :
    (Hints.digitHints Hints.lxDigitGroup ((List.finRange LeanXmss.chainCount).map fun i =>
      (HashSig.digestDigits D i).val)).flatten = (List.range 16).map fun q => ofK (addressOfIndex (lxK D.toNat q)) := by
  have hd : ((List.finRange LeanXmss.chainCount).map fun i => (HashSig.digestDigits D i).val) =
      (List.range 64).map fun i => D.toNat / 4 ^ i % 4 := by
    rw [← map_finRange_val]
    exact List.map_congr_left fun i _ => digit_val D i
  rw [hd, Hints.digitHints, flatten_map_singleton]
  simp only [List.length_map, List.length_range, Hints.lxDigitGroup]
  refine List.map_congr_left fun q hq => ?_
  have hq' : q < 16 := List.mem_range.mp hq
  have hn : min 4 (64 - 4 * q) = 4 := by omega
  rw [take_drop_map_range, foldr_digits, hn]
  exact count_eq (lt_of_lt_of_le (lxK_lt _ q) (by norm_num))

/-! ## The signature -/

/-- **The signature's pushes**: its shifts and windows, its siblings, then its randomizer, its
digit words and its starts. -/
theorem xmssHints_eq (pk : HashSig.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature) :
    Hints.xmssHints pk m sig =
      [("lx_index", (List.range 4).map fun v => eOfNat (sig.leafIndex.val >>> (8 * v))),
        ("lx_windows", (List.range 4).map fun w => ofK (addressOfIndex (lxWin sig.leafIndex.val w)))] ++
      (lxPathPops 32 (xSibs sig) ++ (("randomizer", [cellOf128 sig.randomizer]) ::
        ("lx_digits", (List.range 16).map fun q => ofK (addressOfIndex (lxK (xDigestN pk m sig) q))) ::
          (List.range 64).map fun i => startPop (xVals sig i))) := by
  have hi : ((List.range 4).map fun v => sig.leafIndex.val / 2 ^ (8 * v)).map (fun x => word x 0) =
      (List.range 4).map fun v => eOfNat (sig.leafIndex.val >>> (8 * v)) := by
    rw [List.map_map]
    exact List.map_congr_left fun v _ => by
      simp only [Function.comp_apply, word_eq_eOfNat, Nat.shiftRight_eq_div_pow]
  have hw : ((List.range 4).map fun v => sig.leafIndex.val / 2 ^ (8 * v)).map (fun x => Hints.count (x % 2 ^ 8)) =
      (List.range 4).map fun w => ofK (addressOfIndex (lxWin sig.leafIndex.val w)) := by
    rw [List.map_map]
    exact List.map_congr_left fun w _ => by
      simp only [Function.comp_apply, lxWin, Nat.shiftRight_eq_div_pow]
      exact count_eq (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))
  have hs : (List.finRange LeanXmss.logLifetime).map (fun l => (("lx_path" : String),
      [Hints.cell128 (sig.authenticationPath l)])) = lxPathPops 32 (xSibs sig) := by
    refine List.ext_getElem (by simp [lxPathPops, LeanXmss.logLifetime]) fun i h1 h2 => ?_
    have hi : i < 32 := by simpa [lxPathPops] using h2
    simp only [List.getElem_map, List.getElem_finRange, lxPathPops, List.getElem_range, xSibs, hi, dite_true]
    exact congrArg (fun c => (("lx_path" : String), [c])) (cell128_eq _)
  have hst : (List.finRange LeanXmss.chainCount).map (fun i => (("chain_starts" : String),
      [Hints.cell128 (sig.chainValues i)])) = (List.range 64).map fun i => startPop (xVals sig i) := by
    refine List.ext_getElem (by rw [List.length_map, List.length_finRange, List.length_map, List.length_range]; rfl)
      fun i h1 h2 => ?_
    have hi : i < 64 := by simpa using h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, xVals, hi, dite_true]
    exact congrArg (fun c => (("chain_starts" : String), [c])) (cell128_eq _)
  simp only [Hints.xmssHints, show Hints.lxWindow = 8 from rfl,
    show LeanXmss.logLifetime / 8 = 4 from rfl]
  rw [hi, hw, hs, hst, messageDigest_keccak, digitHints_lx,
    show Hints.cell128 sig.randomizer = cellOf128 sig.randomizer from cell128_eq _]
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rfl

/-- **The check's pops are `xmssHints`'**, stream by stream. -/
theorem xSegPops_sameStreams (pk : HashSig.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature) :
    SameStreams (xSegPops pk m sig) (Hints.xmssHints pk m sig) := by
  have e : xSegPops pk m sig =
      [("lx_index", (List.range 4).map fun v => eOfNat (sig.leafIndex.val >>> (8 * v))),
        ("lx_windows", (List.range 4).map fun w => ofK (addressOfIndex (lxWin sig.leafIndex.val w)))] ++
      ((("randomizer", [cellOf128 sig.randomizer]) ::
        ("lx_digits", (List.range 16).map fun q => ofK (addressOfIndex (lxK (xDigestN pk m sig) q))) ::
          (List.range 64).map fun i => startPop (xVals sig i)) ++ lxPathPops 32 (xSibs sig)) := rfl
  rw [xmssHints_eq, e]
  refine SameStreams.append (a := [_, _]) (b := [_, _]) (fun _ => rfl)
    (sameStreams_append_comm fun p hp q hq => ?_)
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨i, -, rfl⟩
  · exact (by decide : ("randomizer" : String) ≠ "lx_path")
  · exact (by decide : ("lx_digits" : String) ≠ "lx_path")
  · exact (by decide : ("chain_starts" : String) ≠ "lx_path")

/-- **`verify_lean_xmss` completes popping its hints**: on every valuation agreeing below its end
with the completing one, the check pops `xSegPops`, which are `xmssHints pk m sig`, stream by
stream. -/
theorem verify_lean_xmss_complete_pops (C : CallRel) (rd : Reader) (σ : Val) (pk : HashSig.PublicKey)
    (m : HashSig.Message) (sig : LeanXmss.Signature) (hm : MemOK rd 256)
    (hat : ClaimAt rd (σ sSigner) (cellOf128 pk.root) (cellOf128 pk.parameter)
      (cellOf128 (m.extractLsb' 0 128)) (cellOf128 (m.extractLsb' 128 128)))
    (hv : LeanXmss.verifyWithKeccak pk m sig = true) :
    Completes C rd (val% «main_loop2» "pp") (xEnd + 1) xSeg σ (fun σ' => ∀ σ'', AgreeBelow (xEnd + 1) σ' σ'' →
      FallPops rd σ'' xSeg (xSegPops pk m sig) ∧ SameStreams (xSegPops pk m sig) (Hints.xmssHints pk m sig)) :=
  (verify_lean_xmss_complete_pops_of lxWindowsC C rd σ pk m sig hm hat hv).mono le_rfl le_rfl
    fun _ h σ'' hag => ⟨h σ'' hag, xSegPops_sameStreams pk m sig⟩

end
end LeanVM.Guest.B1.Sig
