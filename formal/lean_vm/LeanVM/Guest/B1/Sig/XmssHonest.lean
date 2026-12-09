/-
  LeanVM.Guest.B1.Sig.XmssHonest

  `verify_lean_xmss`'s commands on a free reader: the names an honest run writes satisfy them.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSig
public import Statement.LeanVmGuestProver
public import LeanVM.Guest.Value.Tower
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Word
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Fin

/-!
# `verify_lean_xmss`, honestly

`xHonest` gives each name the word an honest run writes for a key, a message and a signature: the
hints' words, the range checks' witnesses from memory, the dispatches' products and encodings; a
`KECCAK`'s written words that only the free reader's tokens read are `0`, and the digest's two
cells are the encodings of its bytes. On the free reader of a memory holding its first `256`
words and the claim, `xmssRef_honest`: when the signature verifies, the commands hold (each
`KECCAK` holds of any words of its lengths; the product is `g^147` because the digest is a
codeword, `xh_sum`; each window's `his[w]` is the leaf index shifted, `xh_his_pin`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The honest words -/

section Honest

variable (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)

/-- The message digest the signature's randomizer gives. -/
noncomputable def xhD : HashSig.Digest :=
  Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600 pk.parameter pk.root sig.leafIndex m
    sig.randomizer)

/-- Byte `g` of the digest. -/
noncomputable def xhByte (g : ℕ) : ℕ := (xhD pk m sig).toNat / 2 ^ (8 * g) % 256

/-- Window `w` of the leaf index. -/
def xhWin (w : ℕ) : ℕ := sig.leafIndex.val / 2 ^ (8 * w) % 256

/-- The chain ends the signature's values reach. -/
noncomputable def xhEnds : List HashSig.Digest :=
  (List.finRange LeanXmss.chainCount).map fun i ↦ Id.run (LeanXmss.Verification.recoverChain (m := Id)
    keccakF1600 pk.parameter sig.leafIndex i (HashSig.digestDigits (xhD pk m sig) i) (sig.chainValues i))

/-- `digit_product` after group `g`. -/
noncomputable def xhProd : ℕ → E
  | 0 => word (2 ^ digitSum4 (xhByte pk m sig 0)) 0
  | g + 1 => xhProd g * word (2 ^ digitSum4 (xhByte pk m sig (g + 1))) 0

/-- The encoding after group `g`, as `encTerm` folds it. -/
noncomputable def xhEnc : ℕ → E
  | 0 => encConst 0 (xhByte pk m sig 0)
  | g + 1 =>
    if g + 1 = 16 then encConst 16 (xhByte pk m sig 16)
    else if xhByte pk m sig (g + 1) = 0 then xhEnc g
    else xhEnc g + encConst (g + 1) (xhByte pk m sig (g + 1))

end Honest

/-- The word at `g^i`, `0` where the memory has none: a range check's witness. -/
def memAt (rd : K → Option E) (i : ℕ) : E := (rd (addressOfIndex i)).getD 0

/-- **The names' honest words** for the key `pk`, the message `m`, the signature `sig` and the
claim's pointer `p`, over the memory `rd`: the hints' words, the range checks' witnesses, the
dispatches' products and encodings; the `KECCAK`s' written words that only tokens or the free
reader read are `0`. -/
noncomputable def xHonest (rd : K → Option E) (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message)
    (sig : LeanXmss.SignatureFields) (p : E) : XName → E
  | .signer => p
  | .sk j => (digestCells (Node.LeanXmssClaim.toClaim (pk.toPublicKey, m))).getD j 0
  | .c i => (Node.LeanXmssClaim.cells (pk.toPublicKey, m)).getD i 0
  | .his w => eOfNat (sig.leafIndex.val / 2 ^ (8 * w))
  | .win w => gen ^ xhWin sig w
  | .rcw w j => if j = 0 then gen ^ (255 - xhWin sig w)
      else if j = 1 then memAt rd (xhWin sig w) else memAt rd (255 - xhWin sig w)
  | .st k => (Prover.wotsStream (xhEnds pk m sig)).getD k 0
  | .dt _ => 0
  | .dig j => if j = 0 then xhEnc pk m sig 15 else xhEnc pk m sig 17
  | .grp g => gen ^ xhByte pk m sig g
  | .rc g j => if j = 0 then gen ^ (255 - xhByte pk m sig g)
      else if j = 1 then memAt rd (xhByte pk m sig g) else memAt rd (255 - xhByte pk m sig g)
  | .ctk .. => 0
  | .prod g => xhProd pk m sig g
  | .enc g => xhEnc pk m sig g
  | .tk _ => 0

/-! ## Commands on a free reader -/

section Free

variable {X : Type} {rd : Reader} {ρ : X → E}

/-- On a free reader a `KECCAK` holds of any words of the right lengths. -/
theorem keccak_free (hfree : rd.free = true) {msgs : List (Tm X)} {tok : Tm X} {outs : List (Tm X)}
    {imm : ℕ} {f : KeccakFlags} (hm : msgs.length = 9) (ho : outs.length ≤ 3) :
    Cmd.Sat rd ρ (.keccak msgs tok outs imm f) :=
  ⟨by simpa using hm, by simpa using ho, .inl hfree⟩

theorem satList_of_forall {cs : List (Cmd X)} (h : ∀ c ∈ cs, Cmd.Sat rd ρ c) : Cmd.SatList rd ρ cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih => exact ⟨h c (by simp), ih fun c' hc' => h c' (by simp [hc'])⟩

end Free

/-- **A chain's rows hold on a free reader.** -/
theorem lxChain_free {rd : Reader} {ρ : XName → E} (hfree : rd.free = true) (g v t i d : ℕ) :
    Cmd.SatList rd ρ (lxChain g v t i d) := by
  unfold lxChain
  split_ifs
  · trivial
  · exact ⟨keccak_free hfree rfl (by simp), trivial⟩
  · refine ⟨keccak_free hfree rfl (by simp), satList_of_forall fun c hc => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
    split_ifs
    · exact keccak_free hfree rfl (by simp)
    · exact keccak_free hfree rfl (by simp)

/-- **A window's nodes hold on a free reader.** -/
theorem xNode_free {rd : Reader} {ρ : XName → E} (hfree : rd.free = true) (w b r : ℕ) :
    Cmd.Sat rd ρ (xNode w b r) := by
  unfold xNode
  split_ifs
  · exact keccak_free hfree rfl (by simp)
  · exact keccak_free hfree rfl (by simp)

/-! ## Range checks -/

theorem loadHolds_memAt {rd : K → Option E} {i : ℕ} (h : (rd (addressOfIndex i)).isSome = true) :
    LoadHolds rd (gen ^ i) 0 (memAt rd i) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [gen_pow_eq_ofK]
  refine ⟨ofK_isInK _, ?_⟩
  simp only [limb_ofK, memAt, hw, Option.getD_some]
  simpa [addressOfIndex] using hw

/-- `g^255`, an 8-bit dispatch's bound. -/
theorem xBound_eq : xBound = gen ^ 255 := by
  rw [gen_pow_eq_ofK, ← gpowK_eq (by decide)]
  have h : gpowK 255 = K.ofBits 9223372036854810629 := by decide +kernel
  rw [h]
  rfl

/-- `g^147`, the target sum. -/
theorem xTargetW_eq : xTargetW = gen ^ 147 := by
  rw [gen_pow_eq_ofK, ← gpowK_eq (by decide)]
  have h : gpowK 147 = K.ofBits 170393600 := by decide +kernel
  rw [h]
  rfl

/-- **An 8-bit range check of `g^a`**, `a < 256`, on a memory holding its first `256` words. -/
theorem range_honest {X : Type} {rd : Reader} {ρ : X → E}
    (hm : ∀ i < 256, (rd.read (addressOfIndex i)).isSome = true) {a : ℕ} (ha : a < 256) {x y t1 t2 : Tm X}
    (hx : x.eval ρ = gen ^ a) (hy : y.eval ρ = gen ^ (255 - a))
    (h1 : t1.eval ρ = memAt rd.read a) (h2 : t2.eval ρ = memAt rd.read (255 - a)) :
    Cmd.Sat rd ρ (.range x y t1 t2 (.const xBound)) := by
  simp only [Cmd.Sat, Tm.eval, hx, hy, h1, h2]
  refine ⟨loadHolds_memAt (hm a ha), ?_, loadHolds_memAt (hm _ (by omega))⟩
  rw [xBound_eq, ← pow_add]
  congr 1
  omega

/-! ## The codeword -/

section Codeword

variable (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)

/-- **The product is `g` to the digit sums so far.** -/
theorem xhProd_eq : ∀ g, xhProd pk m sig g = gen ^ ∑ j ∈ Finset.range (g + 1), digitSum4 (xhByte pk m sig j)
  | 0 => by
    rw [xhProd, word_two_pow (by have := digitSum4_le (xhByte pk m sig 0); omega)]
    simp
  | g + 1 => by
    rw [xhProd, xhProd_eq g, word_two_pow (by have := digitSum4_le (xhByte pk m sig (g + 1)); omega),
      ← pow_add, Finset.sum_range_succ _ (g + 1)]

/-- Digit `i` of a digest is digit `i mod 4` of its byte `i / 4`, most significant first. -/
theorem digestDigits_val (D : HashSig.Digest) {i : ℕ} (hi : i < 72) :
    (HashSig.digestDigits D (⟨i, hi⟩ : Fin 72)).val = byteDigit (D.toNat / 2 ^ (8 * (i / 4)) % 256) (i % 4) := by
  change (BitVec.extractLsb' (8 * (i / 4) + 6 - 2 * (i % 4)) 2 D).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hj := Nat.mod_lt i (show 0 < 4 by norm_num)
  rw [show 8 * (i / 4) + 6 - 2 * (i % 4) = 8 * (i / 4) + (6 - 2 * (i % 4)) by omega, pow_add,
    ← Nat.div_div_eq_div_mul, byteDigit]
  generalize D.toNat / 2 ^ (8 * (i / 4)) = n
  generalize i % 4 = j at hj ⊢
  interval_cases j <;> simp <;> omega

/-- Sums over the `4 n` digits of `n` groups. -/
theorem sum_digits (f : ℕ → ℕ → ℕ) : ∀ n, ∑ i ∈ Finset.range (4 * n), f (i / 4) (i % 4) =
    ∑ g ∈ Finset.range n, (f g 0 + f g 1 + f g 2 + f g 3)
  | 0 => by simp
  | n + 1 => by
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, sum_digits f n,
      Finset.sum_range_succ]
    simp only [show (4 * n) / 4 = n by omega, show (4 * n + 1) / 4 = n by omega,
      show (4 * n + 1 + 1) / 4 = n by omega, show (4 * n + 1 + 1 + 1) / 4 = n by omega,
      show (4 * n) % 4 = 0 by omega, show (4 * n + 1) % 4 = 1 by omega,
      show (4 * n + 1 + 1) % 4 = 2 by omega, show (4 * n + 1 + 1 + 1) % 4 = 3 by omega]
    ring

/-- A codeword's digits summed by byte. -/
theorem digitSum_bytes (D : HashSig.Digest) :
    HashSig.digitSum (HashSig.digestDigits D : LeanXmss.Encoding) =
      ∑ g ∈ Finset.range 18, digitSum4 (D.toNat / 2 ^ (8 * g) % 256) := by
  rw [HashSig.digitSum, List.sum_ofFn]
  have h := sum_digits (fun q j => byteDigit (D.toNat / 2 ^ (8 * q) % 256) j) 18
  simp only [show (4 * 18 : ℕ) = 72 from rfl] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [digitSum4]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => digestDigits_val D i.isLt

/-- **A verifying signature's digest is a codeword.** -/
theorem xh_valid (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    LeanXmss.Codeword.Valid (xhD pk m sig) := by
  by_contra h
  unfold xhD at h
  simp only [LeanXmss.Verification.verifyFields, LeanXmss.Verification.otsLeaf,
    LeanXmss.Codeword.decode, Id.run_bind, h, ite_false] at hv
  simp at hv

/-- **A verifying signature's bytes' digit sums add up to the target.** -/
theorem xh_sum (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    ∑ g ∈ Finset.range 18, digitSum4 (xhByte pk m sig g) = 147 := by
  have := xh_valid pk m sig hv
  rw [LeanXmss.Codeword.Valid, digitSum_bytes] at this
  exact this

theorem xhProd_target (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    xhProd pk m sig 17 = xTargetW := by
  rw [xhProd_eq, xh_sum pk m sig hv, xTargetW_eq]

end Codeword

/-- **The index pins**: `his[w]` is `his[w + 1] x^8` plus window `w`, the top one window `3` alone. -/
theorem xh_his_pin (sig : LeanXmss.SignatureFields) {w : ℕ} (hw : w < 4) :
    eOfNat (sig.leafIndex.val / 2 ^ (8 * w)) =
      (if w = 3 then word (xhWin sig w) 0
      else if xhWin sig w = 0 then eOfNat (sig.leafIndex.val / 2 ^ (8 * (w + 1))) * word 256 0
      else eOfNat (sig.leafIndex.val / 2 ^ (8 * (w + 1))) * word 256 0 + word (xhWin sig w) 0) := by
  have hL : sig.leafIndex.val < 2 ^ 32 := sig.leafIndex.isLt
  unfold xhWin
  have hk : sig.leafIndex.val / 2 ^ (8 * w) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  split
  · rename_i h3
    subst h3
    have e : (2 : ℕ) ^ (8 * 3) * 256 = 2 ^ 32 := by norm_num
    rw [word_eOfNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [e]; exact hL))]
  · have hd : sig.leafIndex.val / 2 ^ (8 * w) =
        256 * (sig.leafIndex.val / 2 ^ (8 * (w + 1))) + sig.leafIndex.val / 2 ^ (8 * w) % 256 := by
      rw [show 8 * (w + 1) = 8 * w + 8 by ring, pow_add, ← Nat.div_div_eq_div_mul,
        show (2 : ℕ) ^ 8 = 256 by norm_num]
      omega
    have hq : sig.leafIndex.val / 2 ^ (8 * (w + 1)) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hL
    have hmul : eOfNat (sig.leafIndex.val / 2 ^ (8 * (w + 1))) * word 256 0 =
        eOfNat (2 ^ 8 * (sig.leafIndex.val / 2 ^ (8 * (w + 1)))) := by
      rw [word_eOfNat, mul_comm, show (256 : ℕ) = 2 ^ 8 from rfl, eOfNat_two_pow_mul (by omega)]
    rw [hmul]
    split
    · rename_i h0
      rw [hd, h0]
      congr 1
    · rw [word_eOfNat, eOfNat_add_of_lt (by omega)]
      congr 1

/-! ## The commands hold of the honest words -/

section Sat

variable {read : K → Option E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields} {p : E}

theorem xhByte_lt (g : ℕ) : xhByte pk m sig g < 256 := Nat.mod_lt _ (by norm_num)

theorem xhWin_lt (w : ℕ) : xhWin sig w < 256 := Nat.mod_lt _ (by norm_num)

/-- Group `g`'s arm at its honest byte. -/
theorem xh_group (g : ℕ) :
    Cmd.SatList (Reader.freeOf read) (xHonest read pk m sig p) (lxGroup g (xhByte pk m sig g)) := by
  rw [lxGroup, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun j _ _ => lxChain_free rfl _ _ _ _ _, ?_, ?_, trivial⟩
  · cases g <;> rfl
  · cases g with
    | zero => rfl
    | succ g =>
      show xhEnc pk m sig (g + 1) = (encTerm (g + 1) (xhByte pk m sig (g + 1))).eval _
      by_cases h16 : g + 1 = 16
      · obtain rfl : g = 15 := by omega
        rfl
      · rw [xhEnc, encTerm]
        simp only [h16, ↓reduceIte, Nat.add_one_sub_one]
        by_cases h0 : xhByte pk m sig (g + 1) = 0
        · simp only [h0, ↓reduceIte]; rfl
        · simp only [h0, ↓reduceIte]; rfl

/-- Window `w`'s arm at its honest bits. -/
theorem xh_window {w : ℕ} (hw : w < 4) :
    Cmd.SatList (Reader.freeOf read) (xHonest read pk m sig p) (xWindowArm w (xhWin sig w)) := by
  rw [xWindowArm, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun r _ _ => ⟨xNode_free rfl _ _ _, trivial⟩, ?_, trivial⟩
  show (xHonest read pk m sig p (.his w)) = (hisTerm w (xhWin sig w)).eval (xHonest read pk m sig p)
  rw [xHonest, xh_his_pin sig hw, hisTerm]
  split_ifs <;> rfl

/-- **`verify_lean_xmss`'s commands hold of the honest words** on the free reader of a memory
holding its first `256` words and the claim at `p`, when `sig` verifies `m` under `pk`. -/
theorem xmssRef_honest (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true)
    (hc : XClaimAt read p (Node.LeanXmssClaim.toClaim (pk.toPublicKey, m)))
    (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    Cmd.SatList (Reader.freeOf read) (xHonest read pk m sig p) xmssRef := by
  simp only [xmssRef, Cmd.satList_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [xPrologue, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_unroll]
    refine ⟨⟨hc.1, hc.2, keccak_free rfl rfl (by simp), keccak_free rfl rfl (by simp), trivial⟩,
      fun g _ _ => ⟨range_honest hm (xhByte_lt g) rfl
        rfl rfl rfl, trivial⟩⟩
  · simp only [xGroups, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons]
    refine ⟨fun g _ _ => ⟨(Cmd.satArms_iff 0 _).mpr ⟨xhByte pk m sig g, by simpa using xhByte_lt g,
      by rw [Nat.zero_add]; exact gen_pow_eq_ofK _, by simpa using xh_group g⟩, trivial⟩, rfl, rfl, xhProd_target pk m sig hv, trivial⟩
  · simp only [xLeaf, Cmd.satList_cons]
    exact ⟨keccak_free rfl rfl (by simp), satList_of_forall fun c hc => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
      exact keccak_free rfl (by simp) (by simp)⟩
  · rw [Cmd.satList_unroll]
    intro w _ hw
    simp only [xWindow, Cmd.satList_cons]
    refine ⟨range_honest hm (xhWin_lt w) rfl rfl rfl rfl, (Cmd.satArms_iff 0 _).mpr ⟨xhWin sig w, by simpa using xhWin_lt w,
        by rw [Nat.zero_add]; exact gen_pow_eq_ofK _, by simpa using xh_window hw⟩, trivial⟩

end Sat

end
end LeanVM.Guest.B1.Sig
