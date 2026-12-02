/-
  LeanVM.Guest.B1.KeccakGkr.VkHead

  `verify_keccak`'s head: `pack_g`, `y`'s bits, `step_g`, `rem_g`.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.CopyLoop
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# `y` in the exponent

With the table's height `τ` (`tau_g = g^τ`), `pack_g = g^(τ - 4)` and `y_g = g^(τ - 3)`; the
hinted bits of `y = τ - 3`, pinned boolean, give `step_g = g^(y / 16)` and `rem_g = g^(y % 16)`,
which `assert step_g^16·rem_g = y_g` ties back to `y`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- `INV_GEN^4`, as the data writes it, is `g⁻⁴`. -/
theorem word_ginv4_mul : word 8070450532247928836 0 * gen ^ 4 = 1 := by
  rw [show gen ^ 4 = ofK (K.ofBits 16) by rw [← word_two_pow (a := 4) (by decide)]; exact word_eOfNat _,
    show word 8070450532247928836 0 = ofK (K.ofBits 8070450532247928836) from word_eOfNat _,
    ← ofK_mul, show K.ofBits 8070450532247928836 * K.ofBits 16 = 1 by decide +kernel, ofK_one]

theorem word_3 : word 3 0 = gen ^ 2 ^ 0 + 1 := by
  rw [word_eOfNat, show (3 : ℕ) = 2 ^ 1 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one, ← word_eOfNat,
    word_two_pow (by decide)]; simp

theorem word_5 : word 5 0 = gen ^ 2 ^ 1 + 1 := by
  rw [word_eOfNat, show (5 : ℕ) = 2 ^ 2 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one, ← word_eOfNat,
    word_two_pow (by decide)]; norm_num

theorem word_17 : word 17 0 = gen ^ 2 ^ 2 + 1 := by
  rw [word_eOfNat, show (17 : ℕ) = 2 ^ 4 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one, ← word_eOfNat,
    word_two_pow (by decide)]; norm_num

theorem word_257 : word 257 0 = gen ^ 2 ^ 3 + 1 := by
  rw [word_eOfNat, show (257 : ℕ) = 2 ^ 8 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one, ← word_eOfNat,
    word_two_pow (by decide)]; norm_num

/-- **`y` in the exponent**: `step_g = g^⌊y/16⌋` (value `29`, from bit `4`) and
`rem_g = g^(y % 16)` (value `48`, from bits `0 .. 3`), `y = τ - 3`. -/
theorem vkBits_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vkBitsT next kret) :
    σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) ∧ σ (.n (val% «verify_keccak» "s5#1")) = gen ^ (τ - 3) ∧
      σ (.n 29) = gen ^ ((τ - 3) / krStep) ∧ σ (.n 48) = gen ^ ((τ - 3) % krStep) ∧ next := by
  simp only [vkBitsT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e17, e18, e19, e20, -, b0, b1, b2, b3, b4, e26, e27, e28, e29, e30, e31, e32, e33, e34,
    e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52,
    e53, e54, e55, heq, hn⟩ := h
  have h18 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) := by
    rw [e18, htg, e17, show τ = τ - 4 + 4 by omega, pow_add, mul_assoc, mul_comm (gen ^ 4),
      word_ginv4_mul, mul_one]
    congr 1
  have h20 : σ (.n (val% «verify_keccak» "s5#1")) = gen ^ (τ - 3) := by
    rw [e20, h18, e19, word_gen, ← pow_succ]; congr 1; omega
  -- the step: bit 4
  set c : ℕ → E := fun k ↦ σ (.n (25 + k)) with hc
  have hcb : ∀ k < 1, c k * c k = c k := by
    intro k hk
    interval_cases k
    exact b4.symm
  have h29 : σ (.n 29) = ∏ j ∈ Finset.range 1, (1 + c j * (gen ^ 2 ^ j + 1)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hc]
    rw [e29, e28, e27, e26]
    simp only [word_one, Nat.reduceAdd, word_3]
  rw [prod_gen_pow_of_bool hcb] at h29
  set S := bitsVal (fun j ↦ decide (c j = 1)) 1 with hS
  have hSlt : S < 2 := bitsVal_lt _ 1
  -- the remainder: bits 0 .. 3
  set r : ℕ → E := fun k ↦ σ (.n (21 + k)) with hr
  have hrb : ∀ k < 4, r k * r k = r k := by
    intro k hk
    interval_cases k
    · exact b0.symm
    · exact b1.symm
    · exact b2.symm
    · exact b3.symm
  have h48 : σ (.n 48) = ∏ j ∈ Finset.range 4, (1 + r j * (gen ^ 2 ^ j + 1)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hr]
    rw [e48, e47, e46, e45, e44, e43, e42, e41, e40, e39, e38, e37, e36, e35, e34, e33, e32, e31,
      e30]
    simp only [word_one, Nat.reduceAdd, word_3, word_5, word_17, word_257]
  rw [prod_gen_pow_of_bool hrb] at h48
  set R := bitsVal (fun j ↦ decide (r j = 1)) 4 with hR
  have hRlt : R < 16 := bitsVal_lt _ 4
  -- the check
  have hchk : gen ^ (16 * S + R) = gen ^ (τ - 3) := by
    have := eq_of_add_eq_zero' heq
    rw [e53, e52, e51, e50, e49, h29, h48, e55, e54, h18, word_gen, ← pow_succ] at this
    rw [show 16 * S + R = S + S + (S + S) + (S + S + (S + S)) + (S + S + (S + S) + (S + S + (S + S)))
      + R by ring]
    simp only [pow_add]
    rw [this]
    congr 1; omega
  have hy := gen_pow_inj (by omega) (by omega) hchk
  refine ⟨h18, h20, ?_, ?_, hn⟩
  · rw [h29]; congr 1; simp only [krStep]; omega
  · rw [h48]; congr 1; simp only [krStep]; omega

/-! ## Copies, the point, the squeezes -/

theorem copyWordsT_holds {src dst : V} {sOff dOff b n : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (copyWordsT src dst sOff dOff b n) next kret) :
    (∀ i < n, LoadHolds rd (σ src) (sOff + i) (σ (.n (b + i))) ∧
      LoadHolds rd (σ dst) (dOff + i) (σ (.n (b + i)))) ∧ next := by
  rw [copyWordsT, holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  refine ⟨fun i hi ↦ ?_, h.2⟩
  have := h.1 i hi
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at this
  exact this

/-- A squeeze with nothing waiting. -/
theorem sqZeroT_holds {capb o : ℕ} {cap : List E} (hcap : (cap5 capb).map σ = cap)
    (hz : ∀ k < 4, σ (.n ((val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[1]") + k)) = 0) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (sqZeroT capb o) next kret) :
    σ (.n o) = (⟨cap, []⟩ : Fs).squeeze.1 ∧
      (cap5 (o + 8)).map σ = (⟨cap, []⟩ : Fs).squeeze.2.cap ∧ next := by
  rw [sqZeroT] at h
  simp only [keccakA, Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨hk, hn⟩ := h
  have hin : ([V.n (val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[2]"), .n (val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[3]"), .n (val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[4]")] ++ cap5 capb).map σ =
      rateOf (⟨cap, []⟩ : Fs).pend ++ (⟨cap, []⟩ : Fs).cap := by
    rw [List.map_append, hcap, rateOf_nil]
    simp [hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]
  have := squeeze_atom (s := ⟨cap, []⟩) hk hin (b := o) rfl
  refine ⟨this.1, ?_, hn⟩
  rw [← this.2]
  simp [cap5, List.range_succ]

/-- **The segment's grind** of `3` bits, where `grind_check` is sound: the nonce at the cursor's
word `0`, the grind passing, its challenge (value `77`) and capacity (`85 ..`), and the zero cells
the later squeezes read. -/
theorem vkGrindT_holds (hG : GcSoundOn rd 3) (ht : WinTabs rd (σ (.n (val% «verify_keccak» "tabs"))))
    {cap0 : List E} (hcap : (cap5 12).map σ = cap0) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ vkGrindT next kret) :
    LoadHolds rd (σ (.n (val% «verify_keccak» "cursor@1"))) 0 (σ (.n 69)) ∧
      (⟨cap0, []⟩ : Fs).GrindOk segGrindBits (σ (.n 69)) ∧
      (⟨cap0, []⟩ : Fs).grindSqueeze segGrindBits (σ (.n 69)) =
        (σ (.n 77), ⟨(cap5 85).map σ, []⟩) ∧
      (∀ k < 4, σ (.n ((val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[1]") + k)) = 0) ∧ next := by
  simp only [vkGrindT, holdsList_append, holds_fsNonceT, holds_padRunT, PadRunOk, keccakA,
    Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨⟨ln, pn⟩, ⟨-, z1, z2, z3, z4⟩, hk, h⟩ := h
  obtain ⟨pow, hn⟩ := hG ht h
  have sn := fsNonce_scalar pn
  have hgs := grind_atom (s := ⟨cap0, []⟩) (n := σ (.n 69)) (bits := segGrindBits) (o := 77)
    (by rw [segGrindBits_eq]; decide) (by simp [rateScalars]) hk (by
      rw [← hcap]
      dsimp only [List.nil_append]
      rw [rateOf_one, ← sn]
      simp only [List.map_cons, List.map_append, z1, z2, z3, z4]
      rfl) (by rw [segGrindBits_eq]; exact pow)
  refine ⟨ln, hgs.1, ?_, fun k hk ↦ ?_, hn⟩
  · rw [hgs.2]
    rfl
  · interval_cases k
    · exact z1
    · exact z2
    · exact z3
    · exact z4

/-- **The segment's grind and the five squeezes**: the segment coordinate, then the five lane
coordinates. -/
theorem vkSqueezesT_holds (hG : GcSoundOn rd 3)
    (ht : WinTabs rd (σ (.n (val% «verify_keccak» "tabs")))) {cap0 : List E}
    (hcap : (cap5 12).map σ = cap0) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ vkSqueezesT next kret) :
    LoadHolds rd (σ (.n (val% «verify_keccak» "cursor@1"))) 0 (σ (.n 69)) ∧
      (⟨cap0, []⟩ : Fs).GrindOk segGrindBits (σ (.n 69)) ∧
      (⟨cap0, []⟩ : Fs).grindSqueeze segGrindBits (σ (.n 69)) =
        (σ (.n (val% «verify_keccak» "nxt[0]@1")), ⟨(cap5 85).map σ, []⟩) ∧
      (⟨(cap5 85).map σ, []⟩ : Fs).squeezeN 5 =
        ((List.range 5).map (fun i ↦ σ (.n (155 + 13 * i))), ⟨(cap5 215).map σ, []⟩) ∧
      LoadHolds rd (σ (.n (val% «verify_keccak» "segment"))) 0 (σ (.n (val% «verify_keccak» "nxt[0]@1"))) ∧
      (∀ i < 5, LoadHolds rd (σ (.n (val% «verify_keccak» "r_lane"))) i (σ (.n (155 + 13 * i)))) ∧ next := by
  rw [vkSqueezesT, holdsList_append, holdsList_append, holdsList_range_flatten _ _
    (fun _ ↦ rfl)] at h
  obtain ⟨ln, hok, hgs, hz, h⟩ := vkGrindT_holds hG ht hcap h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨l86, -, hall, hn⟩ := h
  have step : ∀ i < 5, σ (.n (155 + 13 * i)) =
        (⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.1 ∧
      (cap5 (163 + 13 * i)).map σ =
        (⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.2.cap ∧
      LoadHolds rd (σ (.n (val% «verify_keccak» "r_lane"))) i (σ (.n (155 + 13 * i))) := by
    intro i hi
    have hb := hall i hi
    rw [holdsList_append] at hb
    obtain ⟨q1, q2, hb⟩ := sqZeroT_holds rfl hz hb
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hb
    refine ⟨q1, ?_, hb⟩
    rw [← q2]; congr 2; omega
  refine ⟨ln, hok, hgs, ?_, l86, fun i hi ↦ (step i hi).2.2, hn⟩
  have hs : ∀ i < 5, (⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.2 =
      ⟨(cap5 (163 + 13 * i)).map σ, []⟩ := by
    intro i hi
    rw [show (⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.2 =
      ⟨(⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.2.cap, []⟩ from rfl,
      ← (step i hi).2.1]
  have s0 := step 0 (by omega); have s1 := step 1 (by omega); have s2 := step 2 (by omega)
  have s3 := step 3 (by omega); have s4 := step 4 (by omega)
  have h0 := hs 0 (by omega); have h1 := hs 1 (by omega); have h2 := hs 2 (by omega)
  have h3 := hs 3 (by omega); have h4 := hs 4 (by omega)
  simp only [↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.one_ne_zero,
    OfNat.ofNat_ne_zero] at s0 s1 s2 s3 s4 h0 h1 h2 h3 h4
  simp only [Fs.squeezeN, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, Nat.reduceMul, Nat.reduceAdd]
  rw [h0, h1, h2, h3, h4, ← s0.1, ← s1.1, ← s2.1, ← s3.1, ← s4.1]

/-- **`verify_keccak`'s head**, where `grind_check` of `3` bits is sound. -/
theorem vkHeadT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    (hG : GcSoundOn rd 3) (ht : WinTabs rd (σ (.n (val% «verify_keccak» "tabs"))))
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vkHeadT next kret) :
    σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) ∧ σ (.n (val% «verify_keccak» "s5#1")) = gen ^ (τ - 3) ∧
    σ (.n 29) = gen ^ ((τ - 3) / krStep) ∧ σ (.n 48) = gen ^ ((τ - 3) % krStep) ∧
    (∀ i < 4, LoadHolds rd (σ (.n (val% «verify_keccak» "chi"))) i (σ (.n ((val% «verify_keccak» "s14.u0.s0#0") + i))) ∧
      LoadHolds rd (σ (.n (val% «verify_keccak» "z_vals"))) i (σ (.n ((val% «verify_keccak» "s14.u0.s0#0") + i)))) ∧
    (1 + σ (.n (val% «verify_keccak» "pack_g")) ≠ 0 → C name% «verify_keccak_loop0» [1, σ (.n (val% «verify_keccak» "pack_g")), σ (.n (val% «verify_keccak» "point")),
        σ (.n (val% «verify_keccak» "chi")) * gen ^ 4] []) ∧
    σ (.n (val% «verify_keccak» "segment")) = σ (.n (val% «verify_keccak» "point")) * σ (.n (val% «verify_keccak» "pack_g")) ∧
    LoadHolds rd (σ (.n (val% «verify_keccak» "cursor@1"))) 0 (σ (.n 69)) ∧
    (⟨[σ (.n (val% «verify_keccak» "fs0@1")), σ (.n (val% «verify_keccak» "fs1@1")), σ (.n (val% «verify_keccak» "fs2@1")), σ (.n (val% «verify_keccak» "fs3@1")), σ (.n (val% «verify_keccak» "fs4@1"))], []⟩ : Fs).GrindOk
      segGrindBits (σ (.n 69)) ∧
    (⟨[σ (.n (val% «verify_keccak» "fs0@1")), σ (.n (val% «verify_keccak» "fs1@1")), σ (.n (val% «verify_keccak» "fs2@1")), σ (.n (val% «verify_keccak» "fs3@1")), σ (.n (val% «verify_keccak» "fs4@1"))], []⟩ : Fs).grindSqueeze
      segGrindBits (σ (.n 69)) = (σ (.n (val% «verify_keccak» "nxt[0]@1")), ⟨(cap5 85).map σ, []⟩) ∧
    (⟨(cap5 85).map σ, []⟩ : Fs).squeezeN 5 =
      ((List.range 5).map (fun i ↦ σ (.n (155 + 13 * i))), ⟨(cap5 215).map σ, []⟩) ∧
    LoadHolds rd (σ (.n (val% «verify_keccak» "segment"))) 0 (σ (.n (val% «verify_keccak» "nxt[0]@1"))) ∧
    (∀ i < 5, LoadHolds rd (σ (.n (val% «verify_keccak» "r_lane"))) i (σ (.n (155 + 13 * i)))) ∧
    (LoadHolds rd (σ (.n (val% «verify_keccak» "cursor@1"))) 1 (σ (.n (val% «verify_keccak» "x@1"))) ∧ FsPackOk σ (.n (val% «verify_keccak» "x@1")) (220 + 1) dsObserve) ∧
    next := by
  rw [vkHeadT, holdsList_append, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append, holdsList_map_atoms] at h
  obtain ⟨hcp, h⟩ := h
  simp only [Atom.Holds] at hcp
  obtain ⟨h18, h20, h34, h48, h⟩ := vkBits_holds hτ1 hτ2 htg h
  obtain ⟨hcw, h⟩ := copyWordsT_holds h
  simp only [vkPointT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e57, e58, -, e60, e61, e62, e63, e64, -, hcall, e65, h⟩ := h
  have hcap : (cap5 12).map σ = [σ (.n (val% «verify_keccak» "fs0@1")), σ (.n (val% «verify_keccak» "fs1@1")), σ (.n (val% «verify_keccak» "fs2@1")), σ (.n (val% «verify_keccak» "fs3@1")), σ (.n (val% «verify_keccak» "fs4@1"))] := by
    simp only [cap5, List.map_cons, List.map_nil]
    rw [hcp 0 (by omega), hcp 1 (by omega), hcp 2 (by omega), hcp 3 (by omega), hcp 4 (by omega)]
  obtain ⟨ln, hok, hgs, q5, l86, lr, h⟩ := vkSqueezesT_holds hG ht hcap h
  obtain ⟨⟨lv, pv⟩, hn⟩ := (holds_fsNextT _ _ _ _ _).1 h
  refine ⟨h18, h20, h34, h48, fun i hi ↦ ⟨by simpa using (hcw i hi).1, by simpa using (hcw i hi).2⟩,
    fun hne ↦ ?_, e65, ln, hok, hgs, q5, l86, lr, ⟨lv, pv⟩, hn⟩
  have := hcall (by rw [e61, e60, word_one]; exact hne)
  simp only [List.map_cons, List.map_nil, e62, e64, e63, word_one, word_16] at this
  exact this

end
end LeanVM.Guest.B1.VerifySub
